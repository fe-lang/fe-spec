import Fe.IR.Program

/-!
# Integer arithmetic

An operation takes the integers its operands are and computes on them as integers, from the
operation's type.  Where the type lacks the exact result, a checked operation fails with
`Panic(0x11)` and a wrapping one reduces modulo `2 ^ bits` into the type's range.  Operations
defined on bit patterns (shifts, bitwise operations, wrapping `pow`) read their operands as the
type's two's-complement bit patterns, as the compiler does (`lower_runtime.rs`,
`Fe/EVM/Int.lean`).

Each function here is total and structural; the interpreter lifts their failures.
-/

namespace Fe.Sem

open Fe.IR

/-- How an operation fails: a `Panic(code)`, or a revert with no data. -/
inductive OpFail where
  | panic (code : Nat)
  | revertEmpty
  deriving Repr, BEq, Inhabited

abbrev OpResult := Except OpFail

/-- An integer type: its width in bits, and whether it is signed. -/
structure IntTy where
  bits : Nat
  signed : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

namespace IntTy

def min (t : IntTy) : Int := if t.signed then -(2 ^ (t.bits - 1)) else 0
def max (t : IntTy) : Int := if t.signed then 2 ^ (t.bits - 1) - 1 else 2 ^ t.bits - 1

def fits (t : IntTy) (n : Int) : Bool := decide (t.min ≤ n ∧ n ≤ t.max)

/-- The type's bit pattern of `n`: `n` modulo `2 ^ bits`. -/
def pattern (t : IntTy) (n : Int) : Nat := (n % (2 ^ t.bits : Nat)).toNat

/-- The value of the type whose bit pattern is `p`. -/
def ofPattern (t : IntTy) (p : Nat) : Int :=
  let p := p % 2 ^ t.bits
  if t.signed && p ≥ 2 ^ (t.bits - 1) then (p : Int) - (2 ^ t.bits : Nat) else p

/-- The value of the type congruent to `n` modulo `2 ^ bits`. -/
def wrap (t : IntTy) (n : Int) : Int := t.ofPattern (t.pattern n)

def checked (t : IntTy) (n : Int) : OpResult Int :=
  if t.fits n then pure n else throw (.panic 0x11)

def clamp (t : IntTy) (n : Int) : Int := if n < t.min then t.min else if t.max < n then t.max else n

/-- `base ^ exp % m`, by binary exponentiation over the `fuel` low bits of `exp`. -/
def powMod (m : Nat) : (fuel : Nat) → (base exp : Nat) → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, base, exp =>
    let rest := powMod m fuel (base * base % m) (exp / 2)
    if exp % 2 = 1 then base % m * rest % m else rest

/-- Checked `a ^ e`: a negative exponent reverts with no data (`lower_runtime.rs` and
    `Fe/EVM/Int.lean`'s `pow`), and a result the type lacks is `Panic(0x11)`.  Beyond an exponent
    of `bits` only the powers of `0`, `1` and `-1` fit, which keeps the computation small. -/
def pow (t : IntTy) (a e : Int) : OpResult Int :=
  if e < 0 then throw .revertEmpty
  else if a = 0 then pure (if e = 0 then 1 else 0)
  else if a = 1 then pure 1
  else if a = -1 then pure (if e % 2 = 0 then 1 else -1)
  else if e > t.bits then throw (.panic 0x11)
  else t.checked (a ^ e.toNat)

/-- Wrapping `a ^ e`: both operands read as bit patterns of the type. -/
def powW (t : IntTy) (a e : Int) : Int :=
  t.ofPattern (powMod (2 ^ t.bits) t.bits (t.pattern a) (t.pattern e))

/-- A left shift by the bit pattern of `b`: the bits that leave the type are dropped. -/
def shl (t : IntTy) (a b : Int) : Int :=
  let n := t.pattern b
  if n ≥ t.bits then 0 else t.wrap (a * 2 ^ n)

/-- A right shift by the bit pattern of `b`, rounding down: logical if unsigned, arithmetic if
    signed (floor division). -/
def shr (t : IntTy) (a b : Int) : Int :=
  let n := t.pattern b
  if n ≥ t.bits then (if a < 0 then -1 else 0) else a.fdiv (2 ^ n)

def bitwise (t : IntTy) (f : Nat → Nat → Nat) (a b : Int) : Int :=
  t.ofPattern (f (t.pattern a) (t.pattern b))

/-- Every bit inverted. -/
def bitNot (t : IntTy) (a : Int) : Int := t.wrap (-a - 1)

def compare (op : CompOp) (a b : Int) : Bool :=
  match op with
  | .eq => a == b
  | .notEq => a != b
  | .lt => decide (a < b)
  | .ltEq => decide (a ≤ b)
  | .gt => decide (b < a)
  | .gtEq => decide (b ≤ a)

/-- A binary operation on two integers of type `t` whose result is an integer: every operator
    but a comparison. -/
def arith (t : IntTy) (op : BinOp) (a b : Int) : OpResult Int :=
  match op with
  | .add .checked => t.checked (a + b)
  | .add .wrapping => pure (t.wrap (a + b))
  | .sub .checked => t.checked (a - b)
  | .sub .wrapping => pure (t.wrap (a - b))
  | .mul .checked => t.checked (a * b)
  | .mul .wrapping => pure (t.wrap (a * b))
  -- Division rounds towards zero; only a signed `MIN / -1` overflows.
  | .div mode =>
    if b = 0 then throw (.panic 0x12)
    else match mode with
      | .checked => t.checked (a.tdiv b)
      | .wrapping => pure (t.wrap (a.tdiv b))
  -- The remainder has the dividend's sign and never overflows.
  | .rem => if b = 0 then throw (.panic 0x12) else pure (a.tmod b)
  | .pow .checked => t.pow a b
  | .pow .wrapping => pure (t.powW a b)
  | .shl => pure (t.shl a b)
  | .shr => pure (t.shr a b)
  | .bitAnd => pure (t.bitwise (· &&& ·) a b)
  | .bitOr => pure (t.bitwise (· ||| ·) a b)
  | .bitXor => pure (t.bitwise (· ^^^ ·) a b)
  | .comp op => pure (if compare op a b then 1 else 0)

def neg (t : IntTy) : Overflow → Int → OpResult Int
  | .checked, a => t.checked (-a)
  | .wrapping, a => pure (t.wrap (-a))

def saturating (t : IntTy) : SaturatingOp → Int → Int → Int
  | .add, a, b => t.clamp (a + b)
  | .sub, a, b => t.clamp (a - b)
  | .mul, a, b => t.clamp (a * b)

/-- The number of zero bits above the highest set bit of `a`'s pattern. -/
def leadingZeros (t : IntTy) (a : Int) : Nat :=
  let p := t.pattern a
  ((List.range t.bits).takeWhile fun n => !p.testBit (t.bits - 1 - n)).length

/-- The number of zero bits below the lowest set bit of `a`'s pattern. -/
def trailingZeros (t : IntTy) (a : Int) : Nat :=
  let p := t.pattern a
  ((List.range t.bits).takeWhile fun n => !p.testBit n).length

/-- The value whose bytes are `a`'s in reverse order. -/
def swapBytes (t : IntTy) (a : Int) : Int :=
  let p := t.pattern a
  t.ofPattern ((List.range (t.bits / 8)).foldl (fun acc n => acc * 256 + p / 256 ^ n % 256) 0)

end IntTy

end Fe.Sem
