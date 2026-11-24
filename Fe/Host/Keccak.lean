/-!
# Keccak-256

The hash the EVM's `KECCAK256` computes: the Keccak-f[1600] sponge with rate 136 bytes, capacity
512 bits and the original Keccak padding (`0x01 … 0x80`).  `sha3_256` is the same sponge with
the FIPS 202 padding (`0x06 … 0x80`), which the tests check against further vectors.
-/

namespace Fe.Host.Keccak

def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of lane `x + 5 * y`. -/
def rotations : Array UInt64 := #[
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

def rotl (x n : UInt64) : UInt64 := if n == 0 then x else (x <<< n) ||| (x >>> (64 - n))

def round (a : Array UInt64) (rc : UInt64) : Array UInt64 := Id.run do
  let lane := fun (a : Array UInt64) (x y : Nat) => a[x % 5 + 5 * (y % 5)]!
  -- θ
  let c := (List.range 5).toArray.map fun x =>
    lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (List.range 5).toArray.map fun x => c[(x + 4) % 5]! ^^^ rotl c[(x + 1) % 5]! 1
  let a := (List.range 25).toArray.map fun i => a[i]! ^^^ d[i % 5]!
  -- ρ and π
  let mut b := Array.replicate 25 (0 : UInt64)
  for x in List.range 5 do
    for y in List.range 5 do
      b := b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rotl (lane a x y) rotations[x + 5 * y]!)
  -- χ and ι
  let a := (List.range 25).toArray.map fun i =>
    let (x, y) := (i % 5, i / 5)
    lane b x y ^^^ (~~~(lane b (x + 1) y) &&& lane b (x + 2) y)
  a.set! 0 (a[0]! ^^^ rc)

def permute (a : Array UInt64) : Array UInt64 := roundConstants.foldl round a

def rate : Nat := 136

/-- The 32-byte digest of `input` with the padding whose first byte is `pad`. -/
def sponge (pad : UInt8) (input : ByteArray) : ByteArray := Id.run do
  let len := input.size
  let blocks := len / rate + 1
  let mut padded := input ++ ⟨Array.replicate (blocks * rate - len) 0⟩
  padded := padded.set! len (padded.get! len ||| pad)
  padded := padded.set! (blocks * rate - 1) (padded.get! (blocks * rate - 1) ||| 0x80)
  let mut state := Array.replicate 25 (0 : UInt64)
  for block in List.range blocks do
    for i in List.range (rate / 8) do
      let word := (List.range 8).foldl
        (fun w j => w ||| ((padded.get! (block * rate + 8 * i + j)).toUInt64 <<< (8 * j).toUInt64)) 0
      state := state.set! i (state[i]! ^^^ word)
    state := permute state
  let mut out := ByteArray.empty
  for i in List.range 4 do
    for j in List.range 8 do
      out := out.push ((state[i]! >>> (8 * j).toUInt64).toUInt8)
  out

def keccak256 (input : ByteArray) : ByteArray := sponge 0x01 input

def sha3_256 (input : ByteArray) : ByteArray := sponge 0x06 input

end Fe.Host.Keccak
