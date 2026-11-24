import Fe.IR.Program

/-!
# Libraries

The serializer writes the types and functions whose keys name no item of a contract's own ingot
(those of `core`, `std` and other dependencies) to a library file, which contracts share, and
the rest to the contract's file.  Linking a contract file against its library (`Fe/IR/Json.lean`)
lays out the program's tables with the library's entries first, so a program has the library's
tables as a prefix: `Library.Extends`.  A fact about a library function, stated for every program
that extends the library, then holds for each contract linked against it.
-/

namespace Fe.IR

/-- The target of a library, and its type and function tables, each entry referring to the
    library's entries only, by their places in these tables. -/
structure Library where
  target : Target
  types : Array TypeInfo
  funcs : Array Func
  deriving Repr, BEq, Inhabited

/-- `prog` is for `lib`'s target, and its tables start with `lib`'s: `lib`'s types and functions
    are `prog`'s at the same indices. -/
def Library.Extends (lib : Library) (prog : Program) : Prop :=
  lib.types.toList <+: prog.types.toList ∧ lib.funcs.toList <+: prog.funcs.toList ∧
    prog.target = lib.target

namespace Library.Extends

variable {lib : Library} {prog : Program}

theorem types_get (h : lib.Extends prog) {i : Nat} (hi : i < lib.types.size) :
    prog.types[i]? = lib.types[i]? := by
  obtain ⟨rest, hrest⟩ := h.1
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← hrest,
    List.getElem?_append_left (by simpa using hi)]

theorem funcs_get (h : lib.Extends prog) {i : Nat} (hi : i < lib.funcs.size) :
    prog.funcs[i]? = lib.funcs[i]? := by
  obtain ⟨rest, hrest⟩ := h.2.1
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← hrest,
    List.getElem?_append_left (by simpa using hi)]

theorem types_get_of (h : lib.Extends prog) {i : Nat} {ty : TypeInfo}
    (hl : lib.types[i]? = some ty) : prog.types[i]? = some ty :=
  (h.types_get (Array.getElem?_eq_some_iff.1 hl).1).trans hl

theorem funcs_get_of (h : lib.Extends prog) {i : Nat} {fn : Func}
    (hl : lib.funcs[i]? = some fn) : prog.funcs[i]? = some fn :=
  (h.funcs_get (Array.getElem?_eq_some_iff.1 hl).1).trans hl

theorem types_getElem_of (h : lib.Extends prog) {i : Nat} {ty : TypeInfo}
    (hl : lib.types[i]? = some ty) (hi : i < prog.types.size) : prog.types[i] = ty := by
  have := h.types_get_of hl
  rw [Array.getElem?_eq_getElem hi] at this
  exact Option.some.inj this

theorem funcs_getElem_of (h : lib.Extends prog) {i : Nat} {fn : Func}
    (hl : lib.funcs[i]? = some fn) (hi : i < prog.funcs.size) : prog.funcs[i] = fn := by
  have := h.funcs_get_of hl
  rw [Array.getElem?_eq_getElem hi] at this
  exact Option.some.inj this

theorem types_size (h : lib.Extends prog) : lib.types.size ≤ prog.types.size := by
  simpa using h.1.length_le

theorem funcs_size (h : lib.Extends prog) : lib.funcs.size ≤ prog.funcs.size := by
  simpa using h.2.1.length_le

theorem target (h : lib.Extends prog) : prog.target = lib.target := h.2.2

end Library.Extends

end Fe.IR
