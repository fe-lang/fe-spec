import Fe.Sem.Monad
import Fe.Sem.Lemmas.Attr

/-!
# Running interpreter computations

An `InterpM ρ σ α` computation run from an interpreter state `s` is the host computation
`(m.run s).run : Fe.M ρ σ (Except SpecError (α × InterpState))`: the result and the final cells,
or the specification giving up, under the host's own outcomes (exits, divergence).  These are
the `simp` lemmas that compute it, one per combinator the interpreter uses, in the style of
`Fe/Core.lean`'s `exec_*`.  `Fe.M.exec` of the result is then what `Fe/Core.lean` computes.

The lemmas are stated on `(m.run s).run` because that is the form the bind lemma produces; the
form is kept by every lemma, so a chain of binds reduces left to right.
-/

namespace Fe.Sem

open Fe.IR

variable {ρ σ α β : Type}

@[simp, fe_sem] theorem go_pure (a : α) (s : InterpState) :
    ((pure a : InterpM ρ σ α).run s).run = pure (.ok (a, s)) := rfl

@[fe_sem] theorem go_bind (m : InterpM ρ σ α) (k : α → InterpM ρ σ β) (s : InterpState) :
    ((m >>= k).run s).run =
      ((m.run s).run >>= fun r => match r with
        | .ok p => ((k p.1).run p.2).run
        | .error e => pure (.error e)) := by
  simp only [StateT.run_bind, ExceptT.run_bind]
  congr 1
  funext r
  cases r <;> rfl

/-- A bind whose first part is a host computation's result: the common case `simp` meets after
    `go_bind` has rewritten the first part to `pure`. -/
@[simp, fe_sem] theorem go_bind_pure (a : α) (k : α → InterpM ρ σ β) (s : InterpState) :
    (((pure a : InterpM ρ σ α) >>= k).run s).run = ((k a).run s).run := by
  simp

@[simp, fe_sem] theorem go_map (f : α → β) (m : InterpM ρ σ α) (s : InterpState) :
    ((f <$> m).run s).run =
      ((m.run s).run >>= fun r => match r with
        | .ok p => pure (.ok (f p.1, p.2))
        | .error e => pure (.error e)) := by
  rw [map_eq_pure_bind, go_bind]
  congr 1

@[simp, fe_sem] theorem go_get (s : InterpState) :
    ((get : InterpM ρ σ InterpState).run s).run = pure (.ok (s, s)) := rfl

@[simp, fe_sem] theorem go_getThe (s : InterpState) :
    ((getThe InterpState : InterpM ρ σ InterpState).run s).run = pure (.ok (s, s)) := rfl

@[simp, fe_sem] theorem go_stateSet (s s' : InterpState) :
    ((MonadStateOf.set s' : InterpM ρ σ PUnit).run s).run = pure (.ok (⟨⟩, s')) := rfl

@[simp, fe_sem] theorem go_set (s s' : InterpState) :
    ((set s' : InterpM ρ σ PUnit).run s).run = pure (.ok (⟨⟩, s')) := rfl

@[simp, fe_sem] theorem go_modify (f : InterpState → InterpState) (s : InterpState) :
    ((modify f : InterpM ρ σ PUnit).run s).run = pure (.ok (⟨⟩, f s)) := rfl

@[simp, fe_sem] theorem go_modifyGet (f : InterpState → α × InterpState) (s : InterpState) :
    ((modifyGet f : InterpM ρ σ α).run s).run = pure (.ok (f s)) := rfl

@[simp, fe_sem] theorem go_throw (e : SpecError) (s : InterpState) :
    ((throwThe SpecError e : InterpM ρ σ α).run s).run = pure (.error e) := rfl

@[simp, fe_sem] theorem go_throw' (e : SpecError) (s : InterpState) :
    ((throw e : InterpM ρ σ α).run s).run = pure (.error e) := rfl

@[simp, fe_sem] theorem go_liftHost (h : Fe.M ρ σ α) (s : InterpState) :
    ((liftHost h : InterpM ρ σ α).run s).run = h >>= fun a => pure (.ok (a, s)) := by
  simp only [liftHost, StateT.run, ExceptT.run, ExceptT.mk, map_eq_pure_bind]

@[simp, fe_sem] theorem go_unsupported (what : String) (s : InterpState) :
    ((unsupported what : InterpM ρ σ α).run s).run = pure (.error (.unsupported what)) := rfl

@[simp, fe_sem] theorem go_malformed (what : String) (s : InterpState) :
    ((malformed what : InterpM ρ σ α).run s).run = pure (.error (.malformed what)) := rfl

@[simp, fe_sem] theorem expectSome_some (what : String) (a : α) :
    (expectSome what (some a) : InterpM ρ σ α) = pure a := rfl

@[simp, fe_sem] theorem expectSome_none (what : String) :
    (expectSome what none : InterpM ρ σ α) = malformed what := rfl

@[simp, fe_sem] theorem expect_ok (a : α) : (expect (.ok a) : InterpM ρ σ α) = pure a := rfl

@[simp, fe_sem] theorem expect_error (what : String) :
    (expect (.error what) : InterpM ρ σ α) = malformed what := rfl

/-- A handler runs from the state the computation started in: `StateT` over `ExceptT` rolls the
    state back. -/
@[simp, fe_sem] theorem go_tryCatch (m : InterpM ρ σ α) (h : SpecError → InterpM ρ σ α)
    (s : InterpState) :
    ((tryCatchThe SpecError m h).run s).run =
      ((m.run s).run >>= fun r => match r with
        | .ok p => pure (.ok p)
        | .error e => ((h e).run s).run) := by
  simp only [tryCatchThe, MonadExceptOf.tryCatch, StateT.run, ExceptT.run, ExceptT.tryCatch,
    ExceptT.mk]
  congr 1
  funext r
  cases r <;> rfl

@[fe_sem] theorem go_ite (c : Prop) [Decidable c] (x y : InterpM ρ σ α) (s : InterpState) :
    (((if c then x else y : InterpM ρ σ α)).run s).run =
      if c then (x.run s).run else (y.run s).run := by
  split <;> rfl

@[fe_sem] theorem go_dite (c : Prop) [Decidable c] (x : c → InterpM ρ σ α) (y : ¬c → InterpM ρ σ α)
    (s : InterpState) :
    (((if h : c then x h else y h : InterpM ρ σ α)).run s).run =
      if h : c then ((x h).run s).run else ((y h).run s).run := by
  split <;> rfl

/-! ## Cells -/

@[simp, fe_sem] theorem go_newCell (v : Option Value) (s : InterpState) :
    ((newCell v : InterpM ρ σ Nat).run s).run =
      pure (.ok (s.cells.size, { s with cells := s.cells.push v })) := rfl

theorem go_readCell (id : Nat) (path : List CellStep) (s : InterpState) :
    ((readCell id path : InterpM ρ σ Value).run s).run =
      match s.cells[id]? with
      | some (some v) => ((expect (v.get path) : InterpM ρ σ Value).run s).run
      | some none => pure (.error (.malformed s!"read of cell {id} before it is initialized"))
      | none => pure (.error (.malformed s!"no cell {id}")) := by
  simp only [readCell, go_bind, go_getThe, pure_bind]
  rcases s.cells[id]? with _ | _ | v <;> rfl

/-- A read of a cell that holds a value. -/
@[simp, fe_sem] theorem go_readCell_some {id : Nat} {v : Value} (path : List CellStep) {s : InterpState}
    (h : s.cells[id]? = some (some v)) :
    ((readCell id path : InterpM ρ σ Value).run s).run =
      ((expect (v.get path) : InterpM ρ σ Value).run s).run := by
  rw [go_readCell, h]

/-- A whole write of a cell. -/
@[simp, fe_sem] theorem go_writeCell_nil {id : Nat} (x : Value) {s : InterpState}
    (h : id < s.cells.size) :
    ((writeCell id [] x : InterpM ρ σ Unit).run s).run =
      pure (.ok ((), { s with cells := s.cells.set id (some x) h })) := by
  simp only [writeCell, go_bind, go_getThe, pure_bind, h, ↓reduceDIte]
  split <;> simp [Value.set] <;> rfl

end Fe.Sem

namespace Fe.M

variable {ρ σ α β : Type}

@[simp, fe_sem] theorem fail_bind (f : Fe.Exit σ) (k : α → Fe.M ρ σ β) :
    (Fe.M.fail f >>= k) = Fe.M.fail f := rfl

@[simp, fe_sem] theorem panic_bind (code : Nat) (k : α → Fe.M ρ σ β) :
    (Fe.M.panic code >>= k) = Fe.M.panic code := rfl

@[simp, fe_sem] theorem revert_bind (data : ByteArray) (k : α → Fe.M ρ σ β) :
    (Fe.M.revert data >>= k) = Fe.M.revert data := rfl

@[simp, fe_sem] theorem stop_bind (data : ByteArray) (k : α → Fe.M ρ σ β) :
    (Fe.M.stop data >>= k) = Fe.M.stop data := by
  funext env w
  rfl

@[simp, fe_sem] theorem diverge_bind (k : α → Fe.M ρ σ β) :
    (Fe.M.diverge >>= k) = Fe.M.diverge := rfl

end Fe.M

namespace Fe.Sem

@[simp, fe_sem] theorem except_pure {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

@[simp, fe_sem] theorem except_throw {ε α : Type} (e : ε) : (throw e : Except ε α) = .error e := rfl

end Fe.Sem

namespace Fe.Sem

/-- A numeral cast to `Int` is the `Int` numeral, so that the `Int` simprocs see it. -/
@[fe_sem] theorem natCast_numeral (n : Nat) :
    ((no_index (OfNat.ofNat n) : Nat) : Int) = OfNat.ofNat n := rfl

end Fe.Sem

namespace Fe.Sem

/-- A checked `set` as the set that needs no proof, so that `simp` can rewrite the array and the
    value without a proof depending on them. -/
@[fe_sem] theorem array_set_eq {α : Type} (xs : Array α) (i : Nat) (v : α) (h : i < xs.size) :
    xs.set i v h = xs.setIfInBounds i v := by
  simp [Array.setIfInBounds, h]

end Fe.Sem

namespace Fe.M

variable {ρ σ α β : Type}

@[simp, fe_sem] theorem throw_bind (e : Fe.Exit σ) (k : α → Fe.M ρ σ β) :
    ((throw e : Fe.M ρ σ α) >>= k) = throw e := rfl

@[simp, fe_sem] theorem map_throw (f : α → β) (e : Fe.Exit σ) :
    (f <$> (throw e : Fe.M ρ σ α)) = throw e := rfl

@[simp, fe_sem] theorem map_panic (f : α → β) (code : Nat) :
    (f <$> (Fe.M.panic code : Fe.M ρ σ α)) = Fe.M.panic code := rfl

@[simp, fe_sem] theorem map_revert (f : α → β) (data : ByteArray) :
    (f <$> (Fe.M.revert data : Fe.M ρ σ α)) = Fe.M.revert data := rfl

theorem panic_eq_throw (code : Nat) : (Fe.M.panic code : Fe.M ρ σ α) = throw (.panic code) := rfl

end Fe.M

namespace Fe.Sem

/-- `if_pos`, as a rewrite with its hypothesis (the core name is deprecated). -/
theorem ite_of_pos {c : Prop} [Decidable c] (h : c) {α : Sort _} (t e : α) :
    (if c then t else e) = t := by simp [h]

theorem ite_of_neg {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} (t e : α) :
    (if c then t else e) = e := by simp [h]

theorem dite_of_neg {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} (t : c → α) (e : ¬c → α) :
    (if h' : c then t h' else e h') = e h := by simp [h]

end Fe.Sem

namespace Fe.Sem

/-- `fits` as the proposition it decides, so that a condition on it is a range on the value. -/
@[fe_sem] theorem IntTy.fits_eq_true (t : IntTy) (n : Int) :
    (t.fits n = true) = (t.min ≤ n ∧ n ≤ t.max) := by
  simp [IntTy.fits]

end Fe.Sem

namespace Fe.Sem

/-- A write of the cell just made. -/
@[fe_sem] theorem push_setIfInBounds_size {α : Type} (xs : Array α) (a b : α) :
    (xs.push a).setIfInBounds xs.size b = xs.push b := by
  simp [Array.setIfInBounds, Array.set_push]

/-- A write of the last cell, at an index `simp` shows is the last. -/
@[fe_sem] theorem push_setIfInBounds_of_eq {α : Type} (xs : Array α) (a b : α) (i : Nat)
    (h : i = xs.size) : (xs.push a).setIfInBounds i b = xs.push b := by
  subst h; exact push_setIfInBounds_size xs a b

/-- A write of an earlier cell, under the cells made after it. -/
@[fe_sem] theorem push_setIfInBounds_of_lt {α : Type} (xs : Array α) (a b : α) (i : Nat)
    (h : i < xs.size) : (xs.push a).setIfInBounds i b = (xs.setIfInBounds i b).push a := by
  simp only [Array.setIfInBounds, Array.size_push, h, Nat.lt_succ_of_lt h, ↓reduceDIte,
    Array.set_push]

/-- A read of the last cell. -/
@[fe_sem] theorem push_getElem_of_eq {α : Type} (xs : Array α) (a : α) (i : Nat) (hi)
    (h : i = xs.size) : (xs.push a)[i]'hi = a := by
  subst h; simp

/-- A read of an earlier cell. -/
@[fe_sem] theorem push_getElem_of_lt {α : Type} (xs : Array α) (a : α) (i : Nat) (hi)
    (h : i < xs.size) : (xs.push a)[i]'hi = xs[i] := by
  simp [Array.getElem_push, h]

@[fe_sem] theorem push_getElem?_of_eq {α : Type} (xs : Array α) (a : α) (i : Nat)
    (h : i = xs.size) : (xs.push a)[i]? = some a := by
  subst h; simp

@[fe_sem] theorem push_getElem?_of_lt {α : Type} (xs : Array α) (a : α) (i : Nat)
    (h : i < xs.size) : (xs.push a)[i]? = xs[i]? := by
  simp [Array.getElem?_push, h, Nat.ne_of_lt h]

end Fe.Sem

namespace Fe.Sem

@[simp, fe_sem] theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

@[simp, fe_sem] theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

end Fe.Sem

namespace Fe.Sem

/-- Cell numbers below the cells made after them. -/
@[fe_sem] theorem lt_add_one_add_one (n : Nat) : n < n + 1 + 1 := by omega

@[fe_sem] theorem lt_add_one_add_one_add_one (n : Nat) : n < n + 1 + 1 + 1 := by omega

@[fe_sem] theorem add_one_lt_add_one_add_one_add_one (n : Nat) : n + 1 < n + 1 + 1 + 1 := by omega

@[fe_sem] theorem add_one_ne_self (n : Nat) : (n + 1 = n) = False := by simp

@[fe_sem] theorem self_ne_add_one (n : Nat) : (n = n + 1) = False := by simp

end Fe.Sem

namespace Fe.Sem

/-- A word is no negative integer. -/
@[fe_sem] theorem natCast_lt_zero (n : Nat) : (((n : Nat) : Int) < 0) = False := by
  simp

@[fe_sem] theorem zero_le_natCast (n : Nat) : ((0 : Int) ≤ ((n : Nat) : Int)) = True := by
  simp

end Fe.Sem

namespace Fe.Sem

/-- A word read as a `u256` is in its range (the numerals are `2 ^ 256` and `2 ^ 256 - 1`, as
    `simp`'s numeral simprocs leave them). -/
@[fe_sem] theorem natCast_mod_word_le (n : Nat) :
    (((n % 115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat) : Int) ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935) = True := by
  simp only [eq_iff_iff, iff_true]
  have := Nat.mod_lt n (show 0 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 by decide)
  omega

end Fe.Sem

namespace Fe.Sem

@[fe_sem] theorem qsort_empty {α : Type} (lt : α → α → Bool) (lo hi : Nat) :
    (#[] : Array α).qsort lt lo hi = #[] := rfl

end Fe.Sem

namespace Fe.Sem

@[fe_sem] theorem empty_push {α : Type} (x : α) : (#[] : Array α).push x = #[x] := rfl

end Fe.Sem

namespace Fe.Sem

/-- `all` over one element, with the bounds `simp` leaves explicit. -/
@[fe_sem] theorem all_singleton {α : Type} (x : α) (p : α → Bool) : #[x].all p 0 1 = p x := by
  simp [Array.all]
  cases p x <;> rfl

end Fe.Sem
