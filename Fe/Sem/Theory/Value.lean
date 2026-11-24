import Fe.Sem.Value

/-!
# Cell store laws

A write at a path of a value is read back at that path.
-/

namespace Fe.Sem.Value

theorem get_set : ∀ (path : List CellStep) (v x v' : Value),
    v.set path x = .ok v' → v'.get path = .ok x
  | [], _, x, v', h => by
    simp only [set, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .field i :: rest, .agg fields, x, v', h | .index i :: rest, .agg fields, x, v', h => by
    simp only [set] at h
    cases hf : fields[i]? with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
    | some f =>
      cases hw : f.set rest x with
      | error e => simp [hf, hw, bind, Except.bind] at h
      | ok w =>
        simp only [hf, hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hi : i < fields.size := (Array.getElem?_eq_some_iff.mp hf).1
        simp [get, hi, get_set rest f x w hw]
  | .variant var i :: rest, .variant tag fields, x, v', h => by
    simp only [set] at h
    by_cases ht : tag = var
    · subst ht
      cases hf : fields[i]? with
      | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
      | some f =>
        cases hw : f.set rest x with
        | error e => simp [hf, hw, bind, Except.bind] at h
        | ok w =>
          simp only [hf, hw, beq_self_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at h
          subst h
          have hi : i < fields.size := (Array.getElem?_eq_some_iff.mp hf).1
          simp [get, hi, get_set rest f x w hw]
    · simp [ht, throw, throwThe, MonadExceptOf.throw] at h
  | .field _ :: _, .int _, _, _, h | .field _ :: _, .bool _, _, _, h
  | .field _ :: _, .word _, _, _, h | .field _ :: _, .variant .., _, _, h
  | .field _ :: _, .ptr _, _, _, h | .field _ :: _, .ref _, _, _, h
  | .field _ :: _, .item, _, _, h
  | .index _ :: _, .int _, _, _, h | .index _ :: _, .bool _, _, _, h
  | .index _ :: _, .word _, _, _, h | .index _ :: _, .variant .., _, _, h
  | .index _ :: _, .ptr _, _, _, h | .index _ :: _, .ref _, _, _, h
  | .index _ :: _, .item, _, _, h
  | .variant .. :: _, .int _, _, _, h | .variant .. :: _, .bool _, _, _, h
  | .variant .. :: _, .word _, _, _, h | .variant .. :: _, .agg _, _, _, h
  | .variant .. :: _, .ptr _, _, _, h | .variant .. :: _, .ref _, _, _, h
  | .variant .. :: _, .item, _, _, h => by
    simp [set, throw, throwThe, MonadExceptOf.throw] at h

/-- The part of an aggregate or variant a step reaches. -/
def _root_.Fe.Sem.CellStep.slot : CellStep → Nat
  | .field i | .index i | .variant _ i => i

/-- The parts a value has: an aggregate's, or a variant's with its tag. -/
def parts : Value → Option (Option Nat × Array Value)
  | .agg fields => some (none, fields)
  | .variant tag fields => some (some tag, fields)
  | _ => none

/-- A step applies to a value: an aggregate's field or element, or a field of the variant the
    value is. -/
def stepFits : Value → CellStep → Bool
  | .agg _, .field _ | .agg _, .index _ => true
  | .variant tag _, .variant v _ => tag == v
  | _, _ => false

/-- The value with its part `i` replaced by `w`. -/
def withPart (v : Value) (i : Nat) (w : Value) : Value :=
  match v with
  | .agg fields => .agg (fields.setIfInBounds i w)
  | .variant tag fields => .variant tag (fields.setIfInBounds i w)
  | v => v

def part? (v : Value) (i : Nat) : Option Value := (v.parts.map (·.2)).bind (·[i]?)

theorem get_cons (v : Value) (s : CellStep) (r : List CellStep) :
    v.get (s :: r) = .ok y ↔ v.stepFits s ∧ ∃ f, v.part? s.slot = some f ∧ f.get r = .ok y := by
  cases v <;> cases s <;> simp [get, stepFits, part?, parts, CellStep.slot, throw, throwThe,
    MonadExceptOf.throw] <;> (try split) <;> (try split) <;> simp_all

theorem set_cons (v x v' : Value) (s : CellStep) (r : List CellStep) :
    v.set (s :: r) x = .ok v' ↔ v.stepFits s ∧ ∃ f w, v.part? s.slot = some f ∧ f.set r x = .ok w ∧
      v' = v.withPart s.slot w := by
  cases v <;> cases s <;> simp [set, stepFits, part?, parts, CellStep.slot, withPart, throw, throwThe,
    MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] <;> (try split) <;> (try split) <;>
    simp_all <;> (try exact eq_comm) <;> (try split) <;> simp_all <;> exact eq_comm

theorem stepFits_withPart (v w : Value) (i : Nat) (s : CellStep) :
    (v.withPart i w).stepFits s = v.stepFits s := by
  cases v <;> cases s <;> rfl

theorem part?_withPart_ne (v w : Value) (i j : Nat) (h : i ≠ j) :
    (v.withPart i w).part? j = v.part? j := by
  cases v <;> simp [withPart, part?, parts, Array.getElem?_setIfInBounds_ne h]

theorem part?_withPart_self (v f w : Value) (i : Nat) (h : v.part? i = some f) :
    (v.withPart i w).part? i = some w := by
  cases v <;> simp_all [withPart, part?, parts] <;>
    exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp h).1

/-- A write at one path leaves what a read at a disjoint path gave: the paths share a prefix
    and then step to different parts. -/
theorem get_set_disjoint (s1 s2 : CellStep) (r1 r2 : List CellStep) (x : Value)
    (hne : s1.slot ≠ s2.slot) : ∀ (pre : List CellStep) (v v' y : Value),
    v.set (pre ++ s1 :: r1) x = .ok v' → v.get (pre ++ s2 :: r2) = .ok y →
    v'.get (pre ++ s2 :: r2) = .ok y
  | [], v, v', y, hs, hg => by
    obtain ⟨_, _, w, _, _, rfl⟩ := (set_cons v x v' s1 r1).mp hs
    obtain ⟨fits, g, hpart, hget⟩ := (get_cons v s2 r2).mp hg
    exact (get_cons _ s2 r2).mpr ⟨by rw [stepFits_withPart]; exact fits, g,
      by rw [part?_withPart_ne _ _ _ _ hne]; exact hpart, hget⟩
  | step :: pre, v, v', y, hs, hg => by
    obtain ⟨fits, f, w, hpart, hset, rfl⟩ := (set_cons v x v' step (pre ++ s1 :: r1)).mp hs
    obtain ⟨_, g, hpart', hget⟩ := (get_cons v step (pre ++ s2 :: r2)).mp hg
    rw [hpart] at hpart'
    cases hpart'
    exact (get_cons _ step _).mpr ⟨by rw [stepFits_withPart]; exact fits, w,
      part?_withPart_self _ _ _ _ hpart, get_set_disjoint s1 s2 r1 r2 x hne pre f w y hset hget⟩

end Fe.Sem.Value
