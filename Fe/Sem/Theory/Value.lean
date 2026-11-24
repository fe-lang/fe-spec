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

end Fe.Sem.Value
