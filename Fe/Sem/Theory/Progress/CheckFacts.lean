import Fe.IR.Check

/-!
# What `Program.check` gives

"Check ⇒ fact" lemmas: from `Program.check prog = .ok ()`, the checks of each body
(`checkBody`, `checkDefinedBeforeUse`, `checkExecutable`, the typing rules and `checkWellFormed`),
and from the typing rules, the rule of each statement and terminator.

`checkDefinedBeforeUse … = .ok ()` is obtained as a fact, but nothing follows from it: its
`while` loop is `repeatM`, whose implementation is `partial` and opaque to the logic (finding C1
of `Fe/Sem/Theory/Progress.lean`).
-/

namespace Fe.IR

theorem Except.bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem Except.bind_ok_unit {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : x = .ok () ∧ f () = .ok b := by
  obtain ⟨⟨⟩, hx, hf⟩ := Except.bind_ok h
  exact ⟨hx, hf⟩

/-- A loop whose body always goes on runs its body successfully on every element. -/
theorem forIn_list_ok {ε α : Type} (f : α → Unit → Except ε (ForInStep Unit))
    (hf : ∀ x y, f x () = .ok y → y = .yield ()) :
    ∀ (xs : List α), forIn xs () f = .ok () →
      ∀ x ∈ xs, f x () = .ok (.yield ())
  | [], _, x, hx => by cases hx
  | a :: as, h, x, hx => by
    rw [List.forIn_cons] at h
    obtain ⟨y, ha, hrest⟩ := Except.bind_ok h
    have hy := hf a y ha
    subst hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact forIn_list_ok f hf as hrest x hx

theorem forIn_array_ok {ε α : Type} (f : α → Unit → Except ε (ForInStep Unit))
    (hf : ∀ x y, f x () = .ok y → y = .yield ()) (xs : Array α)
    (h : forIn xs () f = .ok ()) :
    ∀ x ∈ xs.toList, f x () = .ok (.yield ()) := by
  rw [← Array.forIn_toList] at h
  exact forIn_list_ok f hf xs.toList h

/-- The checks a checked program makes of each of its bodies. -/
structure BodyChecked (prog : Program) (f : Func) (body : Body) : Prop where
  result : ∃ res, (∃ o p d, f.kind = .body o p d res body) ∧ checkTy prog f.name res = .ok ()
  bodyOk : checkBody prog f.name body = .ok ()
  definedBeforeUse : checkDefinedBeforeUse f.name body = .ok ()
  executable : checkExecutable prog f body = .ok ()
  typing : (BodyCtx.mk prog f.name f body).typing = .ok ()
  wellFormed : (BodyCtx.mk prog f.name f body).checkWellFormed = .ok ()

theorem check_funcs (prog : Program) (h : prog.check = .ok ()) :
    checkTypeTable prog = .ok () ∧
    ∀ f ∈ prog.funcs.toList, ∀ owner projection dropImpl result body,
      f.kind = .body owner projection dropImpl result body → BodyChecked prog f body := by
  unfold Program.check at h
  obtain ⟨_, -, h⟩ := Except.bind_ok h
  obtain ⟨_, htable, h⟩ := Except.bind_ok h
  obtain ⟨_, hfuncs, -⟩ := Except.bind_ok h
  cases htable' : checkTypeTable prog with
  | error e => rw [htable'] at htable; cases htable
  | ok u =>
  refine ⟨rfl, ?_⟩
  intro f hf owner projection dropImpl result body hk
  have hloop := forIn_array_ok _ ?_ prog.funcs hfuncs f hf
  · rw [hk] at hloop
    simp only at hloop
    obtain ⟨_, h1, hloop⟩ := Except.bind_ok hloop
    obtain ⟨_, h2, hloop⟩ := Except.bind_ok hloop
    obtain ⟨_, h3, hloop⟩ := Except.bind_ok hloop
    obtain ⟨_, h4, hloop⟩ := Except.bind_ok hloop
    obtain ⟨_, h5, hloop⟩ := Except.bind_ok hloop
    obtain ⟨_, h6, -⟩ := Except.bind_ok hloop
    exact ⟨⟨result, ⟨owner, projection, dropImpl, hk⟩, h1⟩, h2, h3, h4, h5, h6⟩
  · intro x y hxy
    split at hxy
    · obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      cases hxy; rfl
    · obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      obtain ⟨_, -, hxy⟩ := Except.bind_ok hxy
      cases hxy; rfl

/-- The typing rules of a body give each `define` statement's expression rule
    (`BodyCtx.expr`) and each block's terminator rule (`BodyCtx.terminator`). -/
theorem typing_blocks (c : BodyCtx) (h : c.typing = .ok ()) :
    ∀ b ∈ c.body.blocks.toList,
      (∀ s ∈ b.statements.toList, ∀ result e, s.kind = .define result e → c.expr result e = .ok ()) ∧
      c.terminator b.terminator = .ok () := by
  unfold BodyCtx.typing at h
  obtain ⟨_, _, h⟩ := Except.bind_ok h
  obtain ⟨_, _, h⟩ := Except.bind_ok h
  obtain ⟨_, _, h⟩ := Except.bind_ok h
  have hstmts : ∀ (x : Statement) (y : ForInStep Unit), (match x.kind with
      | StatementKind.define result e => do c.expr result e; pure (ForInStep.yield ())
      | StatementKind.store d v => do
        c.place d
        let t ← c.operandTy v
        checkThat (t == d.ty) fun _ =>
          toString c.name ++ toString ": a store of v" ++ toString v.value ++
            toString " into a place of another type"
        c.mutation d true
        pure (ForInStep.yield ())
      | StatementKind.end a => do discard (c.valueTy a); pure (ForInStep.yield ())
      | StatementKind.drop (DropTarget.value v) => do discard (c.valueTy v); pure (ForInStep.yield ())
      | StatementKind.drop (DropTarget.place p) => do c.place p; pure (ForInStep.yield ())
      | StatementKind.checkIndex index array => do
        discard (c.stepTy array (Step.index index)); pure (ForInStep.yield ()) : CheckM (ForInStep Unit)) = .ok y →
      y = .yield () := by
    intro x y hxy
    split at hxy <;>
    repeat' (first | (obtain ⟨_, _, hxy⟩ := Except.bind_ok hxy) | (cases hxy; rfl))
  obtain ⟨_, h, -⟩ := Except.bind_ok h
  intro b hb
  have hloop := forIn_array_ok _ ?_ c.body.blocks h b hb
  · obtain ⟨_, hs, hloop⟩ := Except.bind_ok hloop
    obtain ⟨_, ht, -⟩ := Except.bind_ok hloop
    refine ⟨?_, ht⟩
    intro s' hs' result e hk
    have := forIn_array_ok _ hstmts b.statements hs s' hs'
    rw [hk] at this
    obtain ⟨_, he, -⟩ := Except.bind_ok this
    exact he
  · intro x y hxy
    obtain ⟨_, _, hxy⟩ := Except.bind_ok hxy
    obtain ⟨_, _, hxy⟩ := Except.bind_ok hxy
    cases hxy; rfl

/-! ## The type table has no cycle -/

/-- A chain of `k` containments from `ty`: `ty` holds a part (`containedTys`) from which a chain
    of `k - 1` starts. -/
def ContainChain (prog : Program) : Nat → TypeId → Prop
  | 0, _ => True
  | k + 1, ty => ∃ t ∈ (containedTys prog ty).toList, ContainChain prog k t

/-- One round of `checkTypeTable`'s frontier. -/
def frontierStep (prog : Program) (frontier : Array Nat) : Array Nat :=
  (frontier.flatMap (containedTys prog)).toList.eraseDups.toArray

/-- `g` applied `n` times. -/
def iter {β : Type} (g : β → β) : Nat → β → β
  | 0, b => b
  | n + 1, b => iter g n (g b)

theorem forIn_pure_iterate {ε β : Type} (g : β → β) :
    ∀ (l : List Nat) (b : β), (forIn l b (fun _ b => pure (ForInStep.yield (g b))) : Except ε β) =
      .ok (iter g l.length b)
  | [], b => rfl
  | _ :: l, b => by
    rw [List.forIn_cons]
    show (forIn l (g b) (fun _ b => pure (ForInStep.yield (g b))) : Except ε β) = _
    rw [forIn_pure_iterate g l (g b)]
    rfl

theorem chain_mem_frontier (prog : Program) :
    ∀ (k : Nat) (frontier : Array Nat) (ty : TypeId), ty ∈ frontier.toList → ContainChain prog k ty →
      ∃ t, t ∈ (iter (frontierStep prog) k frontier).toList
  | 0, _, ty, h, _ => ⟨ty, h⟩
  | k + 1, frontier, ty, h, ⟨t, ht, hc⟩ => by
    apply chain_mem_frontier prog k _ t _ hc
    simp only [frontierStep, List.mem_eraseDups, Array.toList_flatMap,
      List.mem_flatMap]
    exact ⟨ty, h, ht⟩

/-- `checkTypeTable` rules out a chain of `types.size` containments from any type of the table:
    every fuelled recursion over the parts of a type (codecs, casts, zeros) that starts at a type
    of the table with fuel `types.size + 1` follows a chain shorter than its fuel. -/
theorem checkTypeTable_acyclic (prog : Program) (h : checkTypeTable prog = .ok ()) (ty : TypeId)
    (hty : ty < prog.types.size) : ¬ ContainChain prog prog.types.size ty := by
  intro hc
  unfold checkTypeTable at h
  obtain ⟨_, _, h⟩ := Except.bind_ok h
  obtain ⟨fin, hloop, hthat⟩ := Except.bind_ok h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
  have hl := forIn_pure_iterate (ε := String) (frontierStep prog)
    (List.range' 0 [:prog.types.size].size [:prog.types.size].step) (List.range prog.types.size).toArray
  have hsz : (List.range' 0 [:prog.types.size].size [:prog.types.size].step).length = prog.types.size := by
    simp [Std.Legacy.Range.size]
  rw [hsz] at hl
  have heq : fin = iter (frontierStep prog) prog.types.size (List.range prog.types.size).toArray := by
    have := hloop.symm.trans hl
    exact Except.ok.inj this
  have hempty : fin.isEmpty = true := by
    unfold checkThat at hthat
    simp only at hthat
    split at hthat
    · assumption
    · cases hthat
  have hmem : ty ∈ (List.range prog.types.size).toArray.toList := by simpa using hty
  obtain ⟨t, ht⟩ := chain_mem_frontier prog _ _ ty hmem hc
  rw [← heq] at ht
  simp [Array.isEmpty] at hempty
  simp [hempty] at ht

end Fe.IR
