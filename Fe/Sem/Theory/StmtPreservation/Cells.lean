import Fe.Sem.Theory.StmtPreservation.Monad
import Fe.Sem.Theory.StateCodec

/-!
# Computations that write no cell

`KeepsCells x`: where `x` succeeds, the interpreter's state (the cells) is as it was; the host's
state may change.  The host codecs (`storeRef` of a host reference, `storeState`, `storeBytes`)
and the place walk (`walkPlain`) write no cell.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

def KeepsCells {α : Type} (x : InterpM ρ σ α) : Prop :=
  ∀ st r s a st' s', RunsTo x st r s a st' s' → st' = st

theorem Keeps.cells {α : Type} {x : InterpM ρ σ α} (h : Keeps x) : KeepsCells x :=
  fun _ _ _ _ _ _ hr => (h _ _ _ _ _ _ hr).1

theorem keepsCells_pure {α : Type} (a : α) : KeepsCells (pure a : InterpM ρ σ α) :=
  (keeps_pure a).cells

theorem keepsCells_bind {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β}
    (hx : KeepsCells x) (hf : ∀ a, KeepsCells (f a)) : KeepsCells (x >>= f) := by
  intro st r s b st' s' h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain rfl := hx _ _ _ _ _ _ h₁
  exact hf a _ _ _ _ _ _ h₂

theorem keepsCells_throw {α : Type} (e : SpecError) :
    KeepsCells (throwThe SpecError e : InterpM ρ σ α) := (keeps_throw e).cells

theorem keepsCells_malformed {α : Type} (w : String) : KeepsCells (malformed w : InterpM ρ σ α) :=
  keepsCells_throw _

theorem keepsCells_unsupported {α : Type} (w : String) :
    KeepsCells (unsupported w : InterpM ρ σ α) := keepsCells_throw _

theorem keepsCells_expectSome {α : Type} (w : String) (o : Option α) :
    KeepsCells (expectSome w o : InterpM ρ σ α) := (keeps_expectSome w o).cells

theorem keepsCells_liftHost {α : Type} (m : Fe.M ρ σ α) : KeepsCells (liftHost m : InterpM ρ σ α) :=
  fun _ _ _ _ _ _ h => (runI_liftHost_inv _ _ _ _ _ _ _ h).2

theorem keepsCells_map {α β : Type} (g : α → β) {x : InterpM ρ σ α} (hx : KeepsCells x) :
    KeepsCells (g <$> x) := by
  rw [map_eq_pure_bind]
  exact keepsCells_bind hx fun _ => keepsCells_pure _

theorem keepsCells_liftOp {α : Type} (o : OpResult α) : KeepsCells (liftOp o : InterpM ρ σ α) := by
  unfold liftOp
  split
  · exact keepsCells_pure _
  · exact keepsCells_liftHost _
  · exact keepsCells_liftHost _

theorem keepsCells_list_forM {α : Type} (f : α → InterpM ρ σ PUnit) (hf : ∀ a, KeepsCells (f a)) :
    ∀ l : List α, KeepsCells (l.forM f)
  | [] => keepsCells_pure _
  | a :: l => keepsCells_bind (hf a) fun _ => keepsCells_list_forM f hf l

/-- The steps of a proof that a computation writes no cell, at reducible transparency (so that a
    recursive call is left for the induction hypothesis). -/
syntax "keeps_cells" : tactic
macro_rules
  | `(tactic| keeps_cells) => `(tactic| first
    | with_reducible exact keepsCells_pure _
    | with_reducible exact keepsCells_malformed _
    | with_reducible exact keepsCells_unsupported _
    | with_reducible exact keepsCells_expectSome _ _
    | with_reducible exact keepsCells_liftHost _
    | with_reducible exact keepsCells_liftOp _
    | with_reducible exact keepsCells_throw _
    | (with_reducible apply keepsCells_map)
    | (with_reducible apply keepsCells_list_forM; intro _)
    | (with_reducible apply keepsCells_bind; rotate_left; intro _)
    | split)

theorem keepsCells_typeInfo (prog : Program) (ty : TypeId) :
    KeepsCells (typeInfo prog ty : InterpM ρ σ TypeInfo) := keepsCells_expectSome _ _

theorem keepsCells_memLayout (info : TypeInfo) : KeepsCells (memLayout info : InterpM ρ σ MemLayout) :=
  keepsCells_expectSome _ _

theorem keepsCells_stateWrite (host : Host ρ σ) (space : AddressSpace) (slot w : Nat) :
    KeepsCells (stateWrite host space slot w) := by
  unfold stateWrite; split <;> keeps_cells

theorem keepsCells_stateRead (host : Host ρ σ) (space : AddressSpace) (slot : Nat) :
    KeepsCells (stateRead host space slot) := by
  unfold stateRead; split <;> keeps_cells

theorem keepsCells_zipExact {α β : Type} (w : String) (a : Array α) (b : Array β) :
    KeepsCells (zipExact w a b : InterpM ρ σ (Array (α × β))) := by
  unfold zipExact; split <;> keeps_cells

theorem keepsCells_slotSpan (prog : Program) (w : String) (ty : TypeId) :
    KeepsCells (slotSpan prog w ty : InterpM ρ σ Nat) := by
  unfold slotSpan
  exact keepsCells_bind (keepsCells_typeInfo _ _) fun _ =>
    keepsCells_bind (keepsCells_expectSome _ _) fun _ => keepsCells_pure _

theorem keepsCells_packedScalar (prog : Program) :
    ∀ fuel ty v, KeepsCells (packedScalar prog fuel ty v : InterpM ρ σ (IntTy × Int))
  | fuel, ty, v => by
    unfold packedScalar
    refine keepsCells_bind (keepsCells_typeInfo _ _) fun info => ?_
    split
    · exact keepsCells_pure _
    · exact keepsCells_pure _
    · split
      · exact keepsCells_malformed _
      · split
        · exact keepsCells_packedScalar prog _ _ _
        · exact keepsCells_unsupported _

theorem keepsCells_storeVariantFields (prog : Program) (w : String)
    (store : Nat → TypeId → Value → InterpM ρ σ Unit) (hs : ∀ a t x, KeepsCells (store a t x)) :
    ∀ at_ l, KeepsCells (storeVariantFields prog w store at_ l)
  | _, [] => keepsCells_pure _
  | at_, (ty, x) :: rest => by
    unfold storeVariantFields
    exact keepsCells_bind (hs _ _ _) fun _ => keepsCells_bind (keepsCells_slotSpan _ _ _) fun _ =>
      keepsCells_storeVariantFields prog w store hs _ rest

theorem keepsCells_flushLanes (write : Nat → Nat → InterpM ρ σ Unit)
    (hw : ∀ a b, KeepsCells (write a b)) (slot : Nat) (p : Option Nat) :
    KeepsCells (flushLanes write slot p) := by
  unfold flushLanes; split
  · exact hw _ _
  · exact keepsCells_pure _

theorem keepsCells_storeProductFields (prog : Program) (w : String)
    (write : Nat → Nat → InterpM ρ σ Unit) (store : TypeId → Placement → Value → InterpM ρ σ Unit)
    (pack : TypeId → Lane → Value → InterpM ρ σ Nat) (hw : ∀ a b, KeepsCells (write a b))
    (hs : ∀ t p x, KeepsCells (store t p x)) (hp : ∀ t l x, KeepsCells (pack t l x)) :
    ∀ slot pending l, KeepsCells (storeProductFields prog w write store pack slot pending l)
  | slot, pending, [] => keepsCells_flushLanes write hw slot pending
  | slot, pending, ((ty, p), x) :: rest => by
    unfold storeProductFields
    split
    · refine keepsCells_bind (keepsCells_slotSpan _ _ _) fun span => ?_
      split
      · exact keepsCells_bind (keepsCells_flushLanes write hw _ _) fun _ =>
          keepsCells_bind (hs _ _ _) fun _ =>
            keepsCells_storeProductFields prog w write store pack hw hs hp _ _ rest
      · exact keepsCells_storeProductFields prog w write store pack hw hs hp _ _ rest
    · have hjp : ∀ q : Nat × Option Nat, KeepsCells (match q with
          | (pendingSlot, pending) => do
            let bits ← pack ty (by assumption) x
            storeProductFields prog w write store pack pendingSlot
              (some (pending.getD 0 + bits * 2 ^ (8 * (by assumption : Lane).offset))) rest) := by
        rintro ⟨_, _⟩
        exact keepsCells_bind (hp _ _ _) fun _ =>
          keepsCells_storeProductFields prog w write store pack hw hs hp _ _ rest
      dsimp only
      split
      · exact keepsCells_bind (keepsCells_flushLanes write hw _ _) fun _ =>
          keepsCells_bind (keepsCells_pure _) hjp
      · exact keepsCells_bind (keepsCells_pure _) hjp

/-- `keeps_cells` with the codec helpers. -/
syntax "keeps_codec" : tactic
macro_rules
  | `(tactic| keeps_codec) => `(tactic| first
    | exact keepsCells_stateWrite _ _ _ _
    | exact keepsCells_stateRead _ _ _
    | exact keepsCells_typeInfo _ _
    | exact keepsCells_memLayout _
    | exact keepsCells_zipExact _ _ _
    | exact keepsCells_slotSpan _ _ _
    | exact keepsCells_packedScalar _ _ _ _
    | keeps_cells)

theorem keepsCells_storeState (prog : Program) (host : Host ρ σ) :
    ∀ fuel space slot lane ty v, KeepsCells (storeState prog host fuel space slot lane ty v)
  | fuel, space, slot, lane, ty, v => by
    unfold storeState
    refine keepsCells_bind (keepsCells_typeInfo _ _) fun info => ?_
    dsimp only
    split
    · split
      · exact keepsCells_stateWrite _ _ _ _
      · refine keepsCells_bind (keepsCells_liftOp _) fun _ => ?_
        split
        · exact keepsCells_bind (keepsCells_stateRead _ _ _) fun _ => keepsCells_stateWrite _ _ _ _
        · exact keepsCells_stateWrite _ _ _ _
    · split
      · exact keepsCells_stateWrite _ _ _ _
      · refine keepsCells_bind (keepsCells_liftOp _) fun _ => ?_
        split
        · exact keepsCells_bind (keepsCells_stateRead _ _ _) fun _ => keepsCells_stateWrite _ _ _ _
        · exact keepsCells_stateWrite _ _ _ _
    · exact keepsCells_stateWrite _ _ _ _
    · exact keepsCells_stateWrite _ _ _ _
    · exact keepsCells_pure _
    · split
      · exact keepsCells_malformed _
      · exact keepsCells_bind (keepsCells_typeInfo _ _) fun _ =>
          keepsCells_bind (keepsCells_map _ (keepsCells_expectSome _ _)) fun _ =>
            keepsCells_list_forM _ (fun _ => keepsCells_storeState prog host _ _ _ _ _ _) _
    · split
      · exact keepsCells_malformed _
      · exact keepsCells_bind (keepsCells_expectSome _ _) fun _ =>
          keepsCells_bind (keepsCells_stateWrite _ _ _ _) fun _ =>
            keepsCells_bind (keepsCells_zipExact _ _ _) fun _ =>
              keepsCells_storeVariantFields prog _ _
                (fun _ _ _ => keepsCells_storeState prog host _ _ _ _ _ _) _ _
    all_goals first
      | exact keepsCells_unsupported _
      | (split
         · exact keepsCells_malformed _
         · split
           · exact keepsCells_storeState prog host _ _ _ _ _ _
           · exact keepsCells_bind (keepsCells_expectSome _ _) fun _ =>
               keepsCells_bind (keepsCells_expectSome _ _) fun _ =>
                 keepsCells_bind (keepsCells_zipExact _ _ _) fun _ =>
                   keepsCells_bind (keepsCells_zipExact _ _ _) fun _ =>
                     keepsCells_storeProductFields prog _ _ _ _
                       (fun _ _ => keepsCells_stateWrite _ _ _ _)
                       (fun _ _ _ => keepsCells_storeState prog host _ _ _ _ _ _)
                       (fun _ _ _ => keepsCells_bind (keepsCells_packedScalar _ _ _ _) fun _ =>
                         keepsCells_liftOp _) _ _ _)

theorem keepsCells_storeBytes (prog : Program) (host : Host ρ σ) :
    ∀ fuel addr ty v, KeepsCells (storeBytes prog host fuel addr ty v)
  | fuel, addr, ty, v => by
    unfold storeBytes
    dsimp only
    repeat' (first
      | with_reducible exact keepsCells_typeInfo _ _
      | with_reducible exact keepsCells_memLayout _
      | with_reducible exact keepsCells_zipExact _ _ _
      | keeps_cells
      | with_reducible exact keepsCells_storeBytes prog host _ _ _ _)

theorem keepsCells_storeRef_host (prog : Program) (host : Host ρ σ) (space : AddressSpace)
    (addr : Nat) (lane : Option Lane) (ty : TypeId) (v : Value) :
    KeepsCells (storeRef prog host (.host space addr lane) ty v) := by
  unfold storeRef
  dsimp only
  split
  · exact keepsCells_storeState _ _ _ _ _ _ _ _
  · exact keepsCells_storeState _ _ _ _ _ _ _ _
  · exact keepsCells_storeBytes _ _ _ _ _ _
  · exact keepsCells_malformed _

end Fe.Sem
