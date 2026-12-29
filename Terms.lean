import FiniteReflection

/-! Finite trees for the fragments OT_h. The syntax is small, even though
the semantic letters and the collapse take values in a larger universe. -/
open Ordinal Collapse
noncomputable section
namespace FR

mutual
  inductive Term where
    | app (level : ℕ) (input : Input)
  inductive Input where
    | nil
    | empty (n : ℕ) (rest : Input)
    | mark (n : ℕ) (arg : Term) (rest : Input)
end

deriving instance DecidableEq for Term, Input

def mark (n : ℕ) (a : SmallOrd) : Letter := toLex (n,↑a)

mutual
  /-- The same bound H applies at every depth of the term. -/
  inductive Names (H : ℕ) : Term → SmallOrd → Prop where
    | app {i u p} (hi : i ≤ H) (args : Renders H u p)
        (ok : Legal (h := i) none p) :
        Names H (.app i u) (psiFR (node i p ok))
  inductive Renders (H : ℕ) : Input → List Letter → Prop where
    | nil : Renders H .nil []
    | empty {u p} (n : ℕ) : Renders H u p → Renders H (.empty n u) (blank n :: p)
    | mark {u p t a} (n : ℕ) : Names H t a → Renders H u p →
        Renders H (.mark n t u) (FR.mark n a :: p)
end

variable {H : ℕ} {u v : Input} {p q : List Letter} {x y : Term} {a b : SmallOrd}

mutual
  theorem Names.unique {x : Term} {a b : SmallOrd} (hx : Names H x a) (hy : Names H x b) : a = b := by
    cases hx with
    | app _ args ok =>
      cases hy with
      | app _ args' ok' =>
        obtain rfl := Renders.unique args args'
        rfl
  theorem Renders.unique {u : Input} {p q : List Letter} (hx : Renders H u p) (hy : Renders H u q) : p = q := by
    cases hx with
    | nil => cases hy; rfl
    | empty n args =>
      cases hy with
      | empty _ args' => rw [Renders.unique args args']
    | mark n ht args =>
      cases hy with
      | mark _ ht' args' => rw [Names.unique ht ht',Renders.unique args args']
end

theorem node_eq {i j hp hq} (eq : node i p hp = node j q hq) : i = j ∧ p = q := by
  have e : raw i p = raw j q := congrArg Subtype.val eq
  simp only [raw,WithTop.coe_inj,toLex_inj,Prod.mk.injEq] at e
  exact ⟨e.1,by simpa using congrArg letters e.2⟩

mutual
  theorem Names.single {x y : Term} {a b : SmallOrd} (hx : Names H x a) (hy : Names H y b) (eq : a = b) : x = y := by
    cases hx with
    | app _ args ok =>
      cases hy with
      | app _ args' ok' =>
        obtain ⟨rfl,rfl⟩ := node_eq (data.injective eq)
        rw [Renders.single args args' rfl]
  theorem Renders.single {u v : Input} {p q : List Letter} (hx : Renders H u p) (hy : Renders H v q) (eq : p = q) : u = v := by
    cases hx <;> cases hy <;> simp [blank,mark] at eq
    · rfl
    · obtain ⟨rfl,rfl⟩ := eq
      congr 1
      exact Renders.single (by assumption) (by assumption) rfl
    · obtain ⟨⟨rfl,ab⟩,rfl⟩ := eq
      congr 1
      · exact Names.single (by assumption) (by assumption) ab
      · exact Renders.single (by assumption) (by assumption) rfl
end

theorem Names.lt_next (hx : Names H x a) : a < psiFR (root (H+1)) := by
  refine Names.rec (motive_1 := fun _ b _ => b < psiFR (root (H+1)))
    (motive_2 := fun _ p _ => bound p ≤ (psiFR (root (H+1))).val)
    ?_ bot_le ?_ ?_ hx
  · intro i u p hi args ok ih
    exact (data.closed (root (H+1))).2 (node i p ok)
      (node_lt.mpr (.inl (Nat.lt_succ_of_le hi))) (by
        change needRaw (node i p ok).val ≤ _
        rw [need_node]
        exact ih)
  · intro _ _ _ _ ih
    exact max_le bot_le ih
  · intro _ _ _ _ _ _ _ ia ih
    exact max_le (Order.succ_le_iff.mpr ia) ih

theorem render_of_bound (p : List Letter) (h : bound p ≤ a.val)
    (ih : ∀ b : SmallOrd, b < a → ∃ t, Names H t b) : ∃ u, Renders H u p := by
  induction p with
  | nil => exact ⟨_,.nil⟩
  | cons l p tail =>
    obtain ⟨w,le⟩ := max_le_iff.mp h
    obtain ⟨u,hu⟩ := tail le
    change weight (ofLex l).2 ≤ a.val at w
    conv => rhs; intro v; rw [← toLex_ofLex l, ← Prod.eta (ofLex l)]
    generalize (ofLex l).2 = x at *
    induction x using WithBot.recBotCoe with
    | bot => exact ⟨_,.empty _ hu⟩
    | coe b =>
      obtain ⟨t,ht⟩ := ih b (show b.val < a.val from Order.succ_le_iff.mp w)
      exact ⟨_,.mark _ ht hu⟩

/-- All ordinals up to and including the marker have finite names.
The root itself is represented by the empty input. -/
theorem names_cover (H : ℕ) (a : SmallOrd) (le : a ≤ psiFR (root H)) :
    ∃ t, Names H t a := by
  induction a using (wellFounded_lt (α := SmallOrd)).induction with
  | h a ih =>
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨_,.app le_rfl .nil (by trivial)⟩
    have z : data.need (root H) = 0 := need_node (v := 0) H [] (by trivial)
    obtain ⟨s,st,eq⟩ := data.noGap (root H) z a lt
    rcases cases_head s with rfl | ⟨i,p,ok,rfl⟩
    · exact (lt_asymm st (node_lt_last ..)).elim
    have hi : i ≤ H := (node_lt.mp st).elim (fun h => h.le) (fun h => h.1.le)
    have b : bound p ≤ a.val := by
      rw [← eq, ← need_node i p ok]
      exact (data.closed _).1
    obtain ⟨u,hu⟩ := render_of_bound p b (fun x xa => ih x xa (xa.trans lt).le)
    rw [← eq]
    exact ⟨_,.app hi hu ok⟩

abbrev OT (H : ℕ) := {x : Term // ∃ a, Names H x a}
def value (x : OT H) := x.property.choose
def Less (x y : OT H) := value x < value y

theorem value_inj : Function.Injective (@value H) := by
  intro x y eq
  exact Subtype.ext (Names.single x.property.choose_spec y.property.choose_spec eq)

instance (H : ℕ) : IsWellOrder (OT H) Less where
  wf := WellFounded.onFun (f := value) wellFounded_lt
  trichotomous _ _ xy yx := value_inj (le_antisymm (le_of_not_gt yx) (le_of_not_gt xy))

def orderType (H : ℕ) := Ordinal.type (@Less H)

theorem root_lt_type (H : ℕ) : (psiFR (root H)).val < orderType H := by
  let a := (psiFR (root H)).val
  have cover (i : (Order.succ a).ToType) :
      ∃ t : OT H, (value t).val = Ordinal.typein (α := (Order.succ a).ToType) (· < ·) i := by
    have le : Ordinal.typein (α := (Order.succ a).ToType) (· < ·) i ≤ a :=
      Order.lt_succ_iff.mp (Ordinal.typein_lt_self i)
    let b : SmallOrd := ⟨_,lt_of_le_of_lt le (psiFR (root H)).property⟩
    obtain ⟨x,hx⟩ := names_cover H b le
    let t : OT H := ⟨x,b,hx⟩
    exact ⟨t,congrArg Subtype.val (Names.unique t.property.choose_spec hx)⟩
  choose f hf using cover
  change a < orderType H
  apply Order.succ_le_iff.mp
  rw [← Ordinal.type_toType (Order.succ a)]
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone f (fun x y lt => ?_)⟩
  change (value (f x)).val < (value (f y)).val
  rw [hf,hf]
  exact (Ordinal.typein_lt_typein _).mpr lt

theorem type_le_next (H : ℕ) : orderType H ≤ (psiFR (root (H+1))).val := by
  let a := (psiFR (root (H+1))).val
  have cover (t : OT H) : ∃ i : a.ToType, Ordinal.typein (α := a.ToType) (· < ·) i = (value t).val := by
    have lt : (value t).val < a := Names.lt_next t.property.choose_spec
    rw [← Ordinal.type_toType a] at lt
    exact Ordinal.typein_surj _ lt
  choose f hf using cover
  change orderType H ≤ a
  rw [← Ordinal.type_toType a]
  apply Ordinal.type_le_iff'.mpr
  refine ⟨RelEmbedding.ofMonotone f (fun x y lt => ?_)⟩
  apply (Ordinal.typein_lt_typein _).mp
  rw [hf,hf]
  exact lt

theorem sup_types : (⨆ H, orderType H) = (psiFR last).val := by
  rw [limit]
  exact le_antisymm
    (Ordinal.iSup_le fun h => (type_le_next h).trans
      (Ordinal.le_iSup (fun j => (psiFR (root j)).val) (h+1)))
    (Ordinal.iSup_le fun h => (root_lt_type h).le.trans (Ordinal.le_iSup orderType h))

open Z2BM4

/-- The embedding needed for a fixed H, constructed in Upper.lean. -/
def Covered (H : ℕ) : Prop :=
  ∃ p : Presentation, Nonempty ((@Less H) ↪r p.lt)

theorem type_lt_last (H : ℕ) : orderType H < (psiFR last).val :=
  lt_of_le_of_lt (type_le_next H)
    (blank_lt (s := root (H+1)) (need_node (v := 0) (H+1) [] (by trivial)) (node_lt_last ..))

theorem upper_of_covered (cover : ∀ H, Covered H) : (psiFR last).val ≤ z2Ordinal := by
  rw [← sup_types]
  apply Ordinal.iSup_le
  intro H
  obtain ⟨p,hp⟩ := cover H
  exact (Ordinal.type_le_iff'.mpr hp).trans
    (Ordinal.le_iSup (fun q : Presentation => Ordinal.type q.lt) p)

/-- No uniform proof for all heights in Z₂ is required. Each presentation
may depend on H. The reverse implication uses the BM4 lower bound. -/
theorem equality_iff : z2Ordinal = (psiFR last).val ↔ ∀ H, Covered H := by
  constructor
  · intro eq H
    have lt := type_lt_last H
    rw [← eq,z2Ordinal] at lt
    obtain ⟨p,hp⟩ := Ordinal.lt_iSup_iff.mp lt
    exact ⟨p,Ordinal.type_le_iff'.mp hp.le⟩
  · exact fun cover => le_antisymm FR.lower (upper_of_covered cover)

end FR
#print axioms FR.sup_types
#print axioms FR.equality_iff
