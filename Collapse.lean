import Mathlib.SetTheory.Cardinal.Regular

/-! Least Bachmann–Howard collapse for a well-ordered set of arguments.
'need' is zero for empty support, otherwise the successor of its maximum. -/
open Ordinal Cardinal
noncomputable section
namespace Collapse
abbrev O := Ordinal.{0}
/-- Level zero keeps zero. Each higher level starts at its initial ordinal. -/
def base (v : O) : O := if v = 0 then 0 else ω_ v
abbrev Below (v : O) := {a : O // a < ω_ (v + 1)}
abbrev SmallOrd := Below 0

@[simp] theorem base_zero : base 0 = 0 := if_pos rfl

theorem base_lt (v : O) : base v < ω_ (v + 1) := by
  unfold base
  split
  · exact Ordinal.omega_pos _
  · exact Ordinal.omega_strictMono (Order.lt_succ _)

universe u
structure Data (H : Type u) [LinearOrder H] (v : O := 0) where
  need : H → O
  small : ∀ t, need t < ω_ (v + 1)
  shape : ∀ t, need t = 0 ∨ ∃ a, need t = Order.succ a
  sparse : ∀ b : Below v, Cardinal.lift.{0} #{s // need s ≤ b.val} <
    Cardinal.lift.{u} (ℵ_ (v + 1))

namespace Data
variable {v : O} {H : Type u} [LinearOrder H] (D : Data H v)

def Closed (t : H) (f : ∀ s, s < t → Below v) (b : O) : Prop :=
  D.need t ≤ b ∧ ∀ s (st : s < t), D.need s ≤ b → (f s st).val < b

theorem succSmall (a : Below v) : Order.succ a.val < ω_ (v + 1) := by
  have h : Order.IsSuccLimit (ω_ (v + 1) : O) := by
    rw [← Cardinal.ord_aleph]
    exact Cardinal.isSuccLimit_ord (by simp)
  exact h.succ_lt a.property

private theorem levelSup {ι : Type*} {f : ι → O}
    (h : Cardinal.lift.{0} #ι < Cardinal.lift (ℵ_ (v + 1)))
    (hf : ∀ i, f i < ω_ (v + 1)) : (⨆ i, f i) < ω_ (v + 1) := by
  apply Ordinal.lift_iSup_lt_of_lt_cof _ hf
  rwa [← Ordinal.lift_cof, Cardinal.cof_omega_add_one]

private theorem natSup {f : ℕ → O} (hf : ∀ n, f n < ω_ (v + 1)) :
    (⨆ n, f n) < ω_ (v + 1) := by
  apply levelSup _ hf
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, ← Cardinal.succ_aleph]
  exact Order.lt_succ_of_le (Cardinal.aleph0_le_aleph v)

private theorem existsClosed (t : H) (f : ∀ s, s < t → Below v) :
    ∃ b : Below v, base v ≤ b.val ∧ D.Closed t f b.val := by
  classical
  let I (b : Below v) := {s // D.need s ≤ b.val}
  let F (b : Below v) (s : I b) : O :=
    if h : s.val < t then Order.succ (f s.val h).val else 0
  have smallF (b : Below v) : (⨆ s, F b s) < ω_ (v + 1) := by
    apply levelSup (D.sparse b)
    intro s
    unfold F
    split
    · exact succSmall _
    · exact Ordinal.omega_pos _
  let next (b : Below v) : Below v := ⟨⨆ s, F b s, smallF b⟩
  let u : ℕ → Below v := Nat.rec ⟨max (base v) (D.need t),max_lt (base_lt v) (D.small t)⟩ (fun _ b => next b)
  let B := ⨆ n, (u n).val
  refine ⟨⟨B,natSup (fun n => (u n).property)⟩,
    (le_max_left _ _).trans (Ordinal.le_iSup (fun n => (u n).val) 0),
    (le_max_right _ _).trans (Ordinal.le_iSup (fun n => (u n).val) 0), ?_⟩
  intro s st hs
  change D.need s ≤ B at hs
  have hit : ∃ n, D.need s ≤ (u n).val := by
    rcases D.shape s with z | ⟨a,eq⟩
    · exact ⟨0,z.symm ▸ (show (0 : O) ≤ (u 0).val from bot_le)⟩
    rw [eq,Order.succ_le_iff] at hs
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hs
    exact ⟨n,eq.symm ▸ Order.succ_le_iff.mpr hn⟩
  obtain ⟨n,hn⟩ := hit
  haveI : Small.{0} (I (u n)) := by
    have h := D.sparse (u n)
    rw [← Cardinal.lift_lt.{_, 1}, Cardinal.lift_lift, Cardinal.lift_lift] at h
    exact Cardinal.small_iff_lift_mk_lt_univ.mpr (h.trans (Cardinal.lift_lt_univ' _))
  have below : F (u n) ⟨s,hn⟩ ≤ (u (n+1)).val :=
    Ordinal.le_iSup (F (u n)) ⟨s,hn⟩
  simp only [F,dif_pos st,Order.succ_le_iff] at below
  exact below.trans_le (Ordinal.le_iSup (fun n => (u n).val) (n+1))

private def stage (t : H) (f : ∀ s, s < t → Below v) : Below v :=
  wellFounded_lt.min {b | base v ≤ b.val ∧ D.Closed t f b.val} (D.existsClosed t f)

variable [WellFoundedLT H]

def psi (t : H) : Below v :=
  wellFounded_lt.fix (C := fun _ : H => Below v) D.stage t

private theorem spec (t : H) : base v ≤ (D.psi t).val ∧ D.Closed t (fun s _ => D.psi s) (D.psi t).val := by
  unfold psi
  rw [WellFounded.fix_eq]
  exact wellFounded_lt.min_mem {b : Below v | base v ≤ b.val ∧ D.Closed t (fun s _ => D.psi s) b.val} (D.existsClosed t _)

theorem above (t : H) : base v ≤ (D.psi t).val := (D.spec t).1

theorem closed (t : H) : D.Closed t (fun s _ => D.psi s) (D.psi t).val :=
  (D.spec t).2

theorem leastAbove (t : H) (b : Below v) (hb : base v ≤ b.val)
    (ok : D.Closed t (fun s _ => D.psi s) b.val) :
    D.psi t ≤ b := by
  unfold psi
  rw [WellFounded.fix_eq]
  exact le_of_not_gt (wellFounded_lt.not_lt_min
    {c : Below v | base v ≤ c.val ∧ D.Closed t (fun s _ => D.psi s) c.val} (x := b) ⟨hb,ok⟩)

theorem compare (s t : H) :
    D.psi s < D.psi t ↔
      (s < t ∧ D.need s ≤ (D.psi t).val) ∨ (D.psi s).val < D.need t := by
  constructor
  · intro lt
    by_cases a : s < t
    · exact .inl ⟨a,(D.closed s).1.trans (le_of_lt lt)⟩
    right
    by_contra! b
    rcases (le_of_not_gt a).eq_or_lt with e | ts
    · exact (lt_irrefl _ (e ▸ lt : D.psi t < D.psi t))
    exact (lt_asymm lt ((D.closed s).2 t ts b))
  · rintro (⟨st,hs⟩ | ht)
    · exact (D.closed t).2 s st hs
    · exact (show (D.psi s).val < (D.psi t).val from ht.trans_le (D.closed t).1)

theorem injective : Function.Injective D.psi := by
  have ne {s t : H} (st : s < t) (eq : D.psi s = D.psi t) : False := by
    have h := (D.closed t).2 s st (eq ▸ (D.closed s).1)
    exact lt_irrefl _ (show (D.psi t).val < (D.psi t).val from eq ▸ h)
  intro s t eq
  exact (lt_trichotomy s t).elim (fun h => (ne h eq).elim)
    (fun h => h.resolve_right (fun gt => ne gt eq.symm))

/-- Every ordinal below a support-free marker has an earlier name. -/
theorem noGapAbove (t : H) (zero : D.need t = 0) (a : Below v)
    (ha : base v ≤ a.val) (lt : a < D.psi t) :
    ∃ s, s < t ∧ D.psi s = a := by
  let S := {s | s ≤ t ∧ D.need s ≤ a.val ∧ a ≤ D.psi s}
  have ne : S.Nonempty := ⟨t,le_rfl,by rw [zero]; exact bot_le,lt.le⟩
  obtain ⟨s,⟨st,b,c⟩,leastS⟩ := wellFounded_lt.has_min S ne
  have eq : D.psi s = a := by
    refine le_antisymm (D.leastAbove s a ha ⟨b,?_⟩) c
    intro r rs hr
    exact lt_of_not_ge (fun ge => leastS r ⟨rs.le.trans st,hr,ge⟩ rs)
  exact ⟨s,st.lt_of_ne (by rintro rfl; exact lt.ne eq.symm),eq⟩

/-- Continuity at a support-free limit of support-free markers. -/
theorem limit (top : H) (z : D.need top = 0) (r : ℕ → H)
    (hr : ∀ i, r i < top) (zr : ∀ i, D.need (r i) = 0)
    (mono : StrictMono r) (cof : ∀ s, s < top → ∃ i, s < r i) :
    (D.psi top).val = ⨆ i, (D.psi (r i)).val := by
  let b : Below v := ⟨⨆ i, (D.psi (r i)).val,
    natSup (fun i => (D.psi (r i)).property)⟩
  have le (i) : (D.psi (r i)).val ≤ b.val :=
    Ordinal.le_iSup (fun i => (D.psi (r i)).val) i
  refine le_antisymm ?_ (Ordinal.iSup_le fun i =>
    ((D.closed top).2 _ (hr i) (by rw [zr]; exact bot_le)).le)
  apply D.leastAbove top b ((D.above _).trans (le 0))
  refine ⟨by rw [z]; exact bot_le,?_⟩
  intro s st sb
  obtain ⟨i,si⟩ := cof s st
  have hit : ∃ j, D.need s ≤ (D.psi (r j)).val := by
    rcases D.shape s with e | ⟨a,e⟩
    · exact ⟨0,by rw [e]; exact bot_le⟩
    rw [e,Order.succ_le_iff] at sb
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp sb
    exact ⟨j,by rw [e]; exact Order.succ_le_iff.mpr hj⟩
  obtain ⟨j,hj⟩ := hit
  let n := max i j + 1
  have jn : r j < r n := mono (Nat.lt_succ_of_le (le_max_right i j))
  have sn : s < r n := si.trans (mono (Nat.lt_succ_of_le (le_max_left i j)))
  have dn := (D.closed (r n)).2 _ jn (by rw [zr]; exact bot_le)
  exact ((D.closed (r n)).2 s sn (hj.trans dn.le)).trans_le (le n)


theorem least (D : Data H 0) (t : H) (b : SmallOrd) (ok : D.Closed t (fun s _ => D.psi s) b.val) :
    D.psi t ≤ b := D.leastAbove t b (by simp) ok

theorem noGap (D : Data H 0) (t : H) (zero : D.need t = 0) (a : SmallOrd) (lt : a < D.psi t) :
    ∃ s, s < t ∧ D.psi s = a := D.noGapAbove t zero a (by simp) lt

end Data
/-- Extensions precede their prefixes. Equal letters are compared by
syntactic equality even when the letter relation is only well-founded. -/
def KB {L : Type*} (r : L → L → Prop) : List L → List L → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: u, b :: v => r a b ∨ (a = b ∧ KB r u v)

/-- Restrict to paths for which every letter decreases a state.
The state determines how to read a letter, e.g. at the first position. -/
def PathFrom {L S : Type*} (r : S → S → Prop) (read : S → L → S) (s : S) : List L → Prop
  | [] => True
  | a :: u => r (read s a) s ∧ PathFrom r read (read s a) u

theorem kb_min_from {L S : Type*} {r : S → S → Prop} {l : L → L → Prop}
    (wr : WellFounded r) (wl : WellFounded l) (read : S → L → S) (s : S)
    (P : Set (List L)) (ok : ∀ p ∈ P, PathFrom r read s p) (ne : P.Nonempty) :
    ∃ p ∈ P, ∀ q ∈ P, ¬KB l q p := by
  induction s using wr.induction generalizing P with
  | h s ih =>
    let A := {a | ∃ u, a :: u ∈ P}
    by_cases existsA : A.Nonempty
    · obtain ⟨a,⟨u,hu⟩,first⟩ := wl.has_min A existsA
      have smaller : r (read s a) s := (show _ ∧ _ from ok _ hu).1
      obtain ⟨v,hv,least⟩ := ih (read s a) smaller {v | a :: v ∈ P}
        (fun v h => (show _ ∧ _ from ok _ h).2) ⟨u,hu⟩
      refine ⟨a :: v,hv,?_⟩
      rintro (_ | ⟨b,w⟩) h before
      · exact before
      rcases before with lt | ⟨rfl,lt⟩
      · exact first b ⟨w,h⟩ lt
      · exact least w h lt
    · have empty (u) (hu : u ∈ P) : u = [] := by
        cases u with
        | nil => rfl
        | cons a v => exact (existsA ⟨a,v,hu⟩).elim
      obtain ⟨u,hu⟩ := ne
      refine ⟨u,hu,fun v hv => ?_⟩
      rw [empty v hv]
      simp [KB]


/-- The original interface when decoding is independent of the state. -/
abbrev Path {L S : Type*} (r : S → S → Prop) (read : L → S) :=
  PathFrom r (fun _ => read)

theorem kb_min {L S : Type*} {r : S → S → Prop} {l : L → L → Prop}
    (wr : WellFounded r) (wl : WellFounded l) (read : L → S) (s : S)
    (P : Set (List L)) (ok : ∀ p ∈ P, Path r read s p) (ne : P.Nonempty) :
    ∃ p ∈ P, ∀ q ∈ P, ¬KB l q p :=
  kb_min_from wr wl (fun _ => read) s P ok ne

/-- Abstract induction used in the upper bound. No linearity of the
term comparison is needed. The premise 'preserves' concerns only heads
whose immediate subterms lie in a well-founded set. -/
theorem terms_wf {T : Type*} (sub head lt : T → T → Prop)
    (finite : WellFounded sub)
    (preserves : ∀ A : T → Prop, WellFounded (fun a b : Subtype A => lt a.val b.val) →
      WellFounded (fun x y : {t // ∀ a, sub a t → A a} => head x.val y.val))
    (rule : ∀ x y, lt x y →
      (head x y ∧ ∀ a, sub a x → lt a y) ∨ (∃ b, sub b y ∧ (x = b ∨ lt x b))) :
    WellFounded lt := by
  let A := Acc lt
  have good : WellFounded (fun a b : Subtype A => lt a.val b.val) := by
    constructor
    intro x
    obtain ⟨x,hx⟩ := x
    induction hx with
    | intro a _ ih =>
      exact Acc.intro _ (fun y h => ih y.val h)
  let B (t : T) := ∀ a, sub a t → A a
  have step (y : Subtype B) : A y.val := by
    induction y using (preserves A good).induction with
    | h y outer =>
      constructor
      intro x xy
      induction x using finite.induction with
      | h x inner =>
        rcases rule x y.val xy with ⟨h,sm⟩ | ⟨b,by',e | e⟩
        · exact outer ⟨x,fun a ax => inner a ax (sm a ax)⟩ h
        · exact e.symm ▸ y.property b by'
        · exact (y.property b by').inv e
  exact ⟨fun t => finite.induction (C := A) t (fun x ih => step ⟨x,ih⟩)⟩

end Collapse
#print axioms Collapse.Data.compare
#print axioms Collapse.Data.noGap
#print axioms Collapse.Data.limit
#print axioms Collapse.terms_wf
#print axioms Collapse.kb_min
