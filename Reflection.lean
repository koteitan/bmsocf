import Z2BM4.Equality
import Mathlib.SetTheory.Ordinal.Rank

/-! The unrestricted forward-diagram calculus. The comparison with generated
matrices starts only at 'ofArray'. -/
namespace Reflection
open Z2BM4 Item1SchemaChallenge StandardCertificateTrace
noncomputable section

structure Diagram (h : Nat) where
  width : Nat
  bits : Nat
  forward : CertificateRank.Forward (M := fullModel) h width bits

def Step {h} (y x : Diagram h) : Prop :=
  CertificateSyntax.Accepted (M := fullModel) h x.width x.bits y.width y.bits

theorem step_wf (h : Nat) : WellFounded (@Step h) := by
  obtain ⟨W,o,E,b,wo,ord,rows,seed⟩ := CertificateRank.initial fullModel_models h
  have num : FormalEndpoint.number fullModel h = (h : Nat) := by
    clear rows seed
    induction h with | zero => rfl | succ n ih => exact congrArg Nat.succ ih
  rw [num] at seed
  apply WellFounded.wellFounded_iff_has_min.mpr
  rintro S ⟨x,hx⟩
  let P : Nat → Prop := fun d => ∃ z ∈ S, ∃ f, CertificateRank.Rep W E h z.width z.bits f d
  obtain ⟨f,rep⟩ := seed _ _ x.forward
  obtain ⟨a,_,hit,least⟩ := wo.minimum P ⟨b,rep.inField,x,hx,f,rep⟩
  change P a at hit
  obtain ⟨z,hz,g,rz⟩ := hit
  refine ⟨z,hz,fun y hy e => ?_⟩
  obtain ⟨d,u,da,ry⟩ := CertificateTraceSound.transfer fullModel_models wo ord rows rz e
  exact least d da ⟨y,hy,u,ry⟩

instance (h : Nat) : IsWellFounded (Diagram h) Step := ⟨step_wf h⟩

def rho {h} (x : Diagram h) := IsWellFounded.rank Step x

def height : Ordinal.{0} := ⨆ h, ⨆ x : Diagram h, Order.succ (rho x)
/-- Internal minimum for *all* forward diagrams in a model, with no
restriction to ancestry masks of matrices. -/
theorem internalMinimum {M : YesMetaZFC.Logic.FirstOrder.Structure sig}
    (hM : YesMetaZFC.Logic.FirstOrder.Theory.Models M Z2) (h : Nat)
    (P : DiagramColumns.Real M)
    (forward : ∀ w e, DiagramColumns.member (DiagramColumns.pair w e) P →
      CertificateRank.Forward (FormalEndpoint.number M h) w e)
    (coded : ∀ d, DiagramColumns.member d P → ∃ w e, d = DiagramColumns.pair w e)
    (nonempty : ∃ d, DiagramColumns.member d P) :
    ∃ w e, DiagramColumns.member (DiagramColumns.pair w e) P ∧
      ∀ u v, CertificateSyntax.Accepted (FormalEndpoint.number M h) w e u v →
        ¬DiagramColumns.member (DiagramColumns.pair u v) P := by
  obtain ⟨W,o,E,b,wo,ord,rows,seed⟩ := CertificateRank.initial hM h
  obtain ⟨G,graph⟩ := CertificateRank.rankGraph hM W E (FormalEndpoint.number M h)
  let R (y x : DiagramColumns.Num M) := ∃ w e u v,
    x = DiagramColumns.pair w e ∧ y = DiagramColumns.pair u v ∧
    CertificateSyntax.Accepted (FormalEndpoint.number M h) w e u v
  have drop : DiagramRanking.Decreases W R G := by
    rintro x a _ xa y ⟨w,e,u,v,rfl,rfl,ok⟩
    obtain ⟨i,j,f,eq,rep⟩ := (graph _ _).mp xa
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
    obtain ⟨d,g,lt,r⟩ := CertificateTraceSound.transfer hM wo ord rows rep ok
    exact ⟨d,lt,(graph _ _).mpr ⟨u,v,g,rfl,r⟩⟩
  obtain ⟨d,hd⟩ := nonempty
  obtain ⟨w,e,rfl⟩ := coded d hd
  obtain ⟨f,rep⟩ := seed w e (forward w e hd)
  obtain ⟨x,hx,least⟩ := DiagramRanking.minimum hM W wo drop P
    ⟨_,b,hd,rep.inField,(graph _ _).mpr ⟨w,e,f,rfl,rep⟩⟩
  obtain ⟨i,j,rfl⟩ := coded x hx
  exact ⟨i,j,hx,fun u v ok => least _ ⟨i,j,u,v,rfl,rfl,ok⟩⟩

/-- A path ending in x may have several values. Any such value bounds
rho x if every certified extension can be followed at a smaller value. -/
theorem pathBound (cap : Ordinal.{0}) (P : ∀ h, Diagram h → Ordinal.{0} → Prop)
    (start : ∀ h d, ∃ a, P h d a ∧ a < cap)
    (extend : ∀ h x a, P h x a → ∀ y, Step y x → ∃ b, P h y b ∧ b < a) :
    height ≤ cap := by
  apply Ordinal.iSup_le
  intro h
  have aux (x : Diagram h) : ∀ a, P h x a → rho x ≤ a := by
    induction x using (step_wf h).induction with
    | h x ih =>
      intro a pa
      unfold rho
      rw [IsWellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro y
      obtain ⟨b,pb,ba⟩ := extend h x a pa y.val y.property
      exact Order.succ_le_iff.mpr (lt_of_le_of_lt (ih _ y.property b pb) ba)
  apply Ordinal.iSup_le
  intro d
  obtain ⟨a,pa,lt⟩ := start h d
  exact Order.succ_le_iff.mpr (lt_of_le_of_lt (aux d a pa) lt)


open YesMetaZFC.BMS StabilityFrame

def ofArray (h : Nat) (x : ValidArray) : Diagram h where
  width := x.raw.length
  bits := ancestryMask h x
  forward := by
    intro k i j kh iw jw edge
    exact (below_iff ..).mpr (isAncestor_lt ((ancestryMask_at h x
      ((below_iff ..).mp kh) ((below_iff ..).mp iw) ((below_iff ..).mp jw)).mp edge))

theorem path_drop {x y : GeneratedArray} (p : GeneratedStrictDescent y x)
    (h : Nat) (hx : HeightDescent.height_l x.val ≤ h) :
    HeightDescent.height_l y.val ≤ h ∧ rho (ofArray h y.val) < rho (ofArray h x.val) := by
  have single {a b : GeneratedArray} (e : GeneratedStep a b)
      (hb : HeightDescent.height_l b.val ≤ h) :
      HeightDescent.height_l a.val ≤ h ∧ rho (ofArray h a.val) < rho (ofArray h b.val) := by
    refine ⟨Nat.le_trans (HeightDescent.step_le_l e) hb,IsWellFounded.rank_lt_of_rel ?_⟩
    obtain ⟨⟨i,eq⟩,ne⟩ := e
    rw [eq] at ne ⊢
    exact expansionAccepted h b.val hb i ne
  induction p with
  | single e => exact single e hx
  | tail _ e ih =>
    obtain ⟨le,lt⟩ := single e hx
    obtain ⟨le',lt'⟩ := ih le
    exact ⟨le',lt_trans lt' lt⟩

local instance : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y n m := (bm4WellOrdered.trichotomy x y).resolve_right (fun p => p.elim n m)

theorem position_le (x : GeneratedArray) (h : Nat) (hx : HeightDescent.height_l x.val ≤ h) :
    Ordinal.typein GeneratedStrictDescent x ≤ rho (ofArray h x.val) := by
  induction x using bm4WellOrdered.wellFounded.induction with
  | h x ih =>
    rw [← IsWellFounded.rank_eq_typein, IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    intro y
    obtain ⟨hy,lt⟩ := path_drop y.property h hx
    apply Order.succ_le_iff.mpr
    rw [IsWellFounded.rank_eq_typein]
    exact lt_of_le_of_lt (ih y.val y.property hy) lt

theorem lower : z2Ordinal ≤ height := by
  rw [z2_eq_bm4]
  change Ordinal.type GeneratedStrictDescent ≤ height
  apply le_of_not_gt
  intro bad
  obtain ⟨x,eq⟩ := Ordinal.typein_surj GeneratedStrictDescent bad
  let h := HeightDescent.height_l x.val
  have lt : rho (ofArray h x.val) < height :=
    (Order.lt_succ _).trans_le ((Ordinal.le_iSup (fun d : Diagram h => Order.succ (rho d))
      (ofArray h x.val)).trans (Ordinal.le_iSup
        (fun n => ⨆ d : Diagram n, Order.succ (rho d)) h))
  exact (not_lt_of_ge (position_le x h le_rfl)) (eq.symm ▸ lt)

end
end Reflection
#print axioms Reflection.step_wf
#print axioms Reflection.internalMinimum
#print axioms Reflection.pathBound
#print axioms Reflection.lower
