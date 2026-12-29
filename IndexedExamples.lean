import Indexed

/-! The first block and the first nested use of two different levels. -/
open Collapse Ordinal Reflection Z2BM4 Item1SchemaChallenge
namespace FR
noncomputable section
namespace FirstBlock

variable {v : O}

private def emptyDiagram (n : ℕ) : Diagram 0 :=
  ⟨0, n, fun _ i _ _ hi => (Nat.not_lt_zero i ((StandardCertificateTrace.below_iff ..).mp hi)).elim⟩

/-- At width zero no rule can supply the very first line of a certificate. -/
private theorem terminal (n : ℕ) (d : Diagram 0) : ¬ Step d (emptyDiagram n) := by
  intro step
  obtain ⟨_,l,p,_,_,_,_,_,c,lines⟩ := step_iff.mp step
  obtain ⟨i,hi,_⟩ := c.decrease
  have pos := Nat.zero_lt_of_lt ((StandardCertificateTrace.below_iff ..).mp hi)
  have impossible (i : ℕ) (h : DiagramColumns.below (M := fullModel) i 0) : False :=
    Nat.not_lt_zero i ((StandardCertificateTrace.below_iff ..).mp h)
  have unseen (x) (h : CertificateSyntax.Seen (M := fullModel) p 0 x) : False :=
    impossible h.choose h.choose_spec.1
  suffices ∀ item xs, ¬ Certificate.Line 0 0 n (CertificateSyntax.Seen (M := fullModel) p 0) item xs from
    this _ _ (lines ⟨0,pos⟩)
  intro item xs line
  cases line with
  | order _ _ _ h | bounded _ h | ancestor _ _ _ _ h _ _ => exact impossible _ h
  | prepare _ h => exact unseen _ h.pivot
  | trans _ _ _ _ h _ | forget _ _ _ h | prefixOrder _ _ _ _ h _ _ | imageBound _ _ h _
  | prefixRow _ _ _ _ _ _ h _ _ _ | inside _ _ _ _ _ _ h _ _ _ | boundary _ _ _ _ h _ _ _ =>
    exact unseen _ h

private def slot (m : WithBot (Below v)) : HeadAt v :=
  node 0 [toLex (0,m)] ((legal_cons ..).mpr ⟨emptyDiagram 0,rfl,trivial⟩)

def stop (v : O) : HeadAt v :=
  node 0 [toLex (1,⊥)] ((legal_cons ..).mpr ⟨emptyDiagram 1,rfl,trivial⟩)

private theorem slot_lt (m n : WithBot (Below v)) : slot m < slot n ↔ m < n := by
  simp [slot,node_lt,KB,Prod.Lex.toLex_lt_toLex]

private theorem slot_stop (m : WithBot (Below v)) : slot m < stop v :=
  node_lt.mpr (.inr ⟨rfl,.inl (Prod.Lex.toLex_lt_toLex.mpr (.inl Nat.zero_lt_one))⟩)

private theorem before {s : HeadAt v} (lt : s < stop v) : ∃ m, s = slot m := by
  rcases cases_head s with rfl | ⟨h,p,ok,rfl⟩
  · exact (lt_asymm lt (node_lt_last ..)).elim
  rcases node_lt.mp lt with a | ⟨rfl,a⟩
  · exact (Nat.not_lt_zero _ a).elim
  cases p with
  | nil => exact False.elim a
  | cons x p =>
    obtain ⟨d,valid,tail⟩ := (legal_cons ..).mp ok
    change (ofLex x).1 = code d at valid
    have le : (ofLex x).1 ≤ 1 := by
      rcases a with lower | ⟨same,_⟩
      · rw [← toLex_ofLex x] at lower
        exact (Prod.Lex.toLex_lt_toLex.mp lower).elim le_of_lt (fun h => h.1.le)
      · rw [same]; exact le_rfl
    have eq : d = emptyDiagram (ofLex x).1 := by
      apply code_inj
      rw [← valid]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with e|e <;> rw [e] <;> rfl
    subst d
    cases p with
    | cons b p =>
      obtain ⟨e,⟨_,_,check⟩,_⟩ := (legal_cons ..).mp tail
      exact (terminal _ e (step_iff.mpr ⟨_,check⟩)).elim
    | nil =>
      have zero : (ofLex x).1 = 0 := by
        rcases a with lower | ⟨_,bad⟩
        · rw [← toLex_ofLex x] at lower
          rcases Prod.Lex.toLex_lt_toLex.mp lower with h|h
          · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
          · exact (not_lt_of_ge bot_le h.2).elim
        · exact False.elim bad
      refine ⟨(ofLex x).2,Subtype.ext ?_⟩
      have hx : x = toLex (0,(ofLex x).2) := by
        rw [← zero, Prod.eta, toLex_ofLex]
      exact congrArg (fun a => raw 0 [a]) hx

private theorem weight_strict : StrictMono (weight (v := v)) := by
  intro a b lt
  induction b using WithBot.recBotCoe with
  | bot => exact (not_lt_of_ge bot_le lt).elim
  | coe b =>
    induction a using WithBot.recBotCoe with
    | bot => exact Order.lt_succ_of_le (show (0 : O) ≤ b.val from bot_le)
    | coe a => exact Order.succ_lt_succ (show a.val < b.val from (show a < b from WithBot.coe_lt_coe.mp lt))

private theorem need_slot (m : WithBot (Below v)) : (dataAt v).need (slot m) = weight m := by
  unfold slot
  simp only [dataAt]
  rw [need_node]
  exact max_eq_left bot_le

private theorem pos_lt {s t : HeadAt v} :
    (position s).val < (position t).val ↔ s < t :=
  (atPosition v).symm.map_rel_iff

private theorem pos_le (t : HeadAt v) (b : O)
    (h : ∀ s, s < t → (position s).val < b) : (position t).val ≤ b := by
  by_contra! small
  let a : Argument v := ⟨b,small.trans (position t).property⟩
  have eq : position (atPosition v a) = a := (atPosition v).symm_apply_apply a
  have lt := h (atPosition v a) (pos_lt.mp (by rw [eq]; exact small))
  rw [eq] at lt
  exact lt_irrefl b lt

private theorem pos_slot_le (m : WithBot (Below v)) : (position (slot m)).val ≤ weight m := by
  induction m using (wellFounded_lt (α := WithBot (Below v))).induction with
  | h m ih =>
    apply pos_le
    intro s lt
    obtain ⟨n,rfl⟩ := before (lt.trans (slot_stop m))
    have nm := (slot_lt ..).mp lt
    exact (ih n nm).trans_lt (weight_strict nm)

private theorem slot_position (x : Below v) :
    (position (slot (v := v) ↑x)).val = 1 + x.val := by
  induction x using (wellFounded_lt (α := Below v)).induction with
  | h x ih =>
    apply le_antisymm
    · apply pos_le
      intro s lt
      obtain ⟨m,rfl⟩ := before (lt.trans (slot_stop _))
      induction m using WithBot.recBotCoe with
      | bot => exact (pos_slot_le _).trans_lt (zero_lt_one.trans_le le_self_add)
      | coe y =>
        have yx : y < x := WithBot.coe_lt_coe.mp ((slot_lt ..).mp lt)
        rw [ih y yx]
        exact (add_lt_add_iff_left _).mpr yx
    · by_cases z : x.val = 0
      · rw [z,add_zero,← zero_add (1 : O),← Order.succ_eq_add_one,Order.succ_le_iff]
        exact (show (0 : O) ≤ (position (slot (v := v) ⊥)).val from bot_le).trans_lt
          (pos_lt.mpr ((slot_lt ..).mpr (WithBot.bot_lt_coe x)))
      apply (Ordinal.add_le_iff z).mpr
      intro a ax
      let y : Below v := ⟨a,ax.trans x.property⟩
      have yx : y < x := ax
      exact (ih y yx).symm.trans_lt (pos_lt.mpr ((slot_lt ..).mpr (WithBot.coe_lt_coe.mpr yx)))

/-- The code 0 block has exactly the order type of the allowed marks. -/
theorem stop_position (v : O) : (position (stop v)).val = ω_ (v + 1) := by
  apply le_antisymm
  · apply pos_le
    intro s lt
    obtain ⟨m,rfl⟩ := before lt
    apply (pos_slot_le m).trans_lt
    induction m using WithBot.recBotCoe with
    | bot => exact Ordinal.omega_pos _
    | coe x => exact Data.succSmall x
  · by_contra! lt
    let x : Below v := ⟨_,lt⟩
    exact lt_irrefl x.val ((le_add_self.trans_eq (slot_position x).symm).trans_lt
      (pos_lt.mpr (slot_stop _)))

private theorem first_value (v : O) : (psiAt v (slot ⊥)).val = base v := by
  apply le_antisymm _ ((dataAt v).above _)
  apply (dataAt v).leastAbove (slot ⊥) ⟨_,base_lt v⟩ le_rfl
  refine ⟨(need_slot _).le.trans bot_le,?_⟩
  intro s lt _
  obtain ⟨m,rfl⟩ := before (lt.trans (slot_stop ⊥))
  exact (not_lt_of_ge bot_le ((slot_lt ..).mp lt)).elim

private theorem slot_value (x : Below v) :
    (psiAt v (slot ↑x)).val = max (base v + 1 + x.val) (Order.succ x.val) := by
  induction x using (wellFounded_lt (α := Below v)).induction with
  | h x ih =>
    let D := dataAt v
    have need : D.need (slot ↑x) = Order.succ x.val := need_slot _
    have b : base v + 1 ≤ (psiAt v (slot ↑x)).val := by
      rw [← Order.succ_eq_add_one,Order.succ_le_iff,← first_value v]
      exact (D.closed _).2 _ ((slot_lt ..).mpr (WithBot.bot_lt_coe x))
        ((need_slot _).le.trans bot_le)
    apply le_antisymm
    · by_contra! lt
      have sm := lt.trans (psiAt v (slot ↑x)).property
      apply (not_le_of_gt lt)
      have low : base v < base v + 1 + x.val :=
        (show base v < base v + 1 from Order.lt_succ _).trans_le le_self_add
      apply D.leastAbove (slot ↑x) ⟨_,sm⟩ (low.le.trans (le_max_left ..))
      refine ⟨need.le.trans (le_max_right ..),?_⟩
      intro s st _
      obtain ⟨m,rfl⟩ := before (st.trans (slot_stop _))
      change (psiAt v (slot m)).val < max _ _
      induction m using WithBot.recBotCoe with
      | bot => exact (first_value v).trans_lt (low.trans_le (le_max_left ..))
      | coe y =>
        have yx := WithBot.coe_lt_coe.mp ((slot_lt ..).mp st)
        rw [ih y yx]
        exact max_lt (((add_lt_add_iff_left _).mpr (show y.val < x.val from yx)).trans_le (le_max_left ..))
          ((Order.succ_lt_succ (show y.val < x.val from yx)).trans_le (le_max_right ..))
    · refine max_le ?_ (need.ge.trans (D.closed _).1)
      by_cases z : x.val = 0
      · rwa [z,add_zero]
      apply (Ordinal.add_le_iff z).mpr
      intro a ax
      let y : Below v := ⟨a,ax.trans x.property⟩
      have yx : y < x := ax
      have prev : (psiAt v (slot ↑y)).val < (psiAt v (slot ↑x)).val :=
        (D.closed _).2 _ ((slot_lt ..).mpr (WithBot.coe_lt_coe.mpr yx))
          (((need_slot _).le.trans (weight_strict (WithBot.coe_lt_coe.mpr yx)).le).trans
            (need.ge.trans (D.closed _).1))
      rw [ih y yx] at prev
      exact (le_max_left ..).trans_lt prev

theorem stop_value (v : O) : (psiAt v (stop v)).val = (base v + 1) * ω := by
  let A := base v + 1
  let D := dataAt v
  let b := psiAt v (stop v)
  have pos : 0 < A := Order.lt_succ_of_le bot_le
  have low : base v < A * ω :=
    (show base v < A from Order.lt_succ _).trans_le (Ordinal.le_mul_left _ omega0_pos)
  apply le_antisymm
  · by_contra! lt
    apply (not_le_of_gt lt)
    apply D.leastAbove (stop v) ⟨_,lt.trans b.property⟩ low.le
    have z : D.need (stop v) = 0 := by simp [D,dataAt,stop,bound,weight]
    refine ⟨z.le.trans bot_le,?_⟩
    intro s st hs
    obtain ⟨m,rfl⟩ := before st
    have hs : weight m ≤ A * ω := (need_slot m).ge.trans hs
    change (psiAt v (slot m)).val < A * ω
    induction m using WithBot.recBotCoe with
    | bot => exact (first_value v).trans_lt low
    | coe x =>
      have sm : x.val < A * ω := Order.succ_le_iff.mp hs
      rw [slot_value]
      apply max_lt _ ((isSuccLimit_mul_right pos isSuccLimit_omega0).succ_lt sm)
      have e : A + A * ω = A * ω := by rw [← mul_one_add,one_add_omega0]
      exact ((add_lt_add_iff_left A).mpr sm).trans_eq e
  · have init : base v < b.val := by
      rw [← first_value v]
      exact (D.closed _).2 _ (slot_stop _) ((need_slot _).le.trans bot_le)
    apply (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr
    intro a ha
    obtain ⟨n,rfl⟩ := lt_omega0.mp ha
    suffices ∀ n : ℕ, A * n < b.val from (this n).le
    intro k
    induction k with
    | zero => rw [Nat.cast_zero,mul_zero]; exact (show 0 ≤ base v from bot_le).trans_lt init
    | succ k ih =>
      let x : Below v := ⟨_,ih.trans b.property⟩
      have drop : (psiAt v (slot ↑x)).val < b.val :=
        (D.closed _).2 _ (slot_stop _) ((need_slot _).le.trans (Order.succ_le_iff.mpr ih))
      rw [slot_value] at drop
      rw [Nat.add_comm,Nat.cast_add,Nat.cast_one,mul_one_add]
      exact (le_max_left ..).trans_lt drop

theorem mark_lt_lengthAt (x : Below v) : 1 + x.val < lengthAt v :=
  (slot_position x).symm.trans_lt (position (slot (v := v) ↑x)).property

theorem psiHat_mark (x : Below v) :
    psiHat v ⟨1 + x.val,mark_lt_lengthAt x⟩ =
      max (base v + 1 + x.val) (Order.succ x.val) := by
  have eq : (⟨1 + x.val,mark_lt_lengthAt x⟩ : Argument v) = position (slot (v := v) ↑x) :=
    Subtype.ext (slot_position x).symm
  rw [eq,psiHat_position,slot_value]

end FirstBlock

theorem nextLevel_lt_lengthAt (v : O) : psiHat (v+1) 0 < lengthAt v := by
  have pos : 0 < v+1 := Order.lt_succ_of_le (show (0:O) ≤ v from bot_le)
  rw [psiHat_zero, base, if_neg pos.ne', ← FirstBlock.stop_position v]
  exact (position (FirstBlock.stop v)).property

theorem psiHat_next (v : O) :
    psiHat v ⟨psiHat (v+1) 0,nextLevel_lt_lengthAt v⟩ = (base v + 1) * ω := by
  have eq : (⟨psiHat (v+1) 0,nextLevel_lt_lengthAt v⟩ : Argument v)
      = position (FirstBlock.stop v) := by
    apply Subtype.ext
    change psiHat (v+1) 0 = _
    have pos : 0 < v+1 := Order.lt_succ_of_le (show (0:O) ≤ v from bot_le)
    rw [psiHat_zero,base,if_neg pos.ne',FirstBlock.stop_position]
  rw [eq,psiHat_position,FirstBlock.stop_value]

theorem psiHat_next_pos (hv : 0 < v) :
    psiHat v ⟨psiHat (v+1) 0,nextLevel_lt_lengthAt v⟩ = ω_ v * ω := by
  rw [psiHat_next,base,if_neg hv.ne']
  exact add_mul_of_isSuccLimit (add_of_omega0_le one_lt_omega0 (omega0_le_omega v))
    isSuccLimit_omega0

theorem one_zero_lt_length : psiHat 1 0 < lengthAt 0 := by
  have h := nextLevel_lt_lengthAt 0
  rw [zero_add] at h
  exact h

theorem psiHat_nested : psiHat 0 ⟨psiHat 1 0,one_zero_lt_length⟩ = ω := by
  have h := psiHat_next 0
  simp only [base_zero,zero_add,one_mul] at h
  refine Eq.trans (congrArg (psiHat 0) (Subtype.ext ?_)) h
  change psiHat 1 0 = psiHat (0+1) 0
  rw [zero_add]

end
end FR
#print axioms FR.FirstBlock.psiHat_mark
#print axioms FR.psiHat_next_pos
#print axioms FR.psiHat_next
#print axioms FR.psiHat_nested
