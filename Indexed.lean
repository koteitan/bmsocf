import FiniteReflection

/-! Indexed finite-reflection collapses on ordinal positions.
The level v chooses the cardinal interval, independently of the layer h. -/
open Collapse Ordinal
noncomputable section
namespace FR

variable {v : O}

/-- Even with ordinal marks the head order has a small presentation. -/
private theorem smallHeads (v : O) : Small.{0} (HeadAt v) := by
  letI : Small.{0} (Below v) := Ordinal.small_Iio _
  let e : RawAt v ≃ Option (ℕ × List (ℕ × Option (Shrink.{0} (Below v)))) :=
    Equiv.optionCongr (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.listEquivOfEquiv
      (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.optionCongr (equivShrink (Below v))))))
  exact small_of_injective (e.injective.comp (Subtype.val_injective (p := Good)))

attribute [local instance] smallHeads

private def presentation (v : O) :=
  RelIso.preimage (equivShrink.{0} (HeadAt v)).symm (· < ·)

/-- Order type before the collapse, including the final marker. -/
def lengthAt (v : O) : O :=
  Ordinal.type ((equivShrink.{0} (HeadAt v)).symm ⁻¹'o (· < ·))

abbrev Argument (v : O) := Set.Iio (lengthAt v)

/-- Read a position as a head, or use the inverse to take its ordinal rank. -/
def atPosition (v : O) : (· < · : Argument v → Argument v → Prop) ≃r
    (· < · : HeadAt v → HeadAt v → Prop) :=
  (Ordinal.enum _).trans (presentation v)

def position (t : HeadAt v) : Argument v := (atPosition v).symm t

/-- The ordinal argument is bounded to exclude positions outside the tree. -/
def psiHat (v : O) (a : Argument v) : O := (psiAt v (atPosition v a)).val

@[simp] theorem psiHat_position (t : HeadAt v) :
    psiHat v (position t) = (psiAt v t).val := by
  simp [psiHat, position]

theorem psiHat_zero_level (t : Head) : psiHat 0 (position t) = (psiFR t).val :=
  psiHat_position t

theorem psiHat_bounds (a : Argument v) :
    base v ≤ psiHat v a ∧ psiHat v a < ω_ (v + 1) :=
  ⟨(dataAt v).above _, (psiAt v (atPosition v a)).property⟩

theorem psiHat_injective (v : O) : Function.Injective (psiHat v) :=
  fun _ _ e => (atPosition v).injective ((dataAt v).injective (Subtype.ext e))

theorem psiHat_separated {w : O} (vw : v < w) (a : Argument v) (b : Argument w) :
    psiHat v a < psiHat w b := by
  have hw := (psiHat_bounds b).1
  rw [base, if_neg (ne_of_gt (lt_of_le_of_lt (show 0 ≤ v from bot_le) vw))] at hw
  exact ((psiHat_bounds a).2.trans_le
    (Ordinal.omega_strictMono.monotone (Order.succ_le_iff.mpr vw))).trans_le hw

theorem lengthAt_pos (v : O) : 0 < lengthAt v :=
  (show (0 : O) ≤ (position (lastAt v)).val from bot_le).trans_lt
    (position (lastAt v)).property

instance (v : O) : Zero (Argument v) := ⟨⟨0, lengthAt_pos v⟩⟩

/-- Replace the first nonblank by a blank without changing the path. -/
private theorem earlier {h : ℕ} {s : State h} {p : List (LetterAt v)}
    (hp : Legal s p) (nz : bound p ≠ 0) :
    ∃ q, Legal s q ∧ KB (· < ·) q p := by
  induction p generalizing s with
  | nil => exact (nz rfl).elim
  | cons a p ih =>
    obtain ⟨d,valid,rest⟩ := (legal_cons ..).mp hp
    by_cases blank : (ofLex a).2 = ⊥
    · have tail : bound p ≠ 0 := by
        intro e
        apply nz
        rw [bound, blank, e]
        exact max_self _
      obtain ⟨q,hq,lt⟩ := ih rest tail
      exact ⟨a :: q, (legal_cons ..).mpr ⟨d,valid,hq⟩, .inr ⟨rfl,lt⟩⟩
    · let b : LetterAt v := toLex ((ofLex a).1,⊥)
      refine ⟨b :: p,(legal_cons ..).mpr ⟨d,valid,rest⟩,.inl ?_⟩
      change toLex _ < a
      conv_rhs => rw [← toLex_ofLex a]
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,bot_lt_iff_ne_bot.mpr blank⟩)

/-- At position zero every mark is blank, so the floor itself is admissible. -/
@[simp] theorem psiHat_zero (v : O) : psiHat v 0 = base v := by
  let t := atPosition v 0
  have first (s : HeadAt v) (lt : s < t) : False := by
    have e := ((atPosition v).symm.map_rel_iff).mpr lt
    rw [show (atPosition v).symm t = 0 from (atPosition v).symm_apply_apply _] at e
    exact (not_lt_of_ge (show (0 : O) ≤ (position s).val from bot_le)) e
  have z : (dataAt v).need t = 0 := by
    change needRaw t.val = 0
    generalize ht : t = u
    rcases cases_head u with rfl | ⟨h,p,ok,rfl⟩
    · rfl
    rw [need_node]
    by_contra nz
    obtain ⟨q,hq,lt⟩ := earlier ok nz
    exact first (node h q hq) (ht.symm ▸ node_lt.mpr (.inr ⟨rfl,lt⟩))
  refine le_antisymm ?_ (psiHat_bounds (v := v) 0).1
  exact (dataAt v).leastAbove t ⟨base v,base_lt v⟩ le_rfl
    ⟨by rw [z]; exact bot_le, fun s st _ => (first s st).elim⟩

theorem psiHat_one_zero : psiHat 1 0 = ω₁ := by
  rw [psiHat_zero, base, if_neg one_ne_zero]

end FR
#print axioms FR.psiHat_zero_level
#print axioms FR.psiHat_one_zero
#print axioms FR.psiHat_separated
