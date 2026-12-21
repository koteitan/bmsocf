import Guard
import Mathlib.Computability.Primrec.List

/-! Primitive recursive numerical tables for the standard interpretation. -/
namespace FR.PR
open Arith Z2BM4 CertifiedPresentation
open Item1SchemaChallenge
noncomputable section
variable {α : Type} [Primcodable α]

theorem bounded {n : α → ℕ} {p : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred (fun t : α × ℕ => p t.1 t.2)) :
    PrimrecPred (fun a => ∀ i < n a, p a i) := by
  have hr : PrimrecRel p := hp
  exact (hr.swap.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq
    (by simp [Function.swap])

theorem witness {n : α → ℕ} {p : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred (fun t : α × ℕ => p t.1 t.2)) :
    PrimrecPred (fun a => ∃ i < n a, p a i) := by
  have hr : PrimrecRel p := hp
  exact (hr.swap.exists_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq
    (by simp [Function.swap])

theorem imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq (fun _ => or_iff_not_imp_left.trans (by simp))

theorem first {f : α → ℕ} (h : Primrec f) : Primrec (fun a => (f a).unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp h)

theorem second {f : α → ℕ} (h : Primrec f) : Primrec (fun a => (f a).unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp h)

def bit (l : List Bool) (n : ℕ) := l[n]?.getD false = true

theorem bits {f : α → List Bool} {n : α → ℕ} (hf : Primrec f) (hn : Primrec n) :
    PrimrecPred (fun a => bit (f a) (n a)) :=
  Primrec.eq.comp (Primrec.option_getD.comp (Primrec.list_getElem?.comp hf hn)
    (Primrec.const false)) (Primrec.const true)

def hist (P : ℕ → Prop) (n : ℕ) := by
  classical
  exact (List.range n).map (fun i => decide (P i))

theorem bit_hist {P : ℕ → Prop} {i n : ℕ} (h : i < n) : bit (hist P n) i ↔ P i := by
  simp [hist,bit,h]

theorem induction {P : α → ℕ → Prop} (g : α → ℕ → List Bool → Prop)
    (hg : PrimrecPred (fun t : α × List Bool => g t.1 t.2.length t.2))
    (eq : ∀ a n, g a n (hist (P a) n) ↔ P a n) : PrimrecRel P := by
  classical
  let f (a : α) (n : ℕ) := decide (P a n)
  let step (a : α) (l : List Bool) := some (decide (g a l.length l))
  have hp : Primrec₂ step := (Primrec.option_some.comp hg.decide).to₂
  apply Primrec₂.primrecRel
  apply Primrec.nat_strong_rec f hp
  intro a n
  change some (decide (g a (hist (P a) n).length (hist (P a) n))) = some (decide (P a n))
  have len : (hist (P a) n).length = n := by simp [hist]
  simp only [len,eq]

theorem relation {R : ℕ → ℕ → Prop} (hr : PrimrecRel R) :
    ∃ r : Bin, ∀ a b : ℕ, holds r std a b ↔ R a b := by
  classical
  let f := fun n : ℕ => if R n.unpair.1 n.unpair.2 then 1 else 0
  have hf : Primrec f := Primrec.ite (hr.comp (first Primrec.id) (second Primrec.id))
    (Primrec.const _) (Primrec.const _)
  obtain ⟨p,nq,g⟩ := Primitive.ofPrimrec (Primrec.nat_iff.mp hf)
  let φ : Binary := .existsE DiagramFormula.N (.conj
    (Primitive.paired (.fvar .here) (.fvar (.there .here)) (.bvar .here))
    (at₂ p (.bvar .here) (number 1)))
  have pure : DiagramFormula.numberQuantifiers φ = true := by
    change (true && DiagramFormula.numberQuantifiers (at₂ p _ _)) = true
    unfold at₂; rw [nq_subst,nq]; rfl
  refine ⟨⟨φ,pure⟩,fun a b => ?_⟩
  change CertifiedPresentation.Rel (M := fullModel) φ a b ↔ R a b
  simp only [CertifiedPresentation.Rel,φ,YesMetaZFC.Logic.FirstOrder.Formula.satisfies,
    Primitive.paired_read,at₂_read]
  change (∃ n : ℕ, Nat.pair a b = n ∧ CertifiedPresentation.Rel (M := fullModel) p n 1) ↔ _
  simp only [g]
  change (∃ n : ℕ, Nat.pair a b = n ∧ f n = 1) ↔ _
  simp [f]

theorem function {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ r : Bin, ∀ a : ℕ, run r std a = f a := by
  obtain ⟨p,nq,g⟩ := Primitive.ofPrimrec (Primrec.nat_iff.mp hf)
  exact ⟨⟨p,nq⟩,run_std _ (f := f) g⟩

end
end FR.PR

namespace FR.PR
variable {α : Type} [Primcodable α]

theorem beta {n i : α → ℕ} (hn : Primrec n) (hi : Primrec i) :
    Primrec (fun t => Nat.beta (n t) (i t)) :=
  Primrec.nat_mod.comp (first hn)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp hi) (second hn)))

theorem pred {n : α → ℕ} (hn : Primrec n) : Primrec (fun t => (n t).pred) :=
  Primrec.nat_sub.comp hn (Primrec.const 1)

theorem identity : Primrec (fun a : α => a) := Primrec.id

macro "pr_step" : tactic => `(tactic|
  first
  | assumption
  | apply FR.PR.identity
  | apply Primrec.const
  | apply PrimrecPred.and
  | apply PrimrecPred.or
  | apply PrimrecPred.not
  | apply FR.PR.bounded
  | apply FR.PR.witness
  | apply FR.PR.imp
  | apply FR.PR.bits
  | apply Primrec.eq.comp
  | apply Primrec.nat_lt.comp
  | apply Primrec.nat_le.comp
  | apply FR.PR.beta
  | apply FR.PR.pred
  | apply Primrec₂.natPair.comp
  | apply Primrec.nat_add.comp
  | apply Primrec.nat_mul.comp
  | apply Primrec.nat_sub.comp
  | apply Primrec.succ.comp
  | apply Primrec.nat_mod.comp
  | apply Primrec.nat_div.comp
  | apply Primrec.ite
  | apply Primrec.list_length.comp
  | apply Primrec.fst.comp
  | apply Primrec.snd.comp
  | apply Primrec.unpair.comp)

macro "pr_auto" : tactic => `(tactic| with_reducible repeat' pr_step)

example : PrimrecPred (fun x : ℕ × ℕ => ∀ i < x.1, ∃ j < x.2,
    (Nat.beta x.1 i = j ∧ x.2.unpair.1 < x.2 + 1) ∨ ¬ i = 0) := by
  pr_auto

end FR.PR
