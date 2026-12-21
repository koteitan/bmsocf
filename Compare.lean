import Terms

/-! Structural comparison does not need to evaluate the ordinal collapse.
The boolean function is total even on raw syntax. Its specification applies
to terms denoting values in the same fragment. -/
namespace FR
open Collapse

mutual
  def before : Term → Term → Bool
    | .app i u, .app j v =>
      ((decide (i < j) || (decide (i = j) && earlier u v)) && allBelow u (.app j v))
        || !(allBelow v (.app i u))
  termination_by x y => sizeOf x + sizeOf y
  decreasing_by all_goals simp <;> omega

  def allBelow : Input → Term → Bool
    | .nil, _ => true
    | .empty _ u, y => allBelow u y
    | .mark _ t u, y => before t y && allBelow u y
  termination_by u y => sizeOf u + sizeOf y
  decreasing_by all_goals simp <;> omega

  def earlier : Input → Input → Bool
    | .nil, _ => false
    | .empty .., .nil | .mark .., .nil => true
    | .empty n u, .empty m v => decide (n < m) || (decide (n = m) && earlier u v)
    | .empty n _, .mark m _ _ => decide (n ≤ m)
    | .mark n _ _, .empty m _ => decide (n < m)
    | .mark n t u, .mark m s v =>
      decide (n < m) || (decide (n = m) && (before t s || (decide (t = s) && earlier u v)))
  termination_by u v => sizeOf u + sizeOf v
  decreasing_by all_goals (simp; omega)
end

private theorem blank_blank (n m : ℕ) (u v : List Letter) :
    KB (· < ·) (blank n :: u) (blank m :: v) ↔
      n < m ∨ n = m ∧ KB (· < ·) u v := by
  simp [KB,blank,Prod.Lex.toLex_lt_toLex]

private theorem blank_mark (n m : ℕ) (a : SmallOrd) (u v : List Letter) :
    KB (· < ·) (blank n :: u) (mark m a :: v) ↔ n ≤ m := by
  simp [KB,blank,mark,Prod.Lex.toLex_lt_toLex,le_iff_lt_or_eq]

private theorem mark_blank (n m : ℕ) (a : SmallOrd) (u v : List Letter) :
    KB (· < ·) (mark n a :: u) (blank m :: v) ↔ n < m := by
  simp [KB,blank,mark,Prod.Lex.toLex_lt_toLex]

private theorem mark_mark (n m : ℕ) (a b : SmallOrd) (u v : List Letter) :
    KB (· < ·) (mark n a :: u) (mark m b :: v) ↔
      n < m ∨ n = m ∧ (a < b ∨ a = b ∧ KB (· < ·) u v) := by
  simp [KB,mark,Prod.Lex.toLex_lt_toLex,and_or_left,or_assoc,and_assoc]

variable {H : ℕ}

mutual
  theorem before_spec {x y : Term} {a b : SmallOrd} (hx : Names H x a) (hy : Names H y b) :
      before x y = true ↔ a < b := by
    cases hx with
    | app _ args ok =>
      cases hy with
      | app _ args' ok' =>
        rw [before]
        simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          Bool.not_eq_true',← Bool.not_eq_true]
        rw [earlier_spec args args',allBelow_spec args (.app (by assumption) args' ok'),
          allBelow_spec args' (.app (by assumption) args ok)]
        unfold psiFR
        rw [data.compare,node_lt,not_le]
        simp only [show ∀ i p ok, data.need (node i p ok) = bound p from need_node]
  termination_by sizeOf x + sizeOf y
  decreasing_by all_goals simp <;> omega

  theorem allBelow_spec {u : Input} {y : Term} {p : List Letter} {b : SmallOrd}
      (hu : Renders H u p) (hy : Names H y b) :
      allBelow u y = true ↔ bound p ≤ b.val := by
    cases hu with
    | nil => simp [allBelow,bound]
    | empty n r =>
      rw [allBelow,allBelow_spec r hy,bound,max_le_iff]
      exact (and_iff_right (show weight (ofLex (blank n)).2 ≤ b.val from bot_le)).symm
    | mark n ht r =>
      rw [allBelow,Bool.and_eq_true,before_spec ht hy,allBelow_spec r hy,bound,max_le_iff]
      apply and_congr_left'
      simp [mark,weight]
  termination_by sizeOf u + sizeOf y
  decreasing_by all_goals simp <;> omega

  theorem earlier_spec {u v : Input} {p q : List Letter}
      (hu : Renders H u p) (hv : Renders H v q) :
      earlier u v = true ↔ KB (· < ·) p q := by
    cases hu with
    | nil => simp [earlier,KB]
    | empty n r =>
      cases hv with
      | nil => simp [earlier,KB]
      | empty m s => simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,
          decide_eq_true_eq,blank_blank,earlier_spec r s]
      | mark m _ s => simp [earlier,blank_mark]
    | mark n ht r =>
      cases hv with
      | nil => simp [earlier,KB]
      | empty m s => simp [earlier,mark_blank]
      | mark m hs s =>
        simp only [earlier,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          mark_mark,before_spec ht hs,earlier_spec r s]
        grind [Names.single,Names.unique]
  termination_by sizeOf u + sizeOf v
  decreasing_by all_goals (simp; omega)
end

theorem before_iff (x y : OT H) : before x.val y.val = true ↔ Less x y :=
  before_spec x.property.choose_spec y.property.choose_spec

/- Test a prefix, equal inputs, and a mark whose value overrides
the order of the outer heads. -/
section
private def seed : Term := .app 0 .nil
private def leaf : Term := .app 0 (.empty 0 .nil)
private def raised : Term := .app 0 (.mark 0 seed .nil)

#guard before leaf seed
#guard !(before seed seed)
#guard before seed raised
#guard !(before raised seed)
#guard before leaf (.app 0 (.mark 0 leaf .nil))
end

end FR
#print axioms FR.before_iff
