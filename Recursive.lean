import Codes

/-! Primitive recursion bounds for the numerical implementation.
A suffix is shorter in the numerical coding. For comparisons, all
recursive calls reduce the sum of the two numerical arguments. -/
namespace FR.Codes
open PR Checker Z2BM4 Item1SchemaChallenge StandardCertificateTrace
variable {α : Type} [Primcodable α]

theorem forward_iff (i d : ℕ) : forward i d ↔
    ∀ k < i, ∀ a < d.unpair.1, ∀ b < d.unpair.1, Marked d.unpair.2 k a b → a < b := by
  constructor
  · intro f k hk a ha b hb m
    exact (below_iff ..).mp (f k a b ((below_iff ..).mpr hk)
      ((below_iff ..).mpr ha) ((below_iff ..).mpr hb) m)
  · intro f k a b hk ha hb m
    exact (below_iff ..).mpr (f k ((below_iff ..).mp hk) a
      ((below_iff ..).mp ha) b ((below_iff ..).mp hb) m)

theorem forwardPR : PrimrecRel forward := by
  change PrimrecPred (fun p : ℕ × ℕ => forward p.1 p.2)
  simp only [forward_iff,mark_iff]
  checker_auto

theorem edgePR {i c n : α → ℕ} (pi : Primrec i) (pc : Primrec c) (pn : Primrec n) :
    PrimrecPred (fun a => edge (i a) (c a) (n a)) := by
  unfold edge next
  apply PrimrecPred.and
  · apply forwardPR.comp pi; pr_auto
  · apply PR.imp
    · exact (Primrec.eq.comp pc (Primrec.const 0)).not
    · apply verifyPR <;> pr_auto

theorem occPR : PrimrecRel occ := by
  apply PR.induction (fun a u l => u ≠ 0 ∧ (arg u = a ∨ bit l (tail u)))
  · simp only [ne_eq,arg,tail,rest]; pr_auto
  · intro a u
    rw [occ]
    split
    · simp [*]
    next h => simp [h,bit_hist (tail_lt h)]

/-- In the noninitial part of a path the source for the next
edge can be reconstructed from the current letter alone. -/
def follow (i u : ℕ) := path i ((num u).unpair.1 + 1) (tail u)

theorem followPR : PrimrecRel follow := by
  apply PR.induction (fun i u l => tail u = 0 ∨
    edge i ((num u).unpair.1 + 1) (num (tail u)) ∧ bit l (tail u))
  · unfold num tail rest
    with_reducible repeat' first | apply edgePR | pr_step
  · intro i u
    unfold follow
    rw [path]
    split
    · simp [*]
    next h =>
      have nz : u ≠ 0 := by rintro rfl; exact h rfl
      rw [bit_hist (tail_lt nz)]
      simp [h,next]

theorem pathPR {i c u : α → ℕ} (pi : Primrec i) (pc : Primrec c) (pu : Primrec u) :
    PrimrecPred (fun a => path (i a) (c a) (u a)) := by
  let P (a : α) := u a = 0 ∨ edge (i a) (c a) (num (u a)) ∧ (tail (u a) = 0 ∨
    edge (i a) (next (c a) (num (u a))+1) (num (tail (u a))) ∧ follow (i a) (tail (u a)))
  have pr : PrimrecPred P := by
    unfold P num tail rest next
    with_reducible repeat' first | apply edgePR | apply followPR.comp | pr_step
  apply pr.of_eq
  intro a
  unfold P
  rw [path]
  split
  · simp [*]
  next h =>
    rw [path]
    split <;> simp [*,follow,next]

theorem activePR : PrimrecRel Active := by
  apply PR.induction (fun H x l => x ≠ 0 ∧ num x ≤ H ∧ path (num x) 0 (rest x) ∧
    ∀ a < rest x, occ a (rest x) → a ≠ 0 → bit l a)
  · simp only [num,rest,ne_eq]
    with_reducible repeat' first | apply pathPR | apply occPR.comp | pr_step
  · intro H x
    rw [Active]
    split
    · simp [*]
    next h =>
      simp only [h,ne_eq,not_false_eq_true,true_and]
      refine and_congr_right' (and_congr_right' (forall_congr' fun a => imp_congr_right fun ha => ?_))
      rw [bit_hist (lt_trans ha (rest_lt h))]

theorem legalPR {H i c u : α → ℕ} (pH : Primrec H) (pi : Primrec i)
    (pc : Primrec c) (pu : Primrec u) :
    PrimrecPred (fun a => legal (H a) (i a) (c a) (u a)) := by
  simp only [legal,ne_eq]
  with_reducible repeat' first
    | apply pathPR
    | apply forwardPR.comp
    | apply occPR.comp
    | apply activePR.comp
    | pr_step
    | (apply Primrec.comp; assumption)

/-- All entries of an earlier diagonal precede the current one,
including calls which exchange the two inputs. -/
def index (t x y : ℕ) := 3 * Nat.pair (x+y) x + t

theorem index_lt {t x y a b : ℕ} (s : ℕ) (ht : t < 3) (h : x + y < a + b) :
    index t x y < index s a b := by
  have q := Nat.pair_lt_max_add_one_sq (x+y) x
  rw [max_eq_left (by omega)] at q
  have v := Nat.max_sq_add_min_le_pair (a+b) a
  rw [max_eq_left (by omega)] at v
  have := lt_of_lt_of_le q (Nat.pow_le_pow_left h 2)
  unfold index
  omega

def entry (t x y : ℕ) := (t = 0 ∧ lt x y) ∨ (t = 1 ∧ lex x y) ∨ (t = 2 ∧ under x y)

def table (k : ℕ) : Prop :=
  let t := k % 3
  let x := (k/3).unpair.2
  let y := (k/3).unpair.1 - x
  index t x y = k ∧ entry t x y

theorem at_index {t : ℕ} (ht : t < 3) (x y : ℕ) : table (index t x y) ↔ entry t x y := by
  have div : index t x y / 3 = Nat.pair (x+y) x := by unfold index; omega
  have mod : index t x y % 3 = t := by unfold index; omega
  simp [table,mod,div]

theorem read_lt {a b x y : ℕ} (s : ℕ) (h : x+y < a+b) :
    bit (hist table (index s a b)) (index 0 x y) ↔ lt x y := by
  rw [bit_hist (index_lt s (by decide) h),at_index (by decide)]
  simp [entry]

theorem read_lex {a b x y : ℕ} (s : ℕ) (h : x+y < a+b) :
    bit (hist table (index s a b)) (index 1 x y) ↔ lex x y := by
  rw [bit_hist (index_lt s (by decide) h),at_index (by decide)]
  simp [entry]

theorem read_under {a b x y : ℕ} (s : ℕ) (h : x+y < a+b) :
    bit (hist table (index s a b)) (index 2 x y) ↔ under x y := by
  rw [bit_hist (index_lt s (by decide) h),at_index (by decide)]
  simp [entry]

def compute (l : List Bool) (t x y : ℕ) :=
  (t = 0 ∧ ((x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧
    (((num x < num y ∨ num x = num y ∧ bit l (index 1 (rest x) (rest y))) ∧
       bit l (index 2 (rest x) y)) ∨ ¬bit l (index 2 (rest y) x))))) ∨
  (t = 1 ∧ ((x ≠ 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧
    (num x < num y ∨ num x = num y ∧
      (bit l (index 0 (arg x) (arg y)) ∨ arg x = arg y ∧ bit l (index 1 (tail x) (tail y))))))) ∨
  (t = 2 ∧ (x = 0 ∨ (bit l (index 0 (arg x) y) ∧ bit l (index 2 (tail x) y))))

theorem compute_iff (t x y : ℕ) :
    compute (hist table (index t x y)) t x y ↔ entry t x y := by
  unfold compute entry
  refine or_congr (and_congr_right' ?_) (or_congr (and_congr_right' ?_) (and_congr_right' ?_))
  · rw [lt]
    by_cases a : x = 0
    · simp [a]
    by_cases b : y = 0
    · simp [b]
    have p := rest_lt a
    have q := rest_lt b
    rw [read_lex t (by omega), read_under t (by omega),read_under t (by omega)]
    simp [a,b]
  · rw [lex]
    by_cases a : x = 0
    · simp [a]
    by_cases b : y = 0
    · simp [b]
    rw [read_lt t (Nat.add_lt_add (arg_lt a) (arg_lt b)),
      read_lex t (Nat.add_lt_add (tail_lt a) (tail_lt b))]
    simp [a,b]
  · rw [under]
    by_cases a : x = 0
    · simp [a]
    rw [read_lt t (Nat.add_lt_add_right (arg_lt a) y),
      read_under t (Nat.add_lt_add_right (tail_lt a) y)]
    simp [a]

theorem computePR {l : α → List Bool} {t x y : α → ℕ} (hl : Primrec l)
    (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => compute (l a) (t a) (x a) (y a)) := by
  simp only [compute,ne_eq,index,num,arg,tail,rest]
  pr_auto

theorem tablePR : PrimrecPred table := by
  suffices a : PrimrecRel (fun (_ : ℕ) k => table k) from a.comp (Primrec.const 0) Primrec.id
  apply PR.induction (fun _ k l =>
    let t := k % 3
    let x := (k/3).unpair.2
    let y := (k/3).unpair.1 - x
    index t x y = k ∧ compute l t x y)
  · apply PrimrecPred.and
    · unfold index; pr_auto
    · apply computePR <;> pr_auto
  · intro _ k
    unfold table
    dsimp only
    refine and_congr_right fun e => ?_
    exact (congrArg (fun n => compute (hist table n) _ _ _) e).symm.to_iff.trans (compute_iff ..)

theorem ltPR : PrimrecRel lt := by
  have pr : Primrec (fun p : ℕ × ℕ => index 0 p.1 p.2) := by unfold index; pr_auto
  exact (tablePR.comp pr).of_eq (fun p => by rw [at_index (by decide)]; simp [entry])

theorem lexPR : PrimrecRel lex := by
  have pr : Primrec (fun p : ℕ × ℕ => index 1 p.1 p.2) := by unfold index; pr_auto
  exact (tablePR.comp pr).of_eq (fun p => by rw [at_index (by decide)]; simp [entry])

end FR.Codes
#print axioms FR.Codes.activePR
#print axioms FR.Codes.ltPR
