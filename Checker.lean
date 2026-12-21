import Primitive

/-! Numerical verification of the witness annotations in FR.Check.
The existential rule arguments are read from a line, never searched for. -/
open Z2BM4 Item1SchemaChallenge CertificateSyntax StandardCertificateTrace
namespace FR.Checker
open Certificate

def dp (x y : ℕ) := (x+y)*(x+y)+x
def F (s x y : ℕ) : ℕ := fact (M := fullModel) s x y
def C (i : ℕ) : ℕ := col (M := fullModel) i
def I (r : Request) (j : ℕ) : ℕ := image r j
def readyN (r : Request) : ℕ := ready r
def S (p t item : ℕ) := Seen (M := fullModel) p t item
def L (r : Request) (i x : ℕ) := Lower r i x
def U (r : Request) (i x : ℕ) := Upper r i x
def Marked (e k i j : ℕ) := Mark (M := fullModel) e k i j
def Prep (p t : ℕ) (r : Request) := ValidRequest (S p t) r

theorem seen_iff (p t x : ℕ) : S p t x ↔ ∃ i < t, Nat.beta p i = x := by
  simp only [S,Seen,Beta,below_iff,betaEntry]

theorem mark_iff (e k i j : ℕ) : Marked e k i j ↔ Nat.beta e (dp k (dp i j)) = 1 :=
  betaEntry ..

theorem tuple (n p : ℕ) : Tuple (M := fullModel) n p := by
  intro i _
  exact ⟨Nat.beta p i,(betaEntry ..).mpr rfl,fun y hy => ((betaEntry ..).mp hy).symm⟩

theorem lower_iff (r : Request) (i x : ℕ) :
    L r i x ↔ i < (r.lowerWidth : ℕ) ∧ Nat.beta r.lowerWord i = x :=
  and_congr (below_iff ..) (betaEntry ..)

theorem upper_iff (r : Request) (i x : ℕ) :
    U r i x ↔ i < (r.upperWidth : ℕ) ∧ Nat.beta r.upperWord i = x :=
  and_congr (below_iff ..) (betaEntry ..)

def prepare (p t : ℕ) (r : Request) :=
  S p t (F (r.row+1) r.lowerBound r.upperBound) ∧
  (∀ i < (r.lowerWidth : ℕ), S p t (F 0 (Nat.beta r.lowerWord i) r.lowerBound)) ∧
  (∀ i < (r.upperWidth : ℕ), (S p t (F 0 r.lowerBound (Nat.beta r.upperWord i)) ∨
    r.lowerBound = Nat.beta r.upperWord i) ∧ S p t (F 0 (Nat.beta r.upperWord i) r.upperBound)) ∧
  ∀ j < (r.upperWidth : ℕ), r.lowerBound < I r j ∧ r.upperBound < I r j ∧
    (∀ i < (r.lowerWidth : ℕ), Nat.beta r.lowerWord i < I r j) ∧
    (∀ i < (r.upperWidth : ℕ), Nat.beta r.upperWord i < I r j)

theorem prep_iff (p t : ℕ) (r : Request) : Prep p t r ↔ prepare p t r := by
  constructor
  · intro h
    refine ⟨h.pivot,fun i l => h.lower i _ ((lower_iff ..).mpr ⟨l,rfl⟩),
      fun i l => h.upper i _ ((upper_iff ..).mpr ⟨l,rfl⟩),?_⟩
    intro j l
    obtain ⟨a,b,c,d⟩ := h.smaller j ((below_iff ..).mpr l)
    exact ⟨(below_iff ..).mp a,(below_iff ..).mp b,
      fun i m => (below_iff ..).mp (c i _ ((lower_iff ..).mpr ⟨m,rfl⟩)),
      fun i m => (below_iff ..).mp (d i _ ((upper_iff ..).mpr ⟨m,rfl⟩))⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,tuple _ _,tuple _ _,?_,?_,?_⟩
    · intro i x e
      obtain ⟨l,rfl⟩ := (lower_iff ..).mp e
      exact b i l
    · intro i x e
      obtain ⟨l,rfl⟩ := (upper_iff ..).mp e
      exact c i l
    · intro j l
      obtain ⟨u,v,m,n⟩ := d j ((below_iff ..).mp l)
      refine ⟨(below_iff ..).mpr u,(below_iff ..).mpr v,?_,?_⟩
      · intro i x e
        obtain ⟨k,rfl⟩ := (lower_iff ..).mp e
        exact (below_iff ..).mpr (m _ k)
      · intro i x e
        obtain ⟨k,rfl⟩ := (upper_iff ..).mp e
        exact (below_iff ..).mpr (n _ k)

def endOK (h w e n p l b : ℕ) :=
  S p n (F 0 b 0) ∧
  (∀ i < w, S p n (F 0 (Nat.beta l i) b)) ∧
  ∀ i < w, ∀ j < w,
    (i < j → S p n (F 0 (Nat.beta l i) (Nat.beta l j))) ∧
    ∀ k < h, Marked e k i j → S p n (F (k+1) (Nat.beta l i) (Nat.beta l j))

theorem end_iff (h w e n p l b : ℕ) :
    Conclusion (M := fullModel) h w e n p l b ↔ endOK h w e n p l b := by
  constructor
  · intro c
    refine ⟨c.decrease,fun i hi => c.bounded i _ ((below_iff ..).mpr hi) ((betaEntry ..).mpr rfl),?_⟩
    intro i hi j hj
    obtain ⟨a,d⟩ := c.pairs i j _ _ ((below_iff ..).mpr hi) ((below_iff ..).mpr hj)
      ((betaEntry ..).mpr rfl) ((betaEntry ..).mpr rfl)
    exact ⟨fun ij => a ((below_iff ..).mpr ij),fun k hk => d k ((below_iff ..).mpr hk)⟩
  · rintro ⟨a,c,d⟩
    refine ⟨tuple _ _,a,?_,?_⟩
    · intro i x hi ex
      obtain rfl := (betaEntry ..).mp ex
      exact c i ((below_iff ..).mp hi)
    · intro i j x y hi hj ex ey
      obtain rfl := (betaEntry ..).mp ex
      obtain rfl := (betaEntry ..).mp ey
      obtain ⟨a',d'⟩ := d i ((below_iff ..).mp hi) j ((below_iff ..).mp hj)
      exact ⟨fun ij => a' ((below_iff ..).mp ij),fun k hk => d' k ((below_iff ..).mp hk)⟩

def skip (c : ℕ) : ℕ → ℕ
  | 0 => c
  | i+1 => (skip c i).pred.unpair.2

def slot (c i : ℕ) := (skip c i).pred.unpair.1

def request (c : ℕ) : Request :=
  ⟨slot c 1,slot c 2,slot c 3,slot c 4,slot c 5,slot c 6,slot c 7⟩

def row (h w e p t item c : ℕ) :=
  let r := request c
  (let i := slot c 1; let j := slot c 2;
    pack [0,i,j] = c ∧ item = F 0 (C i) (C j) ∧
    i < j ∧ j < w) ∨
  (let i := slot c 1;
    pack [1,i] = c ∧ item = F 0 (C i) 0 ∧
    i < w) ∨
  (let k := slot c 1; let i := slot c 2; let j := slot c 3;
    pack [2,k,i,j] = c ∧ item = F (k+1) (C i) (C j) ∧
    k < h ∧ i < w ∧ j < w ∧ Marked e k i j) ∨
  (let s := slot c 1; let x := slot c 2; let y := slot c 3; let z := slot c 4;
    pack [3,s,x,y,z] = c ∧ item = F s x z ∧
    S p t (F s x y) ∧ S p t (F s y z)) ∨
  (let k := slot c 1; let x := slot c 2; let y := slot c 3;
    pack [4,k,x,y] = c ∧ item = F 0 x y ∧
    S p t (F (k+1) x y)) ∨
  (pack (5 :: fields r) = c ∧ item = readyN r ∧
    Prep p t r) ∨
  (let i := slot c 8; let j := slot c 9; let x := slot c 10;
    pack (6 :: fields r ++ [i,j,x]) = c ∧ item = F 0 x (I r j) ∧
    S p t (readyN r) ∧ L r i x ∧ j < (r.upperWidth : ℕ)) ∨
  (let j := slot c 8;
    pack (7 :: fields r ++ [j]) = c ∧ item = F 0 (I r j) r.lowerBound ∧
    S p t (readyN r) ∧ j < (r.upperWidth : ℕ)) ∨
  (let i := slot c 8; let j := slot c 9; let x := slot c 10; let y := slot c 11; let k := slot c 12;
    pack (8 :: fields r ++ [i,j,x,y,k]) = c ∧ item = F (k+1) x (I r j) ∧
    S p t (readyN r) ∧ L r i x ∧ U r j y ∧ S p t (F (k+1) x y)) ∨
  (let i := slot c 8; let j := slot c 9; let x := slot c 10; let y := slot c 11; let s := slot c 12;
    pack (9 :: fields r ++ [i,j,x,y,s]) = c ∧ item = F s (I r i) (I r j) ∧
    S p t (readyN r) ∧ U r i x ∧ U r j y ∧ S p t (F s x y)) ∨
  (let j := slot c 8; let x := slot c 9; let k := slot c 10;
    pack (10 :: fields r ++ [j,x,k]) = c ∧ item = F (k+1) (I r j) r.lowerBound ∧
    S p t (readyN r) ∧ U r j x ∧ k < (r.row : ℕ) ∧ S p t (F (k+1) x r.upperBound))

theorem row_iff (h w e p t item c : ℕ) :
    row h w e p t item c ↔
      ∃ xs, pack xs = c ∧ Line h w e (S p t) item xs := by
  constructor
  · intro test
    unfold row at test
    rcases test with q | q | q | q | q | q | q | q | q | q | q
    · rw [q.2.1]
      exact ⟨_,q.1,.order (slot c 1) (slot c 2) ((below_iff ..).mpr q.2.2.1) ((below_iff ..).mpr q.2.2.2)⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.bounded (slot c 1) ((below_iff ..).mpr q.2.2)⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.ancestor (slot c 1) (slot c 2) (slot c 3) ((below_iff ..).mpr q.2.2.1) ((below_iff ..).mpr q.2.2.2.1) ((below_iff ..).mpr q.2.2.2.2.1) q.2.2.2.2.2⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.trans (slot c 1) (slot c 2) (slot c 3) (slot c 4) q.2.2.1 q.2.2.2⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.forget (slot c 1) (slot c 2) (slot c 3) q.2.2⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.prepare (request c)  q.2.2⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.prefixOrder (request c) (slot c 8) (slot c 9) (slot c 10) q.2.2.1 q.2.2.2.1 ((below_iff ..).mpr q.2.2.2.2)⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.imageBound (request c) (slot c 8) q.2.2.1 ((below_iff ..).mpr q.2.2.2)⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.prefixRow (request c) (slot c 8) (slot c 9) (slot c 10) (slot c 11) (slot c 12) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.inside (request c) (slot c 8) (slot c 9) (slot c 10) (slot c 11) (slot c 12) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2⟩
    · rw [q.2.1]
      exact ⟨_,q.1,.boundary (request c) (slot c 8) (slot c 9) (slot c 10) q.2.2.1 q.2.2.2.1 ((below_iff ..).mpr q.2.2.2.2.1) q.2.2.2.2.2⟩
  · rintro ⟨xs,rfl,line⟩
    cases line with
    | order i j b0 b1 =>
      unfold row
      left
      simp only [slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,(below_iff ..).mp b0,(below_iff ..).mp b1⟩
    | bounded i b0 =>
      unfold row
      iterate 1 right
      left
      simp only [slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,(below_iff ..).mp b0⟩
    | ancestor k i j b0 b1 b2 b3 =>
      unfold row
      iterate 2 right
      left
      simp only [slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,(below_iff ..).mp b0,(below_iff ..).mp b1,(below_iff ..).mp b2,b3⟩
    | trans s x y z b0 b1 =>
      unfold row
      iterate 3 right
      left
      simp only [slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0,b1⟩
    | forget k x y b0 =>
      unfold row
      iterate 4 right
      left
      simp only [slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0⟩
    | prepare r b0 =>
      obtain ⟨_,_,_,_,_,_,_⟩ := r
      unfold row
      iterate 5 right
      left
      simp only [fields,request,slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0⟩
    | prefixOrder r i j x b0 b1 b2 =>
      obtain ⟨_,_,_,_,_,_,_⟩ := r
      unfold row
      iterate 6 right
      left
      simp only [fields,request,List.cons_append,List.nil_append,slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0,b1,(below_iff ..).mp b2⟩
    | imageBound r j b0 b1 =>
      obtain ⟨_,_,_,_,_,_,_⟩ := r
      unfold row
      iterate 7 right
      left
      simp only [fields,request,List.cons_append,List.nil_append,slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0,(below_iff ..).mp b1⟩
    | prefixRow r i j x y k b0 b1 b2 b3 =>
      obtain ⟨_,_,_,_,_,_,_⟩ := r
      unfold row
      iterate 8 right
      left
      simp only [fields,request,List.cons_append,List.nil_append,slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0,b1,b2,b3⟩
    | inside r i j x y s b0 b1 b2 b3 =>
      obtain ⟨_,_,_,_,_,_,_⟩ := r
      unfold row
      iterate 9 right
      left
      simp only [fields,request,List.cons_append,List.nil_append,slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0,b1,b2,b3⟩
    | boundary r j x k b0 b1 b2 b3 =>
      obtain ⟨_,_,_,_,_,_,_⟩ := r
      unfold row
      iterate 10 right
      simp only [fields,request,List.cons_append,List.nil_append,slot,skip,pack,Nat.pred_succ,Nat.unpair_pair]
      exact ⟨trivial,rfl,b0,b1,(below_iff ..).mp b2,b3⟩

theorem skip_succ (x : ℕ) (xs : List ℕ) (n : ℕ) :
    skip (pack (x::xs)) (n+1) = skip (pack xs) n := by
  induction n with
  | zero => simp [skip,pack]
  | succ n ih => rw [skip,ih,skip]

theorem skip_all (xs : List ℕ) : skip (pack xs) xs.length = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons,skip_succ,ih]

theorem nth (xs : List ℕ) (i : ℕ) (h : i < xs.length) :
    skip (pack xs) i ≠ 0 ∧ slot (pack xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => simp [slot,skip,pack]
    | succ i => simpa only [slot,skip_succ,List.getElem_cons_succ] using ih i (Nat.lt_of_succ_lt_succ h)

theorem recover (c n : ℕ) (z : skip c n = 0) (pos : ∀ i < n, skip c i ≠ 0) :
    pack (List.ofFn (fun i : Fin n => slot c i.val)) = c := by
  have go (m j : ℕ) (e : j+m = n) :
      pack (List.ofFn (fun i : Fin m => slot c (j+i.val))) = skip c j := by
    induction m generalizing j with
    | zero => simpa [pack,show j = n by omega] using z.symm
    | succ m ih =>
      rw [List.ofFn_succ,pack]
      simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_succ]
      rw [show (fun i : Fin m => slot c (j + i.val + 1)) =
        (fun i : Fin m => slot c (j+1+i.val)) by funext; congr 1; omega,ih (j+1) (by omega)]
      rw [slot,skip,Nat.pair_unpair,Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (pos _ (by omega)))]
  simpa [skip] using go n 0 (by omega)

theorem soundLine {h w e p t item xs} (r : Line h w e (S p t) item xs) :
    Rule (M := fullModel) h w e (S p t) item := by
  cases r with
  | order i j b0 b1 => exact .order i j b0 b1
  | bounded i b0 => exact .bounded i b0
  | ancestor k i j b0 b1 b2 b3 => exact .ancestor k i j b0 b1 b2 b3
  | trans s x y z b0 b1 => exact .trans s x y z b0 b1
  | forget k x y b0 => exact .forget k x y b0
  | prepare r b0 => exact .prepare r b0
  | prefixOrder r i j x b0 b1 b2 => exact .prefixOrder r i j x b0 b1 b2
  | imageBound r j b0 b1 => exact .imageBound r j b0 b1
  | prefixRow r i j x y k b0 b1 b2 b3 => exact .prefixRow r i j x y k b0 b1 b2 b3
  | inside r i j x y s b0 b1 b2 b3 => exact .inside r i j x y s b0 b1 b2 b3
  | boundary r j x k b0 b1 b2 b3 => exact .boundary r j x k b0 b1 b2 b3

def verify (h w e v f c : ℕ) :=
  let n := c.unpair.1
  let p := c.unpair.2.unpair.1
  let l := c.unpair.2.unpair.2.unpair.1
  let b := c.unpair.2.unpair.2.unpair.2.unpair.1
  let r := c.unpair.2.unpair.2.unpair.2.unpair.2
  skip r n = 0 ∧ endOK h v f n p l b ∧
    ∀ t < n, skip r t ≠ 0 ∧ row h w e p t (Nat.beta p t) (slot r t)

theorem verify_iff {h} (x y : Reflection.Diagram h) (c : ℕ) :
    verify h x.width x.bits y.width y.bits c ↔ Check x y c := by
  constructor
  · obtain ⟨n,d,rfl⟩ : ∃ n d, c = Nat.pair n d := ⟨_,_,(Nat.pair_unpair c).symm⟩
    obtain ⟨p,d',rfl⟩ : ∃ p d', d = Nat.pair p d' := ⟨_,_,(Nat.pair_unpair d).symm⟩
    obtain ⟨l,d'',rfl⟩ : ∃ l d'', d' = Nat.pair l d'' := ⟨_,_,(Nat.pair_unpair d').symm⟩
    obtain ⟨b,r,rfl⟩ : ∃ b r, d'' = Nat.pair b r := ⟨_,_,(Nat.pair_unpair d'').symm⟩
    simp only [verify,Nat.unpair_pair]
    rintro ⟨z,finish,rows⟩
    have each (i : Fin n) := (row_iff ..).mp (rows _ i.isLt).2
    choose lines codes rules using each
    refine ⟨n,p,l,b,lines,?_,?_,(end_iff ..).mpr finish,rules⟩
    · unfold Certificate.number
      simp only [codes,recover r n z (fun t ht => (rows t ht).1)]
    · intro t ht a ha
      obtain rfl := (betaEntry ..).mp ha
      exact soundLine (rules ⟨t,(below_iff ..).mp ht⟩)
  · rintro ⟨n,p,l,b,lines,rfl,_,finish,rules⟩
    simp only [verify,Certificate.number,Nat.unpair_pair]
    let xs := List.ofFn (fun i => pack (lines i))
    have len : xs.length = n := List.length_ofFn
    have final := skip_all xs
    rw [len] at final
    refine ⟨final,(end_iff ..).mp finish,?_⟩
    intro i hi
    obtain ⟨a,e⟩ := nth xs i (by omega)
    refine ⟨a,(row_iff ..).mpr ⟨_,?_,rules ⟨i,hi⟩⟩⟩
    rw [e]
    simp [xs]

variable {α : Type} [Primcodable α]
theorem skipPR {c i : α → ℕ} (pc : Primrec c) (pi : Primrec i) :
    Primrec (fun a => skip (c a) (i a)) := by
  have aux : Primrec₂ skip := by
    have step : Primrec₂ (fun (_ : ℕ) (t : ℕ × ℕ) => t.2.pred.unpair.2) :=
      (PR.second (PR.pred (Primrec.snd.comp Primrec.snd))).to₂
    refine (Primrec.nat_rec Primrec.id step).of_eq ?_
    intro n k
    induction k with | zero => rfl | succ k ih => exact congrArg (fun x : ℕ => x.pred.unpair.2) ih
  exact aux.comp pc pi

theorem slotPR {c i : α → ℕ} (pc : Primrec c) (pi : Primrec i) :
    Primrec (fun a => slot (c a) (i a)) :=
  PR.first (PR.pred (skipPR pc pi))

theorem fact_eq (s x y : ℕ) : F s x y = dp 0 (dp s (dp x y)) := rfl
theorem col_eq (i : ℕ) : C i = dp 0 i + 1 := rfl
def key (r : Request) := dp r.row (dp r.lowerBound (dp r.upperBound
  (dp (dp r.lowerWidth r.lowerWord) (dp r.upperWidth r.upperWord))))
theorem image_eq (r : Request) (j : ℕ) : I r j = dp 1 (dp (key r) j) + 1 := rfl
theorem ready_eq (r : Request) : readyN r = dp 1 (key r) := rfl

theorem dpPR {x y : α → ℕ} (px : Primrec x) (py : Primrec y) :
    Primrec (fun a => dp (x a) (y a)) := by
  unfold dp
  pr_auto

macro "checker_auto" : tactic => `(tactic|
  with_reducible repeat' first
    | apply FR.Checker.slotPR
    | apply FR.Checker.skipPR
    | apply FR.Checker.dpPR
    | pr_step
    | (apply Primrec.comp; assumption))

theorem endPR {h w e n p l b : α → ℕ} (ph : Primrec h) (pw : Primrec w) (pe : Primrec e)
    (pn : Primrec n) (pp : Primrec p) (pl : Primrec l) (pb : Primrec b) :
    PrimrecPred (fun a => endOK (h a) (w a) (e a) (n a) (p a) (l a) (b a)) := by
  simp only [endOK,seen_iff,mark_iff,fact_eq]
  checker_auto

set_option maxHeartbeats 1400000 in
theorem rowPR {h w e p t item c : α → ℕ} (ph : Primrec h) (pw : Primrec w) (pe : Primrec e)
    (pp : Primrec p) (pt : Primrec t) (pi : Primrec item) (pc : Primrec c) :
    PrimrecPred (fun a => row (h a) (w a) (e a) (p a) (t a) (item a) (c a)) := by
  simp only [row,prep_iff,prepare,seen_iff,mark_iff,fact_eq,col_eq,lower_iff,upper_iff,
    image_eq,ready_eq,key,fields,request,List.cons_append,List.nil_append,pack]
  checker_auto

theorem verifyPR {h w e v f c : α → ℕ} (ph : Primrec h) (pw : Primrec w) (pe : Primrec e)
    (pv : Primrec v) (pf : Primrec f) (pc : Primrec c) :
    PrimrecPred (fun a => verify (h a) (w a) (e a) (v a) (f a) (c a)) := by
  simp only [verify,ne_eq]
  apply PrimrecPred.and
  · checker_auto
  apply PrimrecPred.and
  · apply endPR <;> checker_auto
  apply PR.bounded
  · checker_auto
  apply PrimrecPred.and
  · checker_auto
  apply rowPR <;> checker_auto

end FR.Checker
#print axioms FR.Checker.verify_iff
#print axioms FR.Checker.verifyPR
