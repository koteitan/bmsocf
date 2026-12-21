import Checker

/-! Numerical codes. Zero is reserved for a blank in the term sort
and the empty string in the word sort. The parsing context is stored
separately, so that validity can be checked at every suffix. -/
namespace FR.Codes
open Reflection Checker Z2BM4 Item1SchemaChallenge StandardCertificateTrace

def join (n r : ℕ) := Nat.pair n r + 1
def num (x : ℕ) := x.pred.unpair.1
def rest (x : ℕ) := x.pred.unpair.2
def cell (n a u : ℕ) := join n (Nat.pair a u)
def arg (u : ℕ) := (rest u).unpair.1
def tail (u : ℕ) := (rest u).unpair.2

@[simp] theorem num_join (i u : ℕ) : num (join i u) = i := by simp [join,num]
@[simp] theorem rest_join (i u : ℕ) : rest (join i u) = u := by simp [join,rest]
@[simp] theorem num_cell (n a u : ℕ) : num (cell n a u) = n := num_join ..
@[simp] theorem arg_cell (n a u : ℕ) : arg (cell n a u) = a := by simp [arg,cell]
@[simp] theorem tail_cell (n a u : ℕ) : tail (cell n a u) = u := by simp [tail,cell]
@[simp] theorem join_ne (n u : ℕ) : join n u ≠ 0 := Nat.succ_ne_zero _
@[simp] theorem cell_ne (n a u : ℕ) : cell n a u ≠ 0 := join_ne _ _
theorem split {x : ℕ} (h : x ≠ 0) : join (num x) (rest x) = x := by
  simp [join,num,rest]; omega
theorem splitCell {x : ℕ} (h : x ≠ 0) : cell (num x) (arg x) (tail x) = x := by
  simp [cell,arg,tail,split h]
theorem rest_lt {x : ℕ} (h : x ≠ 0) : rest x < x :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.pred_lt h)
theorem tail_lt {x : ℕ} (h : x ≠ 0) : tail x < x :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (rest_lt h)
theorem arg_lt {x : ℕ} (h : x ≠ 0) : arg x < x :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (rest_lt h)

mutual
  def enc : Term → ℕ
    | .app i u => join i (seq u)
  def seq : Input → ℕ
    | .nil => 0
    | .empty n u => cell n 0 (seq u)
    | .mark n t u => cell n (enc t) (seq u)
end
@[simp] theorem enc_ne (t : Term) : enc t ≠ 0 := by cases t; exact join_ne _ _

mutual
  theorem enc_inj {t s : Term} (e : enc t = enc s) : t = s := by
    cases t; cases s
    simp only [enc,join,Nat.add_right_cancel_iff,Nat.pair_eq_pair] at e
    rw [e.1,seq_inj e.2]
  theorem seq_inj {u v : Input} (e : seq u = seq v) : u = v := by
    cases u <;> cases v <;> simp [seq,cell,join,Nat.pair_eq_pair,Ne.symm (enc_ne _)] at e
    · rfl
    · rw [e.1,seq_inj e.2]
    · rw [e.1,enc_inj e.2.1,seq_inj e.2.2]
end

def occ (a u : ℕ) : Prop :=
  if _h : u = 0 then False else arg u = a ∨ occ a (tail u)
termination_by u
decreasing_by exact tail_lt (by assumption)

theorem occ_lt {a u : ℕ} (o : occ a u) : a < u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rw [occ] at o
    split at o
    · contradiction
    next h =>
      rcases o with rfl | o
      · exact arg_lt h
      · exact lt_trans (ih _ (tail_lt h) o) (tail_lt h)

@[simp] theorem occ_zero (a : ℕ) : ¬occ a 0 := by rw [occ]; simp
@[simp] theorem occ_cell (a n b u : ℕ) : occ a (cell n b u) ↔ b = a ∨ occ a u := by
  rw [occ]; simp

def forward (i d : ℕ) := CertificateRank.Forward (M := fullModel) i d.unpair.1 d.unpair.2
def next (c n : ℕ) := if c = 0 then n else n.unpair.1
def edge (i c n : ℕ) := forward i (next c n) ∧
  (c ≠ 0 → verify i c.pred.unpair.1 c.pred.unpair.2 n.unpair.1.unpair.1 n.unpair.1.unpair.2 n.unpair.2)

def context {i} : State i → ℕ
  | none => 0
  | some d => code d + 1

theorem decode {i d : ℕ} (f : forward i d) : ∃ x : Diagram i, code x = d :=
  ⟨⟨_,_,f⟩,Nat.pair_unpair d⟩

theorem fwd {i} (x : Diagram i) : forward i (code x) := by
  simpa [forward,code] using x.forward

theorem edge_iff {i} (s : State i) (n : ℕ) :
    edge i (context s) n ↔ ∃ d, Valid s n d := by
  cases s with
  | none =>
    simp [edge,next,context,Valid]
    exact ⟨fun f => (decode f).imp fun _ e => e.symm,by rintro ⟨x,rfl⟩; exact fwd x⟩
  | some x =>
    simp only [context,edge,next,Nat.succ_ne_zero,if_false,Nat.pred_succ,
      Valid]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨d,e⟩ := decode a
      refine ⟨d,n.unpair.2,by rw [e,Nat.pair_unpair],(verify_iff ..).mp ?_⟩
      rw [← e] at b
      simpa [code] using b
    · rintro ⟨d,c,rfl,h⟩
      rw [Nat.unpair_pair]
      exact ⟨fwd d,by simpa [code] using (verify_iff ..).mpr h⟩

theorem next_eq {i} {s : State i} {n} {d : Diagram i} (h : Valid s n d) :
    next (context s) n = code d := by
  cases s with
  | none => exact h
  | some x =>
    obtain ⟨b,rfl,_⟩ := h
    simp [next,context]

def path (i c u : ℕ) : Prop :=
  if _h : u = 0 then True else edge i c (num u) ∧ path i (next c (num u)+1) (tail u)
termination_by u
decreasing_by exact tail_lt (by assumption)

def Active (H x : ℕ) : Prop :=
  if _h : x = 0 then False else num x ≤ H ∧ path (num x) 0 (rest x) ∧
    ∀ a < rest x, occ a (rest x) → a ≠ 0 → Active H a
termination_by x
decreasing_by exact lt_trans (by assumption) (rest_lt (by assumption))

def legal (H i c u : ℕ) : Prop :=
  (c ≠ 0 → forward i c.pred) ∧ path i c u ∧
  ∀ a < u, occ a u → a ≠ 0 → Active H a

variable {H i n a u x : ℕ}

theorem path_cell (i c n a u : ℕ) :
    path i c (cell n a u) ↔ edge i c n ∧ path i (next c n + 1) u := by
  rw [path]; simp

theorem active_iff (H x : ℕ) : Active H x ↔ x ≠ 0 ∧ num x ≤ H ∧ legal H (num x) 0 (rest x) := by
  rw [Active]; split <;> simp_all [legal]

theorem legal_cell (H i : ℕ) (s : State i) (n a u : ℕ) :
    legal H i (context s) (cell n a u) ↔
      (a ≠ 0 → Active H a) ∧ ∃ d, Valid s n d ∧ legal H i (context (some d)) u := by
  have ok (t : State i) : context t ≠ 0 → forward i (context t).pred := by
    cases t with
    | none => exact fun h => (h rfl).elim
    | some d => exact fun _ => fwd d
  simp only [legal,path_cell,edge_iff]
  constructor
  · rintro ⟨_,⟨⟨d,v⟩,p⟩,h⟩
    refine ⟨h a (occ_lt (by simp)) (by simp),d,v,ok _,?_,?_⟩
    · rwa [next_eq v] at p
    · intro b _ o
      have m : occ b (cell n a u) := by simp [o]
      exact h b (occ_lt m) m
  · rintro ⟨ha,d,v,_,p,h⟩
    refine ⟨ok s,⟨⟨d,v⟩,by rw [next_eq v]; exact p⟩,?_⟩
    intro b _ o
    rcases (occ_cell ..).mp o with rfl | o
    · exact ha
    · exact h _ (occ_lt o) o

theorem names_active {t : Term} {b} (ht : Names H t b) : Active H (enc t) := by
  apply Names.rec (motive_1 := fun t _ _ => Active H (enc t))
    (motive_2 := fun u p _ => ∀ {i} (s : State i), Legal s p → legal H i (context s) (seq u))
    _ _ _ _ ht
  · intro i u p hi args ok ih
    rw [active_iff,enc,num_join,rest_join]
    exact ⟨join_ne _ _,hi,ih none ok⟩
  · intro i s _
    simp only [legal,seq]
    rw [path]
    refine ⟨?_,by simp,by simp⟩
    cases s with
    | none => exact fun h => (h rfl).elim
    | some d => exact fun _ => fwd d
  · intro u p n _ ih i s h
    obtain ⟨d,v,p'⟩ := (legal_cons ..).mp h
    exact (legal_cell ..).mpr ⟨fun k => (k rfl).elim,d,v,ih _ p'⟩
  · intro u p t a n _ _ child ih i s h
    obtain ⟨d,v,p'⟩ := (legal_cons ..).mp h
    exact (legal_cell ..).mpr ⟨fun _ => child,d,v,ih _ p'⟩

mutual
  theorem active_names {x : ℕ} (h : Active H x) : ∃ t b, enc t = x ∧ Names H t b := by
    obtain ⟨nz,hi,g⟩ := (active_iff ..).mp h
    obtain ⟨u,p,e,r,ok⟩ := legal_renders (s := none) g
    exact ⟨_,_,by rw [enc,e,split nz],.app hi r ok⟩
  termination_by x
  decreasing_by exact rest_lt nz

  theorem legal_renders {i x : ℕ} {s : State i} (g : legal H i (context s) x) :
      ∃ u p, seq u = x ∧ Renders H u p ∧ Legal s p := by
    by_cases nz : x = 0
    · exact ⟨.nil,[],nz.symm,.nil,by trivial⟩
    have h := (legal_cell H i s (num x) (arg x) (tail x)).mp (by rw [splitCell nz]; exact g)
    obtain ⟨ha,d,v,g'⟩ := h
    obtain ⟨u,p,e,r,ok⟩ := legal_renders g'
    by_cases b : arg x = 0
    · refine ⟨.empty (num x) u,_,?_,.empty _ r,(legal_cons ..).mpr ⟨d,v,ok⟩⟩
      rw [seq,e,← b,splitCell nz]
    · obtain ⟨t,a,f,n⟩ := active_names (ha b)
      refine ⟨.mark (num x) t u,_,?_,.mark _ n r,(legal_cons ..).mpr ⟨d,v,ok⟩⟩
      rw [seq,e,f,splitCell nz]
  termination_by x
  decreasing_by all_goals first | exact tail_lt nz | exact arg_lt nz
end

/- Three jointly recursive predicates, using the same cases as Compare. -/
mutual
  def lt (x y : ℕ) : Prop :=
    if _h : x = 0 ∨ y = 0 then x = 0 ∧ y ≠ 0 else
      ((num x < num y ∨ num x = num y ∧ lex (rest x) (rest y)) ∧ under (rest x) y)
        ∨ ¬under (rest y) x
  termination_by x + y
  decreasing_by
    all_goals
      have a := rest_lt (x := x) (by tauto)
      have b := rest_lt (x := y) (by tauto)
      omega

  def lex (u v : ℕ) : Prop :=
    if _h : u = 0 ∨ v = 0 then u ≠ 0 ∧ v = 0 else
      num u < num v ∨ num u = num v ∧
        (lt (arg u) (arg v) ∨ arg u = arg v ∧ lex (tail u) (tail v))
  termination_by u + v
  decreasing_by
    all_goals
      have a := tail_lt (x := u) (by tauto)
      have b := arg_lt (x := u) (by tauto)
      have c := tail_lt (x := v) (by tauto)
      have d := arg_lt (x := v) (by tauto)
      omega

  def under (u y : ℕ) : Prop :=
    if _h : u = 0 then True else lt (arg u) y ∧ under (tail u) y
  termination_by u + y
  decreasing_by
    all_goals
      have a := tail_lt (x := u) (by assumption)
      have b := arg_lt (x := u) (by assumption)
      omega
end

theorem under_occ (u y : ℕ) : under u y ↔ ∀ a, occ a u → lt a y := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rw [under]
    split
    · subst u; simp
    next h =>
      rw [ih _ (tail_lt h)]
      have o (a) : occ a u ↔ arg u = a ∨ occ a (tail u) := by rw [occ,dif_neg h]
      simp only [o,or_imp,forall_and,forall_eq']

@[simp] theorem lt_zero (x : ℕ) : ¬lt x 0 := by rw [lt]; simp
@[simp] theorem zero_lt (x : ℕ) : lt 0 x ↔ x ≠ 0 := by rw [lt]; simp

mutual
  theorem lt_iff (x y : Term) : lt (enc x) (enc y) ↔ before x y = true := by
    cases x with
    | app i u =>
      cases y with
      | app j v =>
        rw [lt,dif_neg (by simp),before]
        simp only [enc,num_join,rest_join,lex_iff u v,
          Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          Bool.not_eq_true',← Bool.not_eq_true]
        exact or_congr (and_congr_right' (under_iff u (.app j v))) (not_congr (under_iff v (.app i u)))
  termination_by sizeOf x + sizeOf y
  decreasing_by all_goals simp <;> omega

  theorem lex_iff (u v : Input) : lex (seq u) (seq v) ↔ earlier u v = true := by
    cases u with
    | nil => cases v <;> rw [lex] <;> simp [seq,earlier]
    | empty n u =>
      cases v with
      | nil => rw [lex]; simp [seq,earlier]
      | empty m v => rw [lex]; simp [seq,earlier,lex_iff u v]
      | mark m t v => rw [lex]; simp [seq,earlier,le_iff_lt_or_eq]
    | mark n t u =>
      cases v with
      | nil => rw [lex]; simp [seq,earlier]
      | empty m v => rw [lex]; simp [seq,earlier]
      | mark m s v =>
        rw [lex]
        have e : enc t = enc s ↔ t = s := ⟨enc_inj,congrArg enc⟩
        simp [seq,earlier,e,lt_iff t s,lex_iff u v]
  termination_by sizeOf u + sizeOf v
  decreasing_by all_goals simp ; omega

  theorem under_iff (u : Input) (y : Term) :
      under (seq u) (enc y) ↔ allBelow u y = true := by
    cases u with
    | nil => rw [under]; simp [seq,allBelow]
    | empty n u => rw [under]; simp [seq,allBelow,under_iff u y]
    | mark n x u => rw [under]; simp [seq,allBelow,lt_iff x y,under_iff u y]
  termination_by sizeOf u + sizeOf y
  decreasing_by all_goals simp <;> omega
end

end FR.Codes
#print axioms FR.Codes.lt_iff
#print axioms FR.Codes.active_names
