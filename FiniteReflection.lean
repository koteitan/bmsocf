import Collapse
import Reflection
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot

/-! The full order of annotated reflection paths and its collapse.
The root for a fixed number of rows is the empty word. Only the final
comparison in 'lower' uses the BM4 bound from Reflection. -/
open Collapse Reflection Ordinal Cardinal
open OrderDual
noncomputable section
namespace FR

open Z2BM4 Item1SchemaChallenge CertificateSyntax

variable {h : ℕ}

def code (d : Diagram h) := Nat.pair d.width d.bits

theorem code_inj : Function.Injective (@code h) := by
  rintro ⟨w,e,p⟩ ⟨v,f,q⟩ eq
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp eq
  rfl

/- A line stores the tag and all numerical arguments of the corresponding
constructor of Z2BM4.CertificateSyntax.Rule. The seven fields of a copy
request occur in declaration order. These annotations are part of the
letter order, so forgetting them requires a separate completeness lemma. -/
namespace Certificate
open StandardCertificateTrace

abbrev Request := ReflectionChoice.Request fullModel

def fields (r : Request) : List ℕ :=
  [r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord]

private abbrev colN := @col fullModel
private abbrev factN := @fact fullModel
private abbrev belowN := @DiagramColumns.below fullModel

inductive Line (h w e : ℕ) (prev : ℕ → Prop) : ℕ → List ℕ → Prop where
  | order (i j) : belowN i j → belowN j w →
      Line h w e prev (factN 0 (colN i) (colN j)) [0,i,j]
  | bounded (i) : belowN i w →
      Line h w e prev (factN 0 (colN i) 0) [1,i]
  | ancestor (k i j) : belowN k h → belowN i w → belowN j w →
      Mark (M := fullModel) e k i j →
      Line h w e prev (factN (k+1) (colN i) (colN j)) [2,k,i,j]
  | trans (s x y z) : prev (factN s x y) → prev (factN s y z) →
      Line h w e prev (factN s x z) [3,s,x,y,z]
  | forget (k x y) : prev (factN (k+1) x y) →
      Line h w e prev (factN 0 x y) [4,k,x,y]
  | prepare (r : Request) : ValidRequest prev r →
      Line h w e prev (ready r) (5 :: fields r)
  | prefixOrder (r : Request) (i j x) : prev (ready r) → Lower r i x → belowN j r.upperWidth →
      Line h w e prev (factN 0 x (image r j)) (6 :: fields r ++ [i,j,x])
  | imageBound (r : Request) (j) : prev (ready r) → belowN j r.upperWidth →
      Line h w e prev (factN 0 (image r j) r.lowerBound) (7 :: fields r ++ [j])
  | prefixRow (r : Request) (i j x y k) : prev (ready r) → Lower r i x → Upper r j y →
      prev (factN (k+1) x y) →
      Line h w e prev (factN (k+1) x (image r j)) (8 :: fields r ++ [i,j,x,y,k])
  | inside (r : Request) (i j x y s) : prev (ready r) → Upper r i x → Upper r j y →
      prev (factN s x y) →
      Line h w e prev (factN s (image r i) (image r j)) (9 :: fields r ++ [i,j,x,y,s])
  | boundary (r : Request) (j x k) : prev (ready r) → Upper r j x → belowN k r.row →
      prev (factN (k+1) x r.upperBound) →
      Line h w e prev (factN (k+1) (image r j) r.lowerBound) (10 :: fields r ++ [j,x,k])

theorem annotate {w e : ℕ} {item : DiagramColumns.Num fullModel} {prev : ℕ → Prop}
    (r : Rule (M := fullModel) h w e prev item) : ∃ xs, Line h w e prev item xs := by
  cases r with
  | order i j a b => exact ⟨_,.order i j a b⟩
  | bounded i a => exact ⟨_,.bounded i a⟩
  | ancestor k i j a b c d => exact ⟨_,.ancestor k i j a b c d⟩
  | trans s x y z a b => exact ⟨_,.trans s x y z a b⟩
  | forget k x y a => exact ⟨_,.forget k x y a⟩
  | prepare r a => exact ⟨_,.prepare r a⟩
  | prefixOrder r i j x a b c => exact ⟨_,.prefixOrder r i j x a b c⟩
  | imageBound r j a b => exact ⟨_,.imageBound r j a b⟩
  | prefixRow r i j x y k a b c d => exact ⟨_,.prefixRow r i j x y k a b c d⟩
  | inside r i j x y s a b c d => exact ⟨_,.inside r i j x y s a b c d⟩
  | boundary r j x k a b c d => exact ⟨_,.boundary r j x k a b c d⟩

def pack : List ℕ → ℕ
  | [] => 0
  | i :: is => Nat.pair i (pack is) + 1

def number (n p labels b : ℕ) (rows : Fin n → List ℕ) :=
  Nat.pair n (Nat.pair p (Nat.pair labels
    (Nat.pair b (pack (List.ofFn (fun i => pack (rows i)))))))

end Certificate

/-- The explicit line witnesses supplement the arithmetic trace guard. -/
def Check (x y : Diagram h) (c : ℕ) : Prop :=
  ∃ (n p labels b : ℕ) (rows : Fin n → List ℕ),
    c = Certificate.number n p labels b rows ∧
    Trace (M := fullModel) h x.width x.bits n p ∧
    Conclusion (M := fullModel) h y.width y.bits n p labels b ∧
    ∀ i : Fin n, Certificate.Line h x.width x.bits
      (Seen (M := fullModel) p i.val) (Nat.beta p i.val) (rows i)

theorem step_iff {x y : Diagram h} : Step y x ↔ ∃ c, Check x y c := by
  constructor
  · rintro ⟨n,p,l,b,t,e⟩
    have line (i : Fin n) := Certificate.annotate (t i.val
      ((StandardCertificateTrace.below_iff ..).mpr i.isLt) (Nat.beta p i.val)
      ((StandardCertificateTrace.betaEntry ..).mpr rfl))
    exact ⟨_,n,p,l,b,fun i => (line i).choose,rfl,t,e,fun i => (line i).choose_spec⟩
  · rintro ⟨_,n,p,l,b,_,_,t,e,_⟩
    exact ⟨n,p,l,b,t,e⟩

variable {v : O}

abbrev LetterAt (v : O) := ℕ ×ₗ WithBot (Below v)
abbrev State (h : ℕ) := Option (Diagram h)

def Valid : State h → ℕ → Diagram h → Prop
  | none, n, d => n = code d
  | some x, n, d => ∃ c, n = Nat.pair (code d) c ∧ Check x d c

def read (s : State h) (a : LetterAt v) : State h := by
  classical
  exact if e : ∃ d, Valid s (ofLex a).1 d then some e.choose else none

theorem read_eq {s : State h} {a : LetterAt v} {d : Diagram h} (valid : Valid s (ofLex a).1 d) :
    read s a = some d := by
  have e : ∃ d, Valid s (ofLex a).1 d := ⟨d,valid⟩
  rw [read,dif_pos e]
  congr 1
  have w := e.choose_spec
  generalize e.choose = y at *
  apply code_inj
  cases s with
  | none => exact (show _ = code y from w).symm.trans valid
  | some x =>
    obtain ⟨_,eq,_⟩ := valid
    obtain ⟨_,eq',_⟩ := w
    exact (Nat.pair_eq_pair.mp (eq'.symm.trans eq)).1

def Down : State h → State h → Prop
  | none, _ => False
  | some _, none => True
  | some y, some x => Step y x

theorem down_wf (h : ℕ) : WellFounded (@Down h) := by
  have ok (x : Diagram h) : Acc Down (some x) := by
    induction x using (step_wf h).induction with
    | h x ih =>
      constructor
      rintro (_ | y) e
      · exact False.elim e
      · exact ih y e
  constructor
  rintro (_ | x)
  · constructor
    rintro (_ | y) e
    · exact False.elim e
    · exact ok y
  · exact ok x

abbrev Legal (s : State h) := PathFrom Down (read (v := v)) s

/-- Only a valid certificate permits a new letter. -/
theorem legal_cons (s : State h) (a : LetterAt v) (u : List (LetterAt v)) :
    Legal s (a :: u) ↔ ∃ d, Valid s (ofLex a).1 d ∧ Legal (some d) u := by
  rw [Legal,PathFrom]
  constructor
  · rintro ⟨e,p⟩
    unfold read at e p
    split at e
    next v =>
      rw [dif_pos v] at p
      exact ⟨_,v.choose_spec,p⟩
    next => exact False.elim e
  · rintro ⟨d,v,p⟩
    rw [read_eq v]
    refine ⟨?_,p⟩
    cases s with
    | none => trivial
    | some x =>
      obtain ⟨c,_,check⟩ := v
      exact step_iff.mpr ⟨c,check⟩

/-- Dualize both the alphabet and the ordinary lexicographic list order.
This reverses the prefix convention and preserves comparison at a split. -/
abbrev WordAt (v : O) := (List (LetterAt v)ᵒᵈ)ᵒᵈ
def word (p : List (LetterAt v)) : WordAt v := toDual (p.map toDual)
def letters (w : WordAt v) : List (LetterAt v) := (ofDual w).map ofDual

@[simp] theorem letters_word (p : List (LetterAt v)) : letters (word p) = p := by
  simp [letters,word,List.map_map,Function.comp_def]
@[simp] theorem word_letters (w : WordAt v) : word (letters w) = w := by
  simp [letters,word,List.map_map,Function.comp_def]

theorem word_lt (u w : List (LetterAt v)) : word u < word w ↔ KB (· < ·) u w := by
  change w.map toDual < u.map toDual ↔ _
  induction u generalizing w with
  | nil => simp [KB,List.not_lt_nil]
  | cons a u ih =>
    cases w with
    | nil => simp [KB,List.nil_lt_cons]
    | cons b w =>
      simp only [List.map_cons,List.cons_lt_cons_iff,toDual_lt_toDual,
        toDual_inj,ih,KB]
      rw [eq_comm (a := b)]

abbrev RawAt (v : O) := WithTop (ℕ ×ₗ (WordAt v))
def raw (h : ℕ) (p : List (LetterAt v)) : RawAt v := ↑(toLex (h,word p))

def Good : RawAt v → Prop := WithTop.recTopCoe True
  (fun x => Legal (h := (ofLex x).1) none (letters (ofLex x).2))

abbrev HeadAt (v : O) := {t : RawAt v // Good t}

def node (h : ℕ) (p : List (LetterAt v)) (ok : Legal (h := h) none p) : HeadAt v :=
  ⟨raw h p,by simpa [Good,raw] using ok⟩

def rootAt (v : O) (h : ℕ) : HeadAt v := node h [] (by trivial)
def lastAt (v : O) : HeadAt v := ⟨⊤,trivial⟩

theorem cases_head (t : HeadAt v) :
    t = lastAt v ∨ ∃ h p ok, t = node h p ok := by
  obtain ⟨t,ht⟩ := t
  induction t using WithTop.recTopCoe with
  | top => exact .inl rfl
  | coe x =>
    let h := (ofLex x).1
    let p := letters (ofLex x).2
    refine .inr ⟨h,p,ht,Subtype.ext ?_⟩
    simp [node,raw,h,p]

theorem node_lt {i j : ℕ} {p q : List (LetterAt v)} {hp hq} :
    node i p hp < node j q hq ↔ i < j ∨ i = j ∧ KB (· < ·) p q := by
  change raw i p < raw j q ↔ _
  simp only [raw,WithTop.coe_lt_coe,Prod.Lex.toLex_lt_toLex,word_lt]

theorem node_lt_last (h : ℕ) (p : List (LetterAt v)) (ok) : node h p ok < lastAt v :=
  WithTop.coe_lt_top _

instance head_wf : WellFoundedLT (HeadAt v) := by
  constructor
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro S ne
  let I := {i : ℕ | ∃ p ok, node i p ok ∈ S}
  by_cases hit : I.Nonempty
  · obtain ⟨i,⟨p,hp,inp⟩,hi⟩ := wellFounded_lt.has_min I hit
    let P := {q : List (LetterAt v) | ∃ ok, node i q ok ∈ S}
    obtain ⟨q,⟨hq,inq⟩,lo⟩ := kb_min_from (down_wf i) (wellFounded_lt (α := LetterAt v))
      read none P (fun _ h => h.choose) ⟨p,hp,inp⟩
    refine ⟨_,inq,fun y hy lt => ?_⟩
    rcases cases_head y with rfl | ⟨j,u,hu,rfl⟩
    · exact lt_asymm lt (node_lt_last ..)
    rcases node_lt.mp lt with ji | ⟨rfl,less⟩
    · exact hi j ⟨u,hu,hy⟩ ji
    · exact lo u ⟨hu,hy⟩ less
  · have eq (t) (ht : t ∈ S) : t = lastAt v := by
      rcases cases_head t with e | ⟨j,u,hu,rfl⟩
      · exact e
      · exact (hit ⟨j,u,hu,ht⟩).elim
    obtain ⟨t,ht⟩ := ne
    exact ⟨_,ht,fun y hy => by rw [eq y hy,eq t ht]; exact lt_irrefl _⟩

/-- A blank needs no parameter. A mark x requires a cut strictly above x. -/
def weight : WithBot (Below v) → O :=
  WithBot.recBotCoe 0 (fun x => Order.succ x.val)

def bound : List (LetterAt v) → O
  | [] => 0
  | a :: p => max (weight (ofLex a).2) (bound p)

def needRaw : RawAt v → O :=
  WithTop.recTopCoe 0 (fun x => bound (letters (ofLex x).2))

@[simp] theorem need_node (h : ℕ) (p : List (LetterAt v)) (ok) : needRaw (node h p ok).val = bound p := by
  simp [node,raw,needRaw]

theorem bound_spec (p : List (LetterAt v)) :
    bound p < ω_ (v + 1) ∧ (bound p = 0 ∨ ∃ x, bound p = Order.succ x) := by
  induction p with
  | nil => exact ⟨Ordinal.omega_pos _,.inl rfl⟩
  | cons a p ih =>
    rw [bound]
    rcases le_total (weight (ofLex a).2) (bound p) with h | h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    generalize (ofLex a).2 = b
    induction b using WithBot.recBotCoe with
    | bot => exact ⟨Ordinal.omega_pos _,.inl rfl⟩
    | coe x => exact ⟨Data.succSmall x,.inr ⟨_,rfl⟩⟩

theorem need_spec (t : HeadAt v) :
    needRaw t.val < ω_ (v + 1) ∧ (needRaw t.val = 0 ∨ ∃ x, needRaw t.val = Order.succ x) := by
  rcases cases_head t with rfl | ⟨i,p,hp,rfl⟩
  · exact ⟨Ordinal.omega_pos _,.inl rfl⟩
  · rw [need_node]
    exact bound_spec p

abbrev Entry (b : Below v) := ℕ × Option (Set.Iio b.val)

def widen (b : Below v) (a : Entry b) : LetterAt v :=
  toLex (a.1,match a.2 with
    | none => ⊥
    | some x => ↑(⟨x.val,lt_trans x.property b.property⟩ : (Below v)))

theorem narrow (b : Below v) (p : List (LetterAt v)) (le : bound p ≤ b.val) :
    ∃ q : List (Entry b), q.map (widen b) = p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons a p ih =>
    obtain ⟨wa,wp⟩ := max_le_iff.mp le
    obtain ⟨q,rfl⟩ := ih wp
    suffices ∃ u : Entry b, widen b u = a by
      obtain ⟨u,rfl⟩ := this
      exact ⟨u :: q,rfl⟩
    change weight (ofLex a).2 ≤ b.val at wa
    conv_rhs => rw [← toLex_ofLex a, ← Prod.eta (ofLex a)]
    generalize (ofLex a).2 = x at *
    induction x using WithBot.recBotCoe with
    | bot => exact ⟨((ofLex a).1,none),rfl⟩
    | coe x => exact ⟨((ofLex a).1,some ⟨x.val,Order.succ_le_iff.mp wa⟩),rfl⟩

/-- Below a cut, all heads are coded by finite lists over the cut. -/
theorem sparseAt (b : Below v) :
    Cardinal.lift.{0} #{t : HeadAt v // needRaw t.val ≤ b.val} <
      Cardinal.lift.{1} (ℵ_ (v + 1)) := by
  let κ := Cardinal.lift.{1} (ℵ_ v)
  have inf : ℵ₀ ≤ κ := by
    simpa only [lift_aleph0] using Cardinal.lift_le.{1}.mpr (aleph0_le_aleph v)
  have cut : #(Set.Iio b.val) ≤ κ := by
    rw [Cardinal.mk_Iio_ordinal]
    apply Cardinal.lift_le.mpr
    rw [← Order.lt_succ_iff, succ_aleph, ← lt_ord, ord_aleph]
    exact b.property
  have op {α : Type 1} (h : #α ≤ κ) : #(Option α) ≤ κ := by
    rw [mk_option]
    exact (add_le_add h (one_le_aleph0.trans inf)).trans_eq (add_eq_self inf)
  have pair {α : Type 1} (h : #α ≤ κ) : #(ℕ × α) ≤ κ := by
    rw [mk_prod, mk_nat, lift_aleph0, Cardinal.lift_uzero]
    exact (mul_le_mul' inf h).trans_eq (mul_eq_self inf)
  have lists : #(List (Entry b)) ≤ κ :=
    (mk_list_le_max _).trans (max_le inf (pair (op cut)))
  let decode : Option (ℕ × List (Entry b)) → RawAt v
    | none => ⊤
    | some (i,p) => raw i (p.map (widen b))
  let enc (t : {t : HeadAt v // needRaw t.val ≤ b.val}) : Set.range decode := by
    refine ⟨t.val.val,?_⟩
    obtain ⟨t,ht⟩ := t
    rcases cases_head t with rfl | ⟨i,p,hp,rfl⟩
    · exact ⟨none,rfl⟩
    · rw [need_node] at ht
      obtain ⟨q,rfl⟩ := narrow b p ht
      exact ⟨some (i,q),rfl⟩
  have inj : Function.Injective enc := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : Set.range decode => x.val) e))
  rw [Cardinal.lift_uzero, ← succ_aleph]
  exact ((mk_le_of_injective inj).trans (mk_range_le.trans (op (pair lists)))).trans_lt
    (Cardinal.lift_lt.mpr (Order.lt_succ _))

def dataAt (v : O) : Data (HeadAt v) v where
  need t := needRaw t.val
  small t := (need_spec t).1
  shape t := (need_spec t).2
  sparse := sparseAt

def psiAt (v : O) : HeadAt v → Below v := (dataAt v).psi

theorem limitAt (v : O) :
    (psiAt v (lastAt v)).val = ⨆ i, (psiAt v (rootAt v i)).val := by
  apply (dataAt v).limit (lastAt v) rfl (rootAt v) (fun i => node_lt_last ..)
  · intro i
    exact need_node (v := v) i [] (by trivial)
  · exact fun i j ij => node_lt.mpr (.inl ij)
  · intro t lt
    rcases cases_head t with rfl | ⟨i,p,hp,rfl⟩
    · exact (lt_irrefl _ lt).elim
    · exact ⟨i+1,node_lt.mpr (.inl (Nat.lt_succ_self _))⟩

/-- The original countable notation system is the level-zero instance. -/
abbrev Letter := LetterAt 0
abbrev Word := WordAt 0
abbrev Raw := RawAt 0
abbrev Head := HeadAt 0
abbrev root := rootAt 0
abbrev last := lastAt 0
abbrev data := dataAt 0
def psiFR : Head → SmallOrd := data.psi

theorem sparse (b : SmallOrd) : Countable {t : Head // needRaw t.val ≤ b.val} := by
  have h := sparseAt b
  rw [Cardinal.lift_uzero, ← succ_aleph, Cardinal.lift_succ, Order.lt_succ_iff, aleph_zero, lift_aleph0] at h
  exact mk_le_aleph0_iff.mp h

theorem limit : (psiFR last).val = ⨆ i, (psiFR (root i)).val := limitAt 0

theorem blank_lt {s t : Head} (z : data.need s = 0) (lt : s < t) :
    (psiFR s).val < (psiFR t).val :=
  (data.closed t).2 s lt (by rw [z]; exact bot_le)

def blank (n : ℕ) : Letter := toLex (n,⊥)

theorem append_lt (p : List Letter) (a : Letter) :
    KB (· < ·) (p ++ [a]) p := by
  induction p with
  | nil => trivial
  | cons _ _ ih => exact .inr ⟨rfl,ih⟩

theorem append_bound (p : List Letter) (n : ℕ) :
    bound (p ++ [blank n]) = bound p := by
  induction p with
  | nil => change max (0 : O) 0 = 0; exact max_self _
  | cons a p ih => simp only [List.cons_append,bound,ih]

theorem append_legal (s : State h) (p : List Letter) (ok : Legal s p)
    (a : Letter) (d : Diagram h) (v : Valid (p.foldl read s) (ofLex a).1 d) :
    Legal s (p ++ [a]) ∧ (p ++ [a]).foldl read s = some d := by
  induction p generalizing s with
  | nil => exact ⟨(legal_cons ..).mpr ⟨d,v,trivial⟩,read_eq v⟩
  | cons x p ih =>
    obtain ⟨_,ok'⟩ := (show _ ∧ _ from ok)
    obtain ⟨q,r⟩ := ih (read s x) ok' v
    exact ⟨⟨(show _ ∧ _ from ok).1,q⟩,r⟩

/-- Every unmarked path ending at d bounds its reflection rank. -/
theorem rho_le (d : Diagram h) (p : List Letter) (ok : Legal (h := h) none p)
    (endAt : p.foldl read none = some d) (z : bound p = 0) :
    rho d ≤ (psiFR (node h p ok)).val := by
  induction d using (step_wf h).induction generalizing p with
  | h d ih =>
    unfold rho
    rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨e,de⟩
    obtain ⟨c,hc⟩ := step_iff.mp de
    let n := Nat.pair (code e) c
    have v : Valid (p.foldl read none) (ofLex (blank n)).1 e := by
      rw [endAt]
      exact ⟨c,rfl,hc⟩
    obtain ⟨q,r⟩ := append_legal none p ok (blank n) e v
    have z' := (append_bound p n).trans z
    have smaller : node h _ q < node h p ok :=
      node_lt.mpr (.inr ⟨rfl,append_lt ..⟩)
    exact Order.succ_le_iff.mpr (lt_of_le_of_lt (ih e de _ q r z')
      (blank_lt ((need_node _ _ q).trans z') smaller))

theorem rho_lt_root (d : Diagram h) : rho d < (psiFR (root h)).val := by
  obtain ⟨q,r⟩ := append_legal (h := h) none [] (by trivial) (blank (code d)) d rfl
  have z : bound ([] ++ [blank (code d)]) = 0 := append_bound [] _
  exact lt_of_le_of_lt (rho_le d _ q r z)
    (blank_lt ((need_node _ _ q).trans z) (node_lt.mpr (.inr ⟨rfl,trivial⟩)))

theorem height_le : Reflection.height ≤ (psiFR last).val := by
  rw [limit]
  exact Ordinal.iSup_le fun i => Ordinal.iSup_le fun d =>
    (Order.succ_le_iff.mpr (rho_lt_root d)).trans
      (Ordinal.le_iSup (fun j => (psiFR (root j)).val) i)

theorem lower : Z2BM4.z2Ordinal ≤ (psiFR last).val :=
  Reflection.lower.trans height_le

end FR
#print axioms FR.lower
#print axioms FR.limit
