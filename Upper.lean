import Recursive

/-! The certified numerical presentation for each finite fragment. -/
namespace FR.Codes
open Z2BM4 Item1SchemaChallenge StandardCertificateTrace Checker
open FR.Arith (std run holds)

def cmp (H x y : ℕ) :=
  (¬Active H x ∧ (Active H y ∨ x < y)) ∨ (Active H x ∧ Active H y ∧ lt x y)

theorem cmpPR (H : ℕ) : PrimrecRel (cmp H) := by
  change PrimrecPred (fun p : ℕ × ℕ => cmp H p.1 p.2)
  unfold cmp
  with_reducible repeat' first | apply activePR.comp | apply ltPR.comp | pr_step

variable {H x y z : ℕ}

theorem cmp_active (a : Active H x) (b : Active H y) : cmp H x y ↔ lt x y := by
  simp [cmp,a,b]

theorem compare_names {t s : Term} {a b} (hx : Names H t a) (hy : Names H s b) :
    lt (enc t) (enc s) ↔ a < b :=
  (lt_iff t s).trans (before_spec hx hy)

theorem transitive (a : cmp H x y) (b : cmp H y z) : cmp H x z := by
  rcases a with ⟨nx,ay | xy⟩ | ⟨ax,ay,xy⟩ <;>
    rcases b with ⟨ny,az | yz⟩ | ⟨ay',az,yz⟩
  · exact (ny ay).elim
  · exact (ny ay).elim
  · exact .inl ⟨nx,.inl az⟩
  · exact .inl ⟨nx,.inl az⟩
  · exact .inl ⟨nx,.inr (lt_trans xy yz)⟩
  · exact .inl ⟨nx,.inl az⟩
  · exact (ny ay).elim
  · exact (ny ay).elim
  · obtain ⟨t,_,rfl,p⟩ := active_names ax
    obtain ⟨u,_,rfl,q⟩ := active_names ay
    obtain ⟨v,_,rfl,r⟩ := active_names az
    exact .inr ⟨ax,az,(compare_names p r).mpr
      (lt_trans ((compare_names p q).mp xy) ((compare_names q r).mp yz))⟩

theorem total (H x y : ℕ) : x = y ∨ cmp H x y ∨ cmp H y x := by
  by_cases ax : Active H x <;> by_cases ay : Active H y
  · obtain ⟨t,a,rfl,p⟩ := active_names ax
    obtain ⟨u,b,rfl,q⟩ := active_names ay
    rw [cmp_active ax ay,cmp_active ay ax,compare_names p q,compare_names q p]
    rcases lt_trichotomy a b with h | h | h
    · exact .inr (.inl h)
    · exact .inl (congrArg enc (Names.single p q h))
    · exact .inr (.inr h)
  · exact .inr (.inr (.inl ⟨ay,.inl ax⟩))
  · exact .inr (.inl (.inl ⟨ax,.inl ay⟩))
  · simp [cmp,ax,ay]; omega

def input (x : ℕ) := Nat.pair 0 (rest x)
def ctx (u : ℕ) := u.unpair.1
def raw (u : ℕ) := u.unpair.2
def flag (u : ℕ) := if ctx u = 0 then 0 else 1
def key (u : ℕ) := Nat.pair (num (raw u)) (flag u)
def argAt (u : ℕ) := arg (raw u)
def destCode (u : ℕ) := next (ctx u) (num (raw u))
def tailAt (u : ℕ) := Nat.pair (destCode u + 1) (tail (raw u))
def toDiagram (d : ℕ) := dp d.unpair.1 d.unpair.2
def dest (u : ℕ) := toDiagram (destCode u)
def domain (u d : ℕ) := ctx u ≠ 0 ∧ toDiagram (ctx u).pred = d
def word (u v : ℕ) := flag u = flag v ∧ lex (raw u) (raw v)
def good (H u i : ℕ) := legal H i (ctx u) (raw u)
def support (a u : ℕ) := occ a (raw u)
def sub (H a x : ℕ) := Active H x ∧ occ a (rest x)
def cons (u : ℕ) := raw u ≠ 0

@[simp] theorem ctx_input (x : ℕ) : ctx (input x) = 0 := by simp [ctx,input]
@[simp] theorem raw_input (x : ℕ) : raw (input x) = rest x := by simp [raw,input]
@[simp] theorem ctx_tail (u : ℕ) : ctx (tailAt u) = destCode u + 1 := by simp [ctx,tailAt]
@[simp] theorem raw_tail (u : ℕ) : raw (tailAt u) = tail (raw u) := by simp [raw,tailAt]

theorem sub_lt {a} (s : sub H a x) : a < x :=
  lt_trans (occ_lt s.2) (rest_lt ((active_iff ..).mp s.1).1)

theorem arg_active {i u} (p : good H u i) {a} (h : support a u) : a = 0 ∨ Active H a :=
  or_iff_not_imp_left.mpr (p.2.2 a (occ_lt h) h)

theorem child_active {a} (s : sub H a x) : a = 0 ∨ Active H a :=
  or_iff_not_imp_left.mpr (((active_iff ..).mp s.1).2.2.2.2 a (occ_lt s.2) s.2)

theorem padded (h : x = 0 ∨ Active H x) (g : y = 0 ∨ Active H y) (e : lt x y) :
    cmp H x y := by
  rcases g with rfl | g
  · exact (lt_zero _ e).elim
  rcases h with rfl | h
  · exact .inl ⟨fun a => ((active_iff ..).mp a).1 rfl,.inl g⟩
  exact .inr ⟨h,g,e⟩

theorem term_rule (e : cmp H x y) (a : Active H x) (b : Active H y) :
    ((num x < num y ∨ num x = num y ∧ word (input x) (input y)) ∧
      ∀ t, sub H t x → cmp H t y) ∨ ∃ t, sub H t y ∧ (x = t ∨ cmp H x t) := by
  have p := (cmp_active a b).mp e
  have nx := ((active_iff ..).mp a).1
  have ny := ((active_iff ..).mp b).1
  rw [lt,dif_neg (by tauto),under_occ,under_occ] at p
  rcases p with ⟨q,h⟩ | bad
  · exact .inl ⟨by simpa [word,flag] using q,
      fun t s => padded (child_active s) (.inr b) (h t s.2)⟩
  · push Not at bad
    obtain ⟨t,o,no⟩ := bad
    have s : sub H t y := ⟨b,o⟩
    refine .inr ⟨t,s,?_⟩
    rcases child_active s with rfl | at'
    · exact (no ((zero_lt x).mpr nx)).elim
    exact (total H x t).imp_right fun r => r.resolve_right (fun h => no ((cmp_active at' a).mp h))

variable {i d u v : ℕ}

theorem cons_occ (c : cons u) : support (argAt u) u := by
  unfold support argAt
  rw [occ,dif_neg c]
  exact .inl rfl

theorem tail_occ (c : cons u) (a) (h : support a (tailAt u)) : support a u := by
  unfold support at *
  rw [raw_tail] at h
  rw [occ,dif_neg c]
  exact .inr h

theorem follow_good (g : good H u i) (c : cons u) :
    edge i (ctx u) (num (raw u)) ∧ path i (destCode u + 1) (tail (raw u)) := by
  have h := g.2.1
  rw [path,dif_neg c] at h
  exact h

theorem tail_good (g : good H u i) (c : cons u) : good H (tailAt u) i := by
  obtain ⟨e,p⟩ := follow_good g c
  unfold good legal
  rw [ctx_tail,raw_tail]
  refine ⟨fun _ => e.1,p,?_⟩
  intro a _ h
  have o := tail_occ c a (by simpa [support] using h)
  exact g.2.2 _ (occ_lt o) o

theorem tail_domain (u : ℕ) : domain (tailAt u) (dest u) := by
  simp [domain,dest]

theorem dest_eq (e : key u = key v) : dest u = dest v := by
  obtain ⟨n,f⟩ := Nat.pair_eq_pair.mp e
  unfold dest destCode next
  rw [n]
  unfold flag at f
  split_ifs at f <;> simp_all

theorem word_rule (p : good H u i) (q : good H v i) (e : word u v) :
    cons u ∧ (cons v → key u < key v ∨ (key u = key v ∧
      (cmp H (argAt u) (argAt v) ∨ argAt u = argAt v ∧ word (tailAt u) (tailAt v)))) := by
  obtain ⟨f,h⟩ := e
  rw [lex] at h
  have c : cons u := by intro e; simp [e] at h
  refine ⟨c,fun c' => ?_⟩
  rw [dif_neg (not_or.mpr ⟨c,c'⟩)] at h
  unfold key
  rw [f]
  rcases h with a | ⟨n,b | ⟨eq,w⟩⟩
  · exact .inl (Nat.pair_lt_pair_left _ a)
  · exact .inr ⟨by rw [n],.inl (padded (arg_active p (cons_occ c)) (arg_active q (cons_occ c')) b)⟩
  · exact .inr ⟨by rw [n],.inr ⟨eq,by simpa [word,flag] using w⟩⟩

theorem numeral (i : ℕ) : FormalEndpoint.number fullModel i = (i : ℕ) := by
  induction i with | zero => rfl | succ _ h => exact congrArg Nat.succ h

theorem domain_forward (p : good H u i) (r : domain u d) : Internal.Forward fullModel i d := by
  obtain ⟨nz,rfl⟩ := r
  unfold Internal.Forward
  rw [numeral]
  exact ⟨_,_,rfl,p.1 nz⟩

theorem descent (p : good H u i) (r : domain u d) (c : cons u) :
    Internal.Descent fullModel i (dest u) d := by
  obtain ⟨nz,rfl⟩ := r
  have e := (follow_good p c).1
  let a : Reflection.Diagram i := ⟨_,_,p.1 nz⟩
  have f := e.1
  rw [next,if_neg nz] at f
  let b : Reflection.Diagram i := ⟨_,_,f⟩
  have s := step_iff.mpr ⟨_,(verify_iff a b _).mp (e.2 nz)⟩
  unfold Internal.Descent
  rw [numeral]
  refine ⟨a.width,a.bits,b.width,b.bits,rfl,?_,s⟩
  unfold dest destCode next
  rw [if_neg nz]
  rfl

structure Fits (H : ℕ) (T : Tables) : Prop where
  cmp_ok : holds T.cmp std = cmp H
  active_ok : holds T.active std = (fun x _ => Active H x)
  sub_ok : holds T.sub std = sub H
  level_ok : run T.level std = num
  input_ok : run T.input std = input
  word_ok : holds T.word std = word
  legal_ok : holds T.legal std = good H
  support_ok : holds T.support std = support
  cons_ok : holds T.cons std = (fun u _ => cons u)
  domain_ok : holds T.domain std = domain
  key_ok : run T.key std = key
  arg_ok : run T.arg std = argAt
  tail_ok : run T.tail std = tailAt
  dest_ok : run T.dest std = dest

theorem realize (H : ℕ) : ∃ T, Fits H T := by
  have p0 : PrimrecRel (cmp H) := cmpPR H
  obtain ⟨r0,g0⟩ := PR.relation p0
  have p1 : PrimrecRel (fun x (_ : ℕ) => Active H x) := by
    change PrimrecPred (fun p : ℕ × ℕ => Active H p.1)
    exact activePR.comp (Primrec.const _) Primrec.fst
  obtain ⟨r1,g1⟩ := PR.relation p1
  have p2 : PrimrecRel (sub H) := by
    change PrimrecPred (fun p : ℕ × ℕ => sub H p.1 p.2)
    unfold sub rest
    with_reducible repeat' first | apply activePR.comp | apply occPR.comp | pr_step
  obtain ⟨r2,g2⟩ := PR.relation p2
  have p3 : Primrec num := by unfold num; checker_auto
  obtain ⟨r3,g3⟩ := PR.function p3
  have p4 : Primrec input := by unfold input rest; checker_auto
  obtain ⟨r4,g4⟩ := PR.function p4
  have p5 : PrimrecRel word := by
    change PrimrecPred (fun p : ℕ × ℕ => word p.1 p.2)
    unfold word flag ctx raw
    with_reducible repeat' first | apply lexPR.comp | pr_step
  obtain ⟨r5,g5⟩ := PR.relation p5
  have p6 : PrimrecRel (good H) := by
    change PrimrecPred (fun p : ℕ × ℕ => good H p.1 p.2)
    unfold good ctx raw
    apply legalPR <;> pr_auto
  obtain ⟨r6,g6⟩ := PR.relation p6
  have p7 : PrimrecRel support := by
    change PrimrecPred (fun p : ℕ × ℕ => support p.1 p.2)
    unfold support raw
    apply occPR.comp <;> pr_auto
  obtain ⟨r7,g7⟩ := PR.relation p7
  have p8 : PrimrecRel (fun u (_ : ℕ) => cons u) := by
    change PrimrecPred (fun p : ℕ × ℕ => cons p.1)
    simp only [cons,raw,ne_eq]; pr_auto
  obtain ⟨r8,g8⟩ := PR.relation p8
  have p9 : PrimrecRel domain := by
    change PrimrecPred (fun p : ℕ × ℕ => domain p.1 p.2)
    simp only [domain,ctx,toDiagram,ne_eq]; checker_auto
  obtain ⟨r9,g9⟩ := PR.relation p9
  have p10 : Primrec key := by unfold key flag num raw ctx; checker_auto
  obtain ⟨r10,g10⟩ := PR.function p10
  have p11 : Primrec argAt := by unfold argAt arg raw rest; checker_auto
  obtain ⟨r11,g11⟩ := PR.function p11
  have p12 : Primrec tailAt := by unfold tailAt tail rest destCode next num raw ctx; checker_auto
  obtain ⟨r12,g12⟩ := PR.function p12
  have p13 : Primrec dest := by unfold dest toDiagram destCode next num ctx raw; checker_auto
  obtain ⟨r13,g13⟩ := PR.function p13
  exact ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13⟩,
    funext fun a => funext fun b => propext (g0 a b),
    funext fun a => funext fun b => propext (g1 a b),
    funext fun a => funext fun b => propext (g2 a b),
    funext g3,
    funext g4,
    funext fun a => funext fun b => propext (g5 a b),
    funext fun a => funext fun b => propext (g6 a b),
    funext fun a => funext fun b => propext (g7 a b),
    funext fun a => funext fun b => propext (g8 a b),
    funext fun a => funext fun b => propext (g9 a b),
    funext g10,
    funext g11,
    funext g12,
    funext g13⟩

variable {T : Tables}
private theorem std_num (n : ℕ) : FormalEndpoint.number std.M n = (n : ℕ) := numeral n
private theorem std_lt (x y : ℕ) : DiagramColumns.below (M := std.M) x y ↔ x < y := below_iff x y

theorem Fits.sound (f : Fits H T) : T.Sound H std := by
  let A := fun x => holds T.active std x (FormalEndpoint.number std.M 0)
  let R := holds T.cmp std
  let S := holds T.sub std
  let L := run T.level std
  let I := run T.input std
  let W := holds T.word std
  let G := holds T.legal std
  let U := holds T.support std
  let C := fun x => holds T.cons std x (FormalEndpoint.number std.M 0)
  let D := holds T.domain std
  let K := run T.key std
  let B := run T.arg std
  let V := run T.tail std
  let E := run T.dest std
  let low := @DiagramColumns.below std.M
  let number := FormalEndpoint.number std.M
  constructor
  · change ∀ x : ℕ, (∀ a, S a x → A x ∧ low a x) ∧
      (A x → (∃ i ≤ H, L x = number i) ∧ G (I x) (L x) ∧ ∀ a, U a (I x) → S a x) ∧
      ∀ y, R x y → (¬A y → ¬A x ∧ low x y) ∧ (A x → A y →
        (((low (L x) (L y) ∨ L x = L y ∧ W (I x) (I y)) ∧ ∀ a, S a x → R a y) ∨
          ∃ a, S a y ∧ (x = a ∨ R x a)))
    simp only [A,R,S,L,I,W,G,U,number,low,f.active_ok,f.cmp_ok,f.sub_ok,f.level_ok,
      f.input_ok,f.word_ok,f.legal_ok,f.support_ok,std_num,std_lt]
    intro x
    refine ⟨fun a s => ⟨s.1,(below_iff ..).mpr (sub_lt s)⟩,?_,?_⟩
    · intro h
      obtain ⟨_,l,g⟩ := (active_iff ..).mp h
      exact ⟨⟨_,l,rfl⟩,by simpa [good] using g,fun a e => ⟨h,by simpa [support] using e⟩⟩
    · intro y r
      refine ⟨?_,term_rule r⟩
      rintro n
      rcases r with ⟨nx,h⟩ | ⟨_,h,_⟩
      · exact ⟨nx,(below_iff ..).mpr (h.resolve_left n)⟩
      · exact (n h).elim
  · intro i _
    change ∀ x : ℕ, G x (number i) →
      (∀ d, D x d → Internal.Forward std.M i d ∧ (C x → Internal.Descent std.M i (E x) d)) ∧
      (C x → U (B x) x ∧ G (V x) (number i) ∧ D (V x) (E x) ∧ ∀ a, U a (V x) → U a x) ∧
      ∀ y, G y (number i) →
        (C x → C y → K x = K y → E x = E y) ∧
        (W x y → C x ∧ (C y → low (K x) (K y) ∨ (K x = K y ∧
          (R (B x) (B y) ∨ (B x = B y ∧ W (V x) (V y))))))
    simp only [G,D,C,E,U,B,V,K,W,R,low,number,f.legal_ok,f.domain_ok,f.cons_ok,f.dest_ok,
      f.support_ok,f.arg_ok,f.tail_ok,f.key_ok,f.word_ok,f.cmp_ok,std_num,std_lt]
    intro x g
    exact ⟨fun d r => ⟨domain_forward g r,descent g r⟩,
      fun c => ⟨cons_occ c,tail_good g c,tail_domain x,tail_occ c⟩,
      fun y h => ⟨fun _ _ e => dest_eq e,word_rule g h⟩⟩

theorem Fits.correct (f : Fits H T) : T.Correct H where
  sound := f.sound
  recursive := by
    unfold Tables.order
    rw [f.cmp_ok]
    exact (cmpPR H).computablePred
  trans := by
    unfold Tables.order
    rw [f.cmp_ok]
    exact transitive
  total := by
    unfold Tables.order
    rw [f.cmp_ok]
    exact total H
  names := by
    refine ⟨fun t => enc t.val,?_⟩
    intro x y h
    unfold Tables.order
    rw [f.cmp_ok]
    have a := x.property.choose_spec
    have b := y.property.choose_spec
    exact .inr ⟨names_active a,names_active b,(compare_names a b).mpr h⟩

end FR.Codes

namespace FR
open Z2BM4

theorem tables (H : ℕ) : ∃ T : Tables, T.Correct H := by
  obtain ⟨T,f⟩ := Codes.realize H
  exact ⟨T,f.correct⟩

theorem covered (H : ℕ) : Covered H := by
  obtain ⟨T,c⟩ := tables H
  exact T.covered c

theorem upper : (psiFR last).val ≤ z2Ordinal := upper_of_tables tables

theorem equality : z2Ordinal = (psiFR last).val := le_antisymm lower upper

theorem height_eq : Reflection.height = z2Ordinal :=
  le_antisymm (height_le.trans upper) Reflection.lower

theorem fragment_lt (H : ℕ) : orderType H < z2Ordinal :=
  lt_of_lt_of_le (type_lt_last H) upper

theorem roots_eq : (⨆ h, (psiFR (root h)).val) = z2Ordinal :=
  limit.symm.trans equality.symm

end FR
#print axioms FR.upper
#print axioms FR.equality
