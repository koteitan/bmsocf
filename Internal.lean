import Compare

/-! Internal well-foundedness. All subsets in the argument have to be
represented by the set sort, including the sets of counterexamples. -/
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair below)
open DiagramFormula (N S NT ST)
namespace FR.Internal
abbrev Model := Structure.{0,0,0,0} sig
variable {M : Model}
abbrev Pred (M : Model) := Num M → Prop
abbrev Edge (M : Model) := Num M → Num M → Prop

def SetCode (P : Pred M) := ∃ X : Real M, ∀ x, member x X ↔ P x
def Graph (R : Edge M) := ∃ G : Real M, ∀ x y, column G x y ↔ R x y
def Map (f : Num M → Num M) := Graph (fun x y => f x = y)

private abbrev mem (x : NT B F) (X : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons X .nil))
private abbrev fv {F : SortContext sig} {s} (v : Variable F s) : FirstOrder.Term sig B F s := .fvar v
private abbrev bv {B : SortContext sig} {s} (v : Variable B s) : FirstOrder.Term sig B F s := .bvar v

variable (hm : Theory.Models M Z2) {P Q : Pred M} {R : Edge M} {f : Num M → Num M}
include hm

theorem inter (p : SetCode P) (q : SetCode Q) : SetCode (fun x => P x ∧ Q x) := by
  obtain ⟨X,hX⟩ := p
  obtain ⟨Y,hY⟩ := q
  let φ : OpenFormula sig [N,S,S] := .conj (mem (fv .here) (fv (.there .here)))
    (mem (fv .here) (fv (.there (.there .here))))
  obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read φ (hm _ (.comprehension _))
    (((Env.empty (M := M)).pushFree (sort := S) Y).pushFree (sort := S) X)
  exact ⟨Z,fun x => (hZ x).trans (and_congr (hX x) (hY x))⟩

theorem compl (p : SetCode P) : SetCode (fun x => ¬P x) := by
  obtain ⟨X,hX⟩ := p
  let φ : OpenFormula sig [N,S] := .neg (mem (fv .here) (fv (.there .here)))
  obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read φ (hm _ (.comprehension _))
    ((Env.empty (M := M)).pushFree (sort := S) X)
  exact ⟨Z,fun x => (hZ x).trans (not_congr (hX x))⟩

theorem singleton (a : Num M) : SetCode (fun x => x = a) := by
  let φ : OpenFormula sig [N,N] := .equal (fv .here) (fv (.there .here))
  exact DiagramColumns.comprehension_read φ (hm _ (.comprehension _))
    ((Env.empty (M := M)).pushFree (sort := N) a)

theorem converse (r : Graph R) : Graph (fun x y => R y x) := by
  obtain ⟨G,g⟩ := r
  let φ : OpenFormula sig [N,N,S] := DiagramColumns.columnAt (fv (.there (.there .here)))
    (fv (.there .here)) (fv .here)
  obtain ⟨T,t⟩ := FirstGap.graphOfFormula hm φ ((Env.empty (M := M)).pushFree (sort := S) G)
  exact ⟨T,fun x y => (t x y).trans (g y x)⟩

theorem post (r : Graph R) (p : SetCode P) : SetCode (fun y => ∃ x, P x ∧ R x y) := by
  obtain ⟨X,hX⟩ := p
  obtain ⟨G,g⟩ := r
  let φ : OpenFormula sig [N,S,S] := .existsE N (.conj (mem (bv .here) (fv (.there .here)))
    (DiagramColumns.columnAt (fv (.there (.there .here))) (bv .here) (fv .here)))
  obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read φ (hm _ (.comprehension _))
    (((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := S) X)
  exact ⟨Z,fun y => (hZ y).trans (exists_congr fun x => and_congr (hX x) (g x y))⟩

omit hm in
theorem congrSet (p : SetCode P) (e : ∀ x, P x ↔ Q x) : SetCode Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem fiber (r : Graph R) (y : Num M) : SetCode (fun x => R x y) := by
  apply congrSet (post hm (converse hm r) (singleton hm y))
  simp

theorem allPred (r : Graph R) (p : SetCode P) :
    SetCode (fun x => ∀ y, R y x → P y) := by
  apply congrSet (compl hm (post hm r (compl hm p)))
  simp [imp_iff_not_or,or_comm]

theorem natMin (p : SetCode P) (ne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, below y x → ¬P y := by
  obtain ⟨X,hX⟩ := p
  obtain ⟨x,hx,m⟩ := FirstGap.leastNumber hm X (ne.imp fun y h => (hX y).mpr h)
  exact ⟨x,(hX x).mp hx,fun y h hy => m y h ((hX y).mpr hy)⟩

def Serial (R : Edge M) (P : Pred M) := ∀ x, P x → ∃ y, P y ∧ R y x
def Safe (R : Edge M) (x : Num M) := ∀ P, SetCode P → Serial R P → ¬P x

theorem safeSet (r : Graph R) : SetCode (Safe R) := by
  obtain ⟨G,g⟩ := r
  let φ : OpenFormula sig [N,S] := .forallE S (.imp
    (.forallE N (.imp (mem (bv .here) (bv (.there .here)))
      (.existsE N (.conj (mem (bv .here) (bv (.there (.there .here))))
        (DiagramColumns.columnAt (fv (.there .here)) (bv .here) (bv (.there .here)))))))
    (.neg (mem (fv .here) (bv .here))))
  obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read φ (hm _ (.comprehension _))
    ((Env.empty (M := M)).pushFree (sort := S) G)
  refine ⟨Z,fun x => (hZ x).trans ?_⟩
  change (∀ X : Real M, (∀ a, member a X → ∃ b, member b X ∧ column G b a) → ¬member x X) ↔ _
  simp only [g]
  constructor
  · rintro ok P ⟨X,hX⟩ ser
    have e : (fun a => member a X) = P := funext fun a => propext (hX a)
    subst P
    exact ok X ser
  · exact fun ok X => ok (fun a => member a X) ⟨X,fun _ => Iff.rfl⟩

theorem safe_down {x y : Num M} (hx : Safe R x) (e : R y x) : Safe R y := by
  intro P code ser py
  have c : SetCode (fun a => P a ∨ a = x) := by
    apply congrSet (compl hm (inter hm (compl hm code) (compl hm (singleton hm x))))
    intro a
    tauto
  refine hx _ c ?_ (.inr rfl)
  rintro a (ha | rfl)
  · obtain ⟨b,hb,ba⟩ := ser a ha
    exact ⟨b,.inl hb,ba⟩
  · exact ⟨y,.inl py,e⟩

omit hm in
theorem unsafe_prev {x : Num M} (nx : ¬Safe R x) : ∃ y, ¬Safe R y ∧ R y x := by
  unfold Safe at nx
  push Not at nx
  obtain ⟨P,c,s,h⟩ := nx
  obtain ⟨y,hy,e⟩ := s x h
  exact ⟨y,fun z => z P c s hy,e⟩

def WFOn (R : Edge M) (A : Pred M) :=
  ∀ P, SetCode P → (∀ x, P x → A x) → (∃ x, P x) → ∃ x, P x ∧ ∀ y, R y x → ¬P y

omit hm in
theorem safe_wf : WFOn R (Safe R) := by
  intro P c good ne
  obtain ⟨x,hx⟩ := ne
  by_contra! fail
  exact good x hx P c (fun y hy => by
    obtain ⟨z,e,hz⟩ := fail y hy
    exact ⟨z,hz,e⟩) hx

theorem chooseKey {A : Pred M} (wf : WFOn R A) (map : Map f)
    (c : SetCode P) (ne : ∃ x, P x) (ok : ∀ x, P x → A (f x)) :
    ∃ k, SetCode (fun x => P x ∧ f x = k) ∧ (∃ x, P x ∧ f x = k) ∧
      ∀ y, P y → ¬R (f y) k := by
  obtain ⟨k,hk,m⟩ := wf _ (post hm map c)
    (by rintro _ ⟨x,hx,rfl⟩; exact ok x hx)
    (by obtain ⟨x,hx⟩ := ne; exact ⟨_,x,hx,rfl⟩)
  exact ⟨k,inter hm c (fiber hm map k),hk,fun y hy lt => m _ lt ⟨y,hy,rfl⟩⟩

theorem chooseNat (map : Map f) (c : SetCode P) (ne : ∃ x, P x) :
    ∃ k, SetCode (fun x => P x ∧ f x = k) ∧ (∃ x, P x ∧ f x = k) ∧
      ∀ y, P y → ¬below (f y) k :=
  chooseKey hm (A := fun _ => True) (fun _ p _ => natMin hm p) map c ne (fun _ _ => trivial)

/-- The two nested minimal-counterexample arguments work even on
nonstandard syntax codes. Only the comparison and support need graphs. -/
theorem terms {sub head : Edge M} (r : Graph R) (s : Graph sub)
    (size : ∀ a x, sub a x → below a x)
    (heads : WFOn head (fun x => ∀ a, sub a x → Safe R a))
    (rule : ∀ x y, R x y → (head x y ∧ ∀ a, sub a x → R a y) ∨
      ∃ b, sub b y ∧ (x = b ∨ R x b)) :
    WFOn R (fun _ => True) := by
  have bad := compl hm (safeSet hm r)
  have all (x : Num M) : Safe R x := by
    by_contra hx
    obtain ⟨t,ht,mt⟩ := natMin hm bad ⟨x,hx⟩
    have c := inter hm bad (allPred hm s (safeSet hm r))
    obtain ⟨y,⟨ny,sy⟩,my⟩ := heads _ c (fun _ h => h.2)
      ⟨t,ht,fun a e => Classical.byContradiction (mt a (size _ _ e))⟩
    obtain ⟨u,⟨nu,uy⟩,mu⟩ := natMin hm (inter hm bad (fiber hm r y)) (unsafe_prev ny)
    rcases rule u y uy with ⟨lt,sm⟩ | ⟨b,by',eq | ub⟩
    · exact my u lt ⟨nu,fun a au => Classical.byContradiction
        fun na => mu a (size _ _ au) ⟨na,sm _ au⟩⟩
    · exact nu (eq.symm ▸ sy b by')
    · exact nu (safe_down hm (sy b by') ub)
  exact fun P c _ => safe_wf P c (fun x _ => all x)

/-- A counterexample to minimisation in a fibre with parameter d. -/
def Bad (W D : Edge M) (A : Pred M) (d : Num M) :=
  ∃ P, SetCode P ∧ (∃ x, P x) ∧ (∀ x, P x → A x ∧ D x d) ∧ Serial W P

theorem badSet {W D : Edge M} {A : Pred M} (w : Graph W) (r : Graph D) (a : SetCode A) :
    SetCode (Bad W D A) := by
  obtain ⟨G,g⟩ := w
  obtain ⟨T,t⟩ := r
  obtain ⟨X,p⟩ := a
  let φ : OpenFormula sig [N,S,S,S] := .existsE S <|
    .conj (.existsE N (mem (bv .here) (bv (.there .here)))) <|
    .conj (.forallE N (.imp (mem (bv .here) (bv (.there .here)))
      (.conj (mem (bv .here) (fv (.there .here)))
        (DiagramColumns.columnAt (fv (.there (.there .here))) (bv .here) (fv .here))))) <|
    .forallE N (.imp (mem (bv .here) (bv (.there .here)))
      (.existsE N (.conj (mem (bv .here) (bv (.there (.there .here))))
        (DiagramColumns.columnAt (fv (.there (.there (.there .here)))) (bv .here) (bv (.there .here))))))
  obtain ⟨Z,hZ⟩ := DiagramColumns.comprehension_read φ (hm _ (.comprehension _))
    ((((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := S) T).pushFree (sort := S) X)
  refine ⟨Z,fun d => (hZ d).trans ?_⟩
  change (∃ Y : Real M, (∃ x, member x Y) ∧
    (∀ x, member x Y → member x X ∧ column T x d) ∧
    (∀ x, member x Y → ∃ y, member y Y ∧ column G y x)) ↔ _
  simp only [g,p,t]
  constructor
  · exact fun ⟨Y,h⟩ => ⟨fun x => member x Y,⟨Y,fun _ => Iff.rfl⟩,h⟩
  · rintro ⟨P,⟨Y,hY⟩,h⟩
    have e : (fun x => member x Y) = P := funext fun a => propext (hY a)
    subst P
    exact ⟨Y,h⟩

def Forward (M : Model) (i : ℕ) (d : Num M) :=
  ∃ w e, d = pair w e ∧ CertificateRank.Forward (FormalEndpoint.number M i) w e

def Descent (M : Model) (i : ℕ) (y x : Num M) :=
  ∃ w e u v, x = pair w e ∧ y = pair u v ∧
    CertificateSyntax.Accepted (FormalEndpoint.number M i) w e u v

theorem diagrams (i : ℕ) : WFOn (Descent M i) (Forward M i) := by
  rintro P ⟨X,q⟩ ok ne
  obtain ⟨w,e,m,min⟩ := Reflection.internalMinimum hm i X (by
    intro w e h
    obtain ⟨u,v,eq,a⟩ := ok _ ((q _).mp h)
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hm eq
    exact a) (by
    intro d h
    obtain ⟨w,e,eq,_⟩ := ok _ ((q _).mp h)
    exact ⟨w,e,eq⟩) (ne.imp fun d h => (q d).mpr h)
  refine ⟨_,(q _).mp m,?_⟩
  rintro y ⟨a,b,u,v,eq,rfl,t⟩ h
  obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hm eq
  exact min _ _ t ((q _).mpr h)

/-- Word codes include the current parsing context. An empty word can
have no outgoing strict comparison to another empty word. The key of a
nonempty word determines the diagram after reading the letter. -/
structure Paths (M : Model) (i : ℕ) (R W : Edge M) (A : Pred M) where
  cons : Pred M
  domain : Edge M
  key : Num M → Num M
  arg : Num M → Num M
  tail : Num M → Num M
  dest : Num M → Num M
  words : Graph W
  coded : SetCode A
  nonempty : SetCode cons
  domains : Graph domain
  keys : Map key
  args : Map arg
  tails : Map tail
  definedAt : ∀ x d, A x → domain x d → Forward M i d
  drop : ∀ x d, A x → domain x d → cons x → Descent M i (dest x) d
  safeArg : ∀ x, A x → cons x → Safe R (arg x)
  rest : ∀ x, A x → cons x → A (tail x) ∧ domain (tail x) (dest x)
  det : ∀ x y, A x → A y → cons x → cons y → key x = key y → dest x = dest y
  lex : ∀ x y, A x → A y → W x y → cons x ∧ (cons y →
    below (key x) (key y) ∨ (key x = key y ∧
      (R (arg x) (arg y) ∨ (arg x = arg y ∧ W (tail x) (tail y)))))

variable {i : ℕ} {W : Edge M} {A : Pred M}

/-- Removing a minimal first letter from a counterexample gives another
counterexample, this time in the fibre of its destination diagram. -/
theorem strip (L : Paths M i R W A) (p : SetCode P) (ok : ∀ x, P x → A x)
    (ne : ∃ x, P x) (ser : Serial W P) :
    ∃ x, P x ∧ L.cons x ∧ Bad W L.domain A (L.dest x) := by
  have ne' : ∃ x, P x ∧ L.cons x := by
    obtain ⟨y,hy⟩ := ne
    obtain ⟨x,hx,e⟩ := ser y hy
    exact ⟨x,hx,(L.lex _ _ (ok _ hx) (ok _ hy) e).1⟩
  obtain ⟨k,c,n,m⟩ := chooseNat hm L.keys (inter hm p L.nonempty) ne'
  obtain ⟨a,c',⟨x,⟨⟨hx,cx⟩,kx⟩,ax⟩,m'⟩ := chooseKey hm safe_wf L.args c n
    (fun z hz => L.safeArg z (ok z hz.1.1) hz.1.2)
  refine ⟨x,hx,cx,_,post hm L.tails c',⟨_,x,⟨⟨⟨hx,cx⟩,kx⟩,ax⟩,rfl⟩,?_,?_⟩
  · rintro _ ⟨z,⟨⟨⟨hz,cz⟩,kz⟩,_⟩,rfl⟩
    rw [L.det x z (ok _ hx) (ok _ hz) cx cz (kx.trans kz.symm)]
    exact L.rest _ (ok _ hz) cz
  · rintro _ ⟨y,⟨⟨⟨hy,cy⟩,ky⟩,ay⟩,rfl⟩
    obtain ⟨z,hz,e⟩ := ser y hy
    obtain ⟨cz,lt⟩ := L.lex _ _ (ok _ hz) (ok _ hy) e
    rcases lt cy with h | ⟨eq,h | ⟨e',t⟩⟩
    · exact (m z ⟨hz,cz⟩ (ky ▸ h)).elim
    · exact (m' z ⟨⟨hz,cz⟩,eq.trans ky⟩ (ay ▸ h)).elim
    · exact ⟨_,⟨z,⟨⟨⟨hz,cz⟩,eq.trans ky⟩,e'.trans ay⟩,rfl⟩,t⟩

theorem words (L : Paths M i R W A) : WFOn W A := by
  intro P c ok ne
  by_contra! fail
  have ser : Serial W P := fun y hy => by
    obtain ⟨z,e,hz⟩ := fail y hy
    exact ⟨z,hz,e⟩
  obtain ⟨_,_,_,b⟩ := strip hm L c ok ne ser
  obtain ⟨d,⟨Q,q,n,g,s⟩,minimal⟩ := diagrams hm i _
    (badSet hm L.words L.domains L.coded) (by
      rintro d ⟨U,_,⟨u,hu⟩,h,_⟩
      exact L.definedAt u d (h u hu).1 (h u hu).2) ⟨_,b⟩
  obtain ⟨x,hx,cx,b'⟩ := strip hm L q (fun z hz => (g z hz).1) n s
  exact minimal _ (L.drop _ _ (g x hx).1 (g x hx).2 cx) b'

/-- A local specification for a numerical implementation. Nonterms
precede terms. At a fixed level only the codes of the inputs matter. -/
structure Fragment (M : Model) (H : ℕ) (R : Edge M) where
  active : Pred M
  sub : Edge M
  level : Num M → Num M
  input : Num M → Num M
  W : Edge M
  allowed : ℕ → Pred M
  represented : Graph R
  valid : SetCode active
  children : Graph sub
  levels : Map level
  inputs : Map input
  size : ∀ a x, sub a x → below a x
  inactive : ∀ x, ¬active x → ∀ a, ¬sub a x
  pad : ∀ x y, R x y → ¬active y → ¬active x ∧ below x y
  height : ∀ x, active x → ∃ i ≤ H, level x = FormalEndpoint.number M i
  paths : ∀ i, i ≤ H → Paths M i R W (allowed i)
  legal : ∀ i, i ≤ H → ∀ x, active x → level x = FormalEndpoint.number M i →
    (∀ a, sub a x → Safe R a) → allowed i (input x)
  compare : ∀ x y, R x y → active x → active y →
    (((below (level x) (level y) ∨ (level x = level y ∧ W (input x) (input y))) ∧
      ∀ a, sub a x → R a y) ∨ ∃ b, sub b y ∧ (x = b ∨ R x b))

theorem minimum {H : ℕ} (F : Fragment M H R) : WFOn R (fun _ => True) := by
  let head (x y : Num M) :=
    (¬F.active x ∧ (F.active y ∨ below x y)) ∨ (F.active x ∧ F.active y ∧
      (below (F.level x) (F.level y) ∨ (F.level x = F.level y ∧ F.W (F.input x) (F.input y))))
  have rest {x y} (e : R x y) (nx : ¬ F.active x) : head x y := by
    exact .inl ⟨nx,or_iff_not_imp_left.mpr (fun ny => (F.pad x y e ny).2)⟩
  apply terms hm (head := head) F.represented F.children F.size
  · intro P c ok ne
    by_cases b : ∃ x, P x ∧ ¬F.active x
    · obtain ⟨x,⟨p,n⟩,m⟩ := natMin hm (inter hm c (compl hm F.valid)) b
      refine ⟨x,p,?_⟩
      rintro y (⟨ny,h | lt⟩ | ⟨_,h,_⟩) hy
      · exact n h
      · exact m _ lt ⟨hy,ny⟩
      · exact n h
    have good : ∀ x, P x → F.active x := fun x p => Classical.byContradiction fun n => b ⟨x,p,n⟩
    obtain ⟨k,c',n',m⟩ := chooseNat hm F.levels c ne
    obtain ⟨z,pz,ez⟩ := n'
    obtain ⟨i,hi,eq⟩ := F.height z (good z pz)
    subst k
    obtain ⟨w,_,⟨x,⟨px,ex⟩,ix⟩,mw⟩ := chooseKey hm (words hm (F.paths i hi)) F.inputs c'
      ⟨z, pz, rfl⟩ (fun t h => F.legal i hi _ (good t h.1) (h.2.trans eq) (ok _ h.1))
    refine ⟨x,px,?_⟩
    rintro y (⟨ny,_⟩ | ⟨_,_,lt | ⟨ey,w'⟩⟩) py
    · exact ny (good y py)
    · exact m _ py (ex ▸ lt)
    · exact mw _ ⟨py,ey.trans ex⟩ (ix ▸ w')
  · intro x y e
    by_cases a : F.active x
    · have b := Classical.byContradiction fun n => (F.pad x y e n).1 a
      rcases F.compare x y e a b with ⟨h,s⟩ | sub
      · exact .inl ⟨.inr ⟨a,b,h⟩,s⟩
      · exact .inr sub
    · exact .inl ⟨rest e a,fun t h => (F.inactive x a t h).elim⟩

open CertifiedPresentation

/-- Completeness is used separately at each standard H. -/
noncomputable def derive (φ : Binary)
    (models : ∀ (M : Model), Theory.Models M Z2 → WFOn (Rel (M := M) φ) (fun _ => True)) :
    HilbertDerivation Z2 [] (Item1IntrinsicSevenChallenger.sentence φ) := by
  apply Z2BM4.NativeCompleteness.derive
  intro D hD
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ D).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ D).mpr
  change ∀ P : Real D, (∃ x, member x P) → ∃ x, member x P ∧ ∀ y, Rel φ y x → ¬member y P
  intro P ne
  exact models D hD (fun x => member x P)
    ⟨P, fun _ => Iff.rfl⟩ (fun _ _ => trivial) ne

end FR.Internal
#print axioms FR.Internal.derive
