import Arithmetic

/-! Guarding the comparison by the local laws of its arithmetic tables.
If the laws fail in a model, the guarded comparison there is empty.
Only the standard interpretation has to be a recursive linear order. -/
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below)
open DiagramFormula (numberQuantifiers)
open FR.Internal FR.Arith
namespace FR
noncomputable section

structure Tables where
  cmp : Bin
  active : Bin
  sub : Bin
  level : Bin
  input : Bin
  word : Bin
  legal : Bin
  support : Bin
  cons : Bin
  domain : Bin
  key : Bin
  arg : Bin
  tail : Bin
  dest : Bin

namespace Tables
variable (T : Tables)

local infixr:35 " ⟹ₙ " => Test.imp
local infixr:38 " ⋁ₙ " => Test.disj
local infixr:40 " ⋀ₙ " => Test.conj
local infix:50 " ≐ " => Arith.eq
local infix:50 " ≺ₙ " => Arith.lt

def pathLaws (i : ℕ) : Test :=
  let ok u := test T.legal u (lit i)
  let nonempty u := test T.cons u (lit 0)
  let x := v 0
  let y := v 1
  let d := v 1
  let a := v 2
  let tl := app T.tail x
  let dest := app T.dest x
  let k := app T.key
  let arg := app T.arg
  Test.all 0 (ok x ⟹ₙ
    (Test.all 1 (test T.domain x d ⟹ₙ front i d ⋀ₙ (nonempty x ⟹ₙ drops i dest d))) ⋀ₙ
    (nonempty x ⟹ₙ
      test T.support (arg x) x ⋀ₙ ok tl ⋀ₙ test T.domain tl dest ⋀ₙ
      Test.all 2 (test T.support a tl ⟹ₙ test T.support a x)) ⋀ₙ
    Test.all 1 (ok y ⟹ₙ
      (nonempty x ⟹ₙ nonempty y ⟹ₙ k x ≐ k y ⟹ₙ dest ≐ app T.dest y) ⋀ₙ
      (test T.word x y ⟹ₙ nonempty x ⋀ₙ (nonempty y ⟹ₙ
        k x ≺ₙ k y ⋁ₙ (k x ≐ k y ⋀ₙ (test T.cmp (arg x) (arg y) ⋁ₙ
          (arg x ≐ arg y ⋀ₙ test T.word tl (app T.tail y))))))))

def termLaws (H : ℕ) : Test :=
  let valid t := test T.active t (lit 0)
  let x := v 0
  let y := v 1
  let a := v 2
  let lvl := app T.level
  let inp := app T.input
  Test.all 0 (
    (Test.all 2 (test T.sub a x ⟹ₙ valid x ⋀ₙ a ≺ₙ x)) ⋀ₙ
    (valid x ⟹ₙ
      (someLevel H fun i => lvl x ≐ lit i) ⋀ₙ
      test T.legal (inp x) (lvl x) ⋀ₙ
      Test.all 2 (test T.support a (inp x) ⟹ₙ test T.sub a x)) ⋀ₙ
    Test.all 1 (test T.cmp x y ⟹ₙ
      ((valid y).neg ⟹ₙ (valid x).neg ⋀ₙ x ≺ₙ y) ⋀ₙ
      (valid x ⟹ₙ valid y ⟹ₙ
        ((lvl x ≺ₙ lvl y ⋁ₙ (lvl x ≐ lvl y ⋀ₙ test T.word (inp x) (inp y))) ⋀ₙ
          Test.all 2 (test T.sub a x ⟹ₙ test T.cmp a y)) ⋁ₙ
        Test.ex 2 (test T.sub a y ⋀ₙ (x ≐ a ⋁ₙ test T.cmp x a)))))

def laws (H : ℕ) := (T.termLaws H).conj (every H T.pathLaws)
def Sound (H : ℕ) (D : World) := (T.laws H).check D (fun _ => DiagramColumns.zero D.M)
def guarded (H : ℕ) : Bin :=
  ⟨.conj (T.laws H).close.val T.cmp.val,
    Bool.and_eq_true_iff.mpr ⟨(T.laws H).close.property,T.cmp.property⟩⟩

theorem guard_iff (H : ℕ) (D : World) (x y : Num D.M) :
    holds (T.guarded H) D x y ↔ T.Sound H D ∧ holds T.cmp D x y :=
  and_congr_left' ((T.laws H).closed D x y)

def allowed (D : World) (i : ℕ) (u : Num D.M) :=
  holds T.legal D u (FormalEndpoint.number D.M i) ∧
    ∀ a, holds T.support D a u → Safe (holds T.cmp D) a

variable {H : ℕ} {D : World}

def paths (s : T.Sound H D) (i : ℕ) (hi : i ≤ H) :
    Paths D.M i (holds T.cmp D) (holds T.word D) (T.allowed D i) where
  cons x := holds T.cons D x (FormalEndpoint.number D.M 0)
  domain := holds T.domain D
  key := run T.key D
  arg := run T.arg D
  tail := run T.tail D
  dest := run T.dest D
  words := graph _ D
  coded := inter D.models (fiber D.models (graph T.legal D) _)
    (allPred D.models (graph T.support D) (safeSet D.models (graph T.cmp D)))
  nonempty := fiber D.models (graph T.cons D) _
  domains := graph _ D
  keys := Arith.map _ D
  args := Arith.map _ D
  tails := Arith.map _ D
  definedAt x d ok dom := ((s.2 i hi x ok.1).1 d dom).1
  drop x d ok dom c := ((s.2 i hi x ok.1).1 d dom).2 c
  safeArg x ok c := ok.2 _ (((s.2 i hi x ok.1).2.1 c).1)
  rest x ok c := by
    have r := ((s.2 i hi x ok.1).2.1 c).2
    exact ⟨⟨r.1,fun a e => ok.2 a (r.2.2 a e)⟩,r.2.1⟩
  det x y hx hy := ((s.2 i hi x hx.1).2.2 y hy.1).1
  lex x y hx hy := ((s.2 i hi x hx.1).2.2 y hy.1).2

def fragment (s : T.Sound H D) : Fragment D.M H (holds T.cmp D) where
  active x := holds T.active D x (FormalEndpoint.number D.M 0)
  sub := holds T.sub D
  level := run T.level D
  input := run T.input D
  W := holds T.word D
  allowed := T.allowed D
  represented := graph _ D
  valid := fiber D.models (graph T.active D) _
  children := graph _ D
  levels := Arith.map _ D
  inputs := Arith.map _ D
  size a x e := ((s.1 x).1 a e).2
  inactive x n a h := n (((s.1 x).1 a h).1)
  pad x y e := ((s.1 x).2.2 y e).1
  height x h := ((s.1 x).2.1 h).1
  paths := T.paths s
  legal i _ x h eq safe := by
    have r := ((s.1 x).2.1 h).2
    refine ⟨?_,fun a e => safe a (r.2 a e)⟩
    rw [← eq]
    exact r.1
  compare x y e := ((s.1 x).2.2 y e).2

theorem guarded_minimum (H : ℕ) (D : World) :
    WFOn (holds (T.guarded H) D) (fun _ => True) := by
  intro P c ok ne
  by_cases s : T.Sound H D
  · obtain ⟨x,hx,m⟩ := minimum D.models (T.fragment s) P c ok ne
    exact ⟨x,hx,fun y e => m y ((T.guard_iff H D y x).mp e).2⟩
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun y e => (s ((T.guard_iff H D y x).mp e).1).elim⟩

def proof (H : ℕ) :
    HilbertDerivation Z2 [] (Item1IntrinsicSevenChallenger.sentence (T.guarded H).val) :=
  Internal.derive _ fun M hm => T.guarded_minimum H ⟨M,hm⟩

abbrev order (x y : ℕ) := holds T.cmp std x y

theorem standard (s : T.Sound H std) (x y : ℕ) :
    interprets (T.guarded H).val x y ↔ T.order x y :=
  (T.guard_iff H std x y).trans (and_iff_right s)

structure Correct (H : ℕ) : Prop where
  sound : T.Sound H std
  recursive : ComputablePred (fun p : ℕ × ℕ => T.order p.1 p.2)
  trans : ∀ {x y z}, T.order x y → T.order y z → T.order x z
  total : ∀ x y, x = y ∨ T.order x y ∨ T.order y x
  names : ∃ f : OT H → ℕ, ∀ x y, Less x y → T.order (f x) (f y)

def presentation (c : T.Correct H) : Presentation where
  formula := (T.guarded H).val
  arithmetic := arithmetic _
  recursive := by
    have e : (fun p : ℕ × ℕ => interprets (T.guarded H).val p.1 p.2) =
        (fun p => T.order p.1 p.2) := funext fun p => propext (T.standard c.sound _ _)
    rw [e]
    exact c.recursive
  transitive ab bc := (T.standard c.sound _ _).mpr
    (c.trans ((T.standard c.sound _ _).mp ab) ((T.standard c.sound _ _).mp bc))
  comparable x y := by
    rw [T.standard c.sound,T.standard c.sound]
    exact c.total x y
  derivation := T.proof H

theorem covered (c : T.Correct H) : Covered H := by
  obtain ⟨f,hf⟩ := c.names
  exact ⟨T.presentation c,⟨RelEmbedding.ofMonotone f
    (fun x y h => (T.standard c.sound _ _).mpr (hf x y h))⟩⟩

end Tables

/-- The premises here refer exclusively to standard natural numbers.
No formal derivation or quantification over nonstandard models remains. -/
theorem upper_of_tables (tables : ∀ H, ∃ T : Tables, T.Correct H) :
    (psiFR last).val ≤ z2Ordinal := by
  apply upper_of_covered
  intro H
  obtain ⟨T,c⟩ := tables H
  exact T.covered c

end
end FR
#print axioms FR.Tables.proof
#print axioms FR.upper_of_tables
