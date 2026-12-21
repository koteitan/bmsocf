import Internal

/-! Uniform arithmetic tests with semantics in every Henkin model.
A numerical graph is made total by taking its least output, or zero
when no output exists. This choice is irrelevant on standard inputs
when the supplied graph already computes a total function. -/
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below pair)
open DiagramFormula (N NT numberQuantifiers)
open Z2BM4.CertifiedPresentation
open FR.Internal
namespace FR.Arith
noncomputable section

structure World where
  M : Model
  models : Theory.Models M Z2

def std : World := ⟨fullModel,fullModel_models⟩
abbrev Bin := {r : Binary // numberQuantifiers r = true}
abbrev holds (r : Bin) (D : World) := CertifiedPresentation.Rel (M := D.M) r.val

theorem graph (r : Bin) (D : World) : Graph (holds r D) :=
  FirstGap.graphOfFormula D.models r.val Env.empty

private abbrev z : NT B F := .app Func.zero .nil
private abbrev x : NT B [N,N] := .fvar .here
private abbrev y : NT B [N,N] := .fvar (.there .here)
private abbrev b : NT (N::B) F := .bvar .here

def fallback (r : Bin) : Bin :=
  ⟨.disj r.val (.conj (.equal y z) (.neg (.existsE N (at₂ r.val x b)))),by
    change (numberQuantifiers r.val && (true && numberQuantifiers (at₂ r.val _ _))) = true
    unfold at₂; rw [nq_subst,r.property]; rfl⟩

theorem fallback_iff (r : Bin) (D : World) (u v : Num D.M) :
    holds (fallback r) D u v ↔ holds r D u v ∨
      (v = DiagramColumns.zero D.M ∧ ¬∃ t, holds r D u t) := by
  simp only [holds,fallback,CertifiedPresentation.Rel,Formula.satisfies,at₂_read]
  rfl

def fn (r : Bin) : Bin :=
  ⟨canonical (fallback r).val,by
    let t := fallback r
    change (numberQuantifiers (at₂ t.val _ _) && (true && numberQuantifiers (at₂ t.val _ _))) = true
    unfold at₂; rw [nq_subst,nq_subst,t.property]; rfl⟩

theorem total (r : Bin) (D : World) (u : Num D.M) : ∃ v, holds (fn r) D u v := by
  apply canonical_exists D.models
  by_cases e : ∃ v, holds r D u v
  · obtain ⟨v,h⟩ := e
    exact ⟨v,(fallback_iff r D u v).mpr (.inl h)⟩
  · exact ⟨_,(fallback_iff r D u _).mpr (.inr ⟨rfl,e⟩)⟩

def run (r : Bin) (D : World) (u : Num D.M) := (total r D u).choose

theorem run_iff (r : Bin) (D : World) (u v : Num D.M) :
    holds (fn r) D u v ↔ run r D u = v := by
  have a := (total r D u).choose_spec
  exact ⟨fun h => canonical_unique D.models _ a h,fun h => h ▸ a⟩

theorem map (r : Bin) (D : World) : Map (run r D) := by
  obtain ⟨G,g⟩ := graph (fn r) D
  exact ⟨G,fun u v => (g u v).trans (run_iff r D u v)⟩

theorem run_std (r : Bin) {f : ℕ → ℕ} (h : ∀ a b : ℕ, holds r std a b ↔ f a = b) (a : ℕ) :
    run r std a = f a := by
  have e := (canonical_read _ _ _).mp (show CertifiedPresentation.Rel (M := std.M) (canonical (fallback r).val) a
    (run r std a) from (total r std a).choose_spec)
  rcases (fallback_iff _ _ _ _).mp e.1 with yes | ⟨_,no⟩
  · exact ((h _ _).mp yes).symm
  · exact (no ⟨_,(h a _).mpr rfl⟩).elim

def number : ℕ → NT B F
  | 0 => z
  | n+1 => .app Func.succ (.cons (number n) .nil)

theorem number_read {M : Model} (η : Env M B F) (i : ℕ) :
    (number i).eval η = FormalEndpoint.number M i := by
  induction i with | zero => rfl | succ n ih => exact congrArg DiagramColumns.succ ih

def forward (i : ℕ) : Bin :=
  ⟨.existsE N <| .existsE N <|
    .conj (.equal x (DiagramColumns.pairAt (.bvar (.there .here)) b)) <|
      .forallE N <| .forallE N <| .forallE N <|
      let w := FirstOrder.Term.bvar (.there (.there (.there (.there .here))))
      let e := FirstOrder.Term.bvar (.there (.there (.there .here)))
      let k := FirstOrder.Term.bvar (.there (.there .here))
      let u := FirstOrder.Term.bvar (.there .here)
      .imp (DiagramColumns.belowAt k (number i)) <| .imp (DiagramColumns.belowAt u w) <|
        .imp (DiagramColumns.belowAt b w) <| .imp (DiagramFormula.entry e
          (DiagramColumns.pairAt k (DiagramColumns.pairAt u b)) (number 1)) (DiagramColumns.belowAt u b),
    by rfl⟩

theorem forward_read (D : World) (i : ℕ) (d t : Num D.M) :
    holds (forward i) D d t ↔ Forward D.M i d := by
  simp only [holds,CertifiedPresentation.Rel,forward,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,number_read]
  rfl

def step (i : ℕ) : Bin :=
  ⟨Raw.checker i,by exact CertificateSyntax.accepted_numberQuantifiers ..⟩

theorem step_read (D : World) (i : ℕ) (d e : Num D.M) :
    holds (step i) D d e ↔ Descent D.M i d e := by
  rw [show holds (step i) D d e = CertifiedPresentation.Rel (M := D.M) (Raw.checker i) d e from rfl,Raw.checker_read]
  exact ⟨fun ⟨w,f,u,g,a,c,k⟩ => ⟨w,f,u,g,c,a,k⟩,fun ⟨w,f,u,g,a,c,k⟩ => ⟨w,f,u,g,c,a,k⟩⟩

abbrev Ctx := SortContext sig
abbrev EnvN (B : Ctx) := ℕ → NT B [N,N]
abbrev NumEnv (D : World) := ℕ → Num D.M
abbrev Form (B : Ctx) := Formula sig B [N,N]
abbrev Meaning (D : World) (B : Ctx) := Env D.M B [N,N]
def see (D : World) (η : Meaning D B) (ρ : EnvN B) : NumEnv D := fun i => (ρ i).eval η
def shift (ρ : EnvN B) : EnvN (N::B) := fun i => (ρ i).weakenBound N

theorem see_shift (D : World) (η : Meaning D B) (ρ : EnvN B) (a : Num D.M) :
    see D (η.pushBound (sort := N) a) (shift ρ) = see D η ρ := by
  funext i
  exact FirstOrder.Term.eval_weakenBound ..

structure Value where
  get : (D : World) → NumEnv D → Num D.M
  expr : ∀ {B}, EnvN B → NT B [N,N] → Form B
  pure : ∀ {B} (ρ : EnvN B) t, numberQuantifiers (expr ρ t) = true
  read : ∀ {B} (D : World) (η : Meaning D B) ρ t,
    (expr ρ t).satisfies η ↔ get D (see D η ρ) = t.eval η

def v (i : ℕ) : Value where
  get _ ρ := ρ i
  expr ρ t := .equal (ρ i) t
  pure _ _ := rfl
  read _ _ _ _ := Iff.rfl

def lit (i : ℕ) : Value where
  get D _ := FormalEndpoint.number D.M i
  expr _ t := .equal (number i) t
  pure _ _ := rfl
  read D η ρ t := by simp only [Formula.satisfies,number_read]

theorem at_pure (r : Bin) (a c : NT B F) : numberQuantifiers (at₂ r.val a c) = true :=
  (nq_subst _ _).trans r.property

def app (r : Bin) (a : Value) : Value where
  get D ρ := run r D (a.get D ρ)
  expr ρ t := .existsE N (.conj (a.expr (shift ρ) b) (at₂ (fn r).val b (t.weakenBound N)))
  pure ρ t := by simp only [numberQuantifiers,a.pure,at_pure,Bool.true_and]
  read D η ρ t := by
    simp only [Formula.satisfies,a.read D,see_shift,at₂_read,FirstOrder.Term.eval_weakenBound]
    change (∃ u : Num D.M, a.get D _ = u ∧ holds (fn r) D u (t.eval η)) ↔ _
    simp only [run_iff,exists_eq_left']

structure Test where
  check : (D : World) → NumEnv D → Prop
  expr : ∀ {B}, EnvN B → Form B
  pure : ∀ {B} (ρ : EnvN B), numberQuantifiers (expr ρ) = true
  read : ∀ {B} (D : World) (η : Meaning D B) ρ,
    (expr ρ).satisfies η ↔ check D (see D η ρ)

def test (r : Bin) (a c : Value) : Test where
  check D ρ := holds r D (a.get D ρ) (c.get D ρ)
  expr ρ := .existsE N <| .conj (a.expr (shift ρ) b) <|
    .existsE N <| .conj (c.expr (shift (shift ρ)) b) (at₂ r.val (.bvar (.there .here)) b)
  pure ρ := by simp only [numberQuantifiers,a.pure,c.pure,at_pure,Bool.true_and]
  read D η ρ := by
    simp only [Formula.satisfies,a.read D,c.read D,see_shift,at₂_read]
    change (∃ u : Num D.M, a.get D _ = u ∧ ∃ t : Num D.M, c.get D _ = t ∧ holds r D u t) ↔ _
    simp only [exists_eq_left']

def eq (a c : Value) := test ⟨.equal x y,rfl⟩ a c

def small (a c : Value) := test ⟨DiagramColumns.belowAt x y,rfl⟩ a c

theorem small_iff (a c : Value) (D : World) (ρ : NumEnv D) :
    (small a c).check D ρ ↔ below (a.get D ρ) (c.get D ρ) :=
  by exact DiagramColumns.below_read (M := D.M) (B := []) (F := [N,N]) (((Env.empty (M := D.M)).pushFree (sort := N)
    (c.get D ρ)).pushFree (sort := N) (a.get D ρ)) x y

def put {T : Type} (ρ : ℕ → T) (i : ℕ) (a : T) : ℕ → T := fun j => if j == i then a else ρ j

theorem see_put (D : World) (η : Meaning D B) (ρ : EnvN B) (i : ℕ) (a : Num D.M) :
    see D (η.pushBound (sort := N) a) (put (shift ρ) i b) = put (see D η ρ) i a := by
  funext j
  unfold see put
  split
  · rfl
  · exact FirstOrder.Term.eval_weakenBound ..

namespace Test
def all (i : ℕ) (p : Test) : Test where
  check D ρ := ∀ a, p.check D (put ρ i a)
  expr ρ := .forallE N (p.expr (put (shift ρ) i b))
  pure _ := p.pure _
  read D η ρ := forall_congr' (fun a => (p.read D (η.pushBound (sort := N) a) _).trans (by rw [see_put]))

def ex (i : ℕ) (p : Test) : Test where
  check D ρ := ∃ a, p.check D (put ρ i a)
  expr ρ := .existsE N (p.expr (put (shift ρ) i b))
  pure _ := p.pure _
  read D η ρ := exists_congr (fun a => (p.read D (η.pushBound (sort := N) a) _).trans (by rw [see_put]))

def neg (p : Test) : Test where
  check D ρ := ¬p.check D ρ
  expr ρ := .neg (p.expr ρ)
  pure _ := p.pure _
  read D η ρ := not_congr (p.read D η ρ)

def conj (p q : Test) : Test where
  check D ρ := p.check D ρ ∧ q.check D ρ
  expr ρ := .conj (p.expr ρ) (q.expr ρ)
  pure _ := Bool.and_eq_true_iff.mpr ⟨p.pure _,q.pure _⟩
  read D η ρ := by simp only [Formula.satisfies,p.read D,q.read D]

def disj (p q : Test) : Test where
  check D ρ := p.check D ρ ∨ q.check D ρ
  expr ρ := .disj (p.expr ρ) (q.expr ρ)
  pure _ := Bool.and_eq_true_iff.mpr ⟨p.pure _,q.pure _⟩
  read D η ρ := by simp only [Formula.satisfies,p.read D,q.read D]

def imp (p q : Test) : Test where
  check D ρ := p.check D ρ → q.check D ρ
  expr ρ := .imp (p.expr ρ) (q.expr ρ)
  pure _ := Bool.and_eq_true_iff.mpr ⟨p.pure _,q.pure _⟩
  read D η ρ := by simp only [Formula.satisfies,p.read D,q.read D]

def close (p : Test) : Bin := ⟨p.expr (fun _ => z),p.pure _⟩

theorem closed (p : Test) (D : World) (a c : Num D.M) :
    holds p.close D a c ↔ p.check D (fun _ => DiagramColumns.zero D.M) :=
  by exact p.read (B := []) D (((Env.empty (M := D.M)).pushFree (sort := N) c).pushFree (sort := N) a) (fun _ => z)

end Test

def withIff (p : Test) (q : ∀ D : World, NumEnv D → Prop)
    (ok : ∀ D ρ, p.check D ρ ↔ q D ρ) : Test :=
  { p with check := q, read := fun D η ρ => (p.read D η ρ).trans (ok _ _) }

def lt (a c : Value) := withIff (small a c)
  (fun D ρ => below (a.get D ρ) (c.get D ρ)) (small_iff a c)

def front (i : ℕ) (a : Value) := withIff (test (forward i) a a)
  (fun D ρ => Forward D.M i (a.get D ρ)) (fun D _ => forward_read D i _ _)

def drops (i : ℕ) (a c : Value) := withIff (test (step i) a c)
  (fun D ρ => Descent D.M i (a.get D ρ) (c.get D ρ)) (fun D _ => step_read D i _ _)

def upto (p : ℕ → Test) : ℕ → Test
  | 0 => p 0
  | k+1 => .conj (upto p k) (p (k+1))

theorem upto_read (p : ℕ → Test) (h : ℕ) (D : World) (ρ : NumEnv D) :
    (upto p h).check D ρ ↔ ∀ i ≤ h, (p i).check D ρ := by
  induction h with
  | zero => simp [upto]
  | succ h ih =>
    change ((upto p h).check D ρ ∧ (p (h+1)).check D ρ) ↔ _
    rw [ih]
    exact ⟨fun ⟨a,c⟩ i le => le.eq_or_lt.elim (fun e => e.symm ▸ c)
      (fun l => a i (Nat.le_of_lt_succ l)),fun h' => ⟨fun i l => h' i (Nat.le_succ_of_le l),h' _ le_rfl⟩⟩

def every (h : ℕ) (p : ℕ → Test) := withIff (upto p h)
  (fun D ρ => ∀ i ≤ h, (p i).check D ρ) (upto_read p h)

def someLevel (h : ℕ) (p : ℕ → Test) := withIff (.neg (every h (fun i => .neg (p i))))
  (fun D ρ => ∃ i ≤ h, (p i).check D ρ) (by
    intro D ρ
    change (¬∀ i ≤ h, ¬ (p i).check D ρ) ↔ _
    simp)

open DiagramFormula (S)
-- Adapted from CertifiedPresentationResult.numericalArithmetic for arbitrary binary formulas.
private def NumOnly (B : SortContext sig) := ∀ s ∈ B, s = N

private theorem noSetVar {B} (h : NumOnly B) (v : Variable B S) : False := by
  induction B with
  | nil => cases v
  | cons s B ih =>
    cases v with
    | here => cases h _ List.mem_cons_self
    | there v => exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) v

private theorem noSetTerm {B F} (hb : NumOnly B) (hf : NumOnly F) (t : FirstOrder.Term sig B F S) : False := by
  match t with
  | .bvar v => exact noSetVar hb v
  | .fvar v => exact noSetVar hf v

private theorem numericalArithmetic {B F : SortContext sig} (φ : Formula sig B F)
    (hb : NumOnly B) (hf : NumOnly F) (ok : numberQuantifiers φ = true) :
    Item1IntrinsicArithmeticLeaves.Arithmetic φ := by
  induction φ with
  | truth | falsum => trivial
  | rel r ts =>
    match ts with | .cons _ (.cons X .nil) => exact (noSetTerm hb hf X).elim
  | @equal _ _ s x y => cases s with | num => rfl | set => exact (noSetTerm hb hf x).elim
  | neg _ ih => exact ih hb hf ok
  | imp _ _ il ir | conj _ _ il ir | disj _ _ il ir | iff _ _ il ir =>
    exact ⟨il hb hf (Bool.and_eq_true_iff.mp ok).1,ir hb hf (Bool.and_eq_true_iff.mp ok).2⟩
  | forallE s _ ih | existsE s _ ih =>
    cases s with
    | set => cases ok
    | num =>
      refine ⟨rfl,ih (fun k mem => ?_) hf ok⟩
      rcases List.mem_cons.mp mem with h | h
      · exact h
      · exact hb _ h

theorem arithmetic (r : Bin) : Item1IntrinsicArithmeticLeaves.Arithmetic r.val :=
  numericalArithmetic _ (by intro _ h; cases h) (by intro s h; simpa using h) r.property

end
end FR.Arith
#print axioms FR.Arith.arithmetic
