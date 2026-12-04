import TranscendentalSyntax.LinearTrefoil

/-!
# IN's trefoil identity for colour-separated linear triples

Part of #58's programme for D3 (B1.4). Linear realisability in Isbell nuclei (IN,
arXiv:2606.03369) starts from a measurement of an associative execution
(isbell-nuclei-2606.03369.txt, ll. 477–488):
> **Definition 11.** A real linear realisability situation is a triple (C, Ex, p), where C is a
> set, Ex : C × C → C is an associative execution product, and p : C → R is a function. We write
> Ex(a, b) = ab.
> No unit is assumed, and no compatibility between p and execution is assumed. Instead we measure
> the defect of execution to be additive by the function M : C × C −→ R defined by
> M(a, b) := p(ab) − p(a) − p(b). (3.1)
> We call M the measurement of the linear realisability situation.
>
> **Proposition 12 (Trefoil identity).** The measurement M satisfies
> M(ab, c) + M(a, b) = M(a, bc) + M(b, c) (3.2)
> for all a, b, c ∈ C.
>
> *Proof.* Associativity gives p((ab)c) = p(a(bc)) = p(abc).

**The setting.** The product of `X` and `Y` is an execution `ex` applied to their union,
`ex(X ⊎ Y)`, and `p` takes integer values: the library has no real numbers. IN's measurement is
`measurementDefect ex p X Y`, and (3.2) for one triple is `TrefoilIdentity ex p Φ₁ Φ₂ Φ₃`. A measure
that does not see presentations gives equivalent presentations the same value
(`MeasureRespectsPresentation`).

**What is proved.**
- **IN's proof is pointwise** (`trefoilIdentity_of_presentationEquivalent`): both sides of (3.2)
  are `p` of a bracketing minus `p(Φ₁) + p(Φ₂) + p(Φ₃)`, so the identity holds for a triple as
  soon as `p` gives `ex(ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` and `ex(Φ₁ ⊎ ex(Φ₂ ⊎ Φ₃))` the same value. For a measure
  that respects presentations, it holds wherever these two are equivalent presentations, whatever
  `ex` is elsewhere.
- **The linear case** (`Locations.LinearPair.trefoilIdentity`): for the library's execution, the
  identity holds for every measure that respects presentations, on every triple whose union is a
  colour-separated linear pair, `Λ.LinearPair S L (Φf ⊎ Φa) Φb`, with finitely many classes. These
  are exactly the hypotheses of `Locations.LinearPair.executionAssoc_presentationEquivalent`
  (`LinearTrefoil`), which gives the two bracketings as equivalent presentations; of
  `LinearTrefoil`'s results, the identity needs that one only.

**What this does not claim.**
- **Not IN's Definition 11.** The library's execution is not associative on all constellations
  (`AssociativityCounterexample` in `Calibration`, #282), and the triples here form no set closed
  under execution: the identity is proved triple by triple. IN's later results, which assume a
  total associative product and values in the extended reals, are not transferred.
- **No particular measure.** Which measures respect presentations, `p = −(number of classes)`
  among them, is not treated here.
- Not the triples outside colour-separated linear pairs, nor those with infinitely many classes,
  where `LinearTrefoil` does not give the two bracketings as equivalent presentations.

Scope: the library's ray-injective execution (`rayInjectiveExecutionRaw`), entries under `hMGU`,
and integer-valued measures on raw constellations. The union is #174's
`RawConstellation.disjointUnion`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## IN's measurement and the trefoil identity -/

/-- **IN's measurement** (IN Def 11, (3.1)): `M(X, Y) = p(XY) − p(X) − p(Y)`, for the product
`XY = ex(X ⊎ Y)`, the defect of `p` to be additive along execution. -/
def measurementDefect (ex : RawConstellation σ → RawConstellation σ)
    (p : RawConstellation σ → Int) (X Y : RawConstellation σ) : Int :=
  p (ex (X.disjointUnion Y)) - p X - p Y

/-- **IN's trefoil identity for one triple** (IN Prop 12, (3.2)):
`M(Φ₁Φ₂, Φ₃) + M(Φ₁, Φ₂) = M(Φ₁, Φ₂Φ₃) + M(Φ₂, Φ₃)`. -/
def TrefoilIdentity (ex : RawConstellation σ → RawConstellation σ)
    (p : RawConstellation σ → Int) (Φ₁ Φ₂ Φ₃ : RawConstellation σ) : Prop :=
  measurementDefect ex p (ex (Φ₁.disjointUnion Φ₂)) Φ₃ + measurementDefect ex p Φ₁ Φ₂ =
    measurementDefect ex p Φ₁ (ex (Φ₂.disjointUnion Φ₃)) + measurementDefect ex p Φ₂ Φ₃

/-- **A measure that does not see presentations**: equivalent presentations have the same
value. -/
def MeasureRespectsPresentation (p : RawConstellation σ → Int) : Prop :=
  ∀ {X Y : RawConstellation σ}, X.PresentationEquivalent Y → p X = p Y

/-- **IN Prop 12 for one triple, by IN's proof**: if `p` respects presentations and the two
bracketings `ex(ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` and `ex(Φ₁ ⊎ ex(Φ₂ ⊎ Φ₃))` are equivalent presentations, the
trefoil identity holds. Both sides of (3.2) are `p` of a bracketing minus
`p(Φ₁) + p(Φ₂) + p(Φ₃)`. -/
theorem trefoilIdentity_of_presentationEquivalent {ex : RawConstellation σ → RawConstellation σ}
    {p : RawConstellation σ → Int} (hp : MeasureRespectsPresentation p)
    {Φ₁ Φ₂ Φ₃ : RawConstellation σ}
    (h : (ex ((ex (Φ₁.disjointUnion Φ₂)).disjointUnion Φ₃)).PresentationEquivalent
      (ex (Φ₁.disjointUnion (ex (Φ₂.disjointUnion Φ₃))))) :
    TrefoilIdentity ex p Φ₁ Φ₂ Φ₃ := by
  have hbr := hp h
  unfold TrefoilIdentity measurementDefect
  omega

namespace Locations

variable {Loc : Type} {Λ : Locations σ Loc} {S : Bool → Nat → Prop} {L : Loc → Prop}
  {Φf Φa Φb : RawConstellation σ}

/-- **IN Prop 12 for colour-separated linear triples**: under the hypotheses of
`Locations.LinearPair.executionAssoc_presentationEquivalent`, a triple whose union is a
colour-separated linear pair with finitely many classes, the library's execution satisfies the
trefoil identity for every measure that respects presentations. -/
theorem LinearPair.trefoilIdentity (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hc : ((Φf.disjointUnion Φa).disjointUnion Φb).FiniteClasses S)
    {p : RawConstellation σ → Int} (hp : MeasureRespectsPresentation p) :
    TrefoilIdentity (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) p Φf Φa Φb :=
  trefoilIdentity_of_presentationEquivalent hp (h.executionAssoc_presentationEquivalent hMGU hc)

end Locations

end TranscendentalSyntax.SourceStellar
