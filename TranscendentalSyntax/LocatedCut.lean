import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.LocatedBasis

/-!
# Cut and execution in the located linear semantics: a free ray outlives the cut

Gate 3 of #58's C3 programme: does the located semantics (#299–#306) agree with execution, which
it does not define itself? This module is a reconstruction (#58's evidence label 6), on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites
(`stableLocations`, `selectStable`). The instances are for #292's linear base (`linearBase`:
finite support, at most one partner for each ray, finitely many correct saturated classes, the
counting-classes reading); the general statements hold for any base.

**The scope, first.** This refutes a chosen naive reading of cut, the unguarded disjoint union
followed by execution, not a cut rule of the model, which this semantics has not yet defined: no
cut star, no relocation or freshening of the two contexts and their interface addresses, and no
operation that hides consumed interface sites is constructed. The members used are semantic
elements, not translations of proof-nets: `⊢ X₀` and `⊢ X₀^⊥` are not derivable in unit-free MLL.
So nothing here bears on cut elimination, on full soundness for proof-nets, or on ES2022 Thm 6.12,
which is about `Ex(Φ^ax_S ⊎ Φ^cut_S)` for an MLL proof-net. Nor does it refute ES2022 Prop 5.23 in
its unlocated semantics, where membership of `B` asks nothing about the sites of the execution's
residual rays; it refutes importing Prop 5.23's functional reading into an indexed `A^⊥ ⅋ C` whose
domain and codomain are at disjoint sites. The empty-context target `𝒰_∅` is the model's
self-dual empty-site neutral object, not the source's units.

**The readings.** The naive located cut rule is read as: for `Φ ∈ ⟦⊢ Γ, A⟧` and `Ψ ∈ ⟦⊢ Δ, A^⊥⟧`, the
execution `Ex(Φ ⊎ Ψ)` is in `⟦⊢ Γ, Δ⟧`. In #302's sequent interpretation, `⊢ A` and `⊢ A^⊥` put
their one conclusion at the same index, so `A` and `A^⊥` are at the same sites and the two sides
link directly, with no cut constellation; with `Γ` and `Δ` empty the rule asks
`Ex(Φ ⊎ Ψ) ∈ ⟦⊢⟧`, #299's empty-site neutral object `𝒰_∅` (`IndexedBehaviour.one`). The located
ES2022 Prop 5.23 is read on indexed behaviours, with `A ⊸ C` the indexed par `A^⊥ ⅋ C` (#299):
`Φf ∈ A ⊸ C` gives `Ex(Φf ⊎ Φa) ∈ C` for every `Φa ∈ A`. `Ex` is
`rayInjectiveExecutionRaw` for any selection `B`, the site colours or fewer, under `hMGU`.

**What is proved** (Lean):
- **Execution of a constellation with no link changes nothing for located universes**
  (`universeAt_executionRaw_iff_of_unlinked`): `rayInjectiveExecutionRaw_unlinked` gives
  an equivalent presentation, which a base and locatedness do not see. So **every relation that
  does not see presentations sees such a constellation and its execution alike**
  (`seesExecution_of_unlinked`): Lemma 5.2's conclusion for that pair, #288's hypothesis `(L)`.
- **The naive located cut rule fails** (`IndexedBehaviour.not_cut_of_unlinked`): for any base and any
  indexed behaviour `A`, a member `Φ` of `A` with no link and a ray of a site colour gives
  `Φ ∈ A`, `∅ ∈ A^⊥`, and `Ex(Φ ⊎ ∅) ∉ 𝒰_∅`: the ray of `Φ` has no partner, so it survives
  execution, at a site of `A`.
- **The located Prop 5.23 fails from left to right** (`IndexedBehaviour.not_limp_of_unlinked`):
  for indexed behaviours `A` and `C` at apart sites, `∅ ∈ A ⊸ C`, and a member `Φ` of `A` with no
  link and not located at `C`'s sites gives `Ex(∅ ⊎ Φ) ∉ C`. The pairs it uses satisfy `(L)`
  (`seesExecution_of_unlinked`), so this is not a failure of Lemma 5.2's identity: it is
  locality. ES2022's proof of Prop 5.23 never asks where `Ex(Φf ⊎ Φa)` is; a located behaviour
  does.

`LocatedCutExamples` (`Calibration`) instantiates both at #303's adequate basis `posBasis`, with
`Φ = [+s₀(X)]`: the naive cut of `⊢ X₀` against `⊢ X₀^⊥` leaves `[+s₀(X)]`, not in `⟦⊢⟧`.
`posBasis` realises identity but fails #307's switching-test condition, so this shows that identity
adequacy alone does not rescue naive cut; whether a basis with both properties, such as #310's
`oneRayBasis`, supports a properly defined cut is open. `seesExecution_of_unlinked` gives `(L)` for
these unlinked pairs only, not an execution adjunction or `SeesExecution` for all pairs.

**By hand, not in Lean.**
- With a cut constellation of binary stars linking the sites of `A` to a relocated copy of
  `A^⊥`, the same pair `Φ`, `∅` leaves a free ray at one of the two copies' sites, so it fails
  too.
- At a single address site every behaviour `A` has a one-ray star in `A` or in `A^⊥` (by
  #303's by-hand count of rays at one site: otherwise `A` or `A^⊥` holds a member that forbids
  every ray of the site in the other, which makes the other side `𝒰_s`), so the naive located cut
  rule fails for every atomic behaviour of the linear base, not only for `posBasis`. By hand only;
  not an impossibility theorem for all bases.
- `O_L` is not an execution observation: `[+s(X)]` against `[−s(X)] + [−s(X)]` and
  `[+s(X)] + [+s′(X)]` against `[−s(X)] + [−s′(X)]` both execute to two empty stars, but only the
  second pair is linear. So, on members of `𝒰_L`, `O_L` is `⊥^fin` counting classes restricted to
  unions with at most one partner (#292's `Locations.orthogonalLinearAt_iff`, Lean), strictly
  finer than `⊥^fin` on `𝒰_L`, and not a property of `Ex(X ⊎ Y)`.
- `(L)` is not automatic in one universe: for `Φf = [+s(X)]`, `Φa = [−s(X)] + [−s(X)]` and the
  test `∅`, `Φf ⊎ Φa` is not linear, but its execution, two empty stars, is in `𝒰_s`.

**What is not claimed.** No repair, and none should simply erase the unconsumed rays: projection
alone could force the counterexample into `𝒰_∅` without showing that a legitimate linear cut was
computed. A cut operation should first be defined from typed proof-structure wiring (ES2022 Lemma
4.18, Thm 4.19, Thm 6.12): the two contexts and their interface addresses relocated apart, actual
cut edges between dual occurrences, which interface rays must be consumed, and agreement with the
residual context and with the switching criterion; then tested on a typed pair of proof-net
translations with a cut, against this unlinked counterexample. Not here: the rule is not shown to hold with any added hypothesis
(that the cut sites be consumed, or a projection of the residual rays), and the observational
form, that `Ex(Φ ⊎ Ψ)` passes every test of `⟦⊢ Γ, Δ⟧^⊥`, is open. Nor is this ES2022 Thm 6.12,
whose cut case executes the translation of a proof-net (Thm 4.19), where every ray at a cut is
linked; or a statement about ES2022's unlocated behaviours, where `Ex(Φf ⊎ Φa) ∈ B` carries no
location. Not treated: Lemma 6.8, the typed η bridge, the normalising bases.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {U : PreBehaviour signature} {B : Bool → Nat → Prop} {Φ X : RawConstellation signature}
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## Execution of a constellation with no link -/

/-- **Adding `∅` on the right adds no link.** -/
theorem unlinked_disjointUnion_empty_right (h : DependencyEdge Φ B → False) :
    DependencyEdge (Φ.disjointUnion (emptyConstellation signature)) B → False :=
  fun d => h ((RawConstellation.disjointUnion_empty_right Φ).edge d)

/-- **Nor on the left.** -/
theorem unlinked_disjointUnion_empty_left (h : DependencyEdge Φ B → False) :
    DependencyEdge ((emptyConstellation signature).disjointUnion Φ) B → False :=
  fun d => h ((RawConstellation.disjointUnion_empty_left Φ).edge d)

/-- **A located universe does not tell a constellation with no link from its execution**, for any
base: the execution is the constellation again, up to equivalence of presentations
(`rayInjectiveExecutionRaw_unlinked`). -/
theorem universeAt_executionRaw_iff_of_unlinked (hU : PreBehaviour.BaseUniverse selectStable U)
    (h : DependencyEdge X B → False) (L : StableSite → Prop) :
    stableLocations.UniverseAt selectStable U L (rayInjectiveExecutionRaw hMGU X B) ↔
      stableLocations.UniverseAt selectStable U L X :=
  let e := rayInjectiveExecutionRaw_unlinked hMGU h
  ⟨fun hx => ⟨(hU.congr e).mp hx.1, Locations.LocatedAt.of_presentationEquiv e hx.2⟩,
    fun hx => ⟨(hU.congr e).mpr hx.1, Locations.LocatedAt.of_presentationEquiv e.symm hx.2⟩⟩

/-- **A relation that does not see presentations sees a constellation with no link and its
execution alike**: #288's `SeesExecution`, Lemma 5.2's conclusion for one pair, the hypothesis
`(L)` of #288's Prop 5.23, holds for it against every `Ψ`. -/
theorem seesExecution_of_unlinked {O : RawConstellation signature → RawConstellation signature → Prop}
    (hO : PresentationInvariant O) (h : DependencyEdge X B → False) (Ψ : RawConstellation signature) :
    SeesExecution O (fun Φ => rayInjectiveExecutionRaw hMGU Φ B) X Ψ :=
  hO (rayInjectiveExecutionRaw_unlinked hMGU h).symm Ψ

/-! ## The located cut rule and Prop 5.23 -/

/-- **The located cut rule fails, with empty contexts**: for an indexed behaviour `A` over a
base, a member `Φ` with no link and a ray of a site colour (not located at no site) is in `A`,
`∅` is in `A^⊥`, and `Ex(Φ ⊎ ∅)` is not in the empty-site neutral object `𝒰_∅`, which #302
reads as `⟦⊢⟧`: `Φ`'s ray has no partner, so it survives execution. For any selection `B` of the
execution for which `Φ` has no link. -/
theorem IndexedBehaviour.not_cut_of_unlinked (hU : PreBehaviour.BaseUniverse selectStable U)
    (A : IndexedBehaviour U) (hΦ : A.carrier Φ) (h : DependencyEdge Φ B → False)
    (hloc : ¬ stableLocations.LocatedAt (fun _ => False) selectStable Φ) :
    A.carrier Φ ∧ A.neg.carrier (emptyConstellation signature) ∧
      ¬ (IndexedBehaviour.one hU).carrier
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion (emptyConstellation signature)) B) :=
  ⟨hΦ, IndexedBehaviour.empty_mem hU A.neg, fun hc => hloc
    (Locations.LocatedAt.of_presentationEquiv (RawConstellation.disjointUnion_empty_right Φ)
      ((universeAt_executionRaw_iff_of_unlinked hMGU hU (unlinked_disjointUnion_empty_right h)
        _).mp hc).2)⟩

/-- **The located ES2022 Prop 5.23 fails from left to right**: for indexed behaviours `A` and `C`
at apart sites over a base, `∅` is in `A ⊸ C = A^⊥ ⅋ C`, and for a member `Φ` of `A` with no link
and not located at `C`'s sites, `Ex(∅ ⊎ Φ)` is not in `C`. The pair `∅ ⊎ Φ` satisfies `(L)`
against every test (`seesExecution_of_unlinked`), so the failure is locality, not Lemma 5.2. -/
theorem IndexedBehaviour.not_limp_of_unlinked (hU : PreBehaviour.BaseUniverse selectStable U)
    (A C : IndexedBehaviour U) (hAC : Apart A.sites C.sites) (hΦ : A.carrier Φ)
    (h : DependencyEdge Φ B → False)
    (hloc : ¬ stableLocations.LocatedAt C.sites selectStable Φ) :
    (A.neg.par C hAC).carrier (emptyConstellation signature) ∧ A.carrier Φ ∧
      ¬ C.carrier (rayInjectiveExecutionRaw hMGU
        ((emptyConstellation signature).disjointUnion Φ) B) :=
  ⟨IndexedBehaviour.empty_mem hU _, hΦ, fun hc => hloc
    (Locations.LocatedAt.of_presentationEquiv (RawConstellation.disjointUnion_empty_left Φ)
      ((universeAt_executionRaw_iff_of_unlinked hMGU hU (unlinked_disjointUnion_empty_left h)
        _).mp (C.isBehaviour.subset _ hc)).2)⟩

end TranscendentalSyntax.MLL
