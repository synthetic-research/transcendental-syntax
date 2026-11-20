import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.IndexedBehaviours
import TranscendentalSyntax.LinearLocated
import TranscendentalSyntax.ProofStructureAxiomCut
import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.StableRelocation

/-!
# Cut as a partial composition along an interface, in the located linear semantics

Gate 4 of #58's C3 programme, after #309's refutation of a naive located cut. A reconstruction
(#58's evidence label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not
ask for, at #294's stable sites (`stableLocations`, `selectStable`), in #292's linear base
(`linearBase`: finite support, at most one partner for each ray, finitely many correct saturated
classes, the counting-classes reading). Three things are kept apart: **execution** (`Ex`, the
library's `rayInjectiveExecutionRaw` for the site colours), **admissibility** (whether an
interaction is a composition: `Consumes`) and **observation** (what is visible: the result's
location). The composition is partial: `P ⋆_A Q = Ex(P ⊎ K_A ⊎ Q)`, defined when admissible, and
its observation is no erasure: under admissibility, the result already lies at the residual
sites.

**The cut wiring** (`cutWiring`), motivated by ES2022 Def 4.17 (rendered page 36): a proposed leafwise elaboration, not a proved stable-site translation of it. Def 4.17 puts one star
`[p_{←e}(X), p_{→e}(X)]` per cut `e`, coloured `−c` against the vehicle's `+c`
(`Φ^comp_S = +c.Φ^ax_S ⊎ −c.Φ^cut_S`); its variable `X` reaches every address below the cut, and
Lemma 4.18's ⊗/⅋ case "duplicates the cut star for each pair of rays". At the stable sites the
address is carried by the colour, not by the argument, so one star cannot reach below its site:
`K_A` takes Lemma 4.18's duplicated form directly, **one binary star `[−(k, π)(X), −(m, π)(X)]`
per leaf route `π` of `A`** (`Formula.leafRoutes`), joining the leaf of `A` at `(k, π)` to the
dual leaf of `A^⊥` at `(m, π)`; `A` and `A^⊥` have the same leaf routes
(`Formula.leafRoutes_dual`). **Polarity**: the stars of `K_A` are negative, as Def 4.17's `−c`;
#294's stable vehicles (`ProofStructure.stableVehicle?`) are positive, `[+ℓ₁(X), +ℓ₂(X)]`, so
each cut ray meets one vehicle ray of its site. No Lean simulation relates Def 4.17's
`cutConstellation`, the execution or reduction of its `±c` form, and `cutWiring A k m` with
`selectStable` for compound `A`; `Formula.leafRoutes_dual` ensures agreement of shape only. So
`K_A` is not forced by the source, and the operational correspondence for compound cuts is open.
`compose P K Q` is a raw disjoint union, and `Admissible` does not ask that `K` be `cutWiring`,
that the contexts be fresh, or that `P` and `Q` be translations: the general theorem is about any
linear one-variable triple that consumes its interface. `SiteRelocation.reindex` is an injective map
of indices; the general freshening of `Γ, A` and `A^⊥, Δ` into `Γ, Δ` is described here, and
carried out only in the one-atom example.

**Relocation of the premises** (`SiteRelocation.reindex`). For `P : ⊢ Γ, A` and
`Q : ⊢ A^⊥, Δ`, the residual context is assembled as the sequent `⊢ Γ, Δ`: `Γ` keeps the indices
`0, …, |Γ| − 1`, `Δ` takes `|Γ|, …, |Γ| + |Δ| − 1`, and the two interface occurrences go past it,
`A` to `k = |Γ| + |Δ|` and `A^⊥` to `m = k + 1`. A relocation changes only the index of a site
(an injective map of indices); the stable rays move with it (`SiteRelocation.ray_stableRay`). So
the composite's residual sites are those of #302's interpretation of `⊢ Γ, Δ`, and its interface
sites are fresh.

**What is proved** (Lean):
- **Admissibility** (`Consumes`): every ray of a site colour at an interface site has a partner.
  In the linear base it has at most one; consumption adds at least one.
- **Nothing is left at the interface** (`locatedAt_executionRaw_of_consumes`): if `R` is located
  at the residual sites `L` and the interface sites `C`, every ray of `R` has the one variable
  `X` (`RawConstellation.OneVariable`, #209), and `R` consumes `C`, then `Ex(R)` is located at `L`.
  Each star of `Ex(R)` is, up to α and order, the star of the free rays of a class presented on
  `R` (#209's `rayInjectiveExecution_oneVariable_onRaw`); a free ray of a saturated class has no
  partner (`rayInjectiveSaturated_iff_freePort_not_linkable`), so it is not at an interface site.
- **Observation is the identity** (`linearAt_executionRaw_of_consumes`, `composition_linearAt`):
  with `R` also in the linear base at `L ∪ C`, `Ex(R)` lies in `𝒰_L`, the linear universe at
  the residual sites: it has finite support, no link (`rayInjectiveExecutionRaw_no_dependencyEdge`)
  and so finitely many classes. No ray is erased; the result is the execution.
- **Membership does not see presentations** (`IndexedBehaviour.carrier_of_presentationEquiv`),
  over any base.
- **Inadmissible pairs** (`not_consumes_of_unlinked`): a constellation with no link and a ray at
  an interface site does not consume it. #309's counterexample `[+s₀(X)] ⊎ ∅` is one
  (`LocatedCompositionExamples`).
- **The ax/cut step at the stable sites** (`stableTriple_execution`): the axiom–cut–axiom
  composite `[+a(X), +b(X)] + [−b(X), −c(X)] + [+c(X), +d(X)]`, for `b ≠ c` and `a`, `d` away from
  them, executes to the axiom `[+a(X), +d(X)]`, up to equivalence of presentations, multiplicities
  included. This is ES2022 Lemma 4.18's ax/cut case, as #212 proves it for the colour `c_k`, redone
  for two interface sites; the proof follows #212's (`triple_execution`), with the interface
  colours selected, then all site colours (`rayInjectiveExecutionRaw_reselect`).

**Operational and denotational composition are distinct.** Pairwise consumption is the
operational admissibility condition: it makes `Ex(P ⊎ K_A ⊎ Q)` a located object at `Γ, Δ`'s sites
(Lean). Whether that object lies in `⟦⊢ Γ, Δ⟧` is a separate, denotational question, and the
answer is no in general: #317 proves a counterexample in Lean
(`LocatedDenotationalCutExamples.denotational_counterexample`).

**By hand, not in Lean.**
- **Membership fails under pairwise consumption** (this variant, `A = X₁ ⅋ X₁`, is still by hand;
  #317 proves the dual-polarity variant `A = X₁^⊥ ⅋ X₁^⊥` in Lean,
  `LocatedDenotationalCutExamples.denotational_counterexample`). Take `C = Z₀ ⊗ Z₀` at index `0`, with `Z₀`
  interpreted by `E_s = {∅, [+s(X)]}^⊥⊥`, and `A = X₁ ⅋ X₁` at index `1`, with `X₁` interpreted
  by #303's `P_s`. Let `P = [+g₁, +a₁] + [+a₂, +g₂]`, `Q = [+a₁′, +a₂′]` (with `gᵢ`, `aᵢ` the
  leaves of `C` and `A`, and `aᵢ′` those of `A^⊥` at index `2`), and `K_A` as above. Then
  `P ∈ ⟦⊢ C, A⟧` (a test `t ⊎ φ` has `φ` positive, so `P ⊎ t ⊎ φ` is `[+g₁] + [+g₂] ⊎ t` with
  unlinked rays added, and `[+g₁] + [+g₂] ∈ ⟦C⟧`), `Q ∈ ⟦⊢ A^⊥⟧` (positive), `P ⊎ K_A ⊎ Q` is a
  path and consumes the interface, but `Ex = [+g₁, +g₂] ∉ ⟦⊢ C⟧`: `[−g₁, −g₂]` is in `⟦C⟧^⊥`
  (it is orthogonal to `∅`, `[+g₁]`, `[+g₂]` and `[+g₁] + [+g₂]`) and closes a cycle with it.
- **Where the standard argument breaks.** For a test `T = T_Γ ⊎ T_Δ`, #292's invariance reduces
  membership to `P ⊎ K_A ⊎ Q ⊎ T` being linear and acyclic, and the candidate test for `⟦⊢ Γ, A⟧`
  is `T_Γ ⊎ Ex(K_A ⊎ Q ⊎ T_Δ)`. Two things are needed of it. Location: `Q ⊎ T_Δ` must leave
  nothing at `Δ`'s sites, consumption on the test side, which `T_Δ = ∅ ∈ ⟦Δ⟧^⊥` defeats whenever
  `Q` has a ray at `Δ`; inside the proof it can be bypassed by erasing the test's unlinked foreign
  rays (they make no link). Polarity: `Ex(K_A ⊎ Q)` must be in `⟦A⟧^⊥`. The counterexample above
  has `Δ` empty, so every condition on `Q ⊎ T_Δ`, and so on the triple `(P, Q, T)` along `Δ`, holds
  vacuously, and membership still fails: the obstruction is the polarity, not the location.
- **The obstruction** is a polarity flip. `K_A` composes by turning `Q`'s positive rays at
  `A^⊥`'s sites into negative ones at `A`'s (`Ex(K_A ⊎ Q)`); the semantics pairs `A` with `A^⊥`
  at the same sites with no flip. In the example `Ex(K_A ⊎ Q) = [−a₁, −a₂] ∉ ⟦A^⊥⟧ = P ⊗ P`. The
  standard argument also needs `Ex(K_A ⊎ Q ⊎ T)` at `A`'s sites for every test `T` of `⟦Δ⟧^⊥`,
  which `T = ∅` defeats unless `Q` has no ray at `Δ` (#309's located Prop 5.23).
- **A uniform condition that works**: the transport `Ex(K_A ⊎ Q)` of `Q` is itself a member of
  `⟦⊢ A^⊥, Δ⟧`, at `A`'s sites. With pairwise consumption it gives membership: a cycle or a second
  partner in `Ex(P ⊎ K_A ⊎ Q) ⊎ T_Γ ⊎ T_Δ` maps to one in `P ⊎ T_Γ ⊎ φ`, where `φ` is the shadow of
  `Ex(K_A ⊎ Q) ⊎ T_Δ` on `A`'s sites (its unlinked foreign rays erased inside the proof, not in
  the result), and `φ ∈ ⟦A⟧^⊥`. Over a basis whose atoms are closed under the flip of polarities,
  such as #310's one-ray behaviour `{∅, [+s(X)], [−s(X)]}^⊥⊥`, every member meets it. For proof-net
  translations over #303's `posBasis` it fails (`Ex(K_A ⊎ Q)` has negative rays at positive
  sites), and their membership comes instead from cut elimination and the realised normal form
  (`LocatedCompositionExamples.composite_mem`).
- **Uniform consumption fails** (Lean only on the example, `empty_not_consumes`; the general
  version, under the fresh-site and negative-wiring hypotheses, is by hand): `∅` is a member of
  every located behaviour, and against it `K_A`'s rays at `P`'s sites have no partner.
  So a condition that `K_A ⊎ Q` consume against every member of `⟦⊢ Γ, A⟧` is unsatisfiable, and
  admissibility is pairwise, a property of the objects composed.

**What is not claimed.** No membership theorem: `composition_linearAt` puts the execution in the
residual linear universe `𝒰_L`, not in any sequent interpretation `⟦⊢ Γ, Δ⟧_Ω`. The semantic cut
rule is refuted in Lean by #317; the uniform condition is sufficient by hand only, and #317 proves
`oneRayBasis` flip-closed but not that flip-closed bases meet the condition: these are the next gates, to be
formalised before they guide any change of basis or pole. The operational theorem assumes
`OneVariable`, which arbitrary members of located behaviours need not meet. No erasure of unconsumed rays. Nothing about
compound cut formulas beyond `K_A`'s definition: the executed ax/cut step is for one atomic cut. It
is not ES2022 Thm 6.12, nor Thm 4.19 at the stable sites in general. `LocatedCompositionExamples`
(`Calibration`) checks the typed case, two axioms cut along an atom, against cut elimination.
Scope: the ray-injective reconstruction under `hMGU`; `OneVariable` is a restriction (it holds for
stable vehicles and cut stars, not for every located member).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The cut wiring -/

/-- **The leaf routes of a formula**: the route from its root to each atom, in the order of
`LocatedBasis.interp`'s children (`child w b` appends `b`). -/
def Formula.leafRoutes : Formula → List (List Branch)
  | .atom _ => [[]]
  | .negAtom _ => [[]]
  | .tensor a b =>
      (leafRoutes a).map (List.cons .left) ++ (leafRoutes b).map (List.cons .right)
  | .par a b =>
      (leafRoutes a).map (List.cons .left) ++ (leafRoutes b).map (List.cons .right)

/-- **A formula and its dual have the same leaf routes.** -/
theorem Formula.leafRoutes_dual : ∀ A : Formula, A.dual.leafRoutes = A.leafRoutes
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [Formula.dual, Formula.leafRoutes, Formula.leafRoutes_dual a,
        Formula.leafRoutes_dual b]
  | .par a b => by
      simp only [Formula.dual, Formula.leafRoutes, Formula.leafRoutes_dual a,
        Formula.leafRoutes_dual b]

/-- **A cut star** `[−ℓ(X), −ℓ′(X)]`: ES2022 Def 4.17's `[p_{←e}(X), p_{→e}(X)]`, coloured
negatively as `−c.Φ^cut_S`, at two stable sites. -/
def cutStar (ℓ ℓ' : StableSite) : RawStar signature :=
  binaryStar (stableRay false ℓ) (stableRay false ℓ')

/-- **The cut wiring `K_A`** between `A` at the index `k` and `A^⊥` at the index `m`: one cut
star per leaf route `π` of `A`, joining `(k, π)` to `(m, π)`, Lemma 4.18's duplicated cut star. -/
def cutWiring (A : Formula) (k m : Nat) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => cutStar (.address (k, π)) (.address (m, π)))

/-- **The interface sites** of the cut: the leaves of `A` at `k` and of `A^⊥` at `m`. -/
def interfaceSites (A : Formula) (k m : Nat) : StableSite → Prop :=
  fun ℓ => ∃ π ∈ A.leafRoutes, ℓ = .address (k, π) ∨ ℓ = .address (m, π)

/-- **The composite `P ⊎ K ⊎ Q`.** -/
def compose (P K Q : RawConstellation signature) : RawConstellation signature :=
  (P.disjointUnion K).disjointUnion Q

/-! ## Relocating the premises -/

/-- **The relocation of indices** by an injective `f`: the sequent address `(i, π)` becomes
`(f i, π)`. #295's shift is `f i = i + k`. -/
def SiteRelocation.reindex (f : Nat → Nat) (hf : ∀ {i j : Nat}, f i = f j → i = j) :
    SiteRelocation where
  map
    | .address w => .address (f w.1, w.2)
    | .position w => .position (f w.1, w.2)
  injective {ℓ ℓ'} h := by
    cases ℓ with
    | address w =>
        cases ℓ' with
        | address w' =>
            have h' := StableSite.address.inj h
            simp only [Prod.mk.injEq] at h'
            rw [Prod.ext (hf h'.1) h'.2]
        | position w' => cases h
    | position w =>
        cases ℓ' with
        | address w' => cases h
        | position w' =>
            have h' := StableSite.position.inj h
            simp only [Prod.mk.injEq] at h'
            rw [Prod.ext (hf h'.1) h'.2]

/-! ## Admissibility: consumption of the interface -/

/-- **`R` consumes the interface `C`**: every ray of a site colour at a site of `C` has a
partner in `R`, for the site colours. -/
def Consumes (R : RawConstellation signature) (C : StableSite → Prop) : Prop :=
  ∀ {i : Nat} (r : IndexedRay R i), HasSelectedColour selectStable r.value →
    (∃ ℓ, C ℓ ∧ stableLocations.At ℓ r.value) →
      ∃ (k : Nat) (s : IndexedRay R k), Dual selectStable r.value s.value

/-- **A constellation with no link and a ray at the interface does not consume it**, such as
#309's member `[+s₀(X)]` beside `∅`. -/
theorem not_consumes_of_unlinked {R : RawConstellation signature} {C : StableSite → Prop}
    (h : DependencyEdge R selectStable → False) {i : Nat} (r : IndexedRay R i)
    (hr : HasSelectedColour selectStable r.value) (hat : ∃ ℓ, C ℓ ∧ stableLocations.At ℓ r.value) :
    ¬ Consumes R C := fun hc =>
  let ⟨_, s, hd⟩ := hc r hr hat
  h ⟨_, _, r, s, hd⟩

/-! ## Nothing is left at the interface -/

section Consumption

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Under consumption the execution is located at the residual sites**: for `R` located at
`L ∪ C`, with one variable in every ray, consuming `C`, every ray of a site colour of `Ex(R)` is
at a site of `L`. A star of `Ex(R)` is a variant of the star of the free rays of a class
presented on `R`; a free ray of a saturated class has no partner, so it is not at `C`. -/
theorem locatedAt_executionRaw_of_consumes {R : RawConstellation signature}
    {L C : StableSite → Prop} (hU : R.OneVariable)
    (hloc : stableLocations.LocatedAt (sitesUnion L C) selectStable R) (hcons : Consumes R C) :
    stableLocations.LocatedAt L selectStable (rayInjectiveExecutionRaw hMGU R selectStable) := by
  intro j r hr
  let o : (rayInjectiveExecutionRaw hMGU R selectStable).Occurrence := ⟨j, by rw [r.found]; rfl⟩
  let D := (rayInjectiveExecutionRaw_occurrences hMGU).forward o
  have hstar : (rayInjectiveExecutionRaw hMGU R selectStable).starAt o = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  have hq : (Quotient.mk _ (⟨r.count, r.star⟩ : RawStar signature) :
      UnorderedAlphaStar signature) = Quotient.mk _ (presentedDiagramOver D.onRaw).freeRayStar := by
    rw [← hstar]
    exact (rayInjectiveExecutionRaw_starAt hMGU o).trans
      (rayInjectiveExecution_oneVariable_onRaw hMGU hU
        (RawConstellation.RenamingLinked.equalLinked hU hloc.renamingLinked) D)
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  let p := (presentedDiagramOver D.onRaw).freePortOrder.forward (π.forward r.index)
  obtain ⟨r', hr'⟩ := (presentedDiagramOver D.onRaw).rawRayAtAvailablePort p.val p.property.1
  have he : Term.rename ρ.forward r.value = r'.value :=
    (hρ r.index).trans ((presentedDiagramOver D.onRaw).freeRayValue_eq p r' hr')
  have hsel : HasSelectedColour selectStable r'.value := by
    rw [← he, hasSelectedColour_rename]
    exact hr
  obtain ⟨ℓ, hℓ, hat⟩ := hloc r' hsel
  rcases hℓ with hL | hC
  · exact ⟨ℓ, hL, Locations.At.of_rename ρ (by rw [he]; exact hat)⟩
  · obtain ⟨k, s, hd⟩ := hcons r' hsel ⟨ℓ, hC, hat⟩
    exact ((rayInjectiveSaturated_iff_freePort_not_linkable _ D.onRaw_rayInjective).mp
      D.onRaw_saturated p.val p.property ⟨true, ⟨_, k, r', s, hd⟩, rfl, hr'⟩).elim

private theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | a :: l, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

/-- **The execution of a constellation with finitely many classes has finite support**: its
stars are indexed by the codes of the classes. -/
theorem supportBelow_executionRaw {R : RawConstellation signature} {S : Bool → Nat → Prop}
    (h : R.FiniteClasses S) : ∃ N, (rayInjectiveExecutionRaw hMGU R S).SupportBelow N := by
  obtain ⟨L₀, hL₀⟩ := h
  refine ⟨(L₀.map fun d => d.val.val.natCode).foldr max 0 + 1, fun k hk => ?_⟩
  have hex : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S,
      d.val.val.natCode = k := by
    unfold rayInjectiveExecutionRaw RawConstellation.ofFamily at hk
    split at hk
    · assumption
    · exact absurd hk (by simp)
  obtain ⟨d, rfl⟩ := hex
  exact Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem (hL₀ d)))

/-- **Observation is the identity: under consumption the execution lies in the linear universe
at the residual sites**, `𝒰_L`, for `R` in the linear base at `L ∪ C` with one variable in every
ray. It has finite support, no link for the site colours, so at most one partner and finitely
many classes, and it is located at `L`. No ray is erased. -/
theorem linearAt_executionRaw_of_consumes {R : RawConstellation signature}
    {L C : StableSite → Prop} (hU : R.OneVariable)
    (hR : stableLocations.LinearAt selectStable (sitesUnion L C) R) (hcons : Consumes R C) :
    stableLocations.LinearAt selectStable L (rayInjectiveExecutionRaw hMGU R selectStable) := by
  have hnoedge := rayInjectiveExecutionRaw_no_dependencyEdge hMGU R selectStable
  have hlocEx : stableLocations.LocatedAt L selectStable
      (rayInjectiveExecutionRaw hMGU R selectStable) :=
    locatedAt_executionRaw_of_consumes hMGU hU hR.2 hcons
  obtain ⟨N, hN⟩ := supportBelow_executionRaw hMGU hR.1.2.2
  have hone : (rayInjectiveExecutionRaw hMGU R selectStable).AtMostOnePartner selectStable :=
    fun r s _ hs _ => (hnoedge ⟨_, _, r, s, hs⟩).elim
  exact ⟨⟨⟨N, hN⟩, hone, (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    hN hone hlocEx.renamingLinked).mpr fun t _ _ => (hnoedge t.link).elim⟩, hlocEx⟩

/-- **Admissibility of a composite** `P ⊎ K ⊎ Q` along the interface `C`, with residual sites
`L`: the composite is in the linear base at `L ∪ C`, and consumes `C`. -/
def Admissible (L C : StableSite → Prop) (P K Q : RawConstellation signature) : Prop :=
  stableLocations.LinearAt selectStable (sitesUnion L C) (compose P K Q) ∧
    Consumes (compose P K Q) C

/-- **The partial composition is located at the residual sites, with nothing erased**: an
admissible composite whose rays have one variable executes into `𝒰_L`, the residual linear
universe. Not membership of a sequent interpretation `⟦⊢ Γ, Δ⟧_Ω`, and not a cut rule. -/
theorem composition_linearAt {L C : StableSite → Prop} {P K Q : RawConstellation signature}
    (hU : (compose P K Q).OneVariable) (h : Admissible L C P K Q) :
    stableLocations.LinearAt selectStable L
      (rayInjectiveExecutionRaw hMGU (compose P K Q) selectStable) :=
  linearAt_executionRaw_of_consumes hMGU hU h.1 h.2

/-- **Membership of an indexed behaviour does not see presentations**, over any base. -/
theorem IndexedBehaviour.carrier_of_presentationEquiv {U : PreBehaviour signature}
    (hU : PreBehaviour.BaseUniverse selectStable U) (A : IndexedBehaviour U)
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') (h : A.carrier Φ) :
    A.carrier Φ' := by
  have hu : ∀ {L : StableSite → Prop} {X Y : RawConstellation signature},
      X.PresentationEquiv Y → stableLocations.UniverseAt selectStable U L X →
        stableLocations.UniverseAt selectStable U L Y :=
    fun e hx => ⟨(hU.congr e).mp hx.1, Locations.LocatedAt.of_presentationEquiv e hx.2⟩
  obtain ⟨T, -, hA⟩ := A.isBehaviour
  rw [hA] at h ⊢
  exact ⟨hu e h.1, fun Ψ hΨ =>
    hu ((RawConstellation.PresentationEquiv.refl Ψ).disjointUnion e) (h.2 Ψ hΨ)⟩

end Consumption

/-! ## The ax/cut step at the stable sites -/

/-- **The interface colours** of a cut between the sites `b` and `c`. -/
def interfaceColours (b c : StableSite) : Bool → Nat → Prop :=
  fun _ f => f = b.colour ∨ f = c.colour

theorem opClosed_interfaceColours (b c : StableSite) : OpClosed (interfaceColours b c) :=
  fun _ _ h => h

/-- The sites of an ax/cut step: the cut joins `b ≠ c`, and the outer ends `a` and `d` are
neither. -/
structure StableTripleSites (a b c d : StableSite) : Prop where
  bc : b ≠ c
  ab : a ≠ b
  ac : a ≠ c
  db : d ≠ b
  dc : d ≠ c

section StableTriple

variable (a b c d : StableSite)

/-- The rays of the composite, by star and position: `[+a(X), +b(X)]`, `[−b(X), −c(X)]` and
`[+c(X), +d(X)]`. -/
def stableTripleRay : Nat → Nat → Term signature
  | 0, 0 => stableRay true a
  | 0, _ => stableRay true b
  | 1, 0 => stableRay false b
  | 1, _ => stableRay false c
  | _, 0 => stableRay true c
  | _, _ => stableRay true d

/-- The star of the composite at `i`. -/
def stableTripleStar (i : Nat) : RawStar signature :=
  binaryStar (stableTripleRay a b c d i 0) (stableTripleRay a b c d i 1)

/-- **The axiom–cut–axiom composite at the stable sites**: `[+a(X), +b(X)]`, the cut star
`[−b(X), −c(X)]` and `[+c(X), +d(X)]`, at `0`, `1` and `2`. -/
def stableTriple : RawConstellation signature :=
  RawConstellation.ofList [stableTripleStar a b c d 0, stableTripleStar a b c d 1,
    stableTripleStar a b c d 2]

/-- **Its contraction**, the axiom `[+a(X), +d(X)]`. -/
def stableContraction : RawStar signature := binaryStar (stableRay true a) (stableRay true d)

variable {a b c d}

theorem stableTriple_of_lt {i : Nat} (hi : i < 3) :
    stableTriple a b c d i = some (stableTripleStar a b c d i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

/-- The ray at a star and a position. -/
def stableTripleCanon (i m : Nat) (hi : i < 3) (hm : m < 2) :
    IndexedRay (stableTriple a b c d) i :=
  { count := 2, star := (stableTripleStar a b c d i).2, found := stableTriple_of_lt hi,
    index := ⟨m, hm⟩ }

/-- **Every ray of the composite is at a star below 3 and a position below 2.** -/
theorem stableTriple_ray_cases {i : Nat} (r : IndexedRay (stableTriple a b c d) i) :
    i < 3 ∧ r.index.val < 2 ∧ r.value = stableTripleRay a b c d i r.index.val := by
  have hi : i < 3 := by
    have := RawConstellation.ofList_isSome_iff.mp r.isSome
    simpa using this
  have hf := stableTriple_of_lt (a := a) (b := b) (c := c) (d := d) hi
  have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hf))
  have hm : r.index.val < 2 := by
    have := r.index.isLt
    omega
  refine ⟨hi, hm, ?_⟩
  rw [IndexedRay.value_of_binaryStar r hf]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h | h <;> simp [h, stableTripleRay]

private theorem colour_eq_iff {ℓ ℓ' : StableSite} : ℓ.colour = ℓ'.colour ↔ ℓ = ℓ' :=
  ⟨StableSite.colour_injective, fun h => h ▸ rfl⟩

private theorem interface_iff {ℓ : StableSite} {p : Bool} :
    interfaceColours b c p ℓ.colour ↔ ℓ = b ∨ ℓ = c := by
  unfold interfaceColours
  rw [colour_eq_iff, colour_eq_iff]

private theorem selectStable_colour {ℓ : StableSite} {p : Bool} : selectStable p ℓ.colour :=
  ⟨ℓ, rfl⟩

/-- **Two rays of the composite are linked for the interface colours exactly when they form one
of its two links** (#212's `TripleLink`). -/
theorem stableTriple_dual_iff (h : StableTripleSites a b c d) {i m j m' : Nat}
    (hi : i < 3) (hm : m < 2) (hj : j < 3) (hm' : m' < 2) :
    Dual (interfaceColours b c) (stableTripleRay a b c d i m) (stableTripleRay a b c d j m') ↔
      TripleLink i m j m' := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm₁ : m = 0 ∨ m = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hm₂ : m' = 0 ∨ m' = 1 := by omega
  have := h.bc
  have := h.ab
  have := h.ac
  have := h.db
  have := h.dc
  have := h.bc.symm
  have := h.ab.symm
  have := h.ac.symm
  have := h.db.symm
  have := h.dc.symm
  rcases hi' with rfl | rfl | rfl <;> rcases hm₁ with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
    simp_all [stableTripleRay, dual_stableRay_iff, interface_iff, TripleLink]

/-- **The same for all the site colours**: the outer ends have no partner. -/
theorem stableTriple_dual_stable_iff (h : StableTripleSites a b c d) {i m j m' : Nat}
    (hi : i < 3) (hm : m < 2) (hj : j < 3) (hm' : m' < 2) :
    Dual selectStable (stableTripleRay a b c d i m) (stableTripleRay a b c d j m') ↔
      TripleLink i m j m' := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm₁ : m = 0 ∨ m = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hm₂ : m' = 0 ∨ m' = 1 := by omega
  have := h.bc
  have := h.ab
  have := h.ac
  have := h.db
  have := h.dc
  have := h.bc.symm
  have := h.ab.symm
  have := h.ac.symm
  have := h.db.symm
  have := h.dc.symm
  rcases hi' with rfl | rfl | rfl <;> rcases hm₁ with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
    simp_all [stableTripleRay, dual_stableRay_iff, selectStable_colour, TripleLink]

/-- Linked rays of the composite form a link. -/
theorem stableTriple_link_of_dual (h : StableTripleSites a b c d) {i j : Nat}
    {r : IndexedRay (stableTriple a b c d) i} {s : IndexedRay (stableTriple a b c d) j}
    (hd : Dual (interfaceColours b c) r.value s.value) : TripleLink i r.index.val j s.index.val := by
  obtain ⟨hi, hm, hrv⟩ := stableTriple_ray_cases r
  obtain ⟨hj, hm', hsv⟩ := stableTriple_ray_cases s
  rw [hrv, hsv] at hd
  exact (stableTriple_dual_iff h hi hm hj hm').mp hd

/-- **The interface colours and all the site colours select the same links of the composite.** -/
theorem stableTriple_sameLinks (h : StableTripleSites a b c d) :
    (stableTriple a b c d).SameLinks selectStable (interfaceColours b c) := by
  intro i j r s
  obtain ⟨hi, hm, hrv⟩ := stableTriple_ray_cases r
  obtain ⟨hj, hm', hsv⟩ := stableTriple_ray_cases s
  rw [hrv, hsv, stableTriple_dual_iff h hi hm hj hm', stableTriple_dual_stable_iff h hi hm hj hm']

private theorem stableRay_oneVariable (p : Bool) (ℓ : StableSite) :
    (stableRay p ℓ).HasVar 0 ∧ ∀ z, (stableRay p ℓ).HasVar z → z = 0 := by
  have hpos : 0 < (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity := by
    rw [show (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity =
      signature.arity ℓ.colour from rfl, arity_of_colourable ℓ.colour_colourable]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- **Every ray of the composite has the variable `X`, and no other.** -/
theorem stableTriple_oneVariable : (stableTriple a b c d).OneVariable := by
  intro i r
  obtain ⟨hi, hm, hval⟩ := stableTriple_ray_cases r
  rw [hval]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h | h <;> rw [h] <;>
    simp only [stableTripleRay] <;> exact stableRay_oneVariable _ _

/-- **The composite is objective.** -/
theorem stableTriple_objective : (stableTriple a b c d).Objective := by
  intro i r
  obtain ⟨hi, hm, hval⟩ := stableTriple_ray_cases r
  rw [hval]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h | h <;> rw [h] <;>
    simp only [stableTripleRay] <;> exact objectiveRay_colouredBy plainTerm_X

/-- **Linked rays of the composite have one colour-erased term**, `b(X)` or `c(X)`. -/
theorem stableTriple_equalLinked (h : StableTripleSites a b c d) :
    (stableTriple a b c d).EqualLinked (interfaceColours b c) := by
  intro i j s s' hd
  have hl := stableTriple_link_of_dual h hd
  rw [(stableTriple_ray_cases s).2.2, (stableTriple_ray_cases s').2.2]
  rcases hl with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- **Bounded support**: the stars are at `0`, `1` and `2`. -/
theorem stableTriple_supportBelow : (stableTriple a b c d).SupportBelow 3 := by
  intro i hi
  have := RawConstellation.ofList_isSome_iff.mp hi
  simpa using this

/-- The outer ends have no interface colour. -/
private theorem not_interface_a (h : StableTripleSites a b c d) {p : Bool} :
    ¬ HasSelectedColour (interfaceColours b c) (stableRay p a) := by
  rintro (hs | ⟨_, hs⟩)
  · rcases interface_iff.mp hs with e | e
    · exact h.ab e
    · exact h.ac e
  · exact hs

private theorem not_interface_d (h : StableTripleSites a b c d) {p : Bool} :
    ¬ HasSelectedColour (interfaceColours b c) (stableRay p d) := by
  rintro (hs | ⟨_, hs⟩)
  · rcases interface_iff.mp hs with e | e
    · exact h.db e
    · exact h.dc e
  · exact hs

/-- **Every ray of the composite with an interface colour has one partner.** -/
theorem stableTriple_uniquePartners (h : StableTripleSites a b c d) :
    (stableTriple a b c d).UniquePartners (interfaceColours b c) := by
  intro i r hsel
  obtain ⟨hi, hm, hval⟩ := stableTriple_ray_cases r
  have hex : ∃ j m', j < 3 ∧ m' < 2 ∧ TripleLink i r.index.val j m' := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hm₁ with h' | h'
    · rw [hval, h'] at hsel
      exact absurd hsel (not_interface_a h)
    · exact ⟨1, 0, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨2, 0, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨1, 1, by decide, by decide, by unfold TripleLink; omega⟩
    · rw [hval, h'] at hsel
      exact absurd hsel (not_interface_d h)
  obtain ⟨j, m', hj, hm', hl⟩ := hex
  refine ⟨j, stableTripleCanon j m' hj hm', ?_, fun j' s' hd' => ?_⟩
  · rw [hval, (stableTriple_ray_cases (stableTripleCanon j m' hj hm')).2.2]
    exact (stableTriple_dual_iff h hi hm hj hm').mpr hl
  · have hl' := stableTriple_link_of_dual h hd'
    change j' = j ∧ s'.index.val = m'
    unfold TripleLink at hl hl'
    omega

/-- The two axioms of the composite have one ray with an interface colour each. -/
theorem stableTriple_atMostOneSelected (h : StableTripleSites a b c d) {i : Nat}
    (hi : i = 0 ∨ i = 2) :
    (stableTriple a b c d).AtMostOneSelected (interfaceColours b c) i := by
  intro r s hr hs
  obtain ⟨-, hm, hrv⟩ := stableTriple_ray_cases r
  obtain ⟨-, hm', hsv⟩ := stableTriple_ray_cases s
  rw [hrv] at hr
  rw [hsv] at hs
  have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
  have hm₂ : s.index.val = 0 ∨ s.index.val = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hm₁ with h₁ | h₁ <;> rcases hm₂ with h₂ | h₂ <;>
    rw [h₁, h₂] <;> rw [h₁] at hr <;> rw [h₂] at hs
  all_goals first
    | rfl
    | exact absurd hr (not_interface_a h)
    | exact absurd hs (not_interface_a h)
    | exact absurd hr (not_interface_d h)
    | exact absurd hs (not_interface_d h)

/-- **The composite's dependency graph for the interface colours is acyclic.** -/
theorem stableTriple_acyclic (h : StableTripleSites a b c d) :
    DependencyAcyclic (stableTriple a b c d) (interfaceColours b c) :=
  RawConstellation.UniquePartners.dependencyAcyclic (stableTriple_uniquePartners h) fun e => by
    have hl := stableTriple_link_of_dual h e.dual
    unfold TripleLink at hl
    rcases hl with ⟨h', -, -, -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ | ⟨h', -, -, -⟩
    · exact .inl (stableTriple_atMostOneSelected h (.inl h'))
    · exact .inr (stableTriple_atMostOneSelected h (.inl h'))
    · exact .inr (stableTriple_atMostOneSelected h (.inr h'))
    · exact .inl (stableTriple_atMostOneSelected h (.inr h'))

theorem stableTriple_zero : (stableTriple a b c d 0).isSome := rfl

theorem stableTriple_linked_zero_one :
    (stableTriple a b c d).Linked (interfaceColours b c) 0 1 :=
  ⟨stableTripleCanon 0 1 (by decide) (by decide), stableTripleCanon 1 0 (by decide) (by decide),
    show Dual (interfaceColours b c) (stableRay true b) (stableRay false b) from
      dual_stableRay_iff.mpr ⟨Or.inl rfl, Or.inl rfl, rfl, rfl⟩⟩

theorem stableTriple_linked_one_two :
    (stableTriple a b c d).Linked (interfaceColours b c) 1 2 :=
  ⟨stableTripleCanon 1 1 (by decide) (by decide), stableTripleCanon 2 0 (by decide) (by decide),
    show Dual (interfaceColours b c) (stableRay false c) (stableRay true c) from
      dual_stableRay_iff.mpr ⟨Or.inr rfl, Or.inr rfl, rfl, rfl⟩⟩

/-- **The first axiom reaches every star of the composite.** -/
theorem stableTriple_reach {j : Nat} (hj : j < 3) :
    (stableTriple a b c d).LinkReach (interfaceColours b c) 0 j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact .refl
  · exact RawConstellation.LinkReach.refl.tail stableTriple_linked_zero_one
  · exact (RawConstellation.LinkReach.refl.tail stableTriple_linked_zero_one).tail
      stableTriple_linked_one_two

variable (h : StableTripleSites a b c d)

/-- **The composite is in the linear base at its four sites**: finite support, at most one
partner for each ray, finitely many classes (its interface links form one tree), located at
`{a, d} ∪ {b, c}`. -/
theorem stableTriple_linearAt (h : StableTripleSites a b c d) :
    stableLocations.LinearAt selectStable
      (sitesUnion (fun ℓ => ℓ = a ∨ ℓ = d) (fun ℓ => ℓ = b ∨ ℓ = c)) (stableTriple a b c d) := by
  refine ⟨⟨⟨3, stableTriple_supportBelow⟩, ?_, ?_⟩, ?_⟩
  · intro i j j' r s s' hs hs'
    obtain ⟨hi, hm, hrv⟩ := stableTriple_ray_cases r
    obtain ⟨hj, hmj, hsv⟩ := stableTriple_ray_cases s
    obtain ⟨hj', hmj', hsv'⟩ := stableTriple_ray_cases s'
    rw [hrv, hsv, stableTriple_dual_stable_iff h hi hm hj hmj] at hs
    rw [hrv, hsv', stableTriple_dual_stable_iff h hi hm hj' hmj'] at hs'
    unfold TripleLink at hs hs'
    omega
  · obtain ⟨L₀, hL₀⟩ := RawConstellation.finiteClasses_of_dependencyAcyclic
      stableTriple_supportBelow (stableTriple_uniquePartners h)
      (RawConstellation.EqualLinked.renamingLinked (stableTriple_equalLinked h))
      (stableTriple_acyclic h)
    let e := RayInjectiveCorrectSaturatedDiagram.reselectBijection (stableTriple_sameLinks h)
    exact ⟨L₀.map e.backward, fun d => by
      rw [← e.leftInv d]
      exact List.mem_map_of_mem (hL₀ _)⟩
  · intro i r _
    obtain ⟨hi, hm, hrv⟩ := stableTriple_ray_cases r
    rw [hrv]
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hm' with e | e <;> rw [e] <;>
      simp only [stableTripleRay]
    · exact ⟨a, Or.inl (Or.inl rfl), stableRay_at _ _⟩
    · exact ⟨b, Or.inr (Or.inl rfl), stableRay_at _ _⟩
    · exact ⟨b, Or.inr (Or.inl rfl), stableRay_at _ _⟩
    · exact ⟨c, Or.inr (Or.inr rfl), stableRay_at _ _⟩
    · exact ⟨c, Or.inr (Or.inr rfl), stableRay_at _ _⟩
    · exact ⟨d, Or.inl (Or.inr rfl), stableRay_at _ _⟩

private theorem site_of_at {p : Bool} {ℓ ℓ' : StableSite}
    (hat : stableLocations.At ℓ' (stableRay p ℓ)) : ℓ' = ℓ :=
  stableLocations_colourSeparated hat (stableRay_at p ℓ) (f := ℓ.colour) rfl rfl

/-- **The composite consumes its interface `{b, c}`**: each of its four rays there has its
partner. -/
theorem stableTriple_consumes (h : StableTripleSites a b c d) :
    Consumes (stableTriple a b c d) (fun ℓ => ℓ = b ∨ ℓ = c) := by
  intro i r _ hat
  obtain ⟨ℓ, hℓ, hat⟩ := hat
  obtain ⟨hi, hm, hrv⟩ := stableTriple_ray_cases r
  have hex : ∃ j m', j < 3 ∧ m' < 2 ∧ TripleLink i r.index.val j m' := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hm₁ with h' | h'
    · rw [hrv, h'] at hat
      obtain rfl := site_of_at hat
      rcases hℓ with e | e
      · exact absurd e h.ab
      · exact absurd e h.ac
    · exact ⟨1, 0, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨2, 0, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨1, 1, by decide, by decide, by unfold TripleLink; omega⟩
    · rw [hrv, h'] at hat
      obtain rfl := site_of_at hat
      rcases hℓ with e | e
      · exact absurd e h.db
      · exact absurd e h.dc
  obtain ⟨j, m', hj, hm', hl⟩ := hex
  refine ⟨j, stableTripleCanon j m' hj hm', ?_⟩
  rw [hrv, (stableTriple_ray_cases (stableTripleCanon j m' hj hm')).2.2]
  exact (stableTriple_dual_stable_iff h hi hm hj hm').mpr hl

/-- The diagram of the composite's one component. -/
noncomputable abbrev stableTripleDiagram :
    DiagramOver (quotientOfRaw (stableTriple a b c d)) (interfaceColours b c) :=
  presentedDiagramOver ((stableTriple a b c d).componentDiagram 3 0 stableTriple_supportBelow
    (stableTriple_uniquePartners h) stableTriple_zero)

theorem stableTriple_zero_mem :
    0 ∈ (stableTriple a b c d).component (interfaceColours b c) 3 0 :=
  RawConstellation.self_mem_component stableTriple_supportBelow stableTriple_zero

theorem stableTriple_two_mem :
    2 ∈ (stableTriple a b c d).component (interfaceColours b c) 3 0 :=
  RawConstellation.mem_component_of_linked stableTriple_supportBelow
    (RawConstellation.mem_component_of_linked stableTriple_supportBelow stableTriple_zero_mem
      stableTriple_linked_zero_one) stableTriple_linked_one_two

/-- The vertices of the two axioms. -/
noncomputable abbrev stableTripleV0 :
    Fin ((stableTriple a b c d).component (interfaceColours b c) 3 0).length :=
  (stableTriple a b c d).componentVertex 3 0 stableTriple_zero_mem

noncomputable abbrev stableTripleV2 :
    Fin ((stableTriple a b c d).component (interfaceColours b c) 3 0).length :=
  (stableTriple a b c d).componentVertex 3 0 stableTriple_two_mem

theorem stableTripleV0_label :
    (stableTripleDiagram h).diagram.presentation.map.vertex stableTripleV0 = 0 :=
  RawConstellation.componentVertex_label stableTriple_zero_mem

theorem stableTripleV2_label :
    (stableTripleDiagram h).diagram.presentation.map.vertex stableTripleV2 = 2 :=
  RawConstellation.componentVertex_label stableTriple_two_mem

theorem stableTripleV0_ne_stableTripleV2 :
    (stableTripleV0 : Fin ((stableTriple a b c d).component (interfaceColours b c) 3 0).length) ≠
      stableTripleV2 := by
  intro e
  have h₀ := RawConstellation.componentVertex_label
    (stableTriple_zero_mem (a := a) (b := b) (c := c) (d := d))
  have h₂ := RawConstellation.componentVertex_label
    (stableTriple_two_mem (a := a) (b := b) (c := c) (d := d))
  have h' := congrArg
    (fun v : Fin ((stableTriple a b c d).component (interfaceColours b c) 3 0).length =>
      ((stableTriple a b c d).component (interfaceColours b c) 3 0)[v]) e
  exact absurd (h₀.symm.trans (h'.trans h₂)) (by decide)

include h in
theorem eq_stableTripleV0
    {v : Fin ((stableTriple a b c d).component (interfaceColours b c) 3 0).length}
    (hv : (stableTripleDiagram h).diagram.presentation.map.vertex v = 0) : v = stableTripleV0 :=
  RawConstellation.component_vertex_inj (hv.trans (stableTripleV0_label h).symm)

include h in
theorem eq_stableTripleV2
    {v : Fin ((stableTriple a b c d).component (interfaceColours b c) 3 0).length}
    (hv : (stableTripleDiagram h).diagram.presentation.map.vertex v = 2) : v = stableTripleV2 :=
  RawConstellation.component_vertex_inj (hv.trans (stableTripleV2_label h).symm)

omit h in
/-- The rays of the composite without an interface colour are `+a(X)` and `+d(X)`. -/
private theorem stableTriple_unselected {i : Nat} (r : IndexedRay (stableTriple a b c d) i)
    (hn : ¬ HasSelectedColour (interfaceColours b c) r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 2 ∧ r.index.val = 1) := by
  obtain ⟨hi, hm, hval⟩ := stableTriple_ray_cases r
  rw [hval] at hn
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h' | h' <;> rw [h'] at hn
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl (Or.inl rfl)) hn
  · exact absurd (Or.inl (Or.inl rfl)) hn
  · exact absurd (Or.inl (Or.inr rfl)) hn
  · exact absurd (Or.inl (Or.inr rfl)) hn
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the composite's diagram is free exactly when it is `+a(X)` or `+d(X)`.** -/
theorem stableTriple_freePort_iff (p : RayPort (stableTripleDiagram h).graph) :
    FreePort (stableTripleDiagram h) p ↔
      (p.vertex = stableTripleV0 ∧ p.position = 0) ∨
        (p.vertex = stableTripleV2 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (stableTripleDiagram h).rawRayAtAvailablePort p hp.1
    have hsel := (RawConstellation.componentDiagram_freePort_iff stableTriple_supportBelow
      (stableTriple_uniquePartners h) stableTriple_zero p r hr).mp hp
    rcases stableTriple_unselected r hsel with ⟨hi, hm⟩ | ⟨hi, hm⟩
    · exact .inl ⟨eq_stableTripleV0 h hi, hr ▸ hm⟩
    · exact .inr ⟨eq_stableTripleV2 h hi, hr ▸ hm⟩
  · rintro (⟨hvx, hpos⟩ | ⟨hvx, hpos⟩)
    · obtain ⟨w, m⟩ := p
      change w = stableTripleV0 at hvx
      change m = 0 at hpos
      subst hvx hpos
      exact (RawConstellation.componentDiagram_freePort_iff stableTriple_supportBelow
        (stableTriple_uniquePartners h) stableTriple_zero ⟨stableTripleV0, 0⟩
        ((stableTripleCanon 0 0 (by decide) (by decide)).castOcc
          (stableTripleV0_label h).symm) rfl).mpr (not_interface_a h)
    · obtain ⟨w, m⟩ := p
      change w = stableTripleV2 at hvx
      change m = 1 at hpos
      subst hvx hpos
      exact (RawConstellation.componentDiagram_freePort_iff stableTriple_supportBelow
        (stableTriple_uniquePartners h) stableTriple_zero ⟨stableTripleV2, 1⟩
        ((stableTripleCanon 2 1 (by decide) (by decide)).castOcc
          (stableTripleV2_label h).symm) rfl).mpr (not_interface_d h)

/-- The free port `+a(X)`. -/
noncomputable def stableTriplePortA :
    {p : RayPort (stableTripleDiagram h).graph // FreePort (stableTripleDiagram h) p} :=
  ⟨⟨stableTripleV0, 0⟩, (stableTriple_freePort_iff h _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `+d(X)`. -/
noncomputable def stableTriplePortD :
    {p : RayPort (stableTripleDiagram h).graph // FreePort (stableTripleDiagram h) p} :=
  ⟨⟨stableTripleV2, 1⟩, (stableTriple_freePort_iff h _).mpr (.inr ⟨rfl, rfl⟩)⟩

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

open Classical in
/-- The free ports of the composite's diagram, `+a(X)` first. -/
noncomputable def stableTripleOrder :
    IndexBijection (Fin 2)
      {p : RayPort (stableTripleDiagram h).graph // FreePort (stableTripleDiagram h) p} where
  forward j := if j.val = 0 then stableTriplePortA h else stableTriplePortD h
  backward p := if p.val.vertex = stableTripleV0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm stableTripleV0_ne_stableTripleV2)
  rightInv p := by
    rcases (stableTriple_freePort_iff h p.val).mp p.property with ⟨hvx, hpos⟩ | ⟨hvx, hpos⟩
    · have hb : (if p.val.vertex = stableTripleV0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hvx h
      show (if (if p.val.vertex = stableTripleV0 then (0 : Fin 2) else 1).val = 0 then
        stableTriplePortA h else stableTriplePortD h) = p
      rw [hb]
      obtain ⟨⟨w, m⟩, hp⟩ := p
      change w = stableTripleV0 at hvx
      change m = 0 at hpos
      subst hvx hpos
      rfl
    · have hne : p.val.vertex ≠ stableTripleV0 := hvx ▸ Ne.symm stableTripleV0_ne_stableTripleV2
      have hb : (if p.val.vertex = stableTripleV0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = stableTripleV0 then (0 : Fin 2) else 1).val = 0 then
        stableTriplePortA h else stableTriplePortD h) = p
      rw [hb]
      obtain ⟨⟨w, m⟩, hp⟩ := p
      change w = stableTripleV2 at hvx
      change m = 1 at hpos
      subst hvx hpos
      rfl

/-- **The class of the composite's component.** -/
noncomputable abbrev stableTripleClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (stableTriple a b c d))
      (interfaceColours b c) :=
  (stableTriple a b c d).componentClass stableTriple_supportBelow (stableTriple_uniquePartners h)
    (RawConstellation.EqualLinked.renamingLinked (stableTriple_equalLinked h)) ⟨0, stableTriple_zero⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entry of the composite's class is its contraction `[+a(X), +d(X)]`.** -/
theorem stableTriple_entry :
    rayInjectiveExecution hMGU (stableTripleClass h) =
      Quotient.mk _ (stableContraction a d) := by
  refine rayInjectiveExecution_oneVariable_eq hMGU (stableTripleDiagram h) rfl
    stableTriple_oneVariable (stableTriple_equalLinked h) (stableContraction a d).2
    (stableTripleOrder h) fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · exact (stableTripleDiagram h).freeRayValue_eq (stableTriplePortA h)
      ((stableTripleCanon 0 0 (by decide) (by decide)).castOcc (stableTripleV0_label h).symm) rfl
  · exact (stableTripleDiagram h).freeRayValue_eq (stableTriplePortD h)
      ((stableTripleCanon 2 1 (by decide) (by decide)).castOcc (stableTripleV2_label h).symm) rfl

include h in
/-- **The ax/cut step at the stable sites**: executing the site colours on
`[+a(X), +b(X)] + [−b(X), −c(X)] + [+c(X), +d(X)]` gives the one axiom `[+a(X), +d(X)]`, up to
equivalence of presentations, multiplicities included. The interface colours select the same
links (`stableTriple_sameLinks`), and for them the composite is one tree component (#207's
census), whose entry is its two free rays (#209). -/
theorem stableTriple_execution :
    (rayInjectiveExecutionRaw hMGU (stableTriple a b c d) selectStable).PresentationEquivalent
      (RawConstellation.ofList [stableContraction a d]) := by
  have hc := rayInjectiveExecutionRaw_presentationEquivalent_components hMGU
    stableTriple_supportBelow (stableTriple_uniquePartners h)
    (RawConstellation.EqualLinked.renamingLinked (stableTriple_equalLinked h))
    (fun o => (stableTriple_acyclic h).treeComponent 3 o.val)
    (fun _ : Unit => (⟨0, stableTriple_zero⟩ : (stableTriple a b c d).Occurrence))
    (fun o => ⟨(), stableTriple_reach (stableTriple_supportBelow _ o.property)⟩)
    (fun _ _ _ => rfl) (code := fun _ => 0) (fun _ _ _ => rfl)
    (star := fun _ => stableContraction a d) (fun _ => (stableTriple_entry h hMGU).symm)
  rw [ofFamily_unit] at hc
  obtain ⟨e⟩ := hc
  exact ⟨(rayInjectiveExecutionRaw_reselect hMGU (stableTriple_sameLinks h)).trans e⟩

end StableTriple

end TranscendentalSyntax.MLL
