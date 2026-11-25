import Experiments.LocalisedStellar.StructuralNormalisation
import Experiments.LocalisedStellar.PendantStars
import Experiments.LocalisedStellar.AddressDependence
import Experiments.LocalisedStellar.UnsharedVehicle

/-!
# The localised stellar model: the raw cut is the wired cut, for all members

There are two cuts of members `f` of `⊢ A, Γ` and `g` of `⊢ A^⊥, Δ`, in the localised stellar model
((V0) in #58, C3), under the library's assumption on unification (`hMGU`):
- the *raw cut* is the frozen cut at one address, `frozenCut hMGU (formulaSites A w) f g`, of
  members that have `A` and `A^⊥` at `w`;
- the *wired cut*, `wiredCut hMGU A w x f g`, is that of members that have `A` at `w` and `A^⊥` at
  `x`: by definition the raw cut at `x` of `T f` with `g`, where `T f` is the raw cut
  `frozenCut hMGU (formulaSites A w) f (wiring A w x)` of `f` with a wiring.
`LocalisedStellar.UnitLaws` compares them up to presentation when one member is admissible at the
interface, and the address of the raw cut depends on which: when `f` is admissible at `A`, the wired
cut is the raw cut at `x` of `f`, relocated there, with `g` (`wiredCut_of_admissible_left`); when
`g` is admissible at `A^⊥`, it is the raw cut at `w` of `f` with `g`, relocated there
(`wiredCut_of_admissible_right`). This module is the general case, at both addresses, up to the
sites of plain rays. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**(R), raw is wired** (`wiredCut_same_frozenCut`). For all members, up to the sites of plain rays
(`PlainSiteEquivalent`, `~ps`), the wired cut of `f` and `g` is the raw cut at `x` of `f`, its entry
relocated from `w` to `x`, with `g`: inside a cut, a wire is a renaming. At the other address, it is
the raw cut at `w` of `f` with `g`, relocated from `x` to `w` (`wiredCut_same_frozenCut_right`). So
the raw cut of members at one address is their wired cut, with the second moved to any apart
address (`frozenCut_same_wiredCut`). The hypotheses are the membership of the two, apartness, and
`hMGU`; no admissibility. `~ps` forgets only the sites of plain rays: it keeps the plain rays, which
`~E` erases, and it is not an observational equivalence.

**The pendant lemma** (`frozenCut_structAt_left`, `frozenCut_structAt_right`), up to presentation:
the raw cut of members does not see the structural form (`structAt`) at the cut entry.

**The proof, and the facts of the model that it uses.**
1. `T f` is the structural form `structAt A w f`, relocated, as a presentation
   (`frozenCut_wiring_structural`, `LocalisedStellar.StructuralNormalisation`): every star of `f` is
   kept, its wrong-sign rays at the entry frozen, and one star is added for each missing leaf. It
   rests on the uniqueness of the member-sign ray at a leaf and its freedom from the rays of the
   other sign (`placed_memberSign_unique`, `placed_memberSign_free`, through `exists_covering`).
2. Freezing the wrong-sign rays before the cut changes nothing (`frozenCut_freezeBy`): they have no
   partner at the cut (`wrongSign_unlinked`). Not in their member (`placed_not_dual`); and not in
   the other, as one of the two rays would be negative at a leaf of a positive literal of its own
   formula (`placed_no_negativeRay_at_atom`).
3. The added stars are pendant stars of the cut (`addedPendants`): a leaf that the one member misses
   is covered by the other (`covered_of_missing`, from `coverage_cut`). And pendant stars contract
   to nothing new (`Pendants.frozenContraction_equivalent`, `LocalisedStellar.PendantStars`), in a
   solvable forest: here that of the structural form and `g` (`cut_solvableForest`), the structural
   form being a member (`structAt_mem`, from `cut_closure`).
4. The structural form commutes with relocation, up to the sites of plain rays
   (`structAt_relocate`, from the equivariance `frozenCut_relocate_sites` of the frozen cut). This
   is the only step that is not up to presentation.

**Not used** in (R) and in the pendant lemma: the coherence of two cuts (`two_cuts_coherent`), so no
associativity; admissibility; the unit law of admissible members (`frozenCut_wiring_equivalent`);
the unification of the member-sign pairs (`cut_unifiable`, `LocalisedStellar.CutLinks`).

**The laws of the raw cut** that follow.
- (a) The insertion (`frozenCut_insert_identity`): cutting `f` with the canonical identity and then
  with `g` is cutting `f`, relocated, with `g`, up to the sites of plain rays. It compares a residue
  at `w` with one at `x`, so it uses the equivariance (step 4). At one address nothing moves, and
  `N` at the cut entry does nothing inside the raw cut, up to presentation
  (`frozenCut_normAt_left`, `frozenCut_normAt_right`).
- (b) `N` respects the raw cut (`norm_frozenCut`), up to the sites of plain rays, as for the wired
  cut (`norm_wiredCut`), from which it follows by (R); and `N` at an entry that is not cut goes
  inside it (`normAt_frozenCut_left`, `normAt_frozenCut_right`). There the equivariance is used for
  the relocations of `N` too, and the coherence of two cuts for the locality.
- The raw cut of arrows is an arrow (`frozenCut_isArrow`), and it does not depend on its address, up
  to the sites of plain rays (`frozenCut_address`).

**Its limits** (the last section). Both negatives are needed.
- (R) fails up to presentation at the address `x` (`raw_wired_not_equivalent`). For `f = ∅`, a
  member of `⊢ Xᵢ^⊥` at `w` that is not admissible, and `g = [+x(X)]`, a member of `⊢ Xᵢ` at `x`
  that is admissible, the wired cut is the plain star `[w(X)]` and the raw cut at `x` the plain star
  `[x(X)]`: the ray that `f` does not answer is left over at the near end of the wire in the one, at
  the entry in the other. This does not contradict `wiredCut_of_admissible_right`, which the proof
  uses: with `g` admissible, the wired cut is the raw cut at `w`, here `[w(X)]`, and the witness
  shows only that the raw cut at `x` is not. When neither member is admissible, whether the two
  cuts agree up to presentation, at either address, is not formalised; `LocalisedStellar.UnitLaws`
  records by hand that they do not.
- (R) asks for two members (`raw_wired_not_same_empty`). For `∅`, a member of `⊢ Xᵢ^⊥` at `w`, and
  `∅`, not a member of `⊢ Xᵢ`, the wired cut has one star, the wire of the leaf that neither holds,
  and the raw cut has none, so even `~ps`, which keeps the star occurrences, fails. This is one
  non-member: it does not say that every non-member breaks the comparison. It marks where (R) uses
  collective coverage (`coverage_cut`), which needs two members, and why the clause "for any `g`"
  of the insertion for the wired cut (`insert_identity_ctx`) belongs to the wired form.

`hMGU` is an argument wherever a cut executes, and of the membership of the structural form
(`structAt_mem`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, and the contraction of solvable
  forests.
- Item 2 [H4]: located rays, relocated and frozen.
- Items 4–9 [H1–H4]: the members of formulas, placements and sequents, their coverage of a cut, and
  the closure of the frozen cut.
- Item 10: the polarised cut wiring and the canonical identity.
Item 3 (the selection) is the colours of the cut formulas' sites.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/RawCut.lean` and `Probe/RawCutExamples.lean`, of branch
`research/c3-v0-formula-associativity` at e950331 (the only branch that has them), are unchanged but
for these:
- the names of the library: `MovesPlacement` for `Moves`, `isNegativeRoute` for `litNeg`,
  `classSolution` for `solutionOf`, `relocate_wiring` for `relocate_cutWires`,
  `frozenContraction_congr` for `frozenContraction_equivalent`, and the others of the rename map;
  `placedApart_insert_fresh` for the probe's `placedApart_fresh`, a name that `main` has for
  another lemma;
- in the proofs, `main`'s forms of the probes' relocation and placement lemmas:
  `MovesPlacement.relocate_eq`, `MovesPlacement.relocate_self` and
  `MovesPlacement.relocate_comp_eq` (for `IsArrow.relocate_congr`, `IsArrow.relocate_self` and
  `relocate_fixed`, and `IsArrow.relocate_relocate` and `relocate_eq_of_moves`), `PlacedApart.perm`
  (for `placedApart_perm`, its permutation reversed), `PlainSiteEquivalent.wiredCut` (for
  `comp_congr`), `RawConstellation.rayRef_mapRays` and `RawConstellation.mapRays_disjointUnion`;
  `freezeRay_of_not_selected` for `freezeRay_plain`; and `mapRays_ofFamily`, its arguments
  implicit;
- `main`'s `cut_closure` and `cut_solvableForest`, which take the apartness of
  `(A, w) :: (Γ ++ Δ)` as one hypothesis where the probe's take three; the new
  `placedApart_cut_of_parts` gives it from the three;
- the probe's `wiredCut_eq` is the definition of `wiredCut`, and is not ported;
- `RawCutExamples`' two negatives are here, beside the positive (the last section); its example of
  concurrent games (`posPair_raw_wired`) stays research.

Supporting lemmas, from probes that the earlier packages promoted but did not port these from, are
here:
- `relocate_back`, and `exists_movesPlacement_apart`, the probe's `exists_moves`, proved through
  `main`'s `exists_movesPlacement` (`Probe/AdmissibleCategory.lean`);
- `SolvableForest.of_equivalent` (`Probe/FrozenCutCoherence.lean`);
- `contracted_linkCorrespondence`, the probe's `contracted_across`: `main` has its case of a
  constellation and its image under a map of the rays (`contracted_mapRays`), and step 2 compares
  the cut with the cut of the member with its wrong-sign rays frozen, which is not such an image;
  `freezeRay_siteRay_of_not`, `freeze_wire` and `frozenContraction_of_unlinked`
  (`Probe/FrozenCutRelocation.lean`);
- `TestSide.not_dual`, the probe's `testSide_not_dual`, which `main` states through `LinksAt`
  (`TestSide.linksAt`), and `placed_not_dual` (`Probe/TwoCutsClosure.lean`);
- `not_empty_placed_atom` (`Probe/ResidualStarDeletion.lean`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Supporting lemmas -/

section Support

/-- **An apart placement can be moved onto any other one of the same formulas.** -/
theorem exists_movesPlacement_apart {Θ Θ' : Placement} (h : Θ.map Prod.fst = Θ'.map Prod.fst)
    (hΘ : PlacedApart Θ) (hΘ' : PlacedApart Θ') : ∃ ρ : SiteRelocation, MovesPlacement ρ Θ Θ' :=
  (exists_movesPlacement h hΘ hΘ' [] fun _ _ _ hc => absurd hc List.not_mem_nil).imp fun _ h => h.1

/-- **Back to the same placement is the same constellation.** -/
theorem relocate_back {Θ Θ₁ : Placement} {σ τ : SiteRelocation} (h : MovesPlacement σ Θ Θ₁)
    (h₁ : MovesPlacement τ Θ₁ Θ) {Φ : RawConstellation signature} (hΦ : Located (placedSites Θ) Φ) :
    τ.relocate (σ.relocate Φ) = Φ := by
  have hid : MovesPlacement (SiteRelocation.reindex (fun n => n) fun h => h) Θ Θ :=
    MovesPlacement.of_fixed fun _ _ _ => rfl
  rw [MovesPlacement.relocate_comp_eq h h₁ hid hΦ]
  exact MovesPlacement.relocate_self hid hΦ

/-- **The apartness of a cut's configuration from those of its parts**: of each premiss, and of the
two contexts. The converse is `placedApart_cut`. -/
theorem placedApart_cut_of_parts {A : Formula} {w : SequentVertex} {Γ Δ : Placement}
    (hΦ : PlacedApart ((A, w) :: Γ)) (hΨ : PlacedApart ((A.dual, w) :: Δ))
    (hap : PlacedApart (Γ ++ Δ)) : PlacedApart ((A, w) :: (Γ ++ Δ)) :=
  List.pairwise_cons.mpr ⟨fun d hd => (List.mem_append.mp hd).elim (hΦ.head d) (hΨ.head d), hap⟩

variable {σ : Signature} {R R' : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **A solvable forest is one in every presentation**, for some bound of the support. -/
theorem SolvableForest.of_equivalent (h : R.PresentationEquivalent R')
    (H : SolvableForest R B N) : ∃ M, SolvableForest R' B M := by
  obtain ⟨e⟩ := h
  obtain ⟨M, hM⟩ := RawConstellation.SupportBelow.exists_of_presentationEquiv e H.support
  obtain ⟨κ, hκ⟩ := H.solvable
  classical
  let κ' : Nat → Nat → Term σ := fun j =>
    if hj : (R' j).isSome then fun x =>
      κ (e.symm.occurrence.forward ⟨j, hj⟩).val ((e.symm.star ⟨j, hj⟩).permutation.forward x)
    else Term.var
  have key : ∀ {j : Nat} (s : IndexedRay R' j), Term.subst (κ' j) (Term.underlying s.value) =
      Term.subst (κ (e.symm.occurrence.forward s.occurrence).val)
        (Term.underlying (e.symm.ray s).value) := by
    intro j s
    have hj : κ' j = fun x => κ (e.symm.occurrence.forward s.occurrence).val
        ((e.symm.star s.occurrence).permutation.forward x) := by
      simp only [κ']
      rw [dite_eq_left (show (R' j).isSome from s.occurrence.property)]
      rfl
    rw [hj, e.symm.ray_value s, Term.underlying_rename, Term.subst_rename]
  refine ⟨M, hM, RawConstellation.AtMostOnePartner.of_presentationEquiv e H.partner,
    (DependencyAcyclic.presentationEquiv_iff e).mp H.acyclic, κ', fun s s' hd => ?_⟩
  rw [key s, key s']
  refine hκ (e.symm.ray s) (e.symm.ray s') ?_
  rw [e.symm.ray_value, e.symm.ray_value]
  exact dual_rename B _ _ _ _ hd

/-- **Contraction along a link-for-link correspondence.** Let `R` and `R'` correspond link for link
(#205), for the selections `B` and `B'`, and let `f` and `g` be maps of rays, `g` commuting with the
renamings of variables, such that on every ray of `R` with no partner `f`, after a plain
substitution, is `g`, after the same substitution, on the ray of `R'` at its position. Then the
contraction of `R'` mapped by `g` and that of `R` mapped by `f` are equivalent presentations.
Corresponding classes have the same principal solution (the links' equations have the same
solutions), and the free rays have no partner. -/
theorem contracted_linkCorrespondence (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ
    (Fin n))
    {R R' : RawConstellation σ} {B B' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' B B')
    {f g : Term σ → Term σ}
    (hg : ∀ (π : VariablePermutation) (t : Term σ),
      Term.rename π.forward (g t) = g (Term.rename π.forward t))
    (hfg : ∀ {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i), r.index.val = r'.index.val →
      (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual B r.value s.value) →
      ∀ α : Nat → Term σ, (∀ z, PlainTerm (α z)) →
        g (Term.subst α r'.value) = f (Term.subst α r.value)) :
    ((contracted hMGU R' B').mapRays g).PresentationEquivalent
      ((contracted hMGU R B).mapRays f) := by
  have key : ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
      ((contractedStar hMGU d).mapRays f).Variant
        ((contractedStar hMGU (d.across h)).mapRays g) := by
    intro d
    let δ' := presentedDiagramOver (d.onRaw.across h)
    let m := d.onRaw.acrossMap h
    let u' : δ'.PrincipalProblemSolution := m.principalProblemSolution
      (PresentedDiagram.across_satisfied_iff (h := h)) (classSolution hMGU d)
    let P : (d.across h).Presentation := ⟨δ', rfl, u'⟩
    let Q : (d.across h).Presentation := ⟨presentedDiagramOver (d.across h).onRaw,
      (d.across h).onRaw_class, classSolution hMGU (d.across h)⟩
    have e₁ : (outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).Variant
        (contractedStar hMGU (d.across h)) := Quotient.exact (P.outputStar_eq Q)
    have e₂ : ((contractedStar hMGU d).mapRays f).Variant
        ((outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).mapRays g) := by
      refine ⟨(presentedDiagramOver d.onRaw).freePortOrder.trans
        (m.freePortBijection.symm.trans δ'.freePortOrder.symm),
        VariablePermutation.identity, fun q => ?_⟩
      -- the free port, its ray in `R`, and that ray's counterpart in `R'`
      let p := freePortAt d q
      let p' : {p // FreePort δ' p} := m.freePortBijection.backward p
      obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort p.val p.property.1
      have hv : (presentedDiagramOver d.onRaw).freeRayValue p = r.value :=
        (presentedDiagramOver d.onRaw).freeRayValue_eq p r hr
      have hv' : δ'.freeRayValue p' = (r.across h.shape).value :=
        δ'.freeRayValue_eq p' (r.across h.shape) hr
      have hno : ∀ (j : Nat) (s : IndexedRay R j), ¬ Dual B r.value s.value := fun j s hd =>
        not_dual_freeRayRef d q (rayRef_freeRayRef d q) (b := (j, s.index.val)) s.rayRef_eq
          (by rw [show (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) = r.value from
              hv]
              exact hd)
      have hL : ((contractedStar hMGU d).mapRays f).2 q =
          f (Term.subst (vertexSubst hMGU d p.val.vertex) r.value) := by
        show f ((contractedStar hMGU d).2 q) = _
        rw [contractedStar_ray hMGU d q, show (presentedDiagramOver d.onRaw).freeRayValue
          (freePortAt d q) = r.value from hv]
      have hR : ((outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).mapRays g).2
          (δ'.freePortOrder.backward p') =
          g (Term.subst (vertexSubst hMGU d p.val.vertex) (r.across h.shape).value) := by
        have h₁ : (u'.actualisation (δ'.freePortOrder.forward
            (δ'.freePortOrder.backward p'))).toSource (ScopeCode.forFin _) =
            (u'.actualisation p').toSource (ScopeCode.forFin _) :=
          congrArg (fun x => (u'.actualisation x).toSource (ScopeCode.forFin _))
            (δ'.freePortOrder.rightInv p')
        have h₂ : (u'.actualisation p').toSource (ScopeCode.forFin _) =
            Term.subst (vertexSubst hMGU d p.val.vertex) (δ'.freeRayValue p') :=
          SourceDualDescent.toSource_subst_fromTerm _ _ _ _
        exact congrArg g (h₁.trans (h₂.trans (congrArg _ hv')))
      show Term.rename id (((contractedStar hMGU d).mapRays f).2 q) = _
      rw [Term.rename_id, hL]
      exact (hfg r (r.across h.shape) rfl hno _ (plainTerm_vertexSubst hMGU d _)).symm.trans hR.symm
    exact e₂.trans (variant_mapRays hg e₁)
  unfold contracted
  rw [mapRays_ofFamily, mapRays_ofFamily]
  exact ⟨(RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.acrossBijection h) key).symm⟩

/-- **A test side has no link inside it**: at each site its one ray of the designated sign unifies
with none of its rays of the other sign (`TestSide.free`). -/
theorem TestSide.not_dual {X : RawConstellation signature} {S : StableSite → Prop}
    {σ : StableSite → Bool} (h : TestSide X S σ) {a b : Nat × Nat} {x y : Term signature}
    (hx : X.rayRef a.1 a.2 = some x) (hy : X.rayRef b.1 b.2 = some y) :
    ¬ Dual selectStable x y := by
  intro hd
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, hu⟩ :=
    dual_located (h.loc _ _ _ hx) (h.loc _ _ _ hy) hd
  have hc : c = σ ℓ ∨ c = !σ ℓ := by
    cases c <;> cases σ ℓ <;> simp
  rcases hc with rfl | rfl
  · exact h.free hy hx hu.symm
  · rw [Bool.not_not] at hy
    exact h.free hx hy hu

/-- **A member of an apart placement has no link inside it.** -/
theorem placed_not_dual {Θ : Placement} (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : placed Θ Φ) {a b : Nat × Nat} {x y : Term signature}
    (hx : Φ.rayRef a.1 a.2 = some x) (hy : Φ.rayRef b.1 b.2 = some y) :
    ¬ Dual selectStable x y :=
  TestSide.not_dual (placed_testSide hΘ h) hx hy

/-- **A ray at a site outside `L`, frozen at `L`, is kept.** -/
theorem freezeRay_siteRay_of_not {L : StableSite → Prop} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (ht : PlainTerm t) (h : ¬ L ℓ) :
    freezeRay L (siteRay b ℓ t) = siteRay b ℓ t :=
  freezeRay_of_not_selected fun h' => h ((hasSelectedColour_siteRay_iff ht).mp h')

theorem freeze_wire {L : StableSite → Prop} {a b : StableSite} (ha : L a) (hb : ¬ L b) :
    freeze L (ofPairs [((true, a), (false, b))]) =
      RawConstellation.ofList [binaryStar (unaryApp a.colour X) (siteRay false b X)] := by
  unfold freeze ofPairs
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList
    [RawStar.mapRays _ (binaryStar (siteRay true a X) (siteRay false b X))] = _
  rw [mapRays_binaryStar, freezeRay_siteRay plainTerm_X ha,
    freezeRay_siteRay_of_not plainTerm_X hb]

/-- **`∅` is not a member of `⊢ Xⱼ`**: a member of the basis has a star. -/
theorem not_empty_placed_atom (j : Nat) (v : SequentVertex) :
    ¬ placed [(.atom j, v)] (emptyConstellation signature) := fun h => by
  rw [placed_singleton] at h
  obtain ⟨-, r, -, hne, -⟩ := member_side_basis (i := j) (ℓ := .address v) h
  exact absurd hne (by simp [emptyConstellation])

end Support

section SupportCut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen contraction of a constellation with no link at `L`** only freezes. -/
theorem frozenContraction_of_unlinked {L : StableSite → Prop} {Y : RawConstellation signature}
    (h : DependencyEdge Y (siteColours L) → False) :
    (frozenContraction hMGU L Y).PresentationEquivalent (freeze L Y) := by
  obtain ⟨e⟩ := contracted_of_unlinked hMGU h
  exact ⟨freeze_presentationEquiv L e⟩

end SupportCut

/-! ## Wrong-sign rays at the cut have no partner -/

section Wrong

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **A wrong-sign ray of a member at the cut has no partner.** Inside the member no ray has one
(`placed_not_dual`). The other member's ray at the site would be of the sign opposite to it, which
is the tests' sign there of the other member's formula: one of the two rays is negative at a leaf
of a positive literal of its own formula, and no member has such a ray
(`placed_no_negativeRay_of_placedSign`). -/
theorem wrongSign_unlinked (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {k p : Nat} {x : Term signature}
    (hx : Φ.rayRef k p = some x) (hw : HasSelectedColour (wrongColours A w) x) {b : Nat × Nat}
    {y : Term signature} (hy : (Φ.disjointUnion Ψ).rayRef b.1 b.2 = some y) :
    ¬ Dual (siteColours (formulaSites A w)) x y := by
  intro hd
  obtain ⟨s, ℓ, t, rfl, ht, -, hℓ⟩ := siteRay_of_selected (hΦ.1.2 _ _ _ hx) hd.1
  obtain ⟨π, hπ, rfl, rfl⟩ := (hasSelectedColour_wrongColours ht).mp hw
  rcases Nat.mod_two_eq_zero_or_one b.1 with e | e
  · rw [rayRef_disjointUnion_of_even e] at hy
    exact placed_not_dual hapΦ hΦ (a := (k, p)) (b := (b.1 / 2, b.2)) hx hy
      (Dual.mono (siteColours_le_selectStable _) hd)
  · rw [rayRef_disjointUnion_of_odd e] at hy
    obtain ⟨s', ℓ', t', rfl, ht', -, -⟩ := siteRay_of_selected (hΨ.1.2 _ _ _ hy) hd.2.1
    obtain ⟨-, hs, rfl, -⟩ := (dual_siteColours_iff ht ht').mp hd
    have hleaf : leafSign A w (.address (w.1, w.2 ++ π)) = !isNegativeRoute A π := leafSign_route A
        w hπ
    cases e₁ : isNegativeRoute A π
    · -- a positive leaf of `A`: the member of `A` has no negative ray there
      rw [e₁] at hx
      refine placed_no_negativeRay_of_placedSign hapΦ hΦ ?_ hx
      rw [placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hℓ, hleaf, e₁]
      rfl
    · -- a negative leaf of `A`: the member of `A^⊥` has no negative ray there
      rw [e₁] at hs
      have hs' : s' = false := Bool.not_eq_true' s' |>.mp (by rw [← hs])
      rw [hs'] at hy
      refine placed_no_negativeRay_of_placedSign hapΨ hΨ ?_ hy
      rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
        (by rw [formulaSites_dual]; exact hℓ), leafSign_dual A w hℓ, hleaf, e₁]
      rfl

end Wrong

/-! ## Freezing the wrong-sign rays before the cut -/

section Freeze

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **The rays of `freezeBy (wrongColours A w) Φ ⊎ Ψ`** are those of `Φ ⊎ Ψ`, but for the wrong-sign
rays of `Φ`, which are colour-erased. -/
theorem freezeBy_value {i : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) i)
    (r' : IndexedRay ((freezeBy (wrongColours A w) Φ).disjointUnion Ψ) i)
    (h : r.index.val = r'.index.val) :
    r'.value = r.value ∨ ∃ k p, Φ.rayRef k p = some r.value ∧
      HasSelectedColour (wrongColours A w) r.value ∧ r'.value = Term.underlying r.value := by
  have hx := r.rayRef_eq
  have hx' := r'.rayRef_eq
  rw [← h] at hx'
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [rayRef_disjointUnion_of_even e] at hx hx'
    unfold freezeBy at hx'
    rw [RawConstellation.rayRef_mapRays, hx] at hx'
    have hv : freezeSel (wrongColours A w) r.value = r'.value := Option.some.inj hx'
    by_cases hw : HasSelectedColour (wrongColours A w) r.value
    · exact .inr ⟨_, _, hx, hw, by rw [← hv, freezeSel_of_sel hw]⟩
    · exact .inl (by rw [← hv, freezeSel_of_not hw])
  · rw [rayRef_disjointUnion_of_odd e] at hx hx'
    rw [hx] at hx'
    exact .inl (Option.some.inj hx').symm

/-- The colours of the wrong-sign rays at the leaves of `A` are colours of the sites of `A`. -/
theorem wrongColours_le : ∀ b f, wrongColours A w b f → siteColours (formulaSites A w) b f :=
  fun _ _ ⟨_, hπ, _, hf⟩ => ⟨_, formulaSites_of_route A w hπ, hf⟩

/-- **Freezing the wrong-sign rays of a member keeps the links of the cut.** -/
theorem linkCorrespondence_freezeBy (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (Φ.disjointUnion Ψ).LinkCorrespondence
      ((freezeBy (wrongColours A w) Φ).disjointUnion Ψ) (siteColours (formulaSites A w))
      (siteColours (formulaSites A w)) where
  shape i := by
    unfold RawConstellation.disjointUnion
    split
    · exact RawConstellation.mapRays_shape _ Φ _
    · rfl
  dual_iff r s r' s' hr hs := by
    rcases freezeBy_value r r' hr with er | ⟨k, p, hx, hw, er⟩
    · rcases freezeBy_value s s' hs with es | ⟨k, p, hx, hw, es⟩
      · rw [er, es]
      · refine ⟨fun hd => absurd hd.symm (wrongSign_unlinked hapΦ hapΨ hΦ hΨ hx hw
          (b := (_, r.index.val)) r.rayRef_eq), fun hd => ?_⟩
        rw [es] at hd
        exact absurd hd.2.1 (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _))
    · refine ⟨fun hd => absurd hd (wrongSign_unlinked hapΦ hapΨ hΦ hΨ hx hw
        (b := (_, s.index.val)) s.rayRef_eq), fun hd => ?_⟩
      rw [er] at hd
      exact absurd hd.1 (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _))
  solutions r s r' s' hr hs _ := by
    refine SameLinkSolutions.of_underlying ?_ ?_
    · rcases freezeBy_value r r' hr with er | ⟨-, -, -, -, er⟩
      · rw [er]
      · rw [er, (PlainTerm.underlying_is_plain _).underlying_eq]
    · rcases freezeBy_value s s' hs with es | ⟨-, -, -, -, es⟩
      · rw [es]
      · rw [es, (PlainTerm.underlying_is_plain _).underlying_eq]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Freezing the wrong-sign rays of a member before the cut changes nothing**, up to presentation:
they have no partner, and the cut freezes them anyway. -/
theorem frozenCut_freezeBy (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (frozenCut hMGU (formulaSites A w) (freezeBy (wrongColours A w) Φ) Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  refine contracted_linkCorrespondence hMGU (linkCorrespondence_freezeBy hapΦ hapΨ hΦ hΨ)
    (f := freezeRay (formulaSites A w)) (g := freezeRay (formulaSites A w))
    (fun π t => rename_freezeRay _ π.forward t) fun r r' hr _ α hα => ?_
  rcases freezeBy_value r r' hr with er | ⟨k, p, hx, hw, er⟩
  · rw [er]
  · rw [er, freezeRay_subst hα, freezeRay_subst hα,
      freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _)),
      freezeRay_of_selected (HasSelectedColour.mono wrongColours_le hw)]

end Freeze

/-! ## The added stars of the structural form are pendant stars of the cut -/

section Structural

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **The stars that the structural form adds** to `Φ` at the entry `(A, w)`: for each missing leaf,
its wire from `w` to `w`, the first ray frozen. -/
noncomputable abbrev addedStars (A : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  (keepStars (fun q _ => ¬ Covered A w Φ q) (wiring A w w)).mapRays (freezeSel (wrongColours A w))

/-- **The structural form is the member, its wrong-sign rays frozen, beside the added stars.** -/
theorem structAt_eq (A : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    structAt A w Φ = (freezeBy (wrongColours A w) Φ).disjointUnion (addedStars A w Φ) := by
  unfold structAt freezeBy addedStars
  rw [RawConstellation.mapRays_disjointUnion]

/-- **An added star is at a missing leaf, and has two rays**: a plain residue and the active ray of
the member sign there, with the one variable `X`. -/
theorem addedStars_facts {q : Nat} (hq : (addedStars A w Φ q).isSome) :
    ¬ Covered A w Φ q ∧ ∃ π, A.leafRoutes[q]? = some π ∧
      (addedStars A w Φ).rayRef q 0 =
        some (Term.underlying (siteRay (!isNegativeRoute A π) (.address (w.1, w.2 ++ π)) X)) ∧
      (addedStars A w Φ).rayRef q 1 =
        some (siteRay (!isNegativeRoute A π) (.address (w.1, w.2 ++ π)) X) := by
  rw [isSome_mapRays] at hq
  obtain ⟨st, hst, hmiss⟩ := keepStars_isSome.mp hq
  have hwire : (wiring A w w q).isSome := by rw [hst]; rfl
  obtain ⟨π, hπ⟩ := exists_route_of_wiring hwire
  have hkeep : ∀ p, (addedStars A w Φ).rayRef q p =
      ((wiring A w w).rayRef q p).map (freezeSel (wrongColours A w)) := by
    intro p
    rw [RawConstellation.rayRef_mapRays]
    congr 1
    unfold RawConstellation.rayRef
    rw [keepStars_of_keep (K := fun q _ => ¬ Covered A w Φ q) hst hmiss, hst]
  have hmem := List.mem_of_getElem? hπ
  refine ⟨hmiss, π, hπ, ?_, ?_⟩
  · rw [hkeep, rayRef_wiring.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩]
    show some (freezeSel _ _) = _
    rw [freezeSel_of_sel ((hasSelectedColour_wrongColours plainTerm_X).mpr ⟨π, hmem, rfl, rfl⟩)]
    rfl
  · rw [hkeep, rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩]
    show some (freezeSel _ _) = _
    rw [freezeSel_of_not fun h => ?_]
    obtain ⟨π', -, hs, hℓ⟩ := (hasSelectedColour_wrongColours plainTerm_X).mp h
    rw [← route_eq_of_address hℓ] at hs
    exact Bool.eq_not.mp hs.symm rfl

theorem addedStars_pos {q p : Nat} {x : Term signature}
    (hx : (addedStars A w Φ).rayRef q p = some x) : p = 0 ∨ p = 1 := by
  rw [RawConstellation.rayRef_mapRays] at hx
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hx
  have : (wiring A w w).rayRef q p = some y := by
    unfold RawConstellation.rayRef at hy ⊢
    cases hk : wiring A w w q with
    | none => simp [keepStars, hk] at hy
    | some st =>
        by_cases hK : ¬ Covered A w Φ q
        · rwa [keepStars_of_keep (K := fun q _ => ¬ Covered A w Φ q) hk hK] at hy
        · simp [keepStars, hk, hK] at hy
  obtain ⟨-, -, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_wiring.mp this
  · exact .inl hp
  · exact .inr hp

/-- **A leaf that one member of a cut misses is covered by the other** (`coverage_cut`). -/
theorem covered_of_missing (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {q : Nat} {π : List Branch}
    (hπ : A.leafRoutes[q]? = some π) (hmiss : ¬ Covered A w Φ q) : Covered A.dual w Ψ q := by
  have hmem := List.mem_of_getElem? hπ
  have hℓ : formulaSites A w (.address (w.1, w.2 ++ π)) := formulaSites_of_route A w hmem
  have hsΦ : placedSign ((A, w) :: Γ) (.address (w.1, w.2 ++ π)) = !isNegativeRoute A π := by
    rw [placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hℓ, leafSign_route A w hmem]
  have hsΨ : placedSign ((A.dual, w) :: Δ) (.address (w.1, w.2 ++ π)) = !isNegativeRoute A.dual π :=
      by
    rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
      (by rw [formulaSites_dual]; exact hℓ), leafSign_dual A w hℓ, leafSign_route A w hmem,
      isNegativeRoute_dual A hmem]
  rcases coverage_cut hapΦ hapΨ hΦ hΨ hℓ with ⟨k, ⟨p, t, h⟩, -⟩ | ⟨k, ⟨p, t, h⟩, -⟩
  · rw [hsΦ] at h
    exact absurd ⟨π, hπ, k, p, t, h⟩ hmiss
  · rw [hsΨ] at h
    exact ⟨π, by rw [Formula.leafRoutes_dual]; exact hπ, k, p, t, h⟩

/-- **The added stars are pendant stars of the cut**: the active ray of each links with the ray of
the other member at its leaf. -/
noncomputable def addedPendants (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (E : Covering A.dual w Ψ) :
    Pendants (formulaSites A w) ((freezeBy (wrongColours A w) Φ).disjointUnion Ψ)
      (addedStars A w Φ) where
  ref q := (2 * E.star q + 1, E.pos q)
  site q := .address (w.1, w.2 ++ (A.leafRoutes[q]?).getD [])
  sign q := !isNegativeRoute A ((A.leafRoutes[q]?).getD [])
  val q := E.val q
  site_mem hq := by
    obtain ⟨-, π, hπ, -, -⟩ := addedStars_facts hq
    rw [hπ]
    exact formulaSites_of_route A w (List.mem_of_getElem? hπ)
  val_plain hq := by
    obtain ⟨hmiss, π, hπ, -, -⟩ := addedStars_facts hq
    have hcov := covered_of_missing hapΦ hapΨ hΦ hΨ hπ hmiss
    exact (hΨ.1.2.rayRef_siteRay (E.ray (by rw [Formula.leafRoutes_dual]; exact hπ) hcov)).1
  residue hq := by
    obtain ⟨-, π, hπ, h, -⟩ := addedStars_facts hq
    rw [hπ]
    exact h
  active hq := by
    obtain ⟨-, π, hπ, -, h⟩ := addedStars_facts hq
    rw [hπ]
    exact h
  pos := addedStars_pos
  ray hq := by
    obtain ⟨hmiss, π, hπ, -, -⟩ := addedStars_facts hq
    have hcov := covered_of_missing hapΦ hapΨ hΦ hΨ hπ hmiss
    have h := E.ray (by rw [Formula.leafRoutes_dual]; exact hπ) hcov
    rw [isNegativeRoute_dual A (List.mem_of_getElem? hπ)] at h
    rw [hπ, rayRef_disjointUnion_odd]
    exact h

end Structural

/-! ## The raw cut does not see the structural form -/

section Cut


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **A fresh address for the formula of an entry**: a root address of an index above those of the
placement. -/
theorem placedApart_insert_fresh {n : Nat} (hn : IndexLt n ((A, w) :: Γ))
    (hap : PlacedApart ((A, w) :: Γ)) : PlacedApart ((A, w) :: (A, (n, [])) :: Γ) :=
  PlacedApart.perm (List.Perm.swap _ _ _)
    ((placedApart_fresh_two A A hn hap).sublist (.cons_cons _ (.cons _ (List.Sublist.refl _))))

include hMGU in
/-- **The structural form of a member is a member**: relocated, it presents the frozen cut of the
member with a wiring (`frozenCut_wiring_structural`), which is a member (`cut_closure`). -/
theorem structAt_mem (hapΦ : PlacedApart ((A, w) :: Γ)) (hΦ : placed ((A, w) :: Γ) Φ) :
    placed ((A, w) :: Γ) (structAt A w Φ) := by
  have hap := placedApart_insert_fresh (indexLt_freshIndex ((A, w) :: Γ)) hapΦ
  let y : SequentVertex := (freshIndex ((A, w) :: Γ), [])
  have hy : PlacedApart ((A, y) :: Γ) := hap.tail
  obtain ⟨ρ, hρ⟩ := exists_movesPlacement_apart (Θ := (A, w) :: Γ) (Θ' := (A, y) :: Γ) rfl hapΦ hy
  obtain ⟨σ, hσ⟩ := exists_movesPlacement_apart (Θ := (A, y) :: Γ) (Θ' := (A, w) :: Γ) rfl hy hapΦ
  have hapK : PlacedApart ((A.dual, w) :: [(A, y)]) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_nil]
    exact .cons_cons w (.cons_cons y (List.nil_sublist _))) hap
  have hT : placed ((A, y) :: Γ) (frozenCut hMGU (formulaSites A w) Φ (wiring A w y)) :=
    placed_perm (List.perm_append_singleton (A, y) Γ) (cut_closure hMGU
      (placedApart_cut_of_parts hapΦ hapK
        (PlacedApart.perm (List.perm_append_singleton (A, y) Γ) hy)) hΦ (placed_wiring hap))
  obtain ⟨e⟩ := frozenCut_wiring_structural hMGU hap hΦ hρ
  have hS := hσ.placed_iff.mpr (placed_of_equiv hT e)
  rwa [relocate_back hρ hσ (located_structAt hΦ.1.2)] at hS

/-- **The pendant lemma**: for members `Φ` of `⊢ A, Γ` and `Ψ` of `⊢ A^⊥, Δ`, with `A` and `A^⊥` at
one address, the raw cut of the structural form of `Φ` at the entry with `Ψ` is that of `Φ`, up to
presentation. -/
theorem frozenCut_structAt_left (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (frozenCut hMGU (formulaSites A w) (structAt A w Φ) Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  obtain ⟨E⟩ := exists_covering hapΨ hΨ (List.mem_cons_self (a := (A.dual, w)))
  -- the configuration, with the added stars put last
  let Φ' := freezeBy (wrongColours A w) Φ
  let P := addedStars A w Φ
  have e : ((structAt A w Φ).disjointUnion Ψ).PresentationEquiv
      ((Φ'.disjointUnion Ψ).disjointUnion P) := by
    rw [structAt_eq]
    exact (RawConstellation.disjointUnion_assoc Φ' P Ψ).trans
      (((RawConstellation.PresentationEquiv.refl Φ').disjointUnion
        (RawConstellation.disjointUnion_comm P Ψ)).trans
          (RawConstellation.disjointUnion_assoc Φ' Ψ P).symm)
  obtain ⟨N, H⟩ := cut_solvableForest hMGU (placedApart_cut_of_parts hapΦ hapΨ hap)
    (structAt_mem hMGU hapΦ hΦ) hΨ
  obtain ⟨M, H'⟩ := SolvableForest.of_equivalent ⟨e⟩ H
  obtain ⟨e₁⟩ := frozenContraction_congr hMGU (L := formulaSites A w) ⟨e⟩
  obtain ⟨e₂⟩ := (addedPendants hapΦ hapΨ hΦ hΨ E).frozenContraction_equivalent hMGU H'
  obtain ⟨e₃⟩ := frozenCut_freezeBy hMGU hapΦ hapΨ hΦ hΨ
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **The pendant lemma, on the other side.** -/
theorem frozenCut_structAt_right (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (frozenCut hMGU (formulaSites A w) Φ (structAt A.dual w Ψ)).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  have hapΦ' : PlacedApart ((A.dual.dual, w) :: Γ) := by rw [Formula.dual_dual]; exact hapΦ
  have hΦ' : placed ((A.dual.dual, w) :: Γ) Φ := by rw [Formula.dual_dual]; exact hΦ
  obtain ⟨e₁⟩ := frozenCut_comm hMGU (formulaSites A w) Φ (structAt A.dual w Ψ)
  obtain ⟨e₂⟩ := frozenCut_structAt_left hMGU hapΨ hapΦ'
    (PlacedApart.perm List.perm_append_comm hap) hΨ hΦ'
  rw [formulaSites_dual] at e₂
  obtain ⟨e₃⟩ := frozenCut_comm hMGU (formulaSites A w) Ψ Φ
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Cut

/-! ## The wired cut is the raw cut -/

section Wired


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w x : SequentVertex} {Γ Γ' Δ : Placement} {f g : RawConstellation signature}
  {ρ : SiteRelocation}

include hMGU in
/-- **The structural form at an entry commutes with relocation**, up to the sites of plain rays: the
residues that it adds are at the sites of the entry. Both forms, moved to one fresh address, present
the frozen cut with a wiring to it (`frozenCut_wiring_structural`), and that cut commutes with
relocation (`frozenCut_relocate_sites`). -/
theorem structAt_relocate (hf : IsArrow ((A, w) :: Γ) f)
    (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, x) :: Γ')) :
    PlainSiteEquivalent (structAt A x (ρ.relocate f)) (ρ.relocate (structAt A w f)) := by
  have hρf := hf.relocate hρ
  -- one fresh address for the two placements
  let n := max (freshIndex ((A, w) :: Γ)) (freshIndex ((A, x) :: Γ'))
  let y : SequentVertex := (n, [])
  have hap : PlacedApart ((A, w) :: (A, y) :: Γ) := placedApart_insert_fresh
    (fun c hc => Nat.lt_of_lt_of_le (indexLt_freshIndex _ c hc) (Nat.le_max_left _ _)) hf.apart
  have hap' : PlacedApart ((A, x) :: (A, y) :: Γ') := placedApart_insert_fresh
    (fun c hc => Nat.lt_of_lt_of_le (indexLt_freshIndex _ c hc) (Nat.le_max_right _ _)) hρf.apart
  have hΓ : Γ.map Prod.fst = Γ'.map Prod.fst := by
    have := MovesPlacement.map_fst hρ
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  obtain ⟨σ, hσ⟩ := exists_movesPlacement_apart (Θ := (A, w) :: Γ) (Θ' := (A, y) :: Γ) rfl hf.apart
      hap.tail
  obtain ⟨σ', hσ'⟩ := exists_movesPlacement_apart (Θ := (A, x) :: Γ') (Θ' := (A, y) :: Γ') rfl
      hρf.apart hap'.tail
  obtain ⟨δ, hδ⟩ := exists_movesPlacement_apart (Θ := (A, y) :: Γ') (Θ' := (A, x) :: Γ') rfl
      hap'.tail hρf.apart
  obtain ⟨κ, hκ⟩ := exists_movesPlacement_apart (Θ := (A, w) :: Γ) (Θ' := (A, y) :: Γ')
    (by simp only [List.map_cons, hΓ]) hf.apart hap'.tail
  obtain ⟨τ, hτ⟩ := exists_movesPlacement_apart (Θ := (A, w) :: (A, y) :: Γ)
      (Θ' := (A, x) :: (A, y) :: Γ')
    (by simp only [List.map_cons, hΓ]) hap hap'
  cases hτ with
  | cons _ hτw t =>
    cases t with
    | cons _ hτy tΓ =>
      have e₁ := PlainSiteEquivalent.of_equivalent (frozenCut_wiring_structural hMGU hap hf.mem hσ)
      have e₂ := PlainSiteEquivalent.of_equivalent
        (frozenCut_wiring_structural hMGU hap' hρf.mem hσ')
      have e₃ := frozenCut_relocate_sites hMGU (ρ := τ) (L := formulaSites A w) hf.mem.1.2
        (placed_wiring hap).1.2
      rw [SiteRelocation.imageSites_formulaSites A hτw, relocate_wiring A hτw hτy,
        MovesPlacement.relocate_eq (.cons A hτw tΓ) hρ hf.mem.1.2] at e₃
      have e := ((e₂.symm.trans e₃).trans (e₁.relocate τ)).relocate δ
      have hloc := located_structAt hf.mem.1.2
      rw [relocate_back hσ' hδ (located_structAt hρf.mem.1.2),
        MovesPlacement.relocate_comp_eq hσ (.cons A hτy tΓ) hκ hloc, MovesPlacement.relocate_comp_eq
            hκ hδ hρ hloc] at e
      exact e

/-- **(R) The wired cut is the raw cut**, for all members, up to the sites of plain rays: inside a
cut, a wire is a renaming. For `f` over `(A, w), Γ` and `g` over `(A^⊥, x), Δ`, the wired cut
`wiredCut A w x f g`, by definition, is the raw cut at `x` of `f`, its entry relocated from `w` to
`x`, with `g`. -/
theorem wiredCut_same_frozenCut (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, x) :: Δ) g)
    (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, x) :: Γ)) :
    PlainSiteEquivalent (wiredCut hMGU A w x f g)
      (frozenCut hMGU (formulaSites A x) (ρ.relocate f) g) := by
  have hap₁ : PlacedApart ((A, w) :: (A, x) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (List.sublist_append_left _ _)))
  have hapf : PlacedApart ((A, w) :: Γ) :=
    hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have hapg : PlacedApart ((A.dual, x) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hap
  have hfa : IsArrow ((A, w) :: Γ) f := ⟨hapf, hf⟩
  have hρf := hfa.relocate hρ
  have e₁ := frozenCut_congr hMGU (L := formulaSites A x)
    (frozenCut_wiring_structural hMGU hap₁ hf hρ) ⟨RawConstellation.PresentationEquiv.refl g⟩
  have e₂ := PlainSiteEquivalent.frozenCut hMGU (L := formulaSites A x)
    (structAt_relocate hMGU hfa hρ) (PlainSiteEquivalent.refl g)
  have e₃ := frozenCut_structAt_left hMGU hρf.apart hapg hap.tail.tail hρf.mem hg
  exact ((PlainSiteEquivalent.of_equivalent e₁).trans e₂.symm).trans
    (PlainSiteEquivalent.of_equivalent e₃)

/-- **The raw cut of arrows is an arrow.** -/
theorem frozenCut_isArrow (hap : PlacedApart (Γ ++ Δ)) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) :
    IsArrow (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) f g) :=
  ⟨hap, cut_closure hMGU (placedApart_cut_of_parts hf.apart hg.apart hap) hf.mem hg.mem⟩

/-- **The raw cut does not depend on its address**, up to the sites of plain rays. -/
theorem frozenCut_address (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hap' : PlacedApart ((A, x) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) {ρ₁ ρ₂ : SiteRelocation}
    (h₁ : MovesPlacement ρ₁ ((A, w) :: Γ) ((A, x) :: Γ))
    (h₂ : MovesPlacement ρ₂ ((A.dual, w) :: Δ) ((A.dual, x) :: Δ)) :
    PlainSiteEquivalent (frozenCut hMGU (formulaSites A x) (ρ₁.relocate f) (ρ₂.relocate g))
      (frozenCut hMGU (formulaSites A w) f g) := by
  obtain ⟨τ, hτ⟩ := exists_movesPlacement_apart (Θ := (A, w) :: (Γ ++ Δ)) (Θ' := (A, x) :: (Γ ++ Δ))
      rfl hap hap'
  cases hτ with
  | cons _ hτw t =>
    obtain ⟨tΓ, tΔ⟩ := MovesPlacement.append_inv t rfl
    have e := frozenCut_relocate_sites hMGU (ρ := τ) (L := formulaSites A w) hf.mem.1.2 hg.mem.1.2
    rwa [SiteRelocation.imageSites_formulaSites A hτw, MovesPlacement.relocate_eq (.cons A hτw tΓ)
        h₁ hf.mem.1.2,
      MovesPlacement.relocate_eq (.cons A.dual hτw tΔ) h₂ hg.mem.1.2,
      MovesPlacement.relocate_self t (frozenCut_isArrow hMGU hap.tail hf hg).mem.1.2] at e

/-- **(R), on the other side**: the wired cut is the raw cut at `w` of `f` with `g`, its entry
relocated from `x` to `w`. From (R), as the raw cut does not depend on its address. -/
theorem wiredCut_same_frozenCut_right (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, x) :: Δ) g)
    (hρ : MovesPlacement ρ ((A.dual, x) :: Δ) ((A.dual, w) :: Δ)) :
    PlainSiteEquivalent (wiredCut hMGU A w x f g)
      (frozenCut hMGU (formulaSites A w) f (ρ.relocate g)) := by
  have hapw : PlacedApart ((A, w) :: (Γ ++ Δ)) :=
    hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have hapf : PlacedApart ((A, w) :: Γ) :=
    hapw.sublist (.cons_cons _ (List.sublist_append_left _ _))
  have hapf' : PlacedApart ((A, x) :: Γ) :=
    hap.tail.sublist (.cons_cons _ (List.sublist_append_left _ _))
  have hapg : PlacedApart ((A.dual, x) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hap
  have hapg' : PlacedApart ((A.dual, w) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons _ (.cons _ (List.sublist_append_right _ _))) hap
  have hga : IsArrow ((A.dual, x) :: Δ) g := ⟨hapg, hg⟩
  obtain ⟨ρ₁, h₁⟩ := exists_movesPlacement_apart (Θ := (A, w) :: Γ) (Θ' := (A, x) :: Γ) rfl hapf
      hapf'
  obtain ⟨ρ₂, h₂⟩ := exists_movesPlacement_apart (Θ := (A.dual, w) :: Δ) (Θ' := (A.dual, x) :: Δ)
      rfl hapg' hapg
  have hid : MovesPlacement (SiteRelocation.reindex (fun n => n) fun h => h) ((A.dual, x) :: Δ)
      ((A.dual, x) :: Δ) := MovesPlacement.of_fixed fun _ _ _ => rfl
  have e₁ := wiredCut_same_frozenCut hMGU hap hf hg h₁
  have e₂ := frozenCut_address hMGU hapw hap.tail ⟨hapf, hf⟩ (hga.relocate hρ) h₁ h₂
  rw [MovesPlacement.relocate_comp_eq hρ h₂ hid hga.mem.1.2, MovesPlacement.relocate_self hid
      hga.mem.1.2] at e₂
  exact e₁.trans e₂

/-- **The raw cut of members at one address is their wired cut**, the entry of the second moved to
an apart address, up to the sites of plain rays. -/
theorem frozenCut_same_wiredCut (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, w) :: Δ) g)
    (hρ : MovesPlacement ρ ((A.dual, w) :: Δ) ((A.dual, x) :: Δ)) :
    PlainSiteEquivalent (frozenCut hMGU (formulaSites A w) f g)
      (wiredCut hMGU A w x f (ρ.relocate g)) := by
  have hapg : PlacedApart ((A.dual, w) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons _ (.cons _ (List.sublist_append_right _ _))) hap
  have hga : IsArrow ((A.dual, w) :: Δ) g := ⟨hapg, hg⟩
  have hρg := hga.relocate hρ
  obtain ⟨σ, hσ⟩ := exists_movesPlacement_apart (Θ := (A.dual, x) :: Δ) (Θ' := (A.dual, w) :: Δ)
    (by simp only [List.map_cons]) hρg.apart hapg
  have hid : MovesPlacement (SiteRelocation.reindex (fun n => n) fun h => h) ((A.dual, w) :: Δ)
      ((A.dual, w) :: Δ) := MovesPlacement.of_fixed fun _ _ _ => rfl
  have e := wiredCut_same_frozenCut_right hMGU hap hf hρg.mem hσ
  rw [MovesPlacement.relocate_comp_eq hρ hσ hid hga.mem.1.2, MovesPlacement.relocate_self hid
      hga.mem.1.2] at e
  exact e.symm

end Wired

/-! ## The insertion and the normalisation, for the raw cut -/

section Laws


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A C : Formula} {w x u : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}
  {ρ : SiteRelocation} {n : Nat}

/-- **(a) The insertion, for the raw cut**: cutting a member `f` at `w` with the canonical identity
from `w` to `x`, and then with a member `g` at `x`, is cutting `f`, its entry relocated to `x`, with
`g`, up to the sites of plain rays. Both `f` and `g` are members. -/
theorem frozenCut_insert_identity (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, x) :: Δ) g)
    (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, x) :: Γ)) :
    PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A x)
        (frozenCut hMGU (formulaSites A w) f (etaWires A.dual w x)) g)
      (frozenCut hMGU (formulaSites A x) (ρ.relocate f) g) := by
  have e := frozenCut_congr hMGU (L := formulaSites A x)
    (frozenCut_congr hMGU (L := formulaSites A w) ⟨RawConstellation.PresentationEquiv.refl f⟩
      (canonicalIdentity_equivalent_wiring A w x)) ⟨RawConstellation.PresentationEquiv.refl g⟩
  exact (PlainSiteEquivalent.of_equivalent e).trans
    (wiredCut_same_frozenCut hMGU hap hf hg hρ)

/-- **(a) at one address: `N` at the cut entry does nothing inside the raw cut**, up to
presentation. Here nothing moves, and no relocation is compared: `N` at the entry leaves its
residues at the sites of the entry, where the cut leaves them. -/
theorem frozenCut_normAt_left (hn : IndexLt n ((A, w) :: Γ)) (hap : PlacedApart (Γ ++ Δ))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, w) :: Δ) g) :
    (frozenCut hMGU (formulaSites A w) (normAt hMGU n A w f) g).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) f g) := by
  obtain ⟨e₁⟩ := frozenCut_congr hMGU (L := formulaSites A w) (normAt_structural hMGU hn hf)
    ⟨RawConstellation.PresentationEquiv.refl g⟩
  obtain ⟨e₂⟩ := frozenCut_structAt_left hMGU hf.apart hg.apart hap hf.mem hg.mem
  exact ⟨e₁.trans e₂⟩

/-- **And for the other member.** -/
theorem frozenCut_normAt_right (hn : IndexLt n ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, w) :: Δ) g) :
    (frozenCut hMGU (formulaSites A w) f (normAt hMGU n A.dual w g)).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) f g) := by
  obtain ⟨e₁⟩ := frozenCut_congr hMGU (L := formulaSites A w)
    ⟨RawConstellation.PresentationEquiv.refl f⟩ (normAt_structural hMGU hn hg)
  obtain ⟨e₂⟩ := frozenCut_structAt_right hMGU hf.apart hg.apart hap hf.mem hg.mem
  exact ⟨e₁.trans e₂⟩

/-- **A fresh address for the second member of a raw cut**, and a relocation to it. -/
theorem exists_fresh_moves (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hg : PlacedApart ((A.dual, w) :: Δ)) :
    PlacedApart ((A, w) :: (A, (freshIndex ((A, w) :: (Γ ++ Δ)), [])) :: (Γ ++ Δ)) ∧
      ∃ ρ : SiteRelocation, MovesPlacement ρ ((A.dual, w) :: Δ)
        ((A.dual, (freshIndex ((A, w) :: (Γ ++ Δ)), [])) :: Δ) := by
  have h₂ := placedApart_fresh_two A A (indexLt_freshIndex ((A, w) :: (Γ ++ Δ))) hap
  have h₁ : PlacedApart ((A, w) :: (A, (freshIndex ((A, w) :: (Γ ++ Δ)), [])) :: (Γ ++ Δ)) :=
    PlacedApart.perm (List.Perm.swap _ _ _)
      (h₂.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _))))
  refine ⟨h₁, exists_movesPlacement_apart (by simp only [List.map_cons]) hg ?_⟩
  refine placedApart_of_snd_sublist ?_ h₁
  simp only [List.map_cons, List.map_append]
  exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))

/-- **(b) `N` respects the raw cut**, up to the sites of plain rays, for all members. From the same
for the wired cut (`norm_wiredCut`) and (R). -/
theorem norm_frozenCut (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) :
    PlainSiteEquivalent (norm hMGU (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) f g))
      (frozenCut hMGU (formulaSites A w) (norm hMGU ((A, w) :: Γ) f)
        (norm hMGU ((A.dual, w) :: Δ) g)) := by
  obtain ⟨hap₂, ρ, hρ⟩ := exists_fresh_moves hap hg.apart
  have e₁ := norm_congr hMGU (Θ := Γ ++ Δ) (frozenCut_same_wiredCut hMGU hap₂ hf.mem hg.mem hρ)
  have e₂ := norm_wiredCut hMGU hap₂ hf (hg.relocate hρ)
  have e₃ := PlainSiteEquivalent.wiredCut hMGU (A := A) (w := w)
      (w' := (freshIndex ((A, w) :: (Γ ++ Δ)), []))
    (PlainSiteEquivalent.refl (norm hMGU ((A, w) :: Γ) f)) (norm_relocate hMGU hg hρ)
  have e₄ := frozenCut_same_wiredCut hMGU hap₂ (norm_isArrow hMGU hf).mem
    (norm_isArrow hMGU hg).mem hρ
  exact e₁.trans (e₂.trans (e₃.trans e₄.symm))

/-- **`N` at an entry of the first member that is not cut goes inside the raw cut**, up to the sites
of plain rays. -/
theorem normAt_frozenCut_left (hap : PlacedApart ((A, w) :: (C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (C, u) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: (C, u) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n C u (frozenCut hMGU (formulaSites A w) f g))
      (frozenCut hMGU (formulaSites A w) (normAt hMGU n C u f) g) := by
  obtain ⟨hap₂, ρ, hρ⟩ := exists_fresh_moves (Γ := (C, u) :: Γ) hap hg.apart
  -- a level above the fresh address
  let m := freshIndex ((A, w) :: ((C, u) :: Γ ++ Δ))
  let k := max n (m + 1)
  have hk : IndexLt k ((A, w) :: (A, (m, [])) :: (C, u) :: (Γ ++ Δ)) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | rfl | h | h
    · exact Nat.lt_of_lt_of_le (hn _ (by simp)) (Nat.le_max_left _ _)
    · show m < k
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (hn _ (by simp)) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn c (by simp [h])) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn c (by simp [h])) (Nat.le_max_left _ _)
  have hcut : IsArrow ((C, u) :: (Γ ++ Δ)) (frozenCut hMGU (formulaSites A w) f g) :=
    frozenCut_isArrow hMGU (Γ := (C, u) :: Γ) hap.tail hf hg
  have hf' : IsArrow ((C, u) :: (A, w) :: Γ) f := hf.perm (List.Perm.swap _ _ _)
  have hnc : ∀ {j : Nat}, IndexLt j ((A, w) :: (C, u) :: (Γ ++ Δ)) →
      IndexLt j ((C, u) :: (Γ ++ Δ)) := fun h => h.mono fun c hc => List.mem_cons_of_mem _ hc
  have hnf : ∀ {j : Nat}, IndexLt j ((A, w) :: (C, u) :: (Γ ++ Δ)) →
      IndexLt j ((C, u) :: (A, w) :: Γ) := fun h => h.mono fun c hc => by
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
  have hk' : IndexLt k ((A, w) :: (C, u) :: (Γ ++ Δ)) := hk.mono fun c hc => by
    simp only [List.mem_cons] at hc ⊢
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr h)
  have e₁ := normAt_level hMGU (hnc hk') (hnc hn) hcut
  have e₂ := normAt_congr hMGU (n := k) (C := C) (w := u)
    (frozenCut_same_wiredCut hMGU (Γ := (C, u) :: Γ) hap₂ hf.mem hg.mem hρ)
  have e₃ := normAt_wiredCut_left hMGU hap₂ hk hf (hg.relocate hρ)
  have hNf : IsArrow ((A, w) :: (C, u) :: Γ) (normAt hMGU k C u f) :=
    (normAt_isArrow hMGU (hnf hk') hf').perm (List.Perm.swap _ _ _)
  have e₄ := frozenCut_same_wiredCut hMGU (Γ := (C, u) :: Γ) hap₂ hNf.mem hg.mem hρ
  have e₅ := PlainSiteEquivalent.frozenCut hMGU (L := formulaSites A w)
    (normAt_level hMGU (hnf hn) (hnf hk') hf') (PlainSiteEquivalent.refl g)
  exact e₁.trans (e₂.trans (e₃.trans (e₄.symm.trans e₅)))

/-- **And at an entry of the second member.** By the symmetry of the raw cut. -/
theorem normAt_frozenCut_right (hap : PlacedApart ((A, w) :: (C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (C, u) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: (C, u) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n C u (frozenCut hMGU (formulaSites A w) f g))
      (frozenCut hMGU (formulaSites A w) f (normAt hMGU n C u g)) := by
  have hf' : IsArrow ((A.dual.dual, w) :: Γ) f := by
    rw [Formula.dual_dual]
    exact hf
  have hap' : PlacedApart ((A.dual, w) :: (C, u) :: (Δ ++ Γ)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (PlacedApart.perm ((List.perm_append_comm.cons (C, u)).cons (A, w)) hap)
  have hn' : IndexLt n ((A.dual, w) :: (C, u) :: (Δ ++ Γ)) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | h | h
    · exact hn (A, w) (by simp)
    · exact hn _ (by simp)
    · exact hn c (by simp [h])
    · exact hn c (by simp [h])
  have e₁ := normAt_congr hMGU (n := n) (C := C) (w := u)
    (PlainSiteEquivalent.of_equivalent (frozenCut_swap hMGU A w f g))
  have e₂ := normAt_frozenCut_left hMGU hap' hn' hg hf'
  have e₃ := PlainSiteEquivalent.of_equivalent (frozenCut_swap hMGU A w f (normAt hMGU n C u g))
  exact e₁.trans (e₂.trans e₃.symm)

end Laws

/-! ## The limits of raw = wired -/

section Limits

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ### `[+w(X)]` against `∅` -/

/-- **The raw cut of `∅` and `[±ℓ(X)]`** at sites with `ℓ`: the plain ray `[ℓ(X)]`. -/
theorem frozenCut_empty_oneRay {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} (h : L ℓ) :
    (frozenCut hMGU L (emptyConstellation signature) (oneRay b ℓ X)).PresentationEquivalent
      (RawConstellation.ofList [unaryStar (unaryApp ℓ.colour X)]) := by
  obtain ⟨e₁⟩ := frozenContraction_congr hMGU (L := L)
    ⟨RawConstellation.disjointUnion_empty_left (oneRay b ℓ X)⟩
  obtain ⟨e₂⟩ := frozenContraction_of_unlinked hMGU (L := L)
    (oneRay_unlinked (b := b) (ℓ := ℓ) (siteColours_le_selectStable L))
  rw [freeze_oneRay h] at e₂
  exact ⟨e₁.trans e₂⟩

/-- **Two plain rays at distinct sites are not one presentation.** -/
theorem not_equivalent_plain_oneRay {ℓ ℓ' : StableSite} (h : ℓ ≠ ℓ') :
    ¬ (RawConstellation.ofList [unaryStar (unaryApp ℓ.colour X)]).PresentationEquivalent
      (RawConstellation.ofList [unaryStar (unaryApp ℓ'.colour X)]) := by
  intro e
  obtain ⟨k', p', π, hr⟩ := exists_ray_of_equivalent e (k := 0) (p := 0)
    (x := unaryApp ℓ.colour X) rfl
  obtain ⟨q, hq⟩ := rayRef_singleton hr
  have hq' : unaryApp ℓ.colour (Term.rename π X) = unaryApp ℓ'.colour X := hq
  exact h (unaryApp_site_inj hq').1

variable {i : Nat} {w x : SequentVertex} {ρ : SiteRelocation}

/-- **(R) fails up to presentation.** For `f = ∅`, a member of `⊢ Xᵢ^⊥` at `w`, and `g = [+x(X)]`,
a member of `⊢ Xᵢ` at `x`, the wired cut is `[w(X)]`, the residue at `w`, and the raw cut at `x` of
`f`, relocated (it is `∅` again), with `g` is `[x(X)]`. Up to the sites of plain rays they are the
same. -/
theorem raw_wired_not_equivalent (hap : PlacedApart [(.negAtom i, w), (.negAtom i, x)])
    (hρ : MovesPlacement ρ [(Formula.negAtom i, w)] [(Formula.negAtom i, x)]) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      placed [((Formula.negAtom i).dual, x)] (oneRay true (.address x) X) ∧
      PlainSiteEquivalent
        (wiredCut hMGU (.negAtom i) w x (emptyConstellation signature) (oneRay true (.address x) X))
        (frozenCut hMGU (formulaSites (.negAtom i) x) (ρ.relocate (emptyConstellation signature))
          (oneRay true (.address x) X)) ∧
      ¬ (wiredCut hMGU (.negAtom i) w x (emptyConstellation signature)
          (oneRay true (.address x) X)).PresentationEquivalent
        (frozenCut hMGU (formulaSites (.negAtom i) x) (ρ.relocate (emptyConstellation signature))
          (oneRay true (.address x) X)) := by
  have hf : placed [(.negAtom i, w)] (emptyConstellation signature) := empty_placed_negAtom i w
  have hg := oneRay_admissible_atom i x
  have hwx : w ≠ x := ne_of_placedApart hap
  have hempty : ρ.relocate (emptyConstellation signature) = emptyConstellation signature := rfl
  refine ⟨hf, hg.1, wiredCut_same_frozenCut hMGU (Γ := []) (Δ := []) hap hf hg.1 hρ, ?_⟩
  -- the wired cut is the raw cut at `w`, as `g` is admissible
  have hgap : PlacedApart [((Formula.negAtom i).dual, x)] := List.pairwise_singleton _ _
  have hgap' : PlacedApart [((Formula.negAtom i).dual, w)] := List.pairwise_singleton _ _
  obtain ⟨σ, hσ⟩ := exists_movesPlacement_apart (Θ := [((Formula.negAtom i).dual, x)])
    (Θ' := [((Formula.negAtom i).dual, w)]) rfl hgap hgap'
  have hmove : σ.map (.address x) = .address w := by
    cases hσ with
    | cons _ h _ => exact h.root
  have e₁ := wiredCut_of_admissible_right hMGU (Γ := []) (Δ := []) hap hf hg.1 hg.2 hσ
  rw [relocate_oneRay, hmove] at e₁
  have e₂ := frozenCut_empty_oneRay hMGU (L := formulaSites (.negAtom i) w) (b := true)
    (ℓ := .address w) rfl
  have e₃ := frozenCut_empty_oneRay hMGU (L := formulaSites (.negAtom i) x) (b := true)
    (ℓ := .address x) rfl
  intro h
  rw [hempty] at h
  obtain ⟨a₁⟩ := e₁
  obtain ⟨a₂⟩ := e₂
  obtain ⟨a₃⟩ := e₃
  obtain ⟨a⟩ := h
  exact not_equivalent_plain_oneRay (fun e => hwx (StableSite.address.inj e))
    ⟨(a₂.symm.trans a₁.symm).trans (a.trans a₃)⟩

/-! ### `∅` against `∅` -/

/-- **(R) asks for two members.** `∅` is a member of `⊢ Xᵢ^⊥` at `w`, and not of `⊢ Xᵢ` at `x`. The
wired cut of `∅` with `∅` has a star, the wire of the leaf that neither holds, both of its rays
frozen; the raw cut at `x` has none. So they differ even up to the sites of plain rays. -/
theorem raw_wired_not_same_empty (hap : PlacedApart [(.negAtom i, w), (.negAtom i, x)]) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      ¬ placed [((Formula.negAtom i).dual, x)] (emptyConstellation signature) ∧
      ¬ PlainSiteEquivalent
        (wiredCut hMGU (.negAtom i) w x (emptyConstellation signature)
          (emptyConstellation signature))
        (frozenCut hMGU (formulaSites (.negAtom i) x) (emptyConstellation signature)
          (emptyConstellation signature)) := by
  have hwx : w ≠ x := ne_of_placedApart hap
  refine ⟨empty_placed_negAtom i w, not_empty_placed_atom i x, fun h => ?_⟩
  -- the first stage: one star, its ray at `w` frozen
  obtain ⟨e₁⟩ := frozenCut_wire hMGU i hwx
  rw [wire_eq_ofPairs, freeze_wire (L := formulaSites (.negAtom i) w) (a := .address w)
    (b := .address x) rfl (fun e => hwx (StableSite.address.inj e).symm)] at e₁
  -- the second: the same star, its ray at `x` frozen
  let Y := RawConstellation.ofList [binaryStar (unaryApp (StableSite.address w).colour X)
    (siteRay false (.address x) X)]
  have hY : DependencyEdge Y (siteColours (formulaSites (.negAtom i) x)) → False := fun d => by
    have key : ∀ {k : Nat} (r : IndexedRay Y k),
        HasSelectedColour (siteColours (formulaSites (.negAtom i) x)) r.value →
          r.value = siteRay false (.address x) X := by
      intro k r hr
      obtain ⟨q, hq⟩ := rayRef_singleton r.rayRef_eq
      have hcases : ∀ q : Fin (binaryStar (unaryApp (StableSite.address w).colour X)
          (siteRay false (.address x) X)).1,
          (binaryStar (unaryApp (StableSite.address w).colour X)
            (siteRay false (.address x) X)).2 q = unaryApp (StableSite.address w).colour X ∨
          (binaryStar (unaryApp (StableSite.address w).colour X)
            (siteRay false (.address x) X)).2 q = siteRay false (.address x) X := by
        intro q
        show (if q.val = 0 then _ else _) = _ ∨ (if q.val = 0 then _ else _) = _
        split
        · exact .inl rfl
        · exact .inr rfl
      rcases hcases q with h | h
      · rw [hq.trans h] at hr
        exact absurd hr (PlainTerm.not_hasSelectedColour
          (plainTerm_unaryApp plainTerm_X))
      · exact hq.trans h
    have hl := key d.left d.dual.1
    have hr := key d.right d.dual.2.1
    have hd := Dual.mono (siteColours_le_selectStable _) d.dual
    rw [hl, hr] at hd
    simpa using ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1
  obtain ⟨e₂⟩ := frozenContraction_congr hMGU (L := formulaSites (.negAtom i) x)
    ⟨(e₁.disjointUnion (RawConstellation.PresentationEquiv.refl
      (emptyConstellation signature))).trans (RawConstellation.disjointUnion_empty_right Y)⟩
  obtain ⟨e₃⟩ := frozenContraction_of_unlinked hMGU hY
  -- the raw cut has no star
  obtain ⟨e₄⟩ := frozenContraction_congr hMGU (L := formulaSites (.negAtom i) x)
    ⟨RawConstellation.disjointUnion_empty_left (emptyConstellation signature)⟩
  obtain ⟨e₅⟩ := frozenContraction_of_unlinked hMGU
    (L := formulaSites (.negAtom i) x) (Y := emptyConstellation signature) fun d => by
      have := d.left.found
      simp [emptyConstellation] at this
  -- so a star of the wired cut has no counterpart
  have hl := (PlainSiteEquivalent.of_equivalent ⟨e₂.trans e₃⟩).symm.trans
    (h.trans (PlainSiteEquivalent.of_equivalent ⟨e₄.trans e₅⟩))
  obtain ⟨e⟩ := hl
  have ho : (((freeze (formulaSites (.negAtom i) x) Y).mapRays
      forgetSite) 0).isSome := by
    rw [isSome_mapRays]
    show ((Y.mapRays (freezeRay _)) 0).isSome
    rw [isSome_mapRays]
    rfl
  have := (e.occurrence.forward ⟨0, ho⟩).property
  rw [isSome_mapRays] at this
  simp [freeze, RawConstellation.mapRays, emptyConstellation] at this

end Limits

end TranscendentalSyntax.MLL.LocalisedStellar
