import Experiments.CaseTyped.InternalCompleteness

/-!
# R_c⁺: `≃_c` on arrows is equality of their relations (D-1, D-2)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is D-1 and D-2 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "D4: DT, with VDT": "D-1: the probes give ≃_c ⇒ R_f = R_g"; "D-2: D1-b
in full, with (⇐) by F2"). It proves the target `equivCIffRel` of `CaseTyped.Targets`, DT's D1-b:
two non-empty R_c-shaped candidates at the arrows' placement `{i : A, o : B}` are `≃_c` iff their
closed-point relations `R_f` (`ArrowRel`) are equal. The plan's §5 calls the module `Probes`; it is
named for its content, the relation of an arrow, of which the probes are one half.

**What it proves.**
- *D-2, the verdict depends on an arrow only through its relation* (`psh_iff_of_arrowRel`; DT
  report §1.5, step 4: "The count depends on f only through Graph(f)"): for two arrow-shaped,
  typed, non-empty constellations `f` and `g` with well-shaped splits and one relation, at any
  location where the input and the output are case-typed, `f ⊎ T` and `g ⊎ T` have the same
  verdict for every `T`, interface test or not. The proof is F2's RIT
  (`RelationalCorrespondence.psh_of_oracle`) along an explicit correspondence
  (`arrowCorrespondence`): every star of `f` stands for every star of `g`, every star of `T` for
  itself, and rays stand for each other when they have one sign and one site (`arrowStarRel`,
  `arrowPortRel`). Partners correspond, since the arrows' rays are at two case-typed sites, where
  partners depend on signs and sites only (`partnerC_arrowCorr_iff`); skeleton labels correspond,
  an arrow's stars sharing one label, its split's or its one star's, and its end labels recording
  sign and site only (`sameVertexLabel_arrowCorr_iff`, `sameEndLabel_arrowCorr_iff`); ground port
  relations correspond, since a ground tuple of a star of `f` is a pair of `R_f`, so of `R_g`, which
  a star of `g` realises (`groundPortRel_arrow_transfer`). H3_c moves along it
  (`h3c_of_arrowRel`), so `𝒰_c`'s membership of `f ⊎ T` does not depend on `f` (DT's step 1). At
  the arrows' placement this is `equivC_of_arrowRel`.
- *D-1, the graph probes* (`psh_graphProbe_iff`; DT report §1.5, step 5: "the probe [−i(c)]⊎[+o(d)]
  passes iff d ∈ R_f(c)"; VDT report l. 162): the probe `graphProbe i o c d`, IC6's point with
  consumers (`pointConsumers`) with one guard, is a typed interface test of `⊢ A^⊥, B` for closed
  values `c` and `d` (`testUniverse_graphProbe`). An arrow passes it iff `(c, d) ∈ R_f`: forwards
  through IC6's path diagram and F3's tree lemma (`psh_graphProbe_of_arrowRel`, by
  `exists_correctSaturated_arrowPair` and `pSh_arrowPair`); backwards because a correct saturated
  diagram has a vertex at a star of `f`, every edge having an end there, whose input and output
  rays saturation links to the point and to the consumer, and a sorted ground solution (F1) sends
  their payloads to `c` and `d` (`arrowRel_of_psh_graphProbe`). So `≃_c` arrows have one relation
  (`arrowRel_iff_of_equivC`), the pairs of a relation being closed values (`isValue_of_arrowRel`).
- *`equivCIffRel`* (`equivC_iff_arrowRel` at any sort signature with a sort oracle;
  `equivCIffRel_holds` at the generated types, through `SortOracle.gen`).
- *D1-c, its first half* (DT report §1.5, ll. 221–222, Corollary D1-c): the fibre of `R_f` at a
  closed input is empty or the instance set of one term of `T_B`, the covering star's output
  payload with the guard's variables sent to their values, the covering star being unique by the
  split shape (`exists_instanceSet_fibre`); and an arrow is exhaustive at its input iff `R_f` is
  total (`exhaustiveAt_iff_arrowRel`). With D1-b, `f ↦ R_f` maps the `≃_c`-classes of non-empty
  candidates injectively to partial maps from `V_A` to DT's `Real⁺(B)`, the instance sets of terms
  of `T_B` (DT report l. 16; a single guard's, not the finite unions of `Realisable`), the
  exhaustive ones to total maps.

**How DT's cyclic case enters.** It does not. DT's proof of (⇐) (DT report §1.5, steps 2–4) reads
the verdict through a normal form of the component of `f`: a tree, or, when the test's vertex `X`
holding the `−i` rays is the vertex `Y` holding the `+o` rays, a 2-cycle with 0 classes or
infinitely many (step 3), whose verdict is a closed-walk condition (step 4). RIT needs no such
form: `RelationalCorrespondence.transfer` moves each correct saturated diagram of `f ⊎ T` over its
own graph, cyclic covers of every number of sheets included, each sheet's copy of a star of `f`
going to a star of `g` with the same ground tuple; shadow classes then correspond one to one
(`RelationalCorrespondence.shadowClassCount_iff`), so for every `n` the two pairs both have `n`
classes or neither has, finiteness included. So `X = Y` gets the same count, `0`, `1` or none,
for both arrows, with no cycle analysis, as the plan's Finding 3 expects; C1 (H's (P1), VTb's
covering lemma) is not used. The probes of D-1 are trees (a point, a star of the arrow, a
consumer), so D-1 needs none either.

**Source contract.**
- DT's final report: l. 12 (R_c-shaped candidates), ll. 14–15 (`Graph(f)`, `R_f`), §1.5
  ll. 193–219 (D1-b, its statement l. 197, the five steps ll. 203–219, Lemma 0 l. 200), l. 198 (the
  empty candidate), l. 117 (graph probes, Study 3 §7) and l. 130 (`f ↦ R_f` embeds the
  candidates).
- VDT's final report, §1, claim 3, ll. 152–182 (D1-b re-derived, the probe at l. 162), and its
  table, l. 20.
- The DT/GC record 7236434619 §1 ("Equality (D1-b, D1-c). On non-empty R_c-shaped candidates, ≃_c
  is exactly equality of the relation R_f"), and the VDT record 7238091634 §1.
- The plan, §0 Finding 3 (RIT's corollaries include "the (⇐) direction of D1-b"; cycles later) and
  §3, D-1 and D-2.

**What is not claimed.**
- D1-c's second half, that every partial map from `V_A` to `Real⁺(B)` is realised by a
  candidate, a ground split `{[+i(c), −o(t_c)]}` with `⟦t_c⟧` the value at `c`: it needs that split
  shown R_c-shaped, every branch admissible-shaped in R00's sense included, and is left. So the
  correspondence of classes with maps (TFa's hypothesis) is proved injective here, not bijective.
  Nor that the members of `⊢ A^⊥, B` are candidates (D1-a, J1).
- DT's normal form of the verdict (steps 2–3), D1-d (the `⅋`-codomain), D1-e, D1-a (the members are
  the exhaustive splits, J1), the copy and discard laws and D4 (`copyLaw`): later steps.
- Anything at other placements, or for the empty candidate, which the target excludes (DT report
  l. 198: "∅ is the only candidate with empty R"; the hypothesis `∃ k, (f k).isSome`).

**Choices made here.**
- *D-2 by RIT, not by a normal form.* The plan names two routes: transfer along F2's
  correspondence, or a normal form that both arrows reach through η-ref, `equivC_replaceStar` and
  `equivC_oneValue`. The first is taken. It needs no normal form of candidates, which would rest on
  η-ref's factorisation of a guard's ground instances, a lemma that F2 leaves unproved
  (`CaseTyped.RelationalInvariance`, "VH's exhaustiveness"); and it holds against every test.
- *The correspondence relates every star of `f` to every star of `g`*: RIT asks only that each
  ground tuple of a star be realised by some star standing for it, which equal relations give.
- *The probe's consumer carries the empty sort context* (`graphProbe_eq`): its guard is closed.
- *The empty candidate is excluded* by hypothesis, as in the target.

**Choice.** The correspondence and its lemmas, the ground transfer, the probes' universe,
`arrowRel_of_psh_graphProbe` (with a choice-free oracle) and the fibres (`exists_instanceSet_fibre`,
`exhaustiveAt_iff_arrowRel`) use no choice.
`RelationalCorrespondence.h3c` decides by excluded middle whether a star is an alternative, so
`h3c_of_arrowRel`, and with it
`psh_of_arrowRel`, `psh_iff_of_arrowRel` and `equivC_of_arrowRel`, use `Classical.choice`; so does
IC6's `pSh_arrowPair`, through F3's `pSh_of_tree`, and with it `psh_graphProbe_of_arrowRel`,
`psh_graphProbe_iff`, `arrowRel_of_equivC`, `arrowRel_iff_of_equivC`, `equivC_iff_arrowRel` and
`equivCIffRel_holds`.

**Ledger** (plan §4). Scope: base. Generated here: `equivCIffRel_holds`, `equivC_iff_arrowRel`,
`equivC_of_arrowRel`, `psh_iff_of_arrowRel`, `arrowRel_iff_of_equivC`, `arrowRel_of_equivC` and
`psh_graphProbe_iff` (G1.eqc, given S0.*), and `exists_instanceSet_fibre` and
`exhaustiveAt_iff_arrowRel` (G1.rel, given S0.*). Support: the correspondence and its lemmas
(S0.psh, S0.duality, S0.H3c, S0.sequent), the relation's ground instances (S0.sequent, S0.pres),
the graph probes (S0.interface, S0.psh) and `restrictCtx_eq_some` (S0.universe). Supplied here:
nothing.

**Imports.** `CaseTyped.InternalCompleteness`, for IC6's machinery on an arrow against a point with
consumers (`ArrowShape`, `arrowShape_of_rcShaped`, `pointConsumers`, `partnerC_arrowPair`,
`partnerC_arrowPair_signed`, `exists_correctSaturated_arrowPair`, `pSh_arrowPair`,
`arrowLocation_isCaseTyped`, `plainTerm_of_typed_rayRef`, `inT_of_rayTyped`); through it
`CaseTyped.ArrowPlacement` (the arrows' location), `CaseTyped.RelationalInvariance` (F2:
`RelationalCorrespondence`, its transfer and `h3c`, `GroundPortRel`, `StarGround`),
`CaseTyped.TreeComponents` (F3, `LinkDiagram.partnerC_endPort`,
`LinkDiagram.linkable_of_hasPartner`) and `CaseTyped.Grounding` (F1, `SortOracle.gen`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The relation of an arrow, star by star -/

section Relation

variable {L : Location S} {i o : StableSite} {Φ : RawConstellation signature}

/-- **A pair of the relation from a sorted ground instance of a star** (support; ledger
S0.sequent): the star's input and output payloads under the substitution. -/
theorem arrowRel_of_starGround {k p q : Nat} {s : RawStar signature} {ζ : Nat → Term signature}
    {π t : Term signature} (hs : Φ k = some s) (hz : StarGround L s ζ)
    (hp : Φ.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hq : Φ.rayRef k q = some (LocalisedStellar.siteRay false o t)) :
    ArrowRel S L i o Φ (Term.subst ζ π) (Term.subst ζ t) := by
  obtain ⟨Γ, hΓ, hcl, -⟩ := hz
  obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact ⟨k, s, Γ, hs, hΓ, p', q', π, t, hp', hq', ζ, hcl, rfl, rfl⟩

/-- **A closed sorted substitution of a typed star extends to a sorted ground instance**
(support; ledger S0.pres): the variables of no sort go to `l`, a closed R00 payload. -/
theorem exists_starGround_of_closedSorted {s : RawStar signature} {Γ : SortCtx S}
    (hΓ : ∀ j, RayTyped S L Γ (s.2 j)) {σ : Nat → Term signature} (hσ : ClosedSorted S Γ σ) :
    ∃ ζ, StarGround L s ζ ∧ ∀ x, (Γ x).isSome = true → ζ x = σ x := by
  refine ⟨fun x => if (Γ x).isSome then σ x else branchTerm .left,
    ⟨Γ, hΓ, fun x s' hx => ?_, fun x hx => ?_⟩, fun x hx => ite_eq_left hx⟩
  · have e : (if (Γ x).isSome then σ x else branchTerm .left) = σ x := by rw [hx]; rfl
    show IsValue S s' (if (Γ x).isSome then σ x else branchTerm .left)
    rw [e]
    exact hσ x s' hx
  · have e : (if (Γ x).isSome then σ x else branchTerm .left) = branchTerm .left := by
      rw [hx]; rfl
    show Term.Ground (if (Γ x).isSome then σ x else branchTerm .left) ∧
      R00Payload S Γ (if (Γ x).isSome then σ x else branchTerm .left)
    rw [e]
    exact ⟨ground_branchTerm _, plainTerm_branchTerm _,
      fun y hy => absurd hy (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) y),
      noGenCtor_branchTerm _⟩

/-- **A pair of the relation is a sorted ground instance of a star** (support; ledger
S0.sequent): `ArrowRel`'s closed sorted substitution, extended to the R00 variables, which the
input and output payloads at the two case-typed sites do not have. -/
theorem exists_starGround_of_arrowRel (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    {x y : Term signature} (h : ArrowRel S L i o Φ x y) :
    ∃ k s ζ, Φ k = some s ∧ StarGround L s ζ ∧
      (∃ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π) ∧ Term.subst ζ π = x) ∧
      ∃ q t, Φ.rayRef k q = some (LocalisedStellar.siteRay false o t) ∧ Term.subst ζ t = y := by
  obtain ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩ := h
  obtain ⟨ζ, hζ, hag⟩ := exists_starGround_of_closedSorted hΓ hσ
  have hsorted : ∀ {ℓ : StableSite} {b : Bool} {u : Term signature}, L.IsCaseTyped ℓ →
      RayTyped S L Γ (LocalisedStellar.siteRay b ℓ u) → Term.subst ζ u = Term.subst σ u := by
    intro ℓ b u hct hr
    obtain ⟨τ, -, hτ⟩ := hct
    rcases payload_of_rayTyped hr with ⟨τ', -, hu⟩ | ⟨hn, -⟩
    · refine Term.subst_congr_hasVar _ _ fun z hz => hag z ?_
      obtain ⟨s', hs', -⟩ := InTWith.exists_of_hasVar hu hz
      rw [hs']
      rfl
    · rw [hτ] at hn
      cases hn
  refine ⟨k, s, ζ, hs, hζ, ⟨p.val, π, ?_, hsorted hcti (hp ▸ hΓ p)⟩, q.val, t, ?_,
    hsorted hcto (hq ▸ hΓ q)⟩
  · rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  · rw [rayRef_eq_rayAt hs, starRayAt_val, hq]

end Relation

/-! ## Two arrows against one test: the correspondence of their pairs -/

/-- **The stars of the correspondence between `f ⊎ T` and `g ⊎ T`** (support; ledger S0.psh):
every star of `f` stands for every star of `g`, and every star of the test for itself. -/
def arrowStarRel (f g : RawConstellation signature) (n n' : Nat) : Prop :=
  (n % 2 = 0 ∧ n' % 2 = 0 ∧ Occurs f (n / 2) ∧ Occurs g (n' / 2)) ∨ (n % 2 = 1 ∧ n' = n)

/-- **The rays of the correspondence** (support; ledger S0.psh): two site rays of one sign at one
site, and on the test's side one ray, itself. -/
def arrowPortRel (f g T : RawConstellation signature) (n n' p p' : Nat) : Prop :=
  ∃ (b : Bool) (ℓ : StableSite) (t t' : Term signature),
    (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t) ∧
      (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t') ∧
      (n % 2 = 1 → p' = p)

section Correspondence

variable {L : Location S} {i o : StableSite} {f g T : RawConstellation signature}

/-- **A test's star does not depend on the member** (support; ledger S0.pres). -/
theorem pairUnion_odd_congr {M M' : RawConstellation signature} {n : Nat} (hn : n % 2 = 1) :
    pairUnion M T n = pairUnion M' T n := by
  show RawConstellation.disjointUnion M T n = RawConstellation.disjointUnion M' T n
  unfold RawConstellation.disjointUnion
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Typed duality between two site rays, payload by payload** (support; ledger S0.duality): a
partner stays one when a payload is replaced by a plain one at a case-typed site. -/
theorem dualC_siteRay_congr {b c : Bool} {ℓ m : StableSite} {t t' u u' : Term signature}
    (ht : t' = t ∨ (PlainTerm t' ∧ L.IsCaseTyped ℓ))
    (hu : u' = u ∨ (PlainTerm u' ∧ L.IsCaseTyped m))
    (h : DualC L (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay c m u)) :
    DualC L (LocalisedStellar.siteRay b ℓ t') (LocalisedStellar.siteRay c m u') := by
  obtain ⟨u₀, hy, hpt, hpu, hc⟩ := h.of_siteRay rfl
  obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
  refine ⟨b, _, t', u', rfl, rfl, ?_, ?_, ?_⟩
  · rcases ht with rfl | ⟨h, -⟩
    · exact hpt
    · exact h
  · rcases hu with rfl | ⟨h, -⟩
    · exact hpu
    · exact h
  · rcases ht with rfl | ⟨-, h⟩
    · rcases hu with rfl | ⟨-, h⟩
      · exact hc
      · exact .inl h
    · exact .inl h

/-- **Typed duality between two site rays depends on a case-typed payload only through its
plainness** (support; ledger S0.duality). -/
theorem dualC_siteRay_congr_iff {b c : Bool} {ℓ m : StableSite} {t t' u u' : Term signature}
    (ht : t' = t ∨ (PlainTerm t ∧ PlainTerm t' ∧ L.IsCaseTyped ℓ))
    (hu : u' = u ∨ (PlainTerm u ∧ PlainTerm u' ∧ L.IsCaseTyped m)) :
    DualC L (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay c m u) ↔
      DualC L (LocalisedStellar.siteRay b ℓ t') (LocalisedStellar.siteRay c m u') :=
  ⟨dualC_siteRay_congr (ht.imp id fun h => ⟨h.2.1, h.2.2⟩) (hu.imp id fun h => ⟨h.2.1, h.2.2⟩),
    dualC_siteRay_congr (ht.imp Eq.symm fun h => ⟨h.1, h.2.2⟩)
      (hu.imp Eq.symm fun h => ⟨h.1, h.2.2⟩)⟩

/-- **Partners are dual rays** (support; ledger S0.duality), read at their references. -/
theorem partnerC_iff_dualC {X : RawConstellation signature} {k p j q : Nat} {x y : Term signature}
    (hx : X.rayRef k p = some x) (hy : X.rayRef j q = some y) :
    PartnerC L X k p j q ↔ DualC L x y := by
  constructor
  · rintro ⟨x', y', hx', hy', h⟩
    rw [hx] at hx'
    rw [hy] at hy'
    obtain rfl := Option.some.inj hx'
    obtain rfl := Option.some.inj hy'
    exact h
  · exact fun h => ⟨x, y, hx, hy, h⟩

/-- **A ray of the correspondence, with its two payloads** (support; ledger S0.duality): on the
arrows' side two plain payloads at a case-typed site, on the test's side one payload. -/
theorem arrowPortRel_payload (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hfT : Typed S L f) (hgT : Typed S L g) {n n' p p' : Nat}
    (hs : arrowStarRel f g n n') (hp : arrowPortRel f g T n n' p p') :
    ∃ (b : Bool) (ℓ : StableSite) (t t' : Term signature),
      (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t) ∧
      (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t') ∧
      (t' = t ∨ (PlainTerm t ∧ PlainTerm t' ∧ L.IsCaseTyped ℓ)) := by
  obtain ⟨b, ℓ, t, t', h, h', hodd⟩ := hp
  refine ⟨b, ℓ, t, t', h, h', ?_⟩
  rcases hs with ⟨hn, hn', -, -⟩ | ⟨hn, rfl⟩
  · rw [rayRef_pairUnion, ite_eq_left hn] at h
    rw [rayRef_pairUnion, ite_eq_left hn'] at h'
    refine .inr ⟨plainTerm_of_typed_rayRef hfT h, plainTerm_of_typed_rayRef hgT h', ?_⟩
    rcases hf.sign h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hcti
    · exact hcto
  · obtain rfl := hodd hn
    rw [rayRef_congr (pairUnion_odd_congr (M' := f) hn), h] at h'
    exact .inl (LocalisedStellar.siteRay_inj (Option.some.inj h')).2.2.symm

/-- **Partners correspond** (support; ledger S0.duality): two rays are partners iff the rays
standing for them are; the rays of an arrow are at the two case-typed sites, where partners depend
on signs and sites only. -/
theorem partnerC_arrowCorr_iff (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hfT : Typed S L f) (hgT : Typed S L g)
    {k k' j j' p p' q q' : Nat} (hk : arrowStarRel f g k k') (hj : arrowStarRel f g j j')
    (hp : arrowPortRel f g T k k' p p') (hq : arrowPortRel f g T j j' q q') :
    PartnerC L (pairUnion f T) k p j q ↔ PartnerC L (pairUnion g T) k' p' j' q' := by
  obtain ⟨b, ℓ, t, t', h₁, h₁', ht⟩ := arrowPortRel_payload hcti hcto hf hfT hgT hk hp
  obtain ⟨c, m, u, u', h₂, h₂', hu⟩ := arrowPortRel_payload hcti hcto hf hfT hgT hj hq
  rw [partnerC_iff_dualC h₁ h₂, partnerC_iff_dualC h₁' h₂']
  exact dualC_siteRay_congr_iff ht hu

/-- **At most one ray stands for a ray** (support; ledger S0.sequent): `g` has one ray of each
signed site in each star. -/
theorem arrowPortRel_functional (hg : ArrowShape i o g) {n n' p p₁ p₂ : Nat}
    (hs : arrowStarRel f g n n') (h₁ : arrowPortRel f g T n n' p p₁)
    (h₂ : arrowPortRel f g T n n' p p₂) : p₁ = p₂ := by
  obtain ⟨b, ℓ, t, t₁, hr, hr₁, ho₁⟩ := h₁
  obtain ⟨b', ℓ', t', t₂, hr', hr₂, ho₂⟩ := h₂
  rcases hs with ⟨-, hn', -, -⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [rayRef_pairUnion, ite_eq_left hn'] at hr₁ hr₂
    exact hg.uniq hr₁ hr₂
  · exact (ho₁ hn).trans (ho₂ hn).symm

/-- **A ray stands for at most one ray** (support; ledger S0.sequent). -/
theorem arrowPortRel_injective (hf : ArrowShape i o f) {n n' p₁ p₂ p' : Nat}
    (hs : arrowStarRel f g n n') (h₁ : arrowPortRel f g T n n' p₁ p')
    (h₂ : arrowPortRel f g T n n' p₂ p') : p₁ = p₂ := by
  obtain ⟨b, ℓ, t₁, t, hr₁, hr, ho₁⟩ := h₁
  obtain ⟨b', ℓ', t₂, t', hr₂, hr', ho₂⟩ := h₂
  rcases hs with ⟨hn, -, -, -⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [rayRef_pairUnion, ite_eq_left hn] at hr₁ hr₂
    exact hf.uniq hr₁ hr₂
  · exact (ho₁ hn).symm.trans (ho₂ hn)

/-- **Every site ray has a ray standing for it** (support; ledger S0.sequent): `g`'s star holds a
ray at each of the two signed sites, as `f`'s does. -/
theorem arrowPortRel_total (hf : ArrowShape i o f) (hg : ArrowShape i o g) {n n' p : Nat}
    (hs : arrowStarRel f g n n') {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p', arrowPortRel f g T n n' p p' := by
  rcases hs with ⟨hn, hn', -, hocc⟩ | ⟨hn, rfl⟩
  · have hr₀ := hr
    rw [rayRef_pairUnion, ite_eq_left hn] at hr₀
    rcases hf.sign hr₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨p', π', hp'⟩ := hg.input _ hocc
      refine ⟨p', true, _, t, π', hr, ?_, fun h => absurd h (by omega)⟩
      rw [rayRef_pairUnion, ite_eq_left hn']
      exact hp'
    · obtain ⟨p', t', hp'⟩ := hg.output _ hocc
      refine ⟨p', false, _, t, t', hr, ?_, fun h => absurd h (by omega)⟩
      rw [rayRef_pairUnion, ite_eq_left hn']
      exact hp'
  · refine ⟨p, b, ℓ, t, t, hr, ?_, fun _ => rfl⟩
    rw [rayRef_congr (pairUnion_odd_congr (M' := f) hn)]
    exact hr

/-- **Every site ray stands for a ray** (support; ledger S0.sequent). -/
theorem arrowPortRel_total' (hf : ArrowShape i o f) (hg : ArrowShape i o g) {n n' p' : Nat}
    (hs : arrowStarRel f g n n') {b : Bool} {ℓ : StableSite} {t' : Term signature}
    (hr : (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t')) :
    ∃ p, arrowPortRel f g T n n' p p' := by
  rcases hs with ⟨hn, hn', hocc, -⟩ | ⟨hn, rfl⟩
  · have hr₀ := hr
    rw [rayRef_pairUnion, ite_eq_left hn'] at hr₀
    rcases hg.sign hr₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨p, π, hp⟩ := hf.input _ hocc
      refine ⟨p, true, _, π, t', ?_, hr, fun h => absurd h (by omega)⟩
      rw [rayRef_pairUnion, ite_eq_left hn]
      exact hp
    · obtain ⟨p, t, hp⟩ := hf.output _ hocc
      refine ⟨p, false, _, t, t', ?_, hr, fun h => absurd h (by omega)⟩
      rw [rayRef_pairUnion, ite_eq_left hn]
      exact hp
  · refine ⟨p', b, ℓ, t', t', ?_, hr, fun _ => rfl⟩
    rw [rayRef_congr (pairUnion_odd_congr (M' := g) hn)]
    exact hr

/-- **Every star stands for some star** (support; ledger S0.sequent), when `g` has a star. -/
theorem arrowStarRel_exists {k₀' : Nat} (hg₀ : Occurs g k₀') {n : Nat}
    (hn : Occurs (pairUnion f T) n) : ∃ n', arrowStarRel f g n n' := by
  rcases occurs_pairUnion_cases hn with ⟨h0, hocc⟩ | ⟨h1, -⟩
  · refine ⟨2 * k₀', .inl ⟨h0, by omega, hocc, ?_⟩⟩
    rwa [show 2 * k₀' / 2 = k₀' by omega]
  · exact ⟨n, .inr ⟨h1, rfl⟩⟩

/-- **Some star stands for every star** (support; ledger S0.sequent), when `f` has a star. -/
theorem arrowStarRel_exists' {k₀ : Nat} (hf₀ : Occurs f k₀) {n' : Nat}
    (hn : Occurs (pairUnion g T) n') : ∃ n, arrowStarRel f g n n' := by
  rcases occurs_pairUnion_cases hn with ⟨h0, hocc⟩ | ⟨h1, -⟩
  · refine ⟨2 * k₀, .inl ⟨by omega, h0, ?_, hocc⟩⟩
    rwa [show 2 * k₀ / 2 = k₀ by omega]
  · exact ⟨n', .inr ⟨h1, rfl⟩⟩

/-- **A ray has a partner iff the ray standing for it has one** (support; ledger S0.duality). -/
theorem hasPartner_arrowCorr_iff (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hg : ArrowShape i o g) (hfT : Typed S L f) (hgT : Typed S L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀') {k k' p p' : Nat}
    (hk : arrowStarRel f g k k') (hp : arrowPortRel f g T k k' p p') :
    HasPartner L (pairUnion f T) k p ↔ HasPartner L (pairUnion g T) k' p' := by
  constructor
  · rintro ⟨j, q, hP⟩
    obtain ⟨b, ℓ, u, hy⟩ := hP.symm.siteRay
    obtain ⟨j', hj⟩ := arrowStarRel_exists hg₀ (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨q', hq⟩ := arrowPortRel_total hf hg hj hy
    exact ⟨j', q', (partnerC_arrowCorr_iff hcti hcto hf hfT hgT hk hj hp hq).mp hP⟩
  · rintro ⟨j', q', hP⟩
    obtain ⟨b, ℓ, u, hy⟩ := hP.symm.siteRay
    obtain ⟨j, hj⟩ := arrowStarRel_exists' hf₀ (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨q, hq⟩ := arrowPortRel_total' hf hg hj hy
    exact ⟨j, q, (partnerC_arrowCorr_iff hcti hcto hf hfT hgT hk hj hp hq).mpr hP⟩

/-! ### The skeleton's labels -/

/-- **A test star's alternatives do not depend on the member** (support; ledger S0.H3c): splits are
taken per side. -/
theorem altIn_odd_congr {M M' : RawConstellation signature} {n : Nat} (hn : n % 2 = 1)
    {d : StableSite} : AltIn L M T n d ↔ AltIn L M' T n d := by
  unfold AltIn
  constructor <;> rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact absurd h (by omega)
  · exact .inr ⟨hn, h⟩
  · exact absurd h (by omega)
  · exact .inr ⟨hn, h⟩

/-- **A test star's label does not depend on the member** (support; ledger S0.psh). -/
theorem vertexLabelOf_odd_congr {M M' : RawConstellation signature} {n : Nat} (hn : n % 2 = 1)
    {lab : VertexLabel} : VertexLabelOf L M T n lab ↔ VertexLabelOf L M' T n lab := by
  unfold VertexLabelOf
  simp only [altIn_odd_congr (M := M) (M' := M') hn]

/-- **A test ray's end label does not depend on the member** (support; ledger S0.psh). -/
theorem endLabelOf_odd_congr {M M' : RawConstellation signature} {n p : Nat} (hn : n % 2 = 1)
    {lab : EndLabel} : EndLabelOf L M T n p lab ↔ EndLabelOf L M' T n p lab := by
  unfold EndLabelOf
  simp only [altIn_odd_congr (M := M) (M' := M') hn,
    rayRef_congr (pairUnion_odd_congr (M := M) (M' := M') hn)]

/-- **A member's star and a test's star never share a label** (support; ledger S0.psh): an
alternative's label carries its side, and a star's label is its index. -/
theorem not_sameVertexLabel_of_mod {M : RawConstellation signature} {k j : Nat} (hk : k % 2 = 0)
    (hj : j % 2 = 1) : ¬ SameVertexLabel L M T k j := by
  intro h
  have hsk : sideOf k = false := by unfold sideOf; rw [hk]; rfl
  have hsj : sideOf j = true := by unfold sideOf; rw [hj]; rfl
  have hnalt : ¬ ∃ d, AltIn L M T k d := by
    rintro ⟨d, hd⟩
    rcases (h _).mp (.inl ⟨d, hd, rfl⟩) with ⟨d', -, he⟩ | ⟨-, he⟩
    · injection he with hs
      rw [hsk, hsj] at hs
      cases hs
    · cases he
  rcases (h _).mp (.inr ⟨hnalt, rfl⟩) with ⟨d', -, he⟩ | ⟨-, he⟩
  · cases he
  · injection he with he
    omega

/-- **With a second star, a star of an arrow is an alternative at its input** (support; ledger
S0.H3c), against any test. -/
theorem altIn_arrow_of_ne (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) : AltIn L f T (2 * k) i := by
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨p', π', hp'⟩ := hf.input k' hk'
  exact altIn_member.mpr ⟨hcti, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩

/-- **With a second star, a star of an arrow has its split's label** (support; ledger S0.psh). -/
theorem vertexLabelOf_arrow_of_ne (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) {lab : VertexLabel} :
    VertexLabelOf L f T (2 * k) lab ↔ lab = .alt false i := by
  have halt := altIn_arrow_of_ne (T := T) hcti hf hk hk' hne
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, rfl⟩)
    · rw [sideOf_two_mul, eq_of_isAlternative_arrow hf (altIn_member.mp hd)]
    · exact absurd ⟨i, halt⟩ hn
  · rintro rfl
    exact .inl ⟨i, halt, by rw [sideOf_two_mul]⟩

/-- **The stars of an arrow share one label** (support; ledger S0.psh): its split at the input, or
its one star. -/
theorem sameVertexLabel_arrow (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f) {k₁ k₂ : Nat}
    (h₁ : Occurs f k₁) (h₂ : Occurs f k₂) : SameVertexLabel L f T (2 * k₁) (2 * k₂) := by
  intro lab
  by_cases h : k₁ = k₂
  · subst h
    exact Iff.rfl
  · rw [vertexLabelOf_arrow_of_ne hcti hf h₁ h₂ (Ne.symm h),
      vertexLabelOf_arrow_of_ne hcti hf h₂ h₁ h]

/-- **The end label of a ray of an alternative is its bundle** (support; ledger S0.psh). -/
theorem endLabelOf_of_altIn {M : RawConstellation signature} {n p : Nat} {d : StableSite}
    (hd : AltIn L M T n d) {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t)) {lab : EndLabel} :
    EndLabelOf L M T n p lab ↔ lab = .bundle ℓ b := by
  constructor
  · rintro (⟨-, b', ℓ', t', hr', rfl⟩ | ⟨hn, -⟩)
    · rw [hr] at hr'
      obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
      rfl
    · exact absurd ⟨d, hd⟩ hn
  · rintro rfl
    exact .inl ⟨⟨d, hd⟩, b, ℓ, t, hr, rfl⟩

/-- **Two rays of an arrow share an end label iff they have one sign and one site** (support;
ledger S0.psh): bundles when the arrow has two stars or more, positions when it has one, and one
star has one ray of each signed site. -/
theorem sameEndLabel_arrow_iff (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f)
    {k₁ k₂ p q : Nat} (h₁ : Occurs f k₁) (h₂ : Occurs f k₂) {b c : Bool} {ℓ m : StableSite}
    {t u : Term signature} (hp : f.rayRef k₁ p = some (LocalisedStellar.siteRay b ℓ t))
    (hq : f.rayRef k₂ q = some (LocalisedStellar.siteRay c m u)) :
    SameEndLabel L f T (2 * k₁) p (2 * k₂) q ↔ b = c ∧ ℓ = m := by
  have hp' : (pairUnion f T).rayRef (2 * k₁) p = some (LocalisedStellar.siteRay b ℓ t) :=
    (rayRef_pairUnion_even f T k₁ p).trans hp
  have hq' : (pairUnion f T).rayRef (2 * k₂) q = some (LocalisedStellar.siteRay c m u) :=
    (rayRef_pairUnion_even f T k₂ q).trans hq
  have hsite : b = c → ℓ = m := by
    intro hbc
    rcases hf.sign hp with ⟨hb, hℓ⟩ | ⟨hb, hℓ⟩ <;> rcases hf.sign hq with ⟨hc, hm⟩ | ⟨hc, hm⟩
    · exact hℓ.trans hm.symm
    · rw [hbc, hc] at hb
      cases hb
    · rw [hbc, hc] at hb
      cases hb
    · exact hℓ.trans hm.symm
  by_cases h : k₁ = k₂
  · subst h
    constructor
    · intro hs
      by_cases hbc : b = c
      · exact ⟨hbc, hsite hbc⟩
      · exfalso
        have hpq : p ≠ q := by
          rintro rfl
          rw [hp] at hq
          exact hbc (LocalisedStellar.siteRay_inj (Option.some.inj hq)).1
        have hnalt : ¬ ∃ d, AltIn L f T (2 * k₁) d := by
          rintro ⟨d, hd⟩
          have he := (endLabelOf_of_altIn hd hq').mp
            ((hs _).mp ((endLabelOf_of_altIn hd hp').mpr rfl))
          injection he with _ hb'
          exact hbc hb'
        rcases (hs _).mp (.inr ⟨hnalt, rfl⟩) with ⟨hd, -⟩ | ⟨-, he⟩
        · exact hnalt hd
        · injection he with he
          exact hpq he
    · rintro ⟨rfl, rfl⟩
      obtain rfl := hf.uniq hp hq
      exact fun _ => Iff.rfl
  · have ha₁ := altIn_arrow_of_ne (T := T) hcti hf h₁ h₂ (Ne.symm h)
    have ha₂ := altIn_arrow_of_ne (T := T) hcti hf h₂ h₁ h
    constructor
    · intro hs
      have he := (endLabelOf_of_altIn ha₂ hq').mp
        ((hs _).mp ((endLabelOf_of_altIn ha₁ hp').mpr rfl))
      injection he with hℓ hb
      exact ⟨hb, hℓ⟩
    · rintro ⟨rfl, rfl⟩ lab
      rw [endLabelOf_of_altIn ha₁ hp', endLabelOf_of_altIn ha₂ hq']

/-- **Skeleton vertices correspond** (support; ledger S0.psh): an arrow's stars share one label on
both sides, a test's star keeps its own, and the two sides never meet. -/
theorem sameVertexLabel_arrowCorr_iff (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f)
    (hg : ArrowShape i o g) {k k' j j' : Nat} (hk : arrowStarRel f g k k')
    (hj : arrowStarRel f g j j') :
    SameVertexLabel L f T k j ↔ SameVertexLabel L g T k' j' := by
  rcases hk with ⟨hk0, hk0', hkf, hkg⟩ | ⟨hk1, rfl⟩ <;>
    rcases hj with ⟨hj0, hj0', hjf, hjg⟩ | ⟨hj1, rfl⟩
  · rw [show k = 2 * (k / 2) by omega, show j = 2 * (j / 2) by omega,
      show k' = 2 * (k' / 2) by omega, show j' = 2 * (j' / 2) by omega]
    exact iff_of_true (sameVertexLabel_arrow hcti hf hkf hjf)
      (sameVertexLabel_arrow hcti hg hkg hjg)
  · exact iff_of_false (not_sameVertexLabel_of_mod hk0 hj1) (not_sameVertexLabel_of_mod hk0' hj1)
  · exact iff_of_false (fun h => not_sameVertexLabel_of_mod hj0 hk1 fun lab => (h lab).symm)
      (fun h => not_sameVertexLabel_of_mod hj0' hk1 fun lab => (h lab).symm)
  · exact forall_congr' fun _ =>
      iff_congr (vertexLabelOf_odd_congr hk1) (vertexLabelOf_odd_congr hj1)

/-- **Within one skeleton vertex, keys correspond** (support; ledger S0.psh): the rays standing for
each other have one sign and one site, which is all an arrow's end labels record. -/
theorem sameEndLabel_arrowCorr_iff (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f)
    (hg : ArrowShape i o g) {k k' j j' p p' q q' : Nat} (hk : arrowStarRel f g k k')
    (hj : arrowStarRel f g j j') (hkj : SameVertexLabel L f T k j)
    (hp : arrowPortRel f g T k k' p p') (hq : arrowPortRel f g T j j' q q') :
    SameEndLabel L f T k p j q ↔ SameEndLabel L g T k' p' j' q' := by
  obtain ⟨b, ℓ, t, t', h₁, h₁', hp₁⟩ := hp
  obtain ⟨c, m, u, u', h₂, h₂', hq₁⟩ := hq
  rcases hk with ⟨hk0, hk0', hkf, hkg⟩ | ⟨hk1, rfl⟩ <;>
    rcases hj with ⟨hj0, hj0', hjf, hjg⟩ | ⟨hj1, rfl⟩
  · rw [rayRef_pairUnion, ite_eq_left hk0] at h₁
    rw [rayRef_pairUnion, ite_eq_left hj0] at h₂
    rw [rayRef_pairUnion, ite_eq_left hk0'] at h₁'
    rw [rayRef_pairUnion, ite_eq_left hj0'] at h₂'
    rw [show k = 2 * (k / 2) by omega, show j = 2 * (j / 2) by omega,
      show k' = 2 * (k' / 2) by omega, show j' = 2 * (j' / 2) by omega,
      sameEndLabel_arrow_iff hcti hf hkf hjf h₁ h₂, sameEndLabel_arrow_iff hcti hg hkg hjg h₁' h₂']
  · exact absurd hkj (not_sameVertexLabel_of_mod hk0 hj1)
  · exact absurd (fun lab => (hkj lab).symm) (not_sameVertexLabel_of_mod hj0 hk1)
  · obtain rfl := hp₁ hk1
    obtain rfl := hq₁ hj1
    exact forall_congr' fun _ => iff_congr (endLabelOf_odd_congr hk1) (endLabelOf_odd_congr hj1)

/-! ### Ground port relations -/

/-- **One star, one ground port relation** (support; ledger S0.pres). -/
theorem groundPortRel_congr {X Y : RawConstellation signature} {n n' : Nat} (h : X n = Y n')
    {gt : Nat → Term signature} : GroundPortRel L X n gt ↔ GroundPortRel L Y n' gt := by
  unfold GroundPortRel
  simp only [h, rayRef_congr h]

/-- **The payload of a ray of an arrow is fixed by its sign and its site** (support; ledger
S0.sequent): one star holds one ray of each signed site. -/
theorem ArrowShape.payload_eq (hf : ArrowShape i o f) {k p p' : Nat} {b : Bool}
    {ℓ : StableSite} {u u' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay b ℓ u))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay b ℓ u')) : u = u' := by
  have e : f.rayRef k p = some (LocalisedStellar.siteRay b ℓ u') := by
    rw [hf.uniq h h']
    exact h'
  exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans e))).2.2

/-- **A ground tuple of an arrow's star is one of a star of an arrow with a larger relation**
(support; ledger S0.psh; DT report §1.5, step 4: "the count depends on f only through Graph(f)"):
the tuple's input and output payloads are a pair of the first arrow's relation
(`arrowRel_of_starGround`), so of the second's, which some star of it realises
(`exists_starGround_of_arrowRel`), with the same ground site rays. -/
theorem groundPortRel_arrow_transfer (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    {Φ Ψ : RawConstellation signature} (hΦ : ArrowShape i o Φ) (hΨ : ArrowShape i o Ψ)
    (hΦT : Typed S L Φ) (hΨT : Typed S L Ψ)
    (hR : ∀ x y, ArrowRel S L i o Φ x y → ArrowRel S L i o Ψ x y) {k : Nat}
    {gt : Nat → Term signature} (h : GroundPortRel L (pairUnion Φ T) (2 * k) gt) :
    ∃ k' gt', Occurs Ψ k' ∧ GroundPortRel L (pairUnion Ψ T) (2 * k') gt' ∧
      ∀ p p' b ℓ u u', Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u) →
        Ψ.rayRef k' p' = some (LocalisedStellar.siteRay b ℓ u') → gt' p' = gt p := by
  obtain ⟨s, ζ, hs, hz, hgt⟩ := h
  rw [pairUnion_member] at hs
  have hk : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨p₀, π, hp₀⟩ := hΦ.input k hk
  obtain ⟨q₀, t, hq₀⟩ := hΦ.output k hk
  obtain ⟨k', s', ζ', hs', hz', ⟨p₀', π', hp₀', hπ⟩, q₀', t', hq₀', ht⟩ :=
    exists_starGround_of_arrowRel hcti hcto (hR _ _ (arrowRel_of_starGround hs hz hp₀ hq₀))
  have hk' : Occurs Ψ k' := by
    unfold Occurs
    rw [hs']
    rfl
  refine ⟨k', groundRays (pairUnion Ψ T) (2 * k') ζ', hk',
    ⟨s', ζ', (pairUnion_member Ψ T k').trans hs', hz', fun p r hr => groundRays_of_rayRef hr⟩, ?_⟩
  intro p p' b ℓ u u' hp hp'
  rw [groundRays_of_rayRef ((rayRef_pairUnion_even Ψ T k' p').trans hp'),
    hgt p _ ((rayRef_pairUnion_even Φ T k p).trans hp),
    LocalisedStellar.subst_underlying_siteRay _ _ _ (plainTerm_of_typed_rayRef hΨT hp'),
    LocalisedStellar.subst_underlying_siteRay _ _ _ (plainTerm_of_typed_rayRef hΦT hp)]
  have key : Term.subst ζ' u' = Term.subst ζ u := by
    rcases hΦ.sign hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hΦ.payload_eq hp hp₀, hΨ.payload_eq hp' hp₀', hπ]
    · rw [hΦ.payload_eq hp hq₀, hΨ.payload_eq hp' hq₀', ht]
  rw [key]

end Correspondence

/-! ## RIT for two arrows with one relation (D-2) -/

section SameRelation

variable {L : Location S} {i o : StableSite} {f g : RawConstellation signature}

/-- **The relational correspondence between `f ⊎ T` and `g ⊎ T`** (support; ledger S0.psh; plan
§3, D-2: "(⇐) by F2"; DT report §1.5, steps 1–4): for two arrows with one relation, every star of
`f` stands for every star of `g`, every star of the test `T` for itself, and rays stand for each
other when they have one sign and one site (`arrowStarRel`, `arrowPortRel`). The ground port
relations correspond because the relations are equal (`groundPortRel_arrow_transfer`). Nothing is
asked of `T`. -/
def arrowCorrespondence (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hg : ArrowShape i o g) (hfT : Typed S L f) (hgT : Typed S L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ x y, ArrowRel S L i o f x y → ArrowRel S L i o g x y)
    (hgf : ∀ x y, ArrowRel S L i o g x y → ArrowRel S L i o f x y)
    (T : RawConstellation signature) : RelationalCorrespondence L f T g T where
  star := arrowStarRel f g
  port := arrowPortRel f g T
  port_siteRay _ := fun ⟨b, ℓ, t, t', h, h', _⟩ => ⟨b, ℓ, t, t', h, h'⟩
  port_functional := arrowPortRel_functional hg
  port_injective := arrowPortRel_injective hf
  port_total hs := fun ⟨_, _, hP⟩ =>
    let ⟨_, _, _, hr⟩ := hP.siteRay
    arrowPortRel_total hf hg hs hr
  port_total' hs := fun ⟨_, _, hP⟩ =>
    let ⟨_, _, _, hr⟩ := hP.siteRay
    arrowPortRel_total' hf hg hs hr
  partners := hasPartner_arrowCorr_iff hcti hcto hf hg hfT hgT hf₀ hg₀
  ground_forth n gt h := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h' : GroundPortRel L (pairUnion f T) (2 * (n / 2)) gt := by
        rwa [show 2 * (n / 2) = n by omega]
      obtain ⟨k', gt', hk', hgr, hm⟩ := groundPortRel_arrow_transfer hcti hcto hf hg hfT hgT hfg h'
      have hocc : Occurs f (n / 2) := by
        obtain ⟨s, -, hs, -⟩ := h
        have ho : Occurs (pairUnion f T) n := by
          unfold Occurs
          rw [hs]
          rfl
        rcases occurs_pairUnion_cases ho with ⟨-, h0⟩ | ⟨h1, -⟩
        · exact h0
        · exact absurd h1 (by omega)
      refine ⟨2 * k', gt', .inl ⟨hn, by omega, hocc, by rwa [show 2 * k' / 2 = k' by omega]⟩,
        hgr, fun p p' hp => ?_⟩
      obtain ⟨b, ℓ, u, u', h₁, h₂, -⟩ := hp
      rw [rayRef_pairUnion, ite_eq_left hn] at h₁
      rw [rayRef_pairUnion_even] at h₂
      exact hm p p' b ℓ u u' h₁ h₂
    · refine ⟨n, gt, .inr ⟨hn, rfl⟩, (groundPortRel_congr (pairUnion_odd_congr hn)).mp h,
        fun p p' hp => ?_⟩
      obtain ⟨-, -, -, -, -, -, he⟩ := hp
      rw [he hn]
  ground_back n' gt' h := by
    rcases Nat.mod_two_eq_zero_or_one n' with hn | hn
    · have h' : GroundPortRel L (pairUnion g T) (2 * (n' / 2)) gt' := by
        rwa [show 2 * (n' / 2) = n' by omega]
      obtain ⟨k, gt, hk, hfr, hm⟩ := groundPortRel_arrow_transfer hcti hcto hg hf hgT hfT hgf h'
      have hocc : Occurs g (n' / 2) := by
        obtain ⟨s, -, hs, -⟩ := h
        have ho : Occurs (pairUnion g T) n' := by
          unfold Occurs
          rw [hs]
          rfl
        rcases occurs_pairUnion_cases ho with ⟨-, h0⟩ | ⟨h1, -⟩
        · exact h0
        · exact absurd h1 (by omega)
      refine ⟨2 * k, gt, .inl ⟨by omega, hn, by rwa [show 2 * k / 2 = k by omega], hocc⟩,
        hfr, fun p p' hp => ?_⟩
      obtain ⟨b, ℓ, u, u', h₁, h₂, -⟩ := hp
      rw [rayRef_pairUnion_even] at h₁
      rw [rayRef_pairUnion, ite_eq_left hn] at h₂
      exact (hm p' p b ℓ u' u h₂ h₁).symm
    · refine ⟨n', gt', .inr ⟨hn, rfl⟩, (groundPortRel_congr (pairUnion_odd_congr hn)).mp h,
        fun p p' hp => ?_⟩
      obtain ⟨-, -, -, -, -, -, he⟩ := hp
      rw [he hn]
  vertexLabel := sameVertexLabel_arrowCorr_iff hcti hf hg
  endLabel hk hj hkj hp hq := sameEndLabel_arrowCorr_iff hcti hf hg hk hj hkj hp hq

/-- **H3_c against a test does not depend on the arrow's relation** (support; ledger S0.H3c; DT
report §1.5, step 1: "Membership in 𝒰_c of f⊎T does not depend on f"): H3_c transfers along the
correspondence (`RelationalCorrespondence.h3c`), whose target's splits are `g`'s, well-shaped, and
the test's. -/
theorem h3c_of_arrowRel (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hg : ArrowShape i o g) (hfT : Typed S L f) (hgT : Typed S L g)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ x y, ArrowRel S L i o f x y → ArrowRel S L i o g x y)
    (hgf : ∀ x y, ArrowRel S L i o g x y → ArrowRel S L i o f x y)
    {T : RawConstellation signature} (h : H3c L f T) : H3c L g T :=
  (arrowCorrespondence hcti hcto hf hg hfT hgT hf₀ hg₀ hfg hgf T).h3c
    (fun _ hn' => arrowStarRel_exists' hf₀ hn')
    (fun hk hj hp hq => partnerC_arrowCorr_iff hcti hcto hf hfT hgT hk hj hp hq) h hgs
    h.splitsTest

/-- **Two arrows with one relation pass the same tests, forwards, with a sort oracle** (support;
ledger S0.psh; plan §3, D-2: "(⇐) by F2"): RIT along the correspondence
(`RelationalCorrespondence.psh_of_oracle`), the target pair in `𝒰_c` by `h3c_of_arrowRel`. Every
correct saturated diagram moves over its own graph, cyclic ones included, so DT's cyclic case
`X = Y` needs no analysis. -/
theorem psh_of_arrowRel (O : SortOracle S) (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hg : ArrowShape i o g) (hfT : Typed S L f) (hgU : UniverseOne L g)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ x y, ArrowRel S L i o f x y → ArrowRel S L i o g x y)
    (hgf : ∀ x y, ArrowRel S L i o g x y → ArrowRel S L i o f x y)
    {T : RawConstellation signature} (h : PSh L f T) : PSh L g T := by
  have hU := h.1.core
  exact (arrowCorrespondence hcti hcto hf hg hfT hgU.1 hf₀ hg₀ hfg hgf T).psh_of_oracle O
    ⟨hgU, hU.test, h3c_of_arrowRel hcti hcto hf hg hfT hgU.1 hgs hf₀ hg₀ hfg hgf hU.h3c⟩ h

/-- **Two arrows with one relation pass the same tests** (generated; ledger G1.eqc, given S0.*; DT
report §1.5, step 4, "The count depends on f only through Graph(f)", and D1-b (⇐)): against every
test, interface or not, at every location where the input and the output are case-typed. -/
theorem psh_iff_of_arrowRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hg : ArrowShape i o g)
    (hfU : UniverseOne L f) (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hR : ∀ x y, ArrowRel S L i o f x y ↔ ArrowRel S L i o g x y)
    (T : RawConstellation signature) : PSh L f T ↔ PSh L g T :=
  ⟨psh_of_arrowRel O hcti hcto hf hg hfU.1 hgU hgs hf₀ hg₀ (fun x y => (hR x y).mp)
      (fun x y => (hR x y).mpr),
    psh_of_arrowRel O hcti hcto hg hf hgU.1 hfU hfs hg₀ hf₀ (fun x y => (hR x y).mpr)
      (fun x y => (hR x y).mp)⟩

end SameRelation

/-- **D-2, D1-b's (⇐): two R_c-shaped arrows with one relation are `≃_c`** (generated; ledger
G1.eqc, given S0.*; DT report §1.5, D1-b; DT/GC record 7236434619 §1): at the arrows' placement,
for any sort signature with a sort oracle. They have the same verdict against every test, not only
against the interface tests (`psh_iff_of_arrowRel`). -/
theorem equivC_of_arrowRel (O : SortOracle S) {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
    {A B : CaseSort S.Base} (ha : κ a = some A) (hb : κ b = some B)
    {f g : RawConstellation signature} (hf : RcShaped κ (arrowPlacement a b) f)
    (hg : RcShaped κ (arrowPlacement a b) g) (hf₀ : ∃ k, (f k).isSome)
    (hg₀ : ∃ k, (g k).isSome)
    (hR : ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y) :
    EquivC (arrowLocation κ a b) f g := by
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  obtain ⟨k₀, hk₀⟩ := hf₀
  obtain ⟨k₀', hk₀'⟩ := hg₀
  exact fun T _ => psh_iff_of_arrowRel O hcti hcto (arrowShape_of_rcShaped ha hb hf)
    (arrowShape_of_rcShaped ha hb hg) ⟨hf.typed, hf.support⟩ ⟨hg.typed, hg.support⟩ hf.splits
    hg.splits hk₀ hk₀' hR T

/-! ## Graph probes (D-1) -/

/-- **The graph probe `[−i(c)] ⊎ [+o(d)]`** (support; ledger S0.interface; DT report §1.5, step 5:
"the probe [−i(c)]⊎[+o(d)] passes iff d ∈ R_f(c)"): a point at the input with one consumer at the
output, IC6's `pointConsumers` with one guard (`graphProbe_eq`). -/
def graphProbe (i o : StableSite) (c d : Term signature) : RawConstellation signature :=
  (point i c).disjointUnion (consumers o [d])

/-- **The graph probe is a point with one consumer** (support; ledger S0.interface), whatever the
guard's sort context. -/
theorem graphProbe_eq (i o : StableSite) (c d : Term signature) (Γ : SortCtx S) :
    graphProbe i o c d = pointConsumers i o c [(Γ, d)] :=
  rfl

/-- **Along an edge of a solved diagram, the payloads at its two ends agree** (support; ledger
S0.psh): at a port `⟨v, p⟩` holding a site ray, and at the edge's other end. -/
theorem LinkDiagram.subst_eq_of_endPort {X : RawConstellation signature} {R : LinkRelation}
    {δ : LinkDiagram X R} {ξ : Fin δ.graph.vertexCount → Nat → Term signature}
    (hξ : δ.Solves ξ) {e : Fin δ.graph.edgeCount} {b : Bool} {v : Fin δ.graph.vertexCount}
    {p : Nat} (he : δ.map.endPort e b = ⟨v, p⟩) {b₁ b₂ : Bool} {ℓ₁ ℓ₂ : StableSite}
    {u u' : Term signature}
    (hu : X.rayRef (δ.map.vertex v) p = some (LocalisedStellar.siteRay b₁ ℓ₁ u))
    (hup : PlainTerm u)
    (hu' : X.rayRef (δ.map.vertex (δ.map.endPort e (!b)).vertex) (δ.map.endPort e (!b)).position =
      some (LocalisedStellar.siteRay b₂ ℓ₂ u')) (hu'p : PlainTerm u') :
    Term.subst (ξ v) u = Term.subst (ξ (δ.map.endPort e (!b)).vertex) u' := by
  have h₁ := δ.rayRef_endPort e b
  rw [he] at h₁
  have e₁ : δ.endRay e b = LocalisedStellar.siteRay b₁ ℓ₁ u := Option.some.inj (h₁.symm.trans hu)
  have e₂ : δ.endRay e (!b) = LocalisedStellar.siteRay b₂ ℓ₂ u' :=
    Option.some.inj ((δ.rayRef_endPort e (!b)).symm.trans hu')
  have hE : δ.endTerm ξ e b = δ.endTerm ξ e (!b) := by
    cases b
    · exact hξ e
    · exact (hξ e).symm
  unfold LinkDiagram.endTerm at hE
  rw [e₁, e₂, he] at hE
  exact LocalisedStellar.subst_underlying_siteRay_inj hup hu'p hE

section GraphProbes

variable {L : Location S} {i o : StableSite} {f : RawConstellation signature}

/-- **A point with consumers at another site has no internal link** (support; ledger
S0.interface): its rays are `−` at `i` and `+` at `o`. -/
theorem noInternalLinks_pointConsumers (hio : i ≠ o) {x : Term signature} {G : GuardFamily S} :
    NoInternalLinks L (pointConsumers i o x G) := by
  intro k p j q r r' hr hr' hd
  have hsign : ∀ {m p r}, (pointConsumers i o x G).rayRef m p = some r →
      (∃ u, r = LocalisedStellar.siteRay false i u) ∨
        ∃ u, r = LocalisedStellar.siteRay true o u := by
    intro m p r h
    rcases rayRef_pointConsumers h with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨_, rfl⟩
  rcases hsign hr with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases hsign hr' with ⟨u', rfl⟩ | ⟨u', rfl⟩ <;>
    obtain ⟨w, hw, -⟩ := hd.of_siteRay rfl <;>
    obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj hw <;>
    first
      | exact absurd hb (by decide)
      | exact hio hℓ
      | exact hio hℓ.symm

/-- **An arrow passes the graph probe of a pair of its relation** (support; ledger S0.psh; DT
report §1.5, step 5, (⇐)): the star realising the pair links the point to the consumer, a correct
saturated path (`exists_correctSaturated_arrowPair`), and the skeleton is a tree, so it is the one
class (IC6's `pSh_arrowPair`, through F3). -/
theorem psh_graphProbe_of_arrowRel (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hfU : UniverseOne L f)
    (hfs : SplitsWellShaped L f) {c d : Term signature} (hTU : UniverseOne L (graphProbe i o c d))
    (hcg : Term.Ground c) (hcp : PlainTerm c) (hdg : Term.Ground d) (hdp : PlainTerm d)
    (h : ArrowRel S L i o f c d) : PSh L f (graphProbe i o c d) := by
  obtain ⟨k, s, Γ, hs, -, p, q, π, t, hp, hq, σ, -, hπ, ht⟩ := h
  have h₀ : f.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  have h₁ : f.rayRef k q.val = some (LocalisedStellar.siteRay false o t) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
  have hk : Occurs f k := by
    unfold Occurs
    rw [hs]
    rfl
  have hπp : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π :=
    fun _ _ _ h => plainTerm_of_typed_rayRef hfU.1 h
  have htp : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t) → PlainTerm t :=
    fun _ _ _ h => plainTerm_of_typed_rayRef hfU.1 h
  have hG : ∀ g ∈ ([((fun _ => none : SortCtx S), d)] : GuardFamily S), PlainTerm g.2 := by
    intro g hg
    rw [List.mem_singleton] at hg
    rw [hg]
    exact hdp
  rw [graphProbe_eq i o c d (fun _ => none : SortCtx S)] at hTU ⊢
  refine pSh_arrowPair hio hcti hcto hf hfU hfs hTU (List.pairwise_singleton _ _) hG hcp hπp htp hk
    ?_
  refine exists_correctSaturated_arrowPair hio hcti hcto hf hcp hG h₀ h₁ (hπp _ _ _ h₀)
    (htp _ _ _ h₁) (α := fun _ => c) (β := σ) ?_ (.inr ⟨0, Nat.one_pos, fun _ => d, ?_⟩)
  · rw [LocalisedStellar.subst_eq_self_of_ground hcg, hπ]
  · show Term.subst σ t = Term.subst (fun _ => d) d
    rw [LocalisedStellar.subst_eq_self_of_ground hdg, ht]

/-- **An arrow passing the graph probe of `(c, d)` relates `c` to `d`** (support; ledger S0.psh;
DT report §1.5, step 5, (⇒)): a correct saturated diagram has a vertex at a star of `f`, since
every star of the pair holds a ray with a partner and every edge has an end at `f`; saturation
links that star's input ray to the point and its output ray to the consumer; a sorted ground
solution (F1, `groundCorrect_of_correct`) then sends its input payload to `c` and its output
payload to `d`, a pair of `R_f` (`arrowRel_of_starGround`). With a sort oracle, choice-free for
`SortOracle.gen`. -/
theorem arrowRel_of_psh_graphProbe (O : SortOracle S) (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hfT : Typed S L f) {k₀ : Nat}
    (hk₀ : Occurs f k₀) {c d : Term signature} (hcg : Term.Ground c) (hcp : PlainTerm c)
    (hdg : Term.Ground d) (hdp : PlainTerm d) (h : PSh L f (graphProbe i o c d)) :
    ArrowRel S L i o f c d := by
  have hπp : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π :=
    fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  have htp : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t) → PlainTerm t :=
    fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  rw [graphProbe_eq i o c d (fun _ => none : SortCtx S)] at h
  have hG : ∀ g ∈ ([((fun _ => none : SortCtx S), d)] : GuardFamily S), PlainTerm g.2 := by
    intro g hg
    rw [List.mem_singleton] at hg
    rw [hg]
    exact hdp
  have hG0 : 0 < ([((fun _ => none : SortCtx S), d)] : GuardFamily S).length := Nat.one_pos
  obtain ⟨⟨hU, -⟩, rep, hrep, -, -⟩ := h
  have hδ := hrep ⟨0, Nat.one_pos⟩
  generalize rep ⟨0, Nat.one_pos⟩ = δ at hδ
  obtain ⟨ξ, hξ⟩ := δ.groundCorrect_of_correct O
    (δ.starTyped_of_typed (typed_pairUnion hfT hU.test.1)) (LinkDiagram.siteEdges_of_dualC δ) hδ.1
  -- Every edge has an end at a star of `f`, and the diagram has an edge.
  obtain ⟨w, hw⟩ : ∃ w : Fin δ.graph.vertexCount, δ.map.vertex w % 2 = 0 := by
    let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    obtain ⟨p, hp⟩ : ∃ p, HasPartner L (pairUnion f (pointConsumers i o c
        [((fun _ => none : SortCtx S), d)])) (δ.map.vertex v₀) p := by
      rcases occurs_arrowPair (δ.map.vertexDefined v₀) with ⟨hev, hocc⟩ | h1 | ⟨j, hj, hjl⟩
      · obtain ⟨p, π, hp⟩ := hf.input _ hocc
        refine ⟨p, 1, 0, ?_⟩
        rw [show δ.map.vertex v₀ = 2 * (δ.map.vertex v₀ / 2) by omega]
        exact partnerC_arrowPair_input hcti hcp hp (hπp _ _ _ hp)
      · obtain ⟨p, π, hp⟩ := hf.input k₀ hk₀
        refine ⟨0, 2 * k₀, p, ?_⟩
        rw [h1]
        exact (partnerC_arrowPair_input hcti hcp hp (hπp _ _ _ hp)).symm
      · obtain ⟨p, t, hp⟩ := hf.output k₀ hk₀
        refine ⟨0, 2 * k₀, p, ?_⟩
        rw [hj]
        exact (partnerC_arrowPair_output hcto hp (htp _ _ _ hp) hjl
          (hG _ (List.getElem_mem hjl))).symm
    obtain ⟨e, b, -⟩ := hδ.2 ⟨v₀, p⟩ (LinkDiagram.linkable_of_hasPartner hp)
    rcases partnerC_arrowPair hio hf (δ.partnerC_endPort e b) with ⟨hn, -⟩ | ⟨-, -, hm, -⟩ |
        ⟨hn, -⟩ | ⟨-, hm, -⟩
    · exact ⟨_, hn⟩
    · exact ⟨_, hm⟩
    · exact ⟨_, hn⟩
    · exact ⟨_, hm⟩
  obtain ⟨k, hk⟩ : ∃ k, δ.map.vertex w = 2 * k := ⟨δ.map.vertex w / 2, by omega⟩
  have hs : f k = some (δ.starAt w) := by
    have e : pairUnion f (pointConsumers i o c [((fun _ => none : SortCtx S), d)])
        (δ.map.vertex w) = f k := by
      rw [hk, pairUnion_member]
    exact e.symm.trans (Option.some_get (δ.map.vertexDefined w)).symm
  have hocc : Occurs f k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨p₀, π, hp₀⟩ := hf.input _ hocc
  obtain ⟨p₁, t, hp₁⟩ := hf.output _ hocc
  have hX₀ : (pairUnion f (pointConsumers i o c [((fun _ => none : SortCtx S), d)])).rayRef
      (δ.map.vertex w) p₀ = some (LocalisedStellar.siteRay true i π) := by
    rw [hk, rayRef_pairUnion_even]
    exact hp₀
  have hX₁ : (pairUnion f (pointConsumers i o c [((fun _ => none : SortCtx S), d)])).rayRef
      (δ.map.vertex w) p₁ = some (LocalisedStellar.siteRay false o t) := by
    rw [hk, rayRef_pairUnion_even]
    exact hp₁
  have hP₀ : HasPartner L (pairUnion f (pointConsumers i o c [((fun _ => none : SortCtx S), d)]))
      (δ.map.vertex w) p₀ := by
    rw [hk]
    exact ⟨1, 0, partnerC_arrowPair_input hcti hcp hp₀ (hπp _ _ _ hp₀)⟩
  have hP₁ : HasPartner L (pairUnion f (pointConsumers i o c [((fun _ => none : SortCtx S), d)]))
      (δ.map.vertex w) p₁ := by
    rw [hk]
    exact ⟨_, 0, partnerC_arrowPair_output hcto hp₁ (htp _ _ _ hp₁) hG0
      (hG _ (List.getElem_mem hG0))⟩
  obtain ⟨e₀, b₀, he₀⟩ := hδ.2 ⟨w, p₀⟩ (LinkDiagram.linkable_of_hasPartner hP₀)
  obtain ⟨e₁, b₁, he₁⟩ := hδ.2 ⟨w, p₁⟩ (LinkDiagram.linkable_of_hasPartner hP₁)
  -- The input ray is linked to the point, the output ray to the consumer.
  have hO₀ := δ.partnerC_endPort e₀ b₀
  rw [he₀] at hO₀
  have hO₁ := δ.partnerC_endPort e₁ b₁
  rw [he₁] at hO₁
  have hc : Term.subst (ξ w) π = c := by
    rcases partnerC_arrowPair_signed hio hf hO₀ hX₀ with ⟨-, -, hm, hq, -⟩ | ⟨⟨hb, -⟩, -⟩ |
        ⟨⟨hb, -⟩, -⟩ | ⟨⟨-, hℓ⟩, -⟩
    · rw [LinkDiagram.subst_eq_of_endPort hξ.solves he₀ hX₀ (hπp _ _ _ hp₀)
        (by rw [hm, hq]; exact rayRef_arrowPair_point) hcp,
        LocalisedStellar.subst_eq_self_of_ground hcg]
    · cases hb
    · cases hb
    · exact absurd hℓ hio
  have hd : Term.subst (ξ w) t = d := by
    rcases partnerC_arrowPair_signed hio hf hO₁ hX₁ with ⟨⟨hb, -⟩, -⟩ | ⟨⟨-, hℓ⟩, -⟩ |
        ⟨-, -, -, j, hm, hq, hj⟩ | ⟨⟨hb, -⟩, -⟩
    · cases hb
    · exact absurd hℓ.symm hio
    · have hj0 : j = 0 := by
        simp only [List.length_singleton] at hj
        omega
      subst hj0
      rw [LinkDiagram.subst_eq_of_endPort hξ.solves he₁ hX₁ (htp _ _ _ hp₁)
        (by rw [hm, hq]; exact rayRef_arrowPair_consumer hG0) hdp]
      exact LocalisedStellar.subst_eq_self_of_ground hdg _
    · cases hb
  have hz : StarGround L (δ.starAt w) (ξ w) := hξ.sorted w
  rw [← hc, ← hd]
  exact arrowRel_of_starGround hs hz hp₀ hp₁

/-- **The pairs of an arrow's relation are closed values** (support; ledger S0.pres): the input
payload is in `T_A`, the output payload in `T_B`, and the substitution is closed and sorted. -/
theorem isValue_of_arrowRel {A B : CaseSort S.Base} (hi : L.sortAt i = some A)
    (ho : L.sortAt o = some B) {x y : Term signature} (h : ArrowRel S L i o f x y) :
    IsValue S A x ∧ IsValue S B y := by
  obtain ⟨k, s, Γ, -, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩ := h
  have hπ : InT S Γ A π := inT_of_rayTyped hi (hp ▸ hΓ p)
  have ht : InT S Γ B t := inT_of_rayTyped ho (hq ▸ hΓ q)
  exact ⟨InTWith.subst hπ fun z s' hz => hσ z s' hz.1, InTWith.subst ht fun z s' hz => hσ z s' hz.1⟩

end GraphProbes

/-! ## D-1 and D-2 at the arrows' placement -/

section ArrowPlacement

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **The graph probe of two closed values is an interface test of `⊢ A^⊥, B`** (support; ledger
S0.interface): typed at the two roots, finite, and with no internal link, its two rays being at
two sites. -/
theorem testUniverse_graphProbe (ha : κ a = some A) (hb : κ b = some B) {c d : Term signature}
    (hc : IsValue S A c) (hd : IsValue S B d) :
    TestUniverse (arrowLocation κ a b) (graphProbe (rootSite 0) (rootSite 1) c d) := by
  rw [graphProbe_eq _ _ c d (fun _ => none : SortCtx S)]
  have hws : WellSortedFamily S B [((fun _ => none : SortCtx S), d)] := by
    intro g hg
    rw [List.mem_singleton] at hg
    rw [hg]
    exact isValue_iff_inT_none.mp hd
  exact ⟨⟨typed_pairUnion ((typed_point (isValue_iff_inT_none.mp hc)).arrow_input ha hb)
      ((typed_familyConsumers hws).arrow_output ha hb), _, supportBelow_pointConsumers⟩,
    noInternalLinks_pointConsumers rootSite_zero_ne_one⟩

/-- **D-1's probes: an arrow passes the graph probe of `(c, d)` iff `(c, d)` is in its relation**
(generated; ledger G1.eqc, given S0.*; DT report §1.5, step 5, "the probe [−i(c)]⊎[+o(d)] passes
iff d ∈ R_f(c)"; VDT report l. 162): for a non-empty R_c-shaped arrow, `c` a closed value of `A`
and `d` one of `B`. -/
theorem psh_graphProbe_iff (O : SortOracle S) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hf₀ : ∃ k, (f k).isSome) {c d : Term signature}
    (hc : IsValue S A c) (hd : IsValue S B d) :
    PSh (arrowLocation κ a b) f (graphProbe (rootSite 0) (rootSite 1) c d) ↔
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c d := by
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  obtain ⟨k₀, hk₀⟩ := hf₀
  have hsh := arrowShape_of_rcShaped ha hb hf
  exact ⟨arrowRel_of_psh_graphProbe O rootSite_zero_ne_one hcti hcto hsh hf.typed hk₀
      (ground_of_isValue hc) (InTWith.plainTerm hc) (ground_of_isValue hd) (InTWith.plainTerm hd),
    psh_graphProbe_of_arrowRel rootSite_zero_ne_one hcti hcto hsh ⟨hf.typed, hf.support⟩ hf.splits
      (testUniverse_graphProbe ha hb hc hd).1 (ground_of_isValue hc) (InTWith.plainTerm hc)
      (ground_of_isValue hd) (InTWith.plainTerm hd)⟩

/-- **D-1, one way: `≃_c` keeps the relation** (generated; ledger G1.eqc, given S0.*; plan §3, D-1,
"the probes give ≃_c ⇒ R_f = R_g"): a pair of `R_f` is a pair of closed values
(`isValue_of_arrowRel`), whose graph probe `f` passes, so `g` passes it, so the pair is in `R_g`
(`psh_graphProbe_iff`). -/
theorem arrowRel_of_equivC (O : SortOracle S) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hg : RcShaped κ (arrowPlacement a b) g)
    (hf₀ : ∃ k, (f k).isSome) (hg₀ : ∃ k, (g k).isSome) (h : EquivC (arrowLocation κ a b) f g)
    {x y : Term signature}
    (hxy : ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y) :
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y := by
  obtain ⟨hx, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
    (arrowLocation_sortAt_output.trans hb) hxy
  exact (psh_graphProbe_iff O ha hb hg hg₀ hx hy).mp
    ((h _ (testUniverse_graphProbe ha hb hx hy)).mp
      ((psh_graphProbe_iff O ha hb hf hf₀ hx hy).mpr hxy))

/-- **D-1: `≃_c` is at most equality of the relations** (generated; ledger G1.eqc, given S0.*;
DT report §1.5, D1-b (⇒); plan §3, D-1): two `≃_c` non-empty R_c-shaped arrows have one relation.
-/
theorem arrowRel_iff_of_equivC (O : SortOracle S) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hg : RcShaped κ (arrowPlacement a b) g)
    (hf₀ : ∃ k, (f k).isSome) (hg₀ : ∃ k, (g k).isSome) (h : EquivC (arrowLocation κ a b) f g)
    (x y : Term signature) :
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y :=
  ⟨arrowRel_of_equivC O ha hb hf hg hf₀ hg₀ h,
    arrowRel_of_equivC O ha hb hg hf hg₀ hf₀ fun T hT => (h T hT).symm⟩

/-- **`≃_c` is equality of the relations, at any sort signature with a sort oracle** (generated;
ledger G1.eqc, given S0.*; DT report §1.5, D1-b): D-1 (`arrowRel_iff_of_equivC`) and D-2
(`equivC_of_arrowRel`). -/
theorem equivC_iff_arrowRel (O : SortOracle S) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hg : RcShaped κ (arrowPlacement a b) g)
    (hf₀ : ∃ k, (f k).isSome) (hg₀ : ∃ k, (g k).isSome) :
    EquivC (arrowLocation κ a b) f g ↔
      ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y :=
  ⟨arrowRel_iff_of_equivC O ha hb hf hg hf₀ hg₀, equivC_of_arrowRel O ha hb hf hg hf₀ hg₀⟩

end ArrowPlacement

/-- **`equivCIffRel`, proved** (generated; ledger G1.eqc, given S0.*; DT/GC record 7236434619 §1;
DT report §1.5, D1-b, ll. 193–219; VDT report §1, claim 3a): on the generated types, through the
choice-free sort oracle `SortOracle.gen`. -/
theorem equivCIffRel_holds : equivCIffRel :=
  fun _ _ _ _ _ ha hb _ _ hf hg hf₀ hg₀ => equivC_iff_arrowRel SortOracle.gen ha hb hf hg hf₀ hg₀

/-! ## The fibres of an arrow's relation (D1-c, its first half) -/

section Fibres

variable {L : Location S} {i o : StableSite} {f : RawConstellation signature}

/-- **A sort context cut down to a star sorts only the star's variables** (support; ledger
S0.universe). -/
theorem restrictCtx_eq_some {Γ : SortCtx S} {s : RawStar signature} {x : Nat}
    {τ : CaseSort S.Base} (h : restrictCtx Γ s x = some τ) : x ∈ starVars s ∧ Γ x = some τ := by
  unfold restrictCtx at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- **The fibres of an arrow's relation are instance sets** (generated; ledger G1.rel, given S0.*;
DT report l. 15, "R_f(c) = ⟦t_kρ⟧ for the unique k with c = π_kρ, and ∅ if there is none", and
§1.5, ll. 221–222, Corollary D1-c): if `c`, closed, is related to something by an arrow with
well-shaped splits, then the outputs related to `c` are exactly the closed instances of one term of
`T_B`, the output payload `t` of the one star whose guard `π` covers `c`, with `π`'s variables sent
to their values. So `R_f` is a partial map from closed inputs to DT's `Real⁺(B)` (DT report l. 16),
the instance sets of terms of `T_B`. The star is unique since two guards with the common instance
`c` unify, which the split shape forbids. -/
theorem exists_instanceSet_fibre (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f)
    (hfs : SplitsWellShaped L f) {B : CaseSort S.Base} (ho : L.sortAt o = some B)
    {c d₀ : Term signature} (h₀ : ArrowRel S L i o f c d₀) :
    ∃ (Γ : SortCtx S) (u : Term signature), InT S Γ B u ∧
      ∀ d, ArrowRel S L i o f c d ↔ InstanceSet S Γ u d := by
  obtain ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ₀, hσ₀, hπ₀, -⟩ := h₀
  have hΓc : ∀ j, RayTyped S L (restrictCtx Γ s) (s.2 j) := RayTyped.restrictCtx hΓ
  have hσ₀c : ClosedSorted S (restrictCtx Γ s) σ₀ := fun x s' hx =>
    hσ₀ x s' (restrictCtx_eq_some hx).2
  obtain ⟨τi, hsi, hτi⟩ := hcti
  have hπ : InT S (restrictCtx Γ s) τi π := inT_of_rayTyped hτi (hp ▸ hΓc p)
  have ht : InT S (restrictCtx Γ s) B t := inT_of_rayTyped ho (hq ▸ hΓc q)
  have hground : ∀ x, x ∈ π.varList → Term.Ground (σ₀ x) := fun x hm => by
    obtain ⟨s', hs', -⟩ := InTWith.exists_of_hasVar hπ (Term.hasVar_of_mem_varList hm)
    exact ground_of_isValue (hσ₀c x s' hs')
  let ρ : Nat → Term signature := fun x => if x ∈ π.varList then σ₀ x else .var x
  have key : ∀ θ : Nat → Term signature, Term.subst θ (Term.subst ρ t) =
      Term.subst (fun x => if x ∈ π.varList then σ₀ x else θ x) t := by
    intro θ
    rw [SourceDualDescent.subst_subst]
    refine Term.subst_congr_hasVar _ _ fun x _ => ?_
    by_cases hm : x ∈ π.varList
    · show Term.subst θ (if x ∈ π.varList then σ₀ x else .var x) =
        (if x ∈ π.varList then σ₀ x else θ x)
      rw [ite_eq_left hm, ite_eq_left hm, LocalisedStellar.subst_eq_self_of_ground (hground x hm)]
    · show Term.subst θ (if x ∈ π.varList then σ₀ x else .var x) =
        (if x ∈ π.varList then σ₀ x else θ x)
      rw [ite_eq_right hm, ite_eq_right hm]
      rfl
  have hk₀ : f.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  have hk₁ : f.rayRef k q.val = some (LocalisedStellar.siteRay false o t) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
  refine ⟨restrictCtx Γ s, Term.subst ρ t, InTWith.subst ht fun x s' hx => ?_, fun d => ?_⟩
  · show InTWith S (Z2Var S (restrictCtx Γ s)) s' (if x ∈ π.varList then σ₀ x else .var x)
    by_cases hm : x ∈ π.varList
    · rw [ite_eq_left hm]
      exact InTWith.mono (fun _ _ h => h.elim) (hσ₀c x s' hx.1)
    · rw [ite_eq_right hm]
      exact .var hx
  constructor
  · rintro ⟨k', s', Γ', hs', hΓ', p', q', π', t', hp', hq', σ', hσ', hπ', ht'⟩
    have hk'₀ : f.rayRef k' p'.val = some (LocalisedStellar.siteRay true i π') := by
      rw [rayRef_eq_rayAt hs', starRayAt_val, hp']
    have hkk : k' = k := by
      apply Decidable.byContradiction
      intro hne
      have hk : Occurs f k := by
        unfold Occurs
        rw [hs]
        rfl
      have hk' : Occurs f k' := by
        unfold Occurs
        rw [hs']
        rfl
      have halt : ∀ {j j' : Nat}, Occurs f j → Occurs f j' → j' ≠ j → IsAlternative L f j i :=
        fun {j j'} hj hj' hne' => by
          obtain ⟨p₁, π₁, h₁⟩ := hf.input j hj
          obtain ⟨p₂, π₂, h₂⟩ := hf.input j' hj'
          exact ⟨⟨τi, hsi, hτi⟩, ⟨p₁, π₁, h₁⟩, j', hne', ⟨p₂, π₂, h₂⟩⟩
      exact hfs.disjoint k k' i (halt hk hk' hne) (halt hk' hk (Ne.symm hne)) (Ne.symm hne) _ _ _
        _ hk₀ hk'₀ ⟨σ₀, σ', hπ₀.trans hπ'.symm⟩
    subst hkk
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    have hππ : π' = π := hf.payload_eq hk'₀ hk₀
    have htt : t' = t := hf.payload_eq
      (by rw [rayRef_eq_rayAt hs', starRayAt_val, hq'] : f.rayRef k' q'.val = _) hk₁
    subst hππ htt
    refine ⟨σ', fun x s₀ hx => ?_, ?_⟩
    · obtain ⟨hm, hΓx⟩ := restrictCtx_eq_some hx
      obtain ⟨j, hj⟩ := mem_starVars.mp hm
      exact hσ' x s₀ (((hΓ' j).ctx_eq (hΓ j) hj).trans hΓx)
    · rw [key, ← ht']
      refine Term.subst_congr_hasVar _ _ fun x _ => ?_
      by_cases hm : x ∈ π'.varList
      · rw [ite_eq_left hm]
        exact eq_of_subst_eq_of_hasVar (hπ₀.trans hπ'.symm) (Term.hasVar_of_mem_varList hm)
      · exact ite_eq_right hm
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨k, s, restrictCtx Γ s, hs, hΓc, p, q, π, t, hp, hq,
      fun x => if x ∈ π.varList then σ₀ x else θ x, fun x s' hx => ?_, ?_, (key θ).symm⟩
    · show IsValue S s' (if x ∈ π.varList then σ₀ x else θ x)
      by_cases hm : x ∈ π.varList
      · rw [ite_eq_left hm]
        exact hσ₀c x s' hx
      · rw [ite_eq_right hm]
        exact hθ x s' hx
    · rw [← hπ₀]
      refine Term.subst_congr_hasVar _ _ fun x hx => ?_
      exact ite_eq_left (Term.mem_varList hx)

/-- **An arrow is exhaustive at its input iff its relation is total** (generated; ledger G1.rel,
given S0.*; DT report §1.5, l. 222, "Member classes correspond to total maps"): every closed value
of `A` is covered by a guard iff it is related to something, through the covering star's output
payload. -/
theorem exhaustiveAt_iff_arrowRel {A : CaseSort S.Base} (hf : ArrowShape i o f) :
    ExhaustiveAt S L i A f ↔ ∀ c, IsValue S A c → ∃ d, ArrowRel S L i o f c d := by
  constructor
  · intro h c hc
    obtain ⟨k, s, Γ, p, π, hs, hΓ, hp, θ, hθ, rfl⟩ := h c hc
    have hk : Occurs f k := by
      unfold Occurs
      rw [hs]
      rfl
    obtain ⟨q, t, hq⟩ := hf.output k hk
    obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
    exact ⟨_, k, s, Γ, hs, hΓ, p, q', π, t, hp, hq', θ, hθ, rfl, rfl⟩
  · intro h c hc
    obtain ⟨d, k, s, Γ, hs, hΓ, p, q, π, t, hp, -, σ, hσ, hπ, -⟩ := h c hc
    exact ⟨k, s, Γ, p, π, hs, hΓ, hp, σ, hσ, hπ⟩

end Fibres

end TranscendentalSyntax.MLL.CaseTyped
