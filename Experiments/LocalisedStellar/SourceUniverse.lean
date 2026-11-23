import Experiments.LocalisedStellar.Atoms
import TranscendentalSyntax.SharedVariables

/-!
# The localised stellar model: Def 5.14, and its constructions outside its universe

What the localised stellar model ((V0) in #58, C3) satisfies of ES2022 Def 5.14 in its own
universe, and what becomes of its constructions outside it. In the model, Def 5.14 holds at every
connective of the interpretation in both readings of Def 3.15 that the main library formalises.
Transplanted into ES2022's own universe of all constellations with all colours, or into the joint
universe of the axiom's two sites, with every negation taken there, the model's basis breaks
Def 5.14 at the axiom, and in the joint universe the axiom's vehicle is not in the par. These are
the counterexamples behind the model's hypothesis H1, relative orthogonality per formula location.
Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**Three universes, and which one each result is about.**
- *The model's universes* `𝒰ᵒ_L` (`Universe L`), each negation taken at the location of the
  formula negated (H1). Def 5.14 in both readings and `printed_adapter_fails` are about the model
  itself.
- *ES2022's universe*: all constellations, all colours (ES2022's default, p. 45, after Def 5.1),
  and Def 5.1's `⊥^1` counting classes (`OrthogonalUniv`, `negUniv`). The suffix `Univ` marks
  these counterparts, after the library's universe `univ` of all constellations
  (`PreBehaviour.orthogonalIn_univ`). The counterpart of the model's basis there is
  `Ωᵘ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` (`basisUniv`).
- *The joint universe* `𝒰ᵒ_{u,v}` (`Universe (jointSites u v)`) of the axiom `⊢ Xᵢ, Xᵢ^⊥` at the
  addresses `u ≠ v`: located and linear like the model's universes, but at both of the axiom's
  sites. Its par takes every negation there (`jointPar`, #298's global par), where the model's
  local par negates each operand at its own sites.

The counterexamples in the last two universes do not refute the model, whose universes are the
`𝒰ᵒ_L` at each formula's location. They refute its constructions transplanted into larger
universes, where the tests of one operand reach the sites of the other: that is why the model
takes each negation at the location of its formula (H1). Nor are they about ES2022's
interpretation over an arbitrary Def 6.1 basis: the basis transplanted is the model's.

**Its contract here** (the items and hypotheses of `LocalisedStellar.Core`'s header).
- Items 1, 4 and 5 [H3]: one-class counting on the library's ray-injective execution, in the joint
  universe through the gluing theorem of `LocalisedStellar.Atoms`, and over all constellations for
  all colours with no universe condition (`OrthogonalUniv`, by definition
  `OrthogonalOneClasses fun _ _ => True`).
- Item 2 [H4]: links of site rays, for every selection (`dual_siteRay_X`,
  `site_eq_of_dual_siteRay`).
- Item 3: on a located constellation, one class for the site colours is one class for all colours
  (`singleClass_all_iff`); the counterexamples hold for every selection of the relevant site's
  colour in both polarities, all colours among them (`axiom_not_disjoint_all`) and the site
  colours alone (`axiom_not_disjoint_sites`).
- Items 6–8 [H1, H2]: the negation, the basis and the par, transplanted (`negUniv`, `basisUniv`,
  `jointPar`). What is orthogonal in `𝒰ᵒ_L` to a pre-behaviour is orthogonal to it over all
  constellations (`negUniv_of_neg`, `LocalisedStellar.Core`'s `neg_subset_orthogonal` for all
  colours), so the model's tests of the generators are tests of `Ωᵘ` (`oneRay_testUniv`).
- Item 10: the axiom's vehicle `wire u v`.

**Def 5.14 in the model, in both readings** (`variableDisjoint_weak_of_apart`,
`tensor_operands_variableDisjoint_weak`, `par_operands_variableDisjoint_weak`,
`conclusions_variableDisjoint_weak`, `basis_variableDisjoint_weak`, and their `_strict` forms).
The model's own results (#367) give Def 5.14 at apart sites, at every tensor and par of the
interpretation, between the conclusions of a sequent and between the bases at distinct sites, in
the library's reading `PreBehaviour.Disjoint`, no link across. The main library's bridge
(`PreBehaviour.Disjoint.variableDisjoint_weak`, `PreBehaviour.Disjoint.variableDisjoint_strict`)
turns each into Def 5.14 in the weakest and in the strictest reading of Def 3.15 (`SharedWeak`,
`SharedStrict`), for every selection. The research probe states the weakest-reading forms "in
every reading"; that every reading of the three choices Def 3.15 leaves open lies between the two
is argued by hand in `SharedVariables`, so only the two readings are checked.

**ES2022's universe: Def 5.14 fails at the axiom.**
- *A test with a closed link.* `[−u(X), −v(X)] ⊎ [+v(X)]` (`closedLinkTest u v`) is a test of
  `Ωᵘ_i(u)` (`closedLinkTest_testUniv`): against each generator at `u` it is the path
  `generator — [−u, −v] — [+v]`, one class. It is not in `𝒰ᵒ_u`: it has rays at `v`.
- *It shares a variable, in the strictest reading,* with the member `[+v(X)]` of `⟦Xᵢ^⊥⟧_v^⊥`
  (`closedLinkTest_shares_member`) and with the test `[−v(X)]` of `Ωᵘ_j(v)`
  (`closedLinkTest_shares_test`); the member `[+u(X)]` of `Ωᵘ_i(u)` shares one with the
  closed-link test at `v` reaching `u` (`member_shares_closedLinkTest`).
- *So, for `⊢ Xᵢ, Xᵢ^⊥`,* with `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v = (⟦Xᵢ⟧_u^⊥ ⊗ ⟦Xᵢ^⊥⟧_v^⊥)^⊥` (Def 6.2,
  Remark 6.3, Def 5.18) over all constellations, the operands of its tensor are not disjoint
  (`axiom_tests_not_disjoint`, Def 5.16's hypothesis), and neither is the pair that Def 5.18 names
  (`axiom_members_not_disjoint`). For two positive atoms, neither are the tests that their tensor
  needs (`atoms_tests_not_disjoint`).

**The joint universe: Def 5.14 and the axiom fail** (#298's template, whose `crossed_test` is a
test of one operand at the other's sites).
- The closed-link test lies in `𝒰ᵒ_{u,v}` (`closedLinkTest_universe`) and is orthogonal there to
  every member of `Ωᵒ_i(u)` (`closedLinkTest_joint_test`); so is `[+v(X), −u(X)]` (`freeTest`,
  `freeTest_joint`). `[+v(X)]` is orthogonal there to every test of `Xᵢ` at `v`, the members of
  `⟦Xᵢ^⊥⟧_v` (`oneRay_joint_test`).
- With Def 5.18's negations taken in `𝒰ᵒ_{u,v}`, Def 5.14 fails for the axiom's tensor operands,
  in the strictest reading (`joint_axiom_not_disjoint`).
- The axiom's vehicle is not in the joint par (`wire_not_jointPar`): against the test
  `[+v(X), −u(X)] ⊎ [+v(X)]`, which lies in `𝒰ᵒ_{u,v}` and in `A^⊥ ⊙ B^⊥`, the wire's ray
  `−v(X)` has two partners. The model's local par realises the wire (`typed_realised`, in
  `LocalisedStellar.Atoms`). So a located, linear universe at the sequent's sites is not enough.

**The readings, and disjointness.** Def 3.15 is in the main library in two readings that bracket
the printed text, `SharedStrict` and `SharedWeak` (`SharedVariables`), neither claimed to be the
published definition; Def 5.14 in a reading is `PreBehaviour.VariableDisjoint`.
- Every counterexample is stated in the strictest reading, for every `C′` that selects the site's
  colour in both polarities. A variable shared there is shared in the weakest
  (`SharedStrict.weak`), so these pairs are not disjoint in the weakest reading either
  (`PreBehaviour.VariableDisjoint.strict`), nor in the library's reading (by the bridge). That
  they are disjoint in no reading of the three choices is argued by hand.
- The positive results say that nothing is shared in the weakest reading where the bridge says
  so, from no link across, and so nothing in the strictest either.
- The library's `PreBehaviour.Disjoint` is not ES2022's Def 5.14: it implies Def 5.14 in both
  readings, strictly (`SharedVariablesExamples.bridge_no_converse`, in `Calibration`).

**Def 6.1's printed adapter, in the model** (`printed_adapter_fails`). For every star `φ` and
distinct sites, `Ωᵒ_i(ℓ) + φ ≠ Ωᵒ_i(ℓ′)` (`addStarEach`, Def 6.1's `A + φ`), as sets of
constellations: the member `[+ℓ(X)] + φ` keeps a ray at `ℓ`. So the printed adapter has no
instance in the model's basis, which the relocation basis replaces (H2, `image_basis` in
`LocalisedStellar.Representation`). The main library's `not_printedAdapter` refutes the printed
condition likewise for indexed behaviours over a base.

**Changes from the research proofs.** The statements and hypotheses are the probes', under the
names here: exact dumps of the types, and of the definitions' values, agree.
- *New.* The strictest-reading forms `variableDisjoint_strict_of_apart`,
  `tensor_operands_variableDisjoint_strict`, `par_operands_variableDisjoint_strict`,
  `conclusions_variableDisjoint_strict` and `basis_variableDisjoint_strict`.
- *Of proof.* The weakest-reading forms come from #367's lemmas through the bridge, instead of the
  probe's `not_sharedWeak` of `noLinkAcross_of_apart`. Library lemmas replace the probes' helpers:
  `RawConstellation.linearConstellations_of_noLink` for `noLinks_facts`, `arity_site` for
  `AtomSeparationExamples.arity_colour` (in `Calibration`), `decide` for `bool_ne_not`, and the
  library's counterparts for the probes' copies (`Term.subst_var`, `supportBelow_empty`,
  `RawConstellation.isSome_of_rayRef`, `RawConstellation.SingleClass.of_sameLinks`,
  `sameLinks_of_selectsSites`). The probe's all-colour selection `allSel` is
  `fun _ _ => True`, which it unfolds to. `freeTest_joint` drops two `have`s of the probe's proof
  whose results it does not use.
- *Reused.* `side_oneRay` (the probe's `side_one`) is `LocalisedStellar.Atoms`'.

**Scope.** The model of `LocalisedStellar.Core`, under its hypotheses H1–H4; its counterparts
over all constellations, with all colours, and in the joint universe of the axiom's two sites;
counting classes, on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for, at stable sites; Def 3.15 in the two readings of `SharedVariables`. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** The selected-colour results (`selc_*`, `ProbeV0SelC` beyond `ref_union`) and the
address-disciplined colours (`AddrLocated`, `addr_*`) stay on the research branch. So do the
probe's `freeTest_testU`, `empty_testU` and `wire_testU`, which back the research note's
arguments, by hand, that over all constellations the total par loses the wire and the par of two
positive atoms is empty.

From the research probe `Probe/V0ColourSelection.lean`, with `ProbeV0.ray_hasVar_iff`
(`Probe/V0Experiment.lean`) and `ProbeV0SelC.ref_union` (`Probe/V0SelC.lean`), on branch
`research/c3-v0-completeness`, unchanged, under the names here; the research note is
`research/c3/notes/c3-v0-colour-selection.md` there.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Rays, unions and sides -/

section Helpers

/-- **A site ray has the variables of its payload.** -/
theorem siteRay_hasVar_iff {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat} :
    (siteRay b ℓ t).HasVar x ↔ t.HasVar x := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨⟨0, arity_site ℓ⟩, h⟩

/-- **`±ℓ(X)` has the variable `X`.** -/
theorem hasVar_siteRay_X (b : Bool) (ℓ : StableSite) : (siteRay b ℓ X).HasVar 0 :=
  siteRay_hasVar_iff.mpr rfl

/-- **`±ℓ(X)` and `∓ℓ(X)` are linked** for every selection of `ℓ`'s colour in both polarities. -/
theorem dual_siteRay_X {S : Bool → Nat → Prop} {ℓ : StableSite} (hS : ∀ b, S b ℓ.colour)
    (b : Bool) : Dual S (siteRay b ℓ X) (siteRay (!b) ℓ X) := by
  unfold siteRay
  exact (dual_colouredBy_iff plainTerm_X plainTerm_X).mpr
    ⟨hS _, hS _, (Bool.not_not b).symm, rfl, fun _ => X, rfl⟩

/-- **The rays of `X ⊎ Y`**: those of `X` at the even stars, those of `Y` at the odd ones. -/
theorem rayRef_disjointUnion_cases {X Y : RawConstellation signature} {n p : Nat}
    {x : Term signature} (h : (X.disjointUnion Y).rayRef n p = some x) :
    (n % 2 = 0 ∧ X.rayRef (n / 2) p = some x) ∨ (n % 2 = 1 ∧ Y.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h; exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h; exact .inr ⟨by omega, h⟩

/-- **A one-ray constellation has its one star at `0`.** -/
theorem oneRay_supportBelow (c : Bool) (ℓ : StableSite) (t : Term signature) :
    (oneRay c ℓ t).SupportBelow 1 := fun _ hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simp at this
  omega

/-- **`∅` is a side**, at every site, for every sign and plain payload. -/
theorem empty_side (ℓ : StableSite) (c : Bool) {t : Term signature} (ht : PlainTerm t) :
    Side (emptyConstellation signature) ℓ c t (0, 0) where
  plain := ht
  loc := fun _ _ _ h =>
    absurd (RawConstellation.isSome_of_rayRef h) (by simp [emptyConstellation])
  occ := fun _ h => absurd h (by simp [emptyConstellation])
  special := fun h => absurd h (by simp [emptyConstellation])
  uniq := fun _ _ _ h =>
    absurd (RawConstellation.isSome_of_rayRef h) (by simp [emptyConstellation])
  free := fun _ _ _ h =>
    absurd (RawConstellation.isSome_of_rayRef h) (by simp [emptyConstellation])

/-- **Distinct addresses have distinct sites.** -/
theorem address_ne {u v : SequentVertex} (huv : u ≠ v) : StableSite.address u ≠ .address v :=
  fun e => huv (StableSite.address.inj e)

end Helpers

/-! ## In the model's universe: Def 5.14 in both readings of Def 3.15 -/

section Readings

/-- **Two site rays linked for any selection are at one site.** -/
theorem site_eq_of_dual_siteRay {S : Bool → Nat → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t t' : Term signature} (ht : PlainTerm t) (ht' : PlainTerm t')
    (hd : Dual S (siteRay b ℓ t) (siteRay b' ℓ' t')) : ℓ = ℓ' := by
  unfold siteRay at hd
  exact StableSite.colour_injective ((dual_colouredBy_iff ht ht').mp hd).2.2.2.1

/-- **Def 5.14 at apart sites, in Def 3.15's weakest reading**: pre-behaviours whose members are
located at apart sites share no variable, for every selection. From `disjoint_of_apart` through
the bridge `PreBehaviour.Disjoint.variableDisjoint_weak`. -/
theorem variableDisjoint_weak_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {A B : PreBehaviour signature} (hA : ∀ Φ, A Φ → Located L₁ Φ)
    (hB : ∀ Φ, B Φ → Located L₂ Φ) (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedWeak S A B :=
  (disjoint_of_apart hap hA hB S).variableDisjoint_weak

/-- **The same, in the strictest reading.** -/
theorem variableDisjoint_strict_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {A B : PreBehaviour signature} (hA : ∀ Φ, A Φ → Located L₁ Φ)
    (hB : ∀ Φ, B Φ → Located L₂ Φ) (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedStrict S A B :=
  (disjoint_of_apart hap hA hB S).variableDisjoint_strict

/-- **Def 5.16's hypothesis at every tensor of the interpretation, in the weakest reading**: its
operands share no variable. -/
theorem tensor_operands_variableDisjoint_weak (a b : Formula) (w : SequentVertex)
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedWeak S (interp a (child w .left))
      (interp b (child w .right)) :=
  (tensor_operands_disjoint a b w S).variableDisjoint_weak

/-- **The same, in the strictest reading.** -/
theorem tensor_operands_variableDisjoint_strict (a b : Formula) (w : SequentVertex)
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedStrict S (interp a (child w .left))
      (interp b (child w .right)) :=
  (tensor_operands_disjoint a b w S).variableDisjoint_strict

/-- **Def 5.18's hypothesis at every par of the interpretation, in the weakest reading**: its
operands are those of `tensor_operands_variableDisjoint_weak`, and the operands of the tensor it
builds, the negations at the premises' sites, share no variable either. -/
theorem par_operands_variableDisjoint_weak (a b : Formula) (w : SequentVertex)
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedWeak S
      (neg (formulaSites a (child w .left)) (interp a (child w .left)))
      (neg (formulaSites b (child w .right)) (interp b (child w .right))) :=
  (par_operands_disjoint a b w S).variableDisjoint_weak

/-- **The same, in the strictest reading.** -/
theorem par_operands_variableDisjoint_strict (a b : Formula) (w : SequentVertex)
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedStrict S
      (neg (formulaSites a (child w .left)) (interp a (child w .left)))
      (neg (formulaSites b (child w .right)) (interp b (child w .right))) :=
  (par_operands_disjoint a b w S).variableDisjoint_strict

/-- **Def 5.18's hypotheses for the sequent's par, in the weakest reading** (Def 6.2:
`⟦⊢ C₁, …, Cₙ⟧ = ⟦C₁⟧ ⅋ ⋯`): the interpretations of two conclusions share no variable, and nor
do their tests. -/
theorem conclusions_variableDisjoint_weak (C C' : Formula) {k k' : Nat} (hk : k ≠ k')
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedWeak S (interp C (k, [])) (interp C' (k', [])) ∧
      PreBehaviour.VariableDisjoint SharedWeak S (tests C (k, [])) (tests C' (k', [])) :=
  ⟨(conclusions_disjoint C C' hk S).1.variableDisjoint_weak,
    (conclusions_disjoint C C' hk S).2.variableDisjoint_weak⟩

/-- **The same, in the strictest reading.** -/
theorem conclusions_variableDisjoint_strict (C C' : Formula) {k k' : Nat} (hk : k ≠ k')
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedStrict S (interp C (k, [])) (interp C' (k', [])) ∧
      PreBehaviour.VariableDisjoint SharedStrict S (tests C (k, [])) (tests C' (k', [])) :=
  ⟨(conclusions_disjoint C C' hk S).1.variableDisjoint_strict,
    (conclusions_disjoint C C' hk S).2.variableDisjoint_strict⟩

/-- **Def 6.1's disjointness of the basis, in the weakest reading**: `Ωᵒ_i(ℓ)` and `Ωᵒ_j(ℓ′)` at
distinct sites share no variable, for every selection, whatever `i` and `j`. -/
theorem basis_variableDisjoint_weak (i j : Nat) {ℓ ℓ' : StableSite} (hℓ : ℓ ≠ ℓ')
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedWeak S (basis i ℓ) (basis j ℓ') :=
  (basis_disjoint i j hℓ S).variableDisjoint_weak

/-- **The same, in the strictest reading.** -/
theorem basis_variableDisjoint_strict (i j : Nat) {ℓ ℓ' : StableSite} (hℓ : ℓ ≠ ℓ')
    (S : Bool → Nat → Prop) :
    PreBehaviour.VariableDisjoint SharedStrict S (basis i ℓ) (basis j ℓ') :=
  (basis_disjoint i j hℓ S).variableDisjoint_strict

end Readings

/-! ## ES2022's universe: all constellations, all colours

The counterpart of the model's basis in ES2022's own universe: orthogonals among all
constellations (Defs 5.1, 5.10–5.11), for all colours (p. 45), with Def 5.1's `⊥^1` counting
classes. -/

section Unrestricted

/-- **Orthogonality over all constellations** (ES2022 Def 5.1's `⊥^1`, counting classes, for all
colours): the union has exactly one correct saturated class for all colours, with no universe
condition. By definition, this is `OrthogonalOneClasses fun _ _ => True`. -/
def OrthogonalUniv (X Y : RawConstellation signature) : Prop :=
  (X.disjointUnion Y).SingleClass fun _ _ => True

/-- **The orthogonal over all constellations** (Def 5.1's `A^⊥`). -/
def negUniv (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonal OrthogonalUniv A

/-- **The counterpart `Ωᵘ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` of the basis** over all
constellations: the model's generators, with the biorthogonal taken over all constellations. -/
def basisUniv (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  negUniv (negUniv (generators i ℓ))

/-- **On a located constellation, one class for the site colours is one class for all
colours.** -/
theorem singleClass_all_iff {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Located L Φ) : Φ.SingleClass selectStable ↔ Φ.SingleClass fun _ _ => True :=
  ⟨RawConstellation.SingleClass.of_sameLinks (sameLinks_of_selectsSites selectsSites_all h),
    RawConstellation.SingleClass.of_sameLinks
      (RawConstellation.SameLinks.symm (sameLinks_of_selectsSites selectsSites_all h))⟩

theorem OrthogonalUniv.symm {X Y : RawConstellation signature} (h : OrthogonalUniv X Y) :
    OrthogonalUniv Y X :=
  RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h

/-- **A test of the generators is a test of `Ωᵘ`** (`A^⊥ ⊆ A^⊥⊥⊥`), over all constellations. -/
theorem testUniv_of_generatorsTestUniv {i : Nat} {ℓ : StableSite}
    {τ : RawConstellation signature} (h : negUniv (generators i ℓ) τ) :
    negUniv (basisUniv i ℓ) τ :=
  fun _ hm => OrthogonalUniv.symm (hm τ h)

/-- **What is orthogonal in `𝒰ᵒ_L` to a pre-behaviour is orthogonal to it over all
constellations**: the model's negation of `A` lies in the unrestricted orthogonal of `A`. This is
`neg_subset_orthogonal` for all colours. -/
theorem negUniv_of_neg {L : StableSite → Prop} {A : PreBehaviour signature}
    {τ : RawConstellation signature} (h : neg L A τ) : negUniv A τ := fun ψ hψ =>
  (singleClass_all_iff (h.2 ψ hψ).1.2).mp (h.2 ψ hψ).2

/-- **The generators are members of `Ωᵘ`.** -/
theorem memUniv_of_generators {i : Nat} {ℓ : StableSite} {Φ : RawConstellation signature}
    (h : generators i ℓ Φ) : basisUniv i ℓ Φ :=
  PreBehaviour.subset_biorthogonal (fun _ _ => OrthogonalUniv.symm) _ Φ h

/-- **`[−v(X)]` is a test of `Xⱼ` at `v`** over all constellations. -/
theorem oneRay_testUniv (j : Nat) (v : SequentVertex) :
    negUniv (basisUniv j (.address v)) (oneRay false (.address v) X) :=
  testUniv_of_generatorsTestUniv
    (negUniv_of_neg (oneRay_generatorsTest plainTerm_X (unifiable_X _)))

/-- **`[+v(X)]` lies in `⟦Xᵢ^⊥⟧_v^⊥ = (Ωᵘ_i(v))^⊥⊥`** over all constellations. -/
theorem oneRay_mem_negUniv_negUniv (i : Nat) (v : SequentVertex) :
    negUniv (negUniv (basisUniv i (.address v))) (oneRay true (.address v) X) :=
  PreBehaviour.subset_biorthogonal (fun _ _ => OrthogonalUniv.symm) _ _
    (memUniv_of_generators (.inl rfl))

/-- **The closed-link test at `u` reaching `v`**: `[−u(X), −v(X)] ⊎ [+v(X)]`. Its first star
answers the generators at `u`; a closed link at `v` hangs off it. -/
abbrev closedLinkTest (u v : SequentVertex) : RawConstellation signature :=
  (twoRay false (.address u) X false (.address v) X).disjointUnion (oneRay true (.address v) X)

/-- **It is a test of the generators over all constellations**: against `[+u(X)]` or `[+u(i·Y)]`
it is the path `generator — [−u, −v] — [+v]` (`gluing_universe_singleClass`), one class for the
site colours, so for all colours. -/
theorem closedLinkTest_generatorsTestUniv {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    negUniv (generators i (.address u)) (closedLinkTest u v) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  rintro ψ (rfl | rfl)
  · have h := gluing_universe_singleClass (c₁ := false) (c₂ := false)
      (side_oneRay true (.address u) plainTerm_X) (side_oneRay true (.address v) plainTerm_X) rfl
      hne plainTerm_X plainTerm_X (oneRay_supportBelow _ _ _) (oneRay_supportBelow _ _ _)
      (α := fun x => .var x) (μ := fun _ => X) (β := fun x => .var x) ⟨rfl, rfl⟩
    exact (singleClass_all_iff h.1.2).mp h.2
  · have h := gluing_universe_singleClass (c₁ := false) (c₂ := false)
      (side_oneRay true (.address u) (plainTerm_indexX i))
      (side_oneRay true (.address v) plainTerm_X) rfl hne plainTerm_X plainTerm_X
      (oneRay_supportBelow _ _ _) (oneRay_supportBelow _ _ _)
      (α := fun x => .var x) (μ := fun _ => dot (indexTerm i) X)
      (β := fun _ => dot (indexTerm i) X) ⟨Term.subst_var _, rfl⟩
    exact (singleClass_all_iff h.1.2).mp h.2

/-- **The closed-link test is a test of `Xᵢ` at `u`** over all constellations. It is not in
`𝒰ᵒ_u`: it has rays at `v`. -/
theorem closedLinkTest_testUniv {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    negUniv (basisUniv i (.address u)) (closedLinkTest u v) :=
  testUniv_of_generatorsTestUniv (closedLinkTest_generatorsTestUniv huv i)

/-- **The closed-link test shares a variable with the member `[+v(X)]`, in the strictest
reading**: in `[−u(X), −v(X)] ⊎ [+v(X)] ⊎ [+v(X)]`, the ray `−v(X)` is reached from the test's
`[+v(X)]` and from the member, by one-edge paths. -/
theorem closedLinkTest_shares_member (u v : SequentVertex) {S : Bool → Nat → Prop}
    (hS : ∀ b, S b (StableSite.address v).colour) :
    SharedStrict (closedLinkTest u v) (oneRay true (.address v) X) S :=
  ⟨(0, 1), 0, siteRay false (.address v) X, rfl, hasVar_siteRay_X _ _,
    ⟨2, [((2, 0), (0, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_siteRay_X hS true⟩, trivial⟩, rfl,
      by decide⟩,
    ⟨1, [((1, 0), (0, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_siteRay_X hS true⟩, trivial⟩, rfl,
      by decide⟩⟩

/-- **The closed-link test shares a variable with the test `[−v(X)]`, in the strictest
reading**: the ray `+v(X)` of the closed-link test is reached from its first star and from the
test. -/
theorem closedLinkTest_shares_test (u v : SequentVertex) {S : Bool → Nat → Prop}
    (hS : ∀ b, S b (StableSite.address v).colour) :
    SharedStrict (closedLinkTest u v) (oneRay false (.address v) X) S :=
  ⟨(2, 0), 0, siteRay true (.address v) X, rfl, hasVar_siteRay_X _ _,
    ⟨0, [((0, 1), (2, 0))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_siteRay_X hS false⟩, trivial⟩, rfl,
      by decide⟩,
    ⟨1, [((1, 0), (2, 0))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_siteRay_X hS false⟩, trivial⟩, rfl,
      by decide⟩⟩

/-- **The member `[+u(X)]` shares a variable with the closed-link test at `v` reaching `u`, in
the strictest reading.** -/
theorem member_shares_closedLinkTest (u v : SequentVertex) {S : Bool → Nat → Prop}
    (hS : ∀ b, S b (StableSite.address u).colour) :
    SharedStrict (oneRay true (.address u) X) (closedLinkTest v u) S :=
  ⟨(1, 1), 0, siteRay false (.address u) X, rfl, hasVar_siteRay_X _ _,
    ⟨0, [((0, 0), (1, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_siteRay_X hS true⟩, trivial⟩, rfl,
      by decide⟩,
    ⟨3, [((3, 0), (1, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_siteRay_X hS true⟩, trivial⟩, rfl,
      by decide⟩⟩

/-- **The axiom, through Def 5.16**: in `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v = (⟦Xᵢ⟧_u^⊥ ⊗ ⟦Xᵢ^⊥⟧_v^⊥)^⊥`
(Def 6.2, Remark 6.3, Def 5.18), the counterparts of the tensor's operands over all
constellations are not disjoint in the strictest reading of Def 3.15, for every `C′` selecting
`v`'s colour. -/
theorem axiom_tests_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address v).colour) :
    ¬ PreBehaviour.VariableDisjoint SharedStrict S (negUniv (basisUniv i (.address u)))
      (negUniv (negUniv (basisUniv i (.address v)))) :=
  fun h => h _ _ (closedLinkTest_testUniv huv i) (oneRay_mem_negUniv_negUniv i v)
    (closedLinkTest_shares_member u v hS)

/-- **The axiom, Def 5.18's own hypothesis**: the counterparts of `⟦Xᵢ⟧_u` and
`⟦Xᵢ^⊥⟧_v = Ωᵘ_i(v)^⊥` are not disjoint either, in the strictest reading, for every `C′`
selecting `u`'s colour. -/
theorem axiom_members_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address u).colour) :
    ¬ PreBehaviour.VariableDisjoint SharedStrict S (basisUniv i (.address u))
      (negUniv (basisUniv i (.address v))) :=
  fun h => h _ _ (memUniv_of_generators (.inl rfl)) (closedLinkTest_testUniv (Ne.symm huv) i)
    (member_shares_closedLinkTest u v hS)

/-- **Two positive atoms**: the counterparts of the tests `⟦Xᵢ⟧_u^⊥` and `⟦Xⱼ⟧_v^⊥` that
Def 5.18's tensor needs are not disjoint, in the strictest reading, for every `C′` selecting `v`'s
colour. -/
theorem atoms_tests_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i j : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address v).colour) :
    ¬ PreBehaviour.VariableDisjoint SharedStrict S (negUniv (basisUniv i (.address u)))
      (negUniv (basisUniv j (.address v))) :=
  fun h => h _ _ (closedLinkTest_testUniv huv i) (oneRay_testUniv j v)
    (closedLinkTest_shares_test u v hS)

/-- **For all colours** (ES2022's `C′ = C`). -/
theorem axiom_not_disjoint_all {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ¬ PreBehaviour.VariableDisjoint SharedStrict (fun _ _ => True)
        (negUniv (basisUniv i (.address u))) (negUniv (negUniv (basisUniv i (.address v)))) ∧
      ¬ PreBehaviour.VariableDisjoint SharedStrict (fun _ _ => True) (basisUniv i (.address u))
        (negUniv (basisUniv i (.address v))) :=
  ⟨axiom_tests_not_disjoint huv i fun _ => trivial,
    axiom_members_not_disjoint huv i fun _ => trivial⟩

/-- **For the site colours alone**: the failure does not come from selecting `c` or `t`. -/
theorem axiom_not_disjoint_sites {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ¬ PreBehaviour.VariableDisjoint SharedStrict selectStable
        (negUniv (basisUniv i (.address u))) (negUniv (negUniv (basisUniv i (.address v)))) ∧
      ¬ PreBehaviour.VariableDisjoint SharedStrict selectStable (basisUniv i (.address u))
        (negUniv (basisUniv i (.address v))) :=
  ⟨axiom_tests_not_disjoint huv i fun _ => ⟨_, rfl⟩,
    axiom_members_not_disjoint huv i fun _ => ⟨_, rfl⟩⟩

end Unrestricted

/-! ## The joint universe of the axiom's two sites (#298's template)

`𝒰ᵒ_{u,v}` is located and linear, but holds tests of `Xᵢ` at `u` that sit at `v`: #298's
`crossed_test`. Taking the negations of Def 5.18's operands there (#298's global par) instead of
at each operand's own sites (the model's local par) breaks Def 5.14 and the axiom. -/

section Joint

/-- **The two sites of `⊢ Xᵢ, Xᵢ^⊥`**, at `u` and `v`: the location of the joint universe. -/
abbrev jointSites (u v : SequentVertex) : StableSite → Prop :=
  fun ℓ => ℓ = .address u ∨ ℓ = .address v

/-- **The closed-link test lies in the joint universe.** -/
theorem closedLinkTest_universe {u v : SequentVertex} (huv : u ≠ v) :
    Universe (jointSites u v) (closedLinkTest u v) := by
  have h := gluing_universe_singleClass (c₁ := false) (c₂ := false)
    (empty_side (.address u) true plainTerm_X) (side_oneRay true (.address v) plainTerm_X) rfl
    (address_ne huv) plainTerm_X plainTerm_X supportBelow_empty (oneRay_supportBelow _ _ _)
    (α := fun x => .var x) (μ := fun _ => X) (β := fun x => .var x) ⟨rfl, rfl⟩
  exact h.1.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_left _)

/-- **It is orthogonal, in the joint universe, to every member of `Ωᵒ_i(u)`**: each member is a
side at `u` (`member_side_basis`), and the union is the path `member — [−u, −v] — [+v]`. -/
theorem closedLinkTest_joint_test {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    neg (jointSites u v) (basis i (.address u)) (closedLinkTest u v) := by
  refine ⟨closedLinkTest_universe huv, fun m hm => ?_⟩
  obtain ⟨s, r, hS, -, -⟩ := member_side_basis hm
  obtain ⟨N, hN⟩ := hm.1.1.1
  exact gluing_universe_singleClass (c₁ := false) (c₂ := false) hS
    (side_oneRay true (.address v) plainTerm_X) rfl (address_ne huv) plainTerm_X plainTerm_X hN
    (oneRay_supportBelow _ _ _) (α := fun x => .var x) (μ := fun _ => s) (β := fun _ => s)
    ⟨Term.subst_var _, rfl⟩

/-- **The test `[+v(X), −u(X)]`** of `Xᵢ` at `u`, with a free ray at `v`. -/
abbrev freeTest (u v : SequentVertex) : RawConstellation signature :=
  twoRay true (.address v) X false (.address u) X

/-- **It is orthogonal, in the joint universe, to every member of `Ωᵒ_i(u)`**:
`gluing_universe_singleClass` with no star on the first side. -/
theorem freeTest_joint {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    neg (jointSites u v) (basis i (.address u)) (freeTest u v) := by
  have hpair : ∀ ℓ, (fun ℓ => ℓ = StableSite.address v ∨ ℓ = .address u) ℓ → jointSites u v ℓ :=
    fun _ h => h.elim .inr .inl
  have hfree : Universe (jointSites u v) (freeTest u v) := by
    -- `freeTest` alone has no link, one star
    have hN : (freeTest u v).SupportBelow 1 := fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
      fun k p x hx => ?_⟩
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
      all_goals
        exact twoRay_not_dual (c₁ := true) (c₂ := false) (address_ne huv).symm plainTerm_X
          plainTerm_X (by first | exact .inl rfl | exact .inr rfl)
          (by first | exact .inl rfl | exact .inr rfl)
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
      · exact .inl ⟨_, _, _, .inr rfl, plainTerm_X, rfl⟩
      · exact .inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩
  refine ⟨hfree, fun m hm => ?_⟩
  obtain ⟨s, r, hS, hne, -⟩ := member_side_basis hm
  obtain ⟨N, hN⟩ := hm.1.1.1
  have h := gluing_universe_singleClass (c₁ := true) (c₂ := false)
    (empty_side (.address v) false plainTerm_X) hS hne (address_ne huv).symm plainTerm_X
    plainTerm_X supportBelow_empty hN
    (α := fun _ => s) (μ := fun _ => s) (β := fun x => .var x) ⟨rfl, (Term.subst_var _).symm⟩
  exact Orthogonal.of_equiv (X := emptyConstellation signature)
    ((RawConstellation.disjointUnion_empty_left _).trans
      (RawConstellation.disjointUnion_comm _ _)) hpair h

/-- **`[+v(X)]` is in `(⟦Xᵢ^⊥⟧_v)^⊥` taken in the joint universe**: it is a member of `Ωᵒ_i(v)`,
orthogonal to every test of `Xᵢ` at `v`, the members of `⟦Xᵢ^⊥⟧_v`. -/
theorem oneRay_joint_test {u : SequentVertex} (v : SequentVertex) (i : Nat) :
    neg (jointSites u v) (neg (addressSite v) (basis i (.address v)))
      (oneRay true (.address v) X) :=
  ⟨(oneRay_universe plainTerm_X).of_equiv (fun _ h => .inr h)
      (RawConstellation.PresentationEquiv.refl _),
    fun _ ht => (ht.2 _ (generators_mem (oneRay true (.address v) X) (.inl rfl))).symm.of_equiv
      (RawConstellation.PresentationEquiv.refl _) fun _ h => .inr h⟩

/-- **Def 5.18 with every negation in the joint universe** (#298's global par):
`A ⅋ B = (A^⊥ ⊗ B^⊥)^⊥ = ((A^⊥ ⊙ B^⊥)^⊥⊥)^⊥`. -/
def jointPar (u v : SequentVertex) (A B : PreBehaviour signature) : PreBehaviour signature :=
  neg (jointSites u v) (neg (jointSites u v) (neg (jointSites u v)
    ((neg (jointSites u v) A).pretensor (neg (jointSites u v) B))))

/-- **In the joint universe, Def 5.14 fails for the axiom's tensor operands**: the closed-link test
of `Xᵢ` at `u` shares a variable with `[+v(X)]`, in the strictest reading. -/
theorem joint_axiom_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address v).colour) :
    ¬ PreBehaviour.VariableDisjoint SharedStrict S (neg (jointSites u v) (basis i (.address u)))
      (neg (jointSites u v) (neg (addressSite v) (basis i (.address v)))) :=
  fun h => h _ _ (closedLinkTest_joint_test huv i) (oneRay_joint_test v i)
    (closedLinkTest_shares_member u v hS)

/-- **In the joint universe the axiom is not sound for the global par.** The test
`[+v(X), −u(X)] ⊎ [+v(X)]` lies in `𝒰ᵒ_{u,v}` and in `A^⊥ ⊙ B^⊥`, and the wire's `−v(X)` has two
partners against it. The model's local par realises the wire (`typed_realised`). -/
theorem wire_not_jointPar {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ¬ jointPar u v (basis i (.address u)) (neg (addressSite v) (basis i (.address v)))
      (wire u v) := by
  intro hW
  let T := (freeTest u v).disjointUnion (oneRay true (.address v) X)
  have hTmem : ((neg (jointSites u v) (basis i (.address u))).pretensor
      (neg (jointSites u v) (neg (addressSite v) (basis i (.address v))))) T :=
    ⟨_, _, freeTest_joint huv i, oneRay_joint_test v i, rfl⟩
  have hTOU : Universe (jointSites u v) T := by
    have hN := (show (freeTest u v).SupportBelow 1 from fun n hn => by
        have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega).disjointUnion
        (oneRay_supportBelow true (.address v) X)
    refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hd => ?_) hN,
      fun k p x hx => ?_⟩
    · rcases rayRef_disjointUnion_cases hx with ⟨-, hx⟩ | ⟨-, hx⟩ <;>
        rcases rayRef_disjointUnion_cases hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
          obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
        all_goals
          exact twoRay_not_dual (c₁ := true) (c₂ := false) (address_ne huv).symm plainTerm_X
            plainTerm_X (by first | exact .inl rfl | exact .inr rfl)
            (by first | exact .inl rfl | exact .inr rfl) hd
      · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hy
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
        · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
        · exact address_ne huv ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).2.1
      · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
        · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
        · exact (address_ne huv) ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).2.1.symm
      · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx
        obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hy
        exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
    · rcases rayRef_disjointUnion_cases hx with ⟨-, hx⟩ | ⟨-, hx⟩
      · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
        · exact .inl ⟨_, _, _, .inr rfl, plainTerm_X, rfl⟩
        · exact .inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩
      · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx
        exact .inl ⟨_, _, _, .inr rfl, plainTerm_X, rfl⟩
  have hO := hW.2 T (mem_neg_neg hTOU hTmem)
  have r1 : (T.disjointUnion (wire u v)).rayRef 1 1 = some (siteRay false (.address v) X) := rfl
  have r2 : (T.disjointUnion (wire u v)).rayRef 0 0 = some (siteRay true (.address v) X) := rfl
  have r3 : (T.disjointUnion (wire u v)).rayRef 2 0 = some (siteRay true (.address v) X) := rfl
  have hd : Dual selectStable (siteRay false (.address v) X) (siteRay true (.address v) X) :=
    dual_siteRay_X (fun _ => ⟨_, rfl⟩) false
  have := RawConstellation.atMostOnePartner_iff_refs.mp hO.1.1.2.1 (1, 1) (0, 0) (2, 0) _ _ _
    r1 r2 r3 hd hd
  simp at this

end Joint

/-! ## Def 6.1's printed adapter -/

section Adapter

/-- **`A + φ = {Φ + φ | Φ ∈ A}`** (Def 6.1): each member of `A` with the star `φ` added, as the
library's `addStar` adds it to one constellation. -/
def addStarEach (A : PreBehaviour signature) (φ : RawStar signature) : PreBehaviour signature :=
  fun Ψ => ∃ Φ, A Φ ∧ Ψ = Φ.disjointUnion (RawConstellation.ofList [φ])

/-- **The printed adapter condition has no instance in the model's basis**: for every star `φ` and
distinct sites, `Ωᵒ_i(ℓ) + φ ≠ Ωᵒ_i(ℓ′)`. The member `[+ℓ(X)] + φ` keeps a ray at `ℓ`. -/
theorem printed_adapter_fails (i : Nat) {ℓ ℓ' : StableSite} (hℓ : ℓ ≠ ℓ')
    (φ : RawStar signature) : addStarEach (basis i ℓ) φ ≠ basis i ℓ' := by
  intro h
  have hmem : basis i ℓ' ((oneRay true ℓ X).disjointUnion (RawConstellation.ofList [φ])) := by
    rw [← h]
    exact ⟨_, generators_mem (oneRay true ℓ X) (.inl rfl), rfl⟩
  rcases hmem.1.2 0 0 (siteRay true ℓ X) rfl with ⟨b, ℓ'', t, hℓ'', -, he⟩ | hp
  · exact hℓ ((siteRay_inj he).2.1.trans hℓ'')
  · exact siteRay_not_plain hp

end Adapter

end TranscendentalSyntax.MLL.LocalisedStellar
