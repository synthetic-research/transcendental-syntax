import TranscendentalSyntax.ProofLikeStructure

/-!
# A proof-like vehicle in a located interpretation is the vehicle of a `CorrectMIX` structure

The step from an arbitrary proof-like constellation to a proof-structure, which #314's bridge
(`LocatedSwitchingBridge`, "What is not proved") left open, in #58's C3 programme. A
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`), in #292's
linear base (`linearBase`: finite support, at most one partner for each ray, finitely many correct
saturated classes; the counting-classes reading), with #307's located switching tests and atomic
test condition, over #302's located bases. It is not the sources' semantics, and not an instance of
a printed result.

**Proof-likeness, read at the stable sites** (`LocatedProofLike`, a new located predicate, not ES2022 Def 6.9: no equivalence or simulation with the source's predicate, its terms and ray identities, or its vehicle is proved, and the permutation of leaves encodes multiplicity where the source compares sets; results here are about arbitrary *located-proof-like* constellations). ES2022 Def 6.9 (rendered page 56): `Φ`
is proof-like for `⊢ Γ` when it has binary stars only and `IdRays(Φ) = ♯Γ`, the set of the
addresses (Def 4.9) of the atoms of `ST(⊢ Γ)`: "a binary linking of atoms in `Γ`". Read here:
`Φ` is, up to an equivalence of presentations (`RawConstellation.PresentationEquivalent`), the
list of link stars `[+s_u(X), +s_v(X)]` (`linkStar`, `linkingVehicle`) of a linking `L`
(`IsLinking`): pairs of leaves of `Γ`'s syntax trees whose ends are a permutation of the leaves,
so each leaf is used exactly once. Each `s_u` is the address site of the leaf `u` (#307's
`addressSite`), and both rays are positive, as in #294's stable vehicles (`stableAxiomStar?`) and
#305's link vehicles. Nothing asks the two ends of a pair to carry dual atoms: Def 6.9 does not,
and Example 6.10 calls its wrong linking proof-like.

**The structure** (`structureOf`, `ProofLikeStructure`): `Γ`'s syntax trees with one axiom for
each pair of `L`. It is well formed and cut-free, its conclusions are the roots of `Γ`'s formulas,
and its stable vehicle is `linkingVehicle L` exactly.

**The located Thm 6.11, structural form, choice (a)** (`LocatedBasis.correctMIX_of_proofLike`,
`LocatedBasis.exists_correctMIX_of_proofLike`). Over a located basis of the linear base with #307's
atomic test condition: if `Φ` is proof-like for `⊢ Γ` with the linking `L` and `Φ ∈ ⟦⊢ Γ⟧`, then
`structureOf Γ L` is `CorrectMIX`, and its stable vehicle is `Φ` up to presentation. By #314's
`LocatedBasis.correctMIX_of_mem_skeleton`, through the connective skeleton (`Formula.skeleton`).
This is structural correctness of the linking (acyclicity of every switching graph, MLL+MIX), and
it is **blind to labels**: it holds whatever atoms the pairs of `L` join, and membership in
`⟦⊢ Δ⟧` for any `Δ` with `Γ`'s skeleton gives it (`LocatedBasis.correctMIX_of_proofLike_skeleton`).

**Where typing enters, and where it does not.** `ProofStructure.CorrectMIX` does not look at
labels, but #314's bridge names the structure's positions through a typing, so the structure needs
some `WellTyped` labelling. Under choice (a) that labelling is **not** `Γ`'s: it is
`ProofLikeStructure.typedSequent Γ L`, `Γ` with the `j`-th pair's leaves relabelled `X_j` and
`X_j^⊥`. Its skeleton is `Γ`'s, and it is a device of the proof: it is not claimed that `L` matches
the atoms of `Γ`, and the theorem says nothing typed about `Γ`. An atom-blind linking does not get
matching labels for `Γ` here; as #304 and #58's decision have it, atom matching is the typing
layer's, and the located semantics does not check it.

**Choice (b), kept apart** (`LocatedBasis.typed_of_proofLike`). Under the explicit hypothesis that
`L` joins dual atoms of `Γ` (`ProofLikeStructure.JoinsDual Γ L`: the first end of each pair an atom
`C`, the second `C^⊥`), the same structure is well typed by `Γ`'s own labels, with the conclusions
`Γ`. That is the typing that ES2022 Thm 6.11's "proof-net `⊢ S : Γ`" asks for; here it is a
hypothesis, not a consequence of `Φ ∈ ⟦⊢ Γ⟧`.

**The source's Thm 6.11, which this is not.** ES2022 Thm 6.11 (Completeness for MLL+MIX): "If a
constellation `Φ ∈ ⟦⊢ Γ⟧_Ω` is proof-like w.r.t. `⊢ Γ`, then there exists an MLL+MIX proof-net
`⊢ S : Γ` such that `Φ = Φ^ax_S`." As printed it is typed (a proof-net of `⊢ Γ`), it uses the
orthogonality `⊥^fin` with no restriction on the basis, and its proof relies on Lemma 6.8, whose
proof uses Lemma 6.6, false as printed on the reconstruction (#286). The statement here differs in
each respect: it is untyped (choice (a)), in the linear base at the stable sites over a located basis,
with #307's located tests and atomic test condition in place of Lemma 6.8, and its equality of
vehicles is an equivalence of presentations. It identifies `CorrectMIX` with no notion of
proof-net: the library does not prove ES2022 Thms 4.25 and 4.26.

**Not claimed.** The converse (a `CorrectMIX` structure's vehicle lies in `⟦⊢ Γ⟧`); typed
completeness without hypothesis (b); MLL (connectedness), `⊥^1`, `⊥^R`; the normalising bases; sets
of entries; cut.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-- **The vehicle of a linking**: the list of its link stars `[+s_u(X), +s_v(X)]`, in its order. -/
def linkingVehicle (L : List (SequentVertex × SequentVertex)) : RawConstellation signature :=
  RawConstellation.ofList (L.map fun e => linkStar e.1 e.2)

/-- **`Φ` is proof-like for `⊢ Γ`** (ES2022 Def 6.9, read at the stable sites; a reading, not the
source's definition): up to presentation, `Φ` is the vehicle of a linking of the leaves of `Γ`,
binary positive stars `[+s_u(X), +s_v(X)]` on the leaves' address sites, each leaf used exactly
once. The atoms the pairs join are not constrained. -/
def LocatedProofLike (Γ : List Formula) (Φ : RawConstellation signature) : Prop :=
  ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (linkingVehicle L)

/-- **The stable vehicle of `structureOf Γ L` is the linking's vehicle.** -/
theorem stableVehicle_structureOf {Γ : List Formula} {L : List (SequentVertex × SequentVertex)}
    (hL : IsLinking Γ L) : (structureOf Γ L).stableVehicle? = some (linkingVehicle L) :=
  stableVehicle_eq hL

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **Blind to labels** (a reconstruction toward the structural half of ES2022 Thm 6.11; not that
theorem): over a located basis of the linear base with the atomic test condition, if `Φ` presents
the vehicle of a linking `L` of the leaves of `Γ` and lies in `⟦⊢ Δ⟧` for some `Δ` with `Γ`'s
connective skeleton, then `structureOf Γ L` is `CorrectMIX`. Whatever atoms `L` joins. -/
theorem correctMIX_of_proofLike_skeleton (hΩ : Ω.AtomicTestCondition) {Γ Δ : List Formula}
    {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γ L)
    (hsk : Δ.map Formula.skeleton = Γ.map Formula.skeleton) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (hmem : (Ω.sequent Δ).carrier Φ) :
    (structureOf Γ L).CorrectMIX = true := by
  obtain ⟨e⟩ := hΦ
  obtain ⟨hty, hc⟩ := wellTyped_typedSequent hL
  exact Ω.correctMIX_of_mem_skeleton hΩ (wellFormed hL) cuts_eq hty hc
    (hsk.trans skeleton_typedSequent.symm) (stableVehicle_structureOf hL)
    ((EtaStructure.carrier_congr baseUniverse_linearBase _ e).mp hmem)

/-- **The located Thm 6.11, structural form** (choice (a); a reconstruction, not ES2022 Thm 6.11,
which is typed and rests on Lemma 6.8): over a located basis of the linear base with the atomic
test condition, if `Φ` presents the vehicle of a linking `L` of the leaves of `Γ` and `Φ ∈ ⟦⊢ Γ⟧`,
then `structureOf Γ L` is well formed, cut-free and `CorrectMIX`, and its stable vehicle is `Φ` up
to presentation. Its typing (`typedSequent Γ L`, used by the bridge to name positions) is not
`Γ`'s: only its skeleton is. -/
theorem correctMIX_of_proofLike (hΩ : Ω.AtomicTestCondition) {Γ : List Formula}
    {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) :
    (structureOf Γ L).WellFormed = true ∧ (structureOf Γ L).cuts = [] ∧
      (structureOf Γ L).CorrectMIX = true ∧
      ∃ V, (structureOf Γ L).stableVehicle? = some V ∧ V.PresentationEquivalent Φ := by
  refine ⟨wellFormed hL, cuts_eq, Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem,
    linkingVehicle L, stableVehicle_structureOf hL, ?_⟩
  obtain ⟨e⟩ := hΦ
  exact ⟨e.symm⟩

/-- **"There is an MLL+MIX proof-structure, correct, whose vehicle is `Φ`"**, structurally (choice
(a)): a proof-like `Φ ∈ ⟦⊢ Γ⟧` is, up to presentation, the stable vehicle of a well-formed,
cut-free, `CorrectMIX` structure, typed by some sequent with `Γ`'s skeleton. Not a proof-net of
`⊢ Γ`: the conclusions' labels are `Γ`'s only up to the atoms. -/
theorem exists_correctMIX_of_proofLike (hΩ : Ω.AtomicTestCondition) {Γ : List Formula}
    {Φ : RawConstellation signature} (hΦ : LocatedProofLike Γ Φ) (hmem : (Ω.sequent Γ).carrier Φ) :
    ∃ (n : Nat) (p : ProofStructure n) (label : Fin n → Formula), p.WellFormed = true ∧
      p.cuts = [] ∧ p.WellTyped label = true ∧
      (p.conclusions.map label).map Formula.skeleton = Γ.map Formula.skeleton ∧
      p.CorrectMIX = true ∧ ∃ V, p.stableVehicle? = some V ∧ V.PresentationEquivalent Φ := by
  obtain ⟨L, hL, hΦ⟩ := hΦ
  obtain ⟨hwf, hcut, hc, hV⟩ := Ω.correctMIX_of_proofLike hΩ hL hΦ hmem
  obtain ⟨hty, hlab⟩ := wellTyped_typedSequent hL
  exact ⟨_, structureOf Γ L, _, hwf, hcut, hty, by rw [hlab]; exact skeleton_typedSequent, hc, hV⟩

/-- **Choice (b), typed, under an explicit hypothesis**: if moreover `L` joins dual atoms of `Γ`
(`JoinsDual Γ L`, a hypothesis on the linking that `Φ ∈ ⟦⊢ Γ⟧` does not give), then the structure
is well typed by `Γ`'s own labels, with the conclusions `Γ`. -/
theorem typed_of_proofLike (hΩ : Ω.AtomicTestCondition) {Γ : List Formula}
    {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) :
    (structureOf Γ L).WellTyped (seqLabel Γ) = true ∧
      (structureOf Γ L).conclusions.map (seqLabel Γ) = Γ ∧ (structureOf Γ L).CorrectMIX = true :=
  ⟨wellTyped hL rfl hd, conclusions_label rfl, Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem⟩

/-- **The contrapositive**: if `structureOf Γ L` is not `CorrectMIX`, no presentation of the
linking's vehicle lies in `⟦⊢ Γ⟧`, over a basis with the atomic test condition. -/
theorem not_mem_of_proofLike (hΩ : Ω.AtomicTestCondition) {Γ : List Formula}
    {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γ L)
    (hc : (structureOf Γ L).CorrectMIX = false) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) : ¬ (Ω.sequent Γ).carrier Φ := fun hmem => by
  rw [Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem] at hc
  cases hc

end LocatedBasis

end TranscendentalSyntax.MLL
