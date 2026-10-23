import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.DependencyCycles
import TranscendentalSyntax.ExecutionMatching
import TranscendentalSyntax.ProofStructureOrthogonality
import TranscendentalSyntax.ProofStructureTestUnion

/-!
# The union of a test and its vehicle: its classes, with or without cuts

ES2022 Thm 4.31 and Cor 4.32 for proof-structures with or without cuts. Def 4.27's test
`Φ = Φ_S^{test(ϕ)}` has a cut star `[−c.p_u(X), −c.p_w(X)]` for each cut, beside the vehicle
`Ψ = +t.Φ^ax_S`. A cut star's ray is linked to `+c.p_u(g·X)` by instantiating its own variable,
so #237's equal links fail (#236). This module reads `Φ ⊎ Ψ` for `{±c} ∪ {±t}` through #232's
matchings instead, and the switching graph through `CorrectionGraphsCuts`' Lemma 4.28 with cuts.

- **The links** (`ProofStructure.union_dual_withCuts`): two linked rays are the rays of
  complementary keys (#234), neither a cut star's, or a cut star's `−c.p_v(X)` and
  `+c.p_v(g·X)`.
  - Every selected ray has exactly one partner
    (`ProofStructure.test_vehicle_uniquePartners_withCuts`, read off the union with `g·X`
    through `RawConstellation.UniquePartners.of_linkPattern`).
  - Every ray has the one variable `X` (`ProofStructure.test_vehicle_oneVariable_withCuts`), and
    a cut star has only cut rays (`ProofStructure.union_cutStar_ray`, by #236's homogeneity).
  - The support is bounded by #237's `ProofStructure.test_vehicle_supportBelow`, which needs no
    cut-freeness.
- **#232's matchings** (`ProofStructure.test_vehicle_cutMatched_withCuts`), with the cut stars
  (`ProofStructure.cutStarAt`) for `C` and `g·X` for `ρ`. No two cut stars are linked, a link
  outside the cut stars joins one colour-erased term, and a link into a cut star puts `g·X` for
  its variable. So every diagram is correct (`RawConstellation.CutMatched.diagramsCorrect`,
  `ProofStructure.test_vehicle_diagramsCorrect_withCuts`), and #238's cycles apply, in their
  forms for correct diagrams.
- **The free rays.** The rays with no colour in `{±c} ∪ {±t}` are still the conclusions' roots
  (`ProofStructureTestUnion`'s `ProofStructure.union_unselected_withCuts`), and so are the
  uncoloured ones: `Roots(Φ ⊎ Ψ)` is `[p_{v₁}(X), …, p_{vₙ}(X)]`
  (`ProofStructure.union_roots_withCuts`). No free port is at a cut star
  (`ProofStructure.componentDiagram_freePort_not_cutStar`), so by #232 a class's entry is the
  star of its free rays, unchanged.
- **Thm 4.31 (⇒).** An acyclic dependency graph in which one star reaches every star gives one
  class, whose entry is `[p_{v₁}(X), …, p_{vₙ}(X)]`
  (`ProofStructure.test_vehicle_entries_of_connected_withCuts`). So a well-typed MLL-correct
  structure passes each test
  (`ProofStructure.test_vehicle_entries_of_correctMLL_withCuts`).
- **Cor 4.32, counting classes, for each switching**: `S^ϕ` is a forest exactly when the union
  has finitely many classes (`ProofStructure.test_vehicle_forest_iff_finiteClasses_withCuts`),
  and a tree exactly when it has one class
  (`ProofStructure.test_vehicle_tree_iff_singleClass_withCuts`), whose entry is the star of its
  uncoloured rays (`ProofStructure.test_vehicle_tree_iff_orthogonalRootsClasses_withCuts`).
  Over all switchings, `CorrectMIX` exactly when every test has finitely many classes
  (`ProofStructure.correctMIX_iff_orthogonalFinClasses_withCuts`). On sets of entries that fails
  with cuts: the vicious circle is not MLL+MIX-correct, yet its one test has one entry, `[]`.
- **Thm 4.31, counting classes** (`ProofStructure.correctMLL_iff_tests_withCuts`): `CorrectMLL`
  exactly when there is a live position and each test has one class, whose entry is the
  conclusions' roots. For (⇐), a cycle of a switching graph gives infinitely many classes
  (#238), and two components give two classes
  (`ProofStructure.correctMLL_of_singleClass_withCuts`).
- **On sets of entries, with a conclusion** (`ProofStructure.correctMLL_iff_entries_withCuts`,
  `ProofStructure.test_vehicle_tree_iff_orthogonalRoots_withCuts`). A component without the
  first conclusion's star has an entry without its root
  (`ProofStructure.componentClassOf_entry_ne_withCuts`), so one entry gives a connected graph,
  and a cycle in the one component, where that root is a free ray, would give infinitely many
  entries (`ProofStructure.test_vehicle_dependency_of_singleEntry_withCuts`).
- **On sets of entries, without a conclusion, the theorem fails**
  (`ProofStructure.test_vehicle_entry_of_conclusions_eq_nil`,
  `ProofStructure.test_vehicle_orthogonalRoots_of_conclusions_eq_nil`). Every ray is then
  selected and has a partner, so a saturated diagram has no free port, and every class has the
  empty entry, the star of the conclusions' roots. A cyclic structure with no conclusion, such
  as the vicious circle, passes each test on sets of entries, with infinitely many classes.

These results do not need a cut: they cover cut-free structures too. #237's statements for
cut-free structures are their case `p.cuts = []`, or follow from them
(`ProofStructure.test_vehicle_uniquePartners`, `ProofStructure.test_vehicle_entries_of_connected`,
`ProofStructure.componentClass_entry_ne` and the others, at the end). What rests on renaming
links, which hold only without cuts, keeps its own proof: the entry of each component's class
(`ProofStructure.componentClass_entry`, by #209) and the memberships
(`ProofStructure.test_vehicle_mem_of_connected`, by #204 and #224).

Scope: ES2022 Defs 4.22–4.27, Lemma 4.28, Thm 4.31 and Cor 4.32 with cuts, on the ray-injective
reconstruction of execution, with `hMGU` for entries, for well-formed structures whose test and
vehicle are constructed, and well typed for the criterion. ES2022 identifies `CorrectMLL` with
MLL-certifiability through Thm 4.26, which it cites and which is not proved here. With cuts,
that needs a typing: `CertifiabilityExamples.untypedCorrect` (`Calibration`, #250) is well
formed and `CorrectMLL`, passes each test by the per-switching results here, which need no
typing, and has no typing, so it is not certifiable.
Thm 4.31 holds counting classes, as its proof counts ("infinitely many closed diagrams
normalising into the empty star"), and on sets of entries when `Concl(S)` is not empty. When it
is empty, the theorem's equation reads `Ex = []`, which the vicious circle meets on sets though
it is not MLL-certifiable. The proof's step "a component has no conclusion (because of cuts);
then, by Proposition 4.30, there is a cycle" does not hold for a component of `S^ϕ`. A switched
par detaches its other premise's side, with or without cuts, and that side can be a tree with no
conclusion, whose class has the entry `[]`. The conclusion survives: such a component is a
second class, and on sets a second entry when `Concl(S)` is not empty. Not here: the sequent's
tests (§5) with cuts. New implementation mathematics.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Unique partners across a pattern of links -/

section LinkPattern

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **Unique partners are reflected by a pattern of links** that keeps the selected rays. -/
theorem RawConstellation.UniquePartners.of_linkPattern (h : R.LinkPattern R' S S')
    (hsel : ∀ {i : Nat} (r : IndexedRay R i), HasSelectedColour S r.value →
      HasSelectedColour S' (r.across h.shape).value)
    (hup : R'.UniquePartners S') : R.UniquePartners S := by
  intro i r hr
  obtain ⟨j, s', hd', huniq⟩ := hup (r.across h.shape) (hsel r hr)
  let s : IndexedRay R j := s'.across h.symm.shape
  refine ⟨j, s, (h.dual_iff r s (r.across h.shape) s' rfl rfl).mpr hd', fun j' s₂ hd₂ => ?_⟩
  have hd₂' := (h.dual_iff r s₂ (r.across h.shape) (s₂.across h.shape) rfl rfl).mp hd₂
  exact huniq j' (s₂.across h.shape) hd₂'

end LinkPattern

/-! ## Correct diagrams from matchings into cut stars -/

/-- **Links matched into cut stars make every diagram correct**: with one variable, #232's
assignment, `ρ` at the stars of `C` and the variable elsewhere, solves the links of every
diagram. -/
theorem RawConstellation.CutMatched.diagramsCorrect {Φ : RawConstellation σ}
    {B : Bool → Nat → Prop} {C : Nat → Prop} {ρ : Nat → Term σ} (hU : Φ.OneVariable)
    (hC : Φ.CutMatched B C ρ) : Φ.DiagramsCorrect B := fun δ =>
  (presentedDiagramOver δ).correct2022_of_linksSolvedBy hU
    (RawConstellation.LinksSolvedBy.diagram (hC.linksSolvedBy hU))

/-! ## Classes when every diagram is correct -/

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## Terms -/

/-- **`gRay` keeps a positive ray**: only a cut star's `−c.p_v(X)` moves. -/
theorem gRay_eq_coloured_true {t u : Term signature} (h : gRay (n := n) t = coloured true u) :
    t = coloured true u := by
  by_cases hc : ∃ v : Fin n, t = coloured false (located v X)
  · obtain ⟨v, rfl⟩ := hc
    rw [gRay_X] at h
    exact absurd (coloured_inj h).1 (by decide)
  · rwa [gRay_of_not hc] at h

/-- `gRay` keeps the selected rays. -/
theorem hasSelectedColour_gRay {t : Term signature} (h : HasSelectedColour selectCT t) :
    HasSelectedColour selectCT (gRay (n := n) t) := by
  by_cases hc : ∃ v : Fin n, t = coloured false (located v X)
  · obtain ⟨v, rfl⟩ := hc
    rw [gRay_X]
    exact hasSelectedColour_colouredWith .c false _
  · rw [gRay_of_not hc]
    exact h

/-- **Complementary keys' rays have one colour-erased term.** -/
theorem underlying_keyRay_comp {κ : RayKey n} (hκ : p.KeyInUse κ) :
    Term.underlying (p.keyRay κ) = Term.underlying (p.keyRay κ.comp) := by
  cases κ with
  | c b v => rfl
  | t b a =>
      obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
      show Term.underlying (p.keyRay (.t b a)) = Term.underlying (p.keyRay (.t (!b) a))
      rw [keyRay_t hcπ, keyRay_t hcπ]
      rfl

/-- **A cut star's ray matches its partner**: the colour-erased `+c.p_v(g·X)` is that of
`−c.p_v(X)` with `g·X` put for `X`. -/
theorem underlying_coloured_gX_eq_subst (v : Fin n) :
    Term.underlying (coloured true (located v gX)) =
      Term.subst (fun _ => gX) (Term.underlying (coloured false (located v X))) := by
  change Term.app (.plain Colour.c.symbol)
      (fun _ => Term.app (.plain (6 + 2 * v.val)) (fun _ => Term.underlying gX)) =
    Term.app (.plain Colour.c.symbol) (fun _ => Term.app (.plain (6 + 2 * v.val)) (fun _ => gX))
  rw [PlainTerm.underlying_eq plainTerm_gX]

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-! ## The rays and links of the union -/

/-- **Every selected ray of the union with `g·X` has exactly one partner**: the ray of the
complement of its key. -/
theorem gUnion_uniquePartners (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) : (p.gUnion R V).UniquePartners selectCT := by
  intro i r hsel
  obtain ⟨κ, hκ, hr⟩ := gUnion_ray_keyed hwf hR hV r hsel
  obtain ⟨j, s, hs⟩ := gUnion_carries_of_keyInUse hwf hR hV hκ.comp
  refine ⟨j, s, by rw [hr, hs]; exact dual_keyRay_comp hκ, fun j' s' hd => ?_⟩
  obtain ⟨κ', hκ', hs'⟩ := gUnion_ray_keyed hwf hR hV s' hd.2.1
  rw [hr, hs'] at hd
  have := eq_comp_of_dual_keyRay hwf hκ hκ' hd
  subst this
  exact gUnion_key_unique hwf hR hV hκ.comp s' s hs' hs

/-- **A ray of the union with `g·X` is a key's ray or a conclusion's root.** -/
theorem gUnion_ray_cases (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (p.gUnion R V) k) :
    (∃ κ, p.KeyInUse κ ∧ r.value = p.keyRay κ) ∨ ∃ w ∈ p.conclusions, r.value = located w X := by
  by_cases hsel : HasSelectedColour selectCT r.value
  · exact .inl (gUnion_ray_keyed hwf hR hV r hsel)
  · refine .inr ?_
    have hk : ∀ κ, r.value ≠ p.keyRay κ := fun κ h => hsel (h ▸ keyRay_selected κ)
    have hbin : ∀ κ₁ κ₂, p.gUnion R V k = some (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)) →
        False := by
      intro κ₁ κ₂ hst
      obtain ⟨i, hi, -⟩ := r.value_of_found hst
      rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
      · exact hk κ₁ (hi.trans hi')
      · exact hk κ₂ (hi.trans hi')
    rcases gUnion_star_cases hR hV r.found with
      ⟨-, ⟨v, -, -, hst⟩ | ⟨l, -, hst⟩ | ⟨l, b, -, hst⟩ | ⟨l, b, -, hst⟩ | ⟨v, hv, hst⟩ |
        ⟨e, -, hst⟩⟩ | ⟨j, hj, -, -, -, hst⟩
    · exact (hbin _ _ (r.found.trans (congrArg some hst))).elim
    · obtain ⟨i, hi, -⟩ := r.value_of_found (r.found.trans (congrArg some hst))
      rcases ternaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩ | ⟨-, hi'⟩
      · exact (hk _ (hi.trans hi')).elim
      · exact (hk _ (hi.trans hi')).elim
      · exact (hk _ (hi.trans hi')).elim
    · exact (hbin _ _ (r.found.trans (congrArg some hst))).elim
    · obtain ⟨i, hi, -⟩ := r.value_of_found (r.found.trans (congrArg some hst))
      exact (hk (.c false (l.detached b)) hi).elim
    · obtain ⟨i, hi, -⟩ := r.value_of_found (r.found.trans (congrArg some hst))
      rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
      · exact (hk _ (hi.trans hi')).elim
      · exact ⟨v, hv, hi.trans hi'⟩
    · exact (hbin _ _ (r.found.trans (congrArg some hst))).elim
    · exact (hbin _ _ (r.found.trans (congrArg some hst))).elim

/-- **The ray of the union with `g·X` at a ray's place** carries `gRay` of it. -/
theorem union_ray_gUnion (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (R.disjointUnion V) k) :
    ∃ r' : IndexedRay (p.gUnion R V) k,
      r.index.val = r'.index.val ∧ r'.value = gRay (n := n) r.value :=
  ⟨r.across (gUnion_linkPattern hwf hR hV).shape, rfl, RawConstellation.mapRays_value _ r rfl⟩

/-- **Unique partners for a test with cuts beside its vehicle**, for `{±c} ∪ {±t}`: every
selected ray has exactly one partner, a cut star's `−c.p_v(X)` the ray `+c.p_v(g·X)`. -/
theorem test_vehicle_uniquePartners_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).UniquePartners selectCT :=
  RawConstellation.UniquePartners.of_linkPattern (gUnion_linkPattern hwf hR hV)
    (fun r hr => by
      have h : (r.across (gUnion_linkPattern hwf hR hV).shape).value = gRay (n := n) r.value :=
        RawConstellation.mapRays_value _ r rfl
      rw [h]
      exact hasSelectedColour_gRay hr)
    (gUnion_uniquePartners hwf hR hV)

/-- **A ray of a test with cuts beside its vehicle** is a cut star's `−c.p_v(X)`, the ray of a
key in use, or a conclusion's root `p_w(X)`. -/
theorem union_ray_cases_withCuts (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (R.disjointUnion V) k) :
    (∃ v : Fin n, r.value = coloured false (located v X)) ∨
      (∃ κ, p.KeyInUse κ ∧ r.value = p.keyRay κ) ∨ ∃ w ∈ p.conclusions, r.value = located w X := by
  by_cases hc : ∃ v : Fin n, r.value = coloured false (located v X)
  · exact .inl hc
  · obtain ⟨r', -, hr'⟩ := union_ray_gUnion hwf hR hV r
    rw [gRay_of_not hc] at hr'
    rw [← hr']
    exact .inr (gUnion_ray_cases hwf hR hV r')

/-- **The links of a test with cuts beside its vehicle**: two rays linked for `{±c} ∪ {±t}`
are the rays of complementary keys in use, neither a cut star's, or a cut star's `−c.p_v(X)`
and `+c.p_v(g·X)`, in either order. -/
theorem union_dual_withCuts (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {i j : Nat} (s : IndexedRay (R.disjointUnion V) i)
    (s' : IndexedRay (R.disjointUnion V) j) (hd : Dual selectCT s.value s'.value) :
    ((¬ ∃ v : Fin n, s.value = coloured false (located v X)) ∧
        (¬ ∃ v : Fin n, s'.value = coloured false (located v X)) ∧
        ∃ κ, p.KeyInUse κ ∧ s.value = p.keyRay κ ∧ s'.value = p.keyRay κ.comp) ∨
      (∃ v : Fin n, s.value = coloured false (located v X) ∧
        s'.value = coloured true (located v gX)) ∨
      ∃ v : Fin n, s.value = coloured true (located v gX) ∧
        s'.value = coloured false (located v X) := by
  obtain ⟨r, hidx, hr⟩ := union_ray_gUnion hwf hR hV s
  obtain ⟨r', hidx', hr'⟩ := union_ray_gUnion hwf hR hV s'
  have hd' := ((gUnion_linkPattern hwf hR hV).dual_iff s s' r r' hidx hidx').mp hd
  obtain ⟨κ, hκ, hκr⟩ := gUnion_ray_keyed hwf hR hV r hd'.1
  obtain ⟨κ', hκ', hκr'⟩ := gUnion_ray_keyed hwf hR hV r' hd'.2.1
  rw [hκr, hκr'] at hd'
  have hc := eq_comp_of_dual_keyRay hwf hκ hκ' hd'
  subst hc
  rw [hr] at hκr
  rw [hr'] at hκr'
  by_cases h1 : ∃ v : Fin n, s.value = coloured false (located v X)
  · obtain ⟨v, hv⟩ := h1
    rw [hv, gRay_X] at hκr
    have hκv := keyRay_eq_coloured hκ hκr.symm
    subst hκv
    exact .inr (.inl ⟨v, hv, gRay_eq_coloured_true hκr'⟩)
  · by_cases h2 : ∃ v : Fin n, s'.value = coloured false (located v X)
    · obtain ⟨v, hv⟩ := h2
      rw [hv, gRay_X] at hκr'
      have hκv := keyRay_eq_coloured hκ.comp hκr'.symm
      have hκc : κ = .c true v := by
        cases κ with
        | c b w =>
            injection hκv with hb hw
            subst hw
            cases b
            · exact absurd hb (by decide)
            · rfl
        | t b a => cases hκv
      subst hκc
      exact .inr (.inr ⟨v, gRay_eq_coloured_true hκr, hv⟩)
    · exact .inl ⟨h1, h2, κ, hκ, (gRay_of_not h1).symm.trans hκr,
        (gRay_of_not h2).symm.trans hκr'⟩

/-- **Every ray of a test with cuts beside its vehicle has the one variable `X`.** -/
theorem test_vehicle_oneVariable_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).OneVariable := by
  intro k r
  rcases union_ray_cases_withCuts hwf hR hV r with ⟨v, hr⟩ | ⟨κ, hκ, hr⟩ | ⟨w, -, hr⟩ <;>
    rw [hr]
  · exact ⟨hasVar_of_colouredWith _ _ (hasVar_of_located v rfl),
      onlyX_colouredWith _ _ (onlyX_located v onlyX_X)⟩
  · cases κ with
    | c b v =>
        exact ⟨hasVar_of_colouredWith _ _ (hasVar_of_located v hasVar_zero_gX),
          onlyX_colouredWith _ _ (onlyX_located v onlyX_gX)⟩
    | t b a =>
        obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
        rw [keyRay_t hcπ]
        exact ⟨hasVar_of_colouredWith _ _ (hasVar_of_located c (hasVar_zero_pathTerm π)),
          onlyX_colouredWith _ _ (onlyX_located c (onlyX_pathTerm π))⟩
  · exact ⟨hasVar_of_located w rfl, onlyX_located w onlyX_X⟩

/-! ## The cut stars -/

/-- The **cut stars** of a constellation: its stars with a ray `−c.p_v(X)`. -/
def cutStarAt (_p : ProofStructure n) (Φ : RawConstellation signature) (k : Nat) : Prop :=
  ∃ (r : IndexedRay Φ k) (v : Fin n), r.value = coloured false (located v X)

/-- **A cut star of a test beside its vehicle has only cut rays** `−c.p_v(X)`: the test's stars
are homogeneous (#236), and the vehicle's rays are `+t`-rays. -/
theorem union_cutStar_ray (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (h : p.cutStarAt (R.disjointUnion V) k)
    (s : IndexedRay (R.disjointUnion V) k) :
    ∃ v : Fin n, s.value = coloured false (located v X) := by
  obtain ⟨r, v, hr⟩ := h
  have hcut : CutRay (n := n) s.value := by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨L, rfl, hL⟩ := test?_cutHomogeneous hR
      have hst : L[k / 2]? = some ⟨r.count, r.star⟩ :=
        (RawConstellation.disjointUnion_of_even _ _ hk).symm.trans r.found
      obtain ⟨i, hi, -⟩ := r.value_of_found r.found
      obtain ⟨j, hj, -⟩ := s.value_of_found r.found
      rcases hL _ (List.mem_of_getElem? hst) with hall | hnone
      · rw [hj]
        exact hall j
      · refine absurd ?_ (hnone i)
        rw [← hi, hr]
        exact cutRay_X v
    · exfalso
      have hst : V (k / 2) = some ⟨r.count, r.star⟩ :=
        (RawConstellation.disjointUnion_of_odd _ _ hk).symm.trans r.found
      obtain ⟨i, hi, -⟩ := r.value_of_found r.found
      obtain ⟨c, π, hc⟩ := testVehicle?_star hV hst i
      rw [hr, hc] at hi
      exact absurd (colouredWith_injective hi).1 (by decide)
  rcases union_ray_cases_withCuts hwf hR hV s with hc | ⟨κ, hκ, hs⟩ | ⟨w, -, hs⟩
  · exact hc
  · exfalso
    rw [hs] at hcut
    cases κ with
    | c b w => exact not_cutRay_gX b w hcut
    | t b a =>
        obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
        rw [keyRay_t hcπ] at hcut
        obtain ⟨w, x, h⟩ := hcut
        exact absurd (colouredWith_injective h).1 (by decide)
  · exfalso
    rw [hs] at hcut
    obtain ⟨w', x, h⟩ := hcut
    have hsel : HasSelectedColour selectCT (coloured false (located w' (Term.var x))) :=
      hasSelectedColour_colouredWith .c false _
    exact PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X) (h ▸ hsel)

/-- **#232's matchings, for a test with cuts beside its vehicle**, with the cut stars for `C`
and `g·X` for `ρ`: no two cut stars are linked, two links outside the cut stars join one
colour-erased term, and a link into a cut star puts `g·X` for its variable. -/
theorem test_vehicle_cutMatched_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).CutMatched selectCT (p.cutStarAt (R.disjointUnion V)) fun _ => gX where
  not_both := by
    intro i j s s' hd hi hj
    obtain ⟨v, hv⟩ := union_cutStar_ray hwf hR hV hi s
    obtain ⟨v', hv'⟩ := union_cutStar_ray hwf hR hV hj s'
    rcases union_dual_withCuts hwf hR hV s s' hd with ⟨h1, -, -⟩ | ⟨w, -, hw⟩ | ⟨w, hw, -⟩
    · exact h1 ⟨v, hv⟩
    · rw [hv'] at hw
      exact absurd (coloured_inj hw).1 (by decide)
    · rw [hv] at hw
      exact absurd (coloured_inj hw).1 (by decide)
  equal := by
    intro i j s s' hd hi hj
    rcases union_dual_withCuts hwf hR hV s s' hd with ⟨-, -, κ, hκ, hs, hs'⟩ | ⟨w, hw, -⟩ |
        ⟨w, -, hw⟩
    · rw [hs, hs']
      exact underlying_keyRay_comp hκ
    · exact (hi ⟨s, w, hw⟩).elim
    · exact (hj ⟨s', w, hw⟩).elim
  matching := by
    intro i j s s' hd hi hj
    rcases union_dual_withCuts hwf hR hV s s' hd with ⟨-, h2, -⟩ | ⟨w, hw, -⟩ | ⟨w, hs, hs'⟩
    · exact absurd (union_cutStar_ray hwf hR hV hj s') h2
    · exact (hi ⟨s, w, hw⟩).elim
    · rw [hs, hs']
      exact underlying_coloured_gX_eq_subst w

/-- **Every diagram over a test with cuts beside its vehicle is correct**, for `{±c} ∪ {±t}`. -/
theorem test_vehicle_diagramsCorrect_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).DiagramsCorrect selectCT :=
  (test_vehicle_cutMatched_withCuts hwf hR hV).diagramsCorrect
    (test_vehicle_oneVariable_withCuts hwf hR hV)

end Union

/-! ## The classes of a test with cuts beside its vehicle -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **No free port of a component's diagram is at a cut star**: a free port's ray is
uncoloured. -/
theorem componentDiagram_freePort_not_cutStar (hwf : p.WellFormed = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {N o : Nat} (hN : (R.disjointUnion V).SupportBelow N)
    (hup : (R.disjointUnion V).UniquePartners selectCT) (ho : ((R.disjointUnion V) o).isSome)
    (q : {q : RayPort ((R.disjointUnion V).componentDiagram N o hN hup ho).presentation.graph //
      FreePort (presentedDiagramOver ((R.disjointUnion V).componentDiagram N o hN hup ho)) q}) :
    ¬ p.cutStarAt (R.disjointUnion V)
      (((R.disjointUnion V).componentDiagram N o hN hup ho).presentation.map.vertex
        q.val.vertex) := by
  intro hC
  obtain ⟨r, hr⟩ := (presentedDiagramOver
    ((R.disjointUnion V).componentDiagram N o hN hup ho)).rawRayAtAvailablePort q.val
      q.property.1
  have hsel := ((R.disjointUnion V).componentDiagram_freePort_iff hN hup ho q.val r hr).mp
    q.property
  obtain ⟨v, hv⟩ := union_cutStar_ray hwf hR hV hC r
  rw [hv] at hsel
  exact hsel (hasSelectedColour_colouredWith .c false _)

/-- **The entry of a component that contains every conclusion's star is the star of the
conclusions' roots**, cuts allowed: its free rays, which are the roots (#209), unchanged by
#232's matchings, since none is at a cut star. -/
theorem componentClassOf_entry_rootsStar_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hR : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : (testUnion p choices atoms Ψ).SupportBelow N)
    (o : (testUnion p choices atoms Ψ).Occurrence)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length), conclusionIndex p choices atoms i ∈
      (testUnion p choices atoms Ψ).component selectCT N o.val) :
    rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClassOf hN
      (test_vehicle_uniquePartners_withCuts hwf hR hΨ)
      (test_vehicle_diagramsCorrect_withCuts hwf hR hΨ) o) = rootsStar p := by
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners_withCuts hwf hR hΨ
  refine (rayInjectiveExecution_cutMatched hMGU
    (d := (testUnion p choices atoms Ψ).componentClassOf hN hup
      (test_vehicle_diagramsCorrect_withCuts hwf hR hΨ) o)
    (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN hup
      o.property)) rfl (test_vehicle_oneVariable_withCuts hwf hR hΨ)
    (test_vehicle_cutMatched_withCuts hwf hR hΨ)
    (componentDiagram_freePort_not_cutStar hwf hR hΨ hN hup o.property)
    (rootPortsWithCuts hN hup o.property hatoms hΨ hall)).trans ?_
  exact congrArg (fun f => (Quotient.mk _ ⟨(conclusionRoots p).length, f⟩ :
    UnorderedAlphaStar signature))
    (funext (freeRayValue_rootPorts_withCuts hN hup o.property hatoms hΨ hall))

/-- **The entries of two components differ** when one contains the first conclusion's star and
the other does not, cuts allowed: the first entry has the root `p_{v₀}(X)`, and every ray of
the second is the root of a conclusion whose star it contains. -/
theorem componentClassOf_entry_ne_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hR : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : (testUnion p choices atoms Ψ).SupportBelow N)
    (h0 : 0 < p.conclusions.length) {o : (testUnion p choices atoms Ψ).Occurrence}
    (hsep : ¬ (testUnion p choices atoms Ψ).LinkReach selectCT (conclusionIndex p choices atoms 0)
      o.val) :
    rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClassOf hN
        (test_vehicle_uniquePartners_withCuts hwf hR hΨ)
        (test_vehicle_diagramsCorrect_withCuts hwf hR hΨ) (conclusionOccWithCuts h0)) ≠
      rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClassOf hN
        (test_vehicle_uniquePartners_withCuts hwf hR hΨ)
        (test_vehicle_diagramsCorrect_withCuts hwf hR hΨ) o) := by
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners_withCuts hwf hR hΨ
  have hU : (testUnion p choices atoms Ψ).OneVariable :=
    test_vehicle_oneVariable_withCuts hwf hR hΨ
  have hC := test_vehicle_cutMatched_withCuts hwf hR hΨ
  let m₀ := conclusionOccWithCuts (choices := choices) (atoms := atoms) (Ψ := Ψ) h0
  let δ₀ := presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N m₀.val hN hup
    m₀.property)
  let δ := presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN hup
    o.property)
  rw [rayInjectiveExecution_cutMatched hMGU δ₀ rfl hU hC
      (componentDiagram_freePort_not_cutStar hwf hR hΨ hN hup m₀.property) δ₀.freePortOrder,
    rayInjectiveExecution_cutMatched hMGU δ rfl hU hC
      (componentDiagram_freePort_not_cutStar hwf hR hΨ hN hup o.property) δ.freePortOrder]
  intro heq
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact heq
  -- the first conclusion's root is a free ray of the first component
  have hm₀ : conclusionIndex p choices atoms 0 ∈ (testUnion p choices atoms Ψ).component selectCT N
      m₀.val := (testUnion p choices atoms Ψ).self_mem_component hN m₀.property
  let q₀ : {q // FreePort δ₀ q} := ⟨_, rootPort_free_withCuts hN hup m₀.property h0 hm₀⟩
  have hv₀ : δ₀.freeRayValue q₀ = located (p.conclusions[0]'h0) X :=
    δ₀.freeRayValue_eq q₀ ((rootRayWithCuts h0).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm₀))) rfl
  have hray := hρ (δ₀.freePortOrder.backward q₀)
  change Term.rename ρ.forward (δ₀.freeRayValue (δ₀.freePortOrder.forward
    (δ₀.freePortOrder.backward q₀))) = δ.freeRayValue (δ.freePortOrder.forward _) at hray
  rw [δ₀.freePortOrder.rightInv, hv₀] at hray
  -- every free ray of the second component is the root of a conclusion it contains
  obtain ⟨i, hi, hj, -, hv⟩ := freePort_root_withCuts hN hup o.property hatoms hΨ
    (δ.freePortOrder.forward (π.forward (δ₀.freePortOrder.backward q₀)))
  rw [hv] at hray
  have hc : p.conclusions[0]'h0 = p.conclusions[i] :=
    (located_injective (n := n) hray).1
  have hnd : p.conclusions.Nodup :=
    List.Nodup.sublist List.filter_sublist ((wellFormed_iff p).mp hwf).1
  have hi0 : i = 0 := by
    have h1 := hnd.idxOf_getElem 0 h0
    have h2 := hnd.idxOf_getElem i hi
    rw [hc] at h1
    omega
  subst hi0
  apply hsep
  have hmem : conclusionIndex p choices atoms 0 ∈ (testUnion p choices atoms Ψ).component selectCT N
      o.val := by
    rw [← hj]
    exact List.getElem_mem _
  exact ((testUnion p choices atoms Ψ).mem_component.mp hmem).2.2.symm

/-- **ES2022 Thm 4.31 (⇒), from the dependency graph, cuts allowed**: when the union of a test
and its vehicle has an acyclic dependency graph in which one star reaches every star, it has
exactly one class, whose entry is the star of the conclusions' roots `[p_{v₁}(X), …, p_{vₙ}(X)]`.
The cut stars have no free ray. -/
theorem test_vehicle_entries_of_connected_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (hacyc : DependencyAcyclic (R.disjointUnion V) selectCT)
    (o : (R.disjointUnion V).Occurrence)
    (hconn : ∀ o' : (R.disjointUnion V).Occurrence,
      (R.disjointUnion V).LinkReach selectCT o.val o'.val) :
    ∃ N, (R.disjointUnion V).SupportBelow N ∧
      ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
        (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p := by
  obtain ⟨-, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
  subst hRL'
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  have hup : (testUnion p choices atoms V).UniquePartners selectCT :=
    test_vehicle_uniquePartners_withCuts hwf hR hV
  have hcorr : (testUnion p choices atoms V).DiagramsCorrect selectCT :=
    test_vehicle_diagramsCorrect_withCuts hwf hR hV
  have htree : ∀ o : (testUnion p choices atoms V).Occurrence,
      (testUnion p choices atoms V).TreeComponent selectCT N o.val := fun o =>
    hacyc.treeComponent N o.val
  have hall : ∀ (i : Nat) (hi : i < p.conclusions.length), conclusionIndex p choices atoms i ∈
      (testUnion p choices atoms V).component selectCT N o.val := fun i hi =>
    (testUnion p choices atoms V).mem_component.mpr
      ⟨hN _ (conclusionOccWithCuts hi).property, (conclusionOccWithCuts hi).property,
        hconn (conclusionOccWithCuts hi)⟩
  refine ⟨N, hN, (testUnion p choices atoms V).componentClassOf hN hup hcorr o, fun d => ?_, ?_⟩
  · obtain ⟨o', rfl⟩ := (testUnion p choices atoms V).exists_eq_componentClassOf hN hup hcorr
      htree d
    exact (((testUnion p choices atoms V).componentClassOf_eq_iff hN hup hcorr htree o o').mpr
      (hconn o')).symm
  · exact componentClassOf_entry_rootsStar_withCuts hMGU hwf hR hatoms hV hN o hall

/-- **ES2022 Thm 4.31's equation, from the dependency graph, cuts allowed**: the execution of
the union has exactly one entry, `[p_{v₁}(X), …, p_{vₙ}(X)]`. -/
theorem test_vehicle_entries_eq_rootsStar_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (hacyc : DependencyAcyclic (R.disjointUnion V) selectCT)
    (o : (R.disjointUnion V).Occurrence)
    (hconn : ∀ o' : (R.disjointUnion V).Occurrence,
      (R.disjointUnion V).LinkReach selectCT o.val o'.val) :
    ∀ s, rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT s ↔ s = rootsStar p := by
  obtain ⟨-, -, d, hd, hentry⟩ :=
    test_vehicle_entries_of_connected_withCuts hMGU hwf hR hV hacyc o hconn
  intro s
  constructor
  · rintro ⟨d', rfl⟩
    rw [hd d', hentry]
  · rintro rfl
    exact ⟨d, hentry⟩

/-- **`R ⊥^R V`, counting classes, cuts allowed** (thesis §69.4), when the union's dependency
graph is acyclic and one star reaches every star. -/
theorem test_vehicle_orthogonalRootsClasses_of_connected_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (hacyc : DependencyAcyclic (R.disjointUnion V) selectCT)
    (o : (R.disjointUnion V).Occurrence)
    (hconn : ∀ o' : (R.disjointUnion V).Occurrence,
      (R.disjointUnion V).LinkReach selectCT o.val o'.val) :
    OrthogonalRootsClasses hMGU selectCT R V := by
  obtain ⟨N, hN, d, hd, hentry⟩ :=
    test_vehicle_entries_of_connected_withCuts hMGU hwf hR hV hacyc o hconn
  exact ⟨N, hN, d, hd, hentry.trans (union_roots_withCuts hR hV hN).symm⟩

end Classes

/-! ## ES2022 Cor 4.32 with cuts -/

/-- **The union has a star when the structure has a live position**: the star of the ray
`+c.p_v(g·X)` of a live `v`. -/
theorem union_occurrence_of_live_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (hlive : p.live ≠ []) :
    Nonempty (R.disjointUnion V).Occurrence := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hlive
  obtain ⟨k, r, -⟩ := gUnion_carries_of_keyInUse hwf hR hV (κ := .c true v) hv
  exact ⟨⟨k, RawConstellation.occurs_of_shape (gUnion_linkPattern hwf hR hV).symm.shape
    r.occurrence.property⟩⟩

/-- **A structure with a conclusion has a live position.** -/
theorem live_ne_nil_of_conclusions (hc : p.conclusions ≠ []) : p.live ≠ [] := fun h =>
  hc (by unfold conclusions; rw [h]; rfl)

section Corollary

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **ES2022 Cor 4.32's first point, cuts allowed, counting classes**: the switching graph is
a forest exactly when the union of the test and its vehicle has finitely many classes. -/
theorem test_vehicle_forest_iff_finiteClasses_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (p.switching choices).forest = true ↔ (R.disjointUnion V).FiniteClasses selectCT := by
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  rw [← dependencyAcyclic_iff_forest_withCuts hwf hR hV]
  exact ((R.disjointUnion V).finiteClasses_iff_dependencyAcyclic_of_diagramsCorrect hN
    (test_vehicle_uniquePartners_withCuts hwf hR hV)
    (test_vehicle_diagramsCorrect_withCuts hwf hR hV)).symm

/-- **The MLL+MIX criterion with cuts, counting classes**: a well-formed, well-typed structure,
with or without cuts, is MLL+MIX-correct exactly when every test beside the vehicle has
finitely many classes. Read on sets of entries it fails with cuts: the vicious circle
(`ProofStructureTestUnionCutsExamples.vicious_mix_set_reading`). -/
theorem correctMIX_iff_orthogonalFinClasses_withCuts (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMIX = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V →
        OrthogonalFinClasses selectCT R V := by
  rw [correctMIX_iff_dependencyAcyclic_withCuts hwf hty]
  refine ⟨fun h choices R V hR hV => ?_, fun h choices R V hR hV => ?_⟩
  · exact (test_vehicle_forest_iff_finiteClasses_withCuts hwf hR hV).mp
      ((dependencyAcyclic_iff_forest_withCuts hwf hR hV).mp (h choices R V hR hV))
  · exact (dependencyAcyclic_iff_forest_withCuts hwf hR hV).mpr
      ((test_vehicle_forest_iff_finiteClasses_withCuts hwf hR hV).mpr (h choices R V hR hV))

/-- **ES2022 Cor 4.32's second point, cuts allowed, counting classes**: for a structure with a
live position, the switching graph is a tree exactly when the union has exactly one class. -/
theorem test_vehicle_tree_iff_singleClass_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hlive : p.live ≠ []) :
    (p.switching choices).forest = true ∧ (p.switching choices).connected = true ↔
      (R.disjointUnion V).SingleClass selectCT := by
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  have hup : (R.disjointUnion V).UniquePartners selectCT :=
    test_vehicle_uniquePartners_withCuts hwf hR hV
  have hcorr := test_vehicle_diagramsCorrect_withCuts hwf hR hV
  rw [← dependencyAcyclic_iff_forest_withCuts hwf hR hV,
    ← linkConnected_iff_connected_withCuts hwf hR hV]
  constructor
  · rintro ⟨hacyc, hconn⟩
    obtain ⟨o⟩ := union_occurrence_of_live_withCuts hwf hR hV hlive
    exact (R.disjointUnion V).singleClass_of_reach_of_diagramsCorrect hN hup hcorr
      (fun o => hacyc.treeComponent N o.val) o
      fun o' => hconn o.val o'.val o.property o'.property
  · intro h
    have hacyc := (R.disjointUnion V).dependencyAcyclic_of_singleClass_of_diagramsCorrect hN hup
      hcorr h
    refine ⟨hacyc, fun i j hi hj => Classical.byContradiction fun hn => ?_⟩
    exact (R.disjointUnion V).not_singleClass_of_not_reach_of_diagramsCorrect hN hup hcorr
      (fun o => hacyc.treeComponent N o.val) (o := ⟨i, hi⟩) (o' := ⟨j, hj⟩) hn h

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Cor 4.32's third point, cuts allowed, counting classes**: for a structure with a
live position, the switching graph is a tree exactly when the union has one class, whose entry
is the star of its uncoloured rays, `R ⊥^R V`. -/
theorem test_vehicle_tree_iff_orthogonalRootsClasses_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hlive : p.live ≠ []) :
    (p.switching choices).forest = true ∧ (p.switching choices).connected = true ↔
      OrthogonalRootsClasses hMGU selectCT R V := by
  constructor
  · rintro ⟨hf, hc⟩
    have hacyc := (dependencyAcyclic_iff_forest_withCuts hwf hR hV).mpr hf
    have hconn := (linkConnected_iff_connected_withCuts hwf hR hV).mpr hc
    obtain ⟨o⟩ := union_occurrence_of_live_withCuts hwf hR hV hlive
    exact test_vehicle_orthogonalRootsClasses_of_connected_withCuts hMGU hwf hR hV hacyc o
      fun o' => hconn o.val o'.val o.property o'.property
  · rintro ⟨-, -, d, hd, -⟩
    exact (test_vehicle_tree_iff_singleClass_withCuts hwf hR hV hlive).mpr ⟨d, hd⟩

/-- **One entry gives an acyclic, connected dependency graph, for a structure with a
conclusion**, cuts allowed: a component without the first conclusion's star would add an entry
without its root, and a cycle in the one component, which has that free root, would give
infinitely many entries (#238). -/
theorem test_vehicle_dependency_of_singleEntry_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h0 : 0 < p.conclusions.length)
    (h : SingleEntry (rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT)) :
    DependencyAcyclic (R.disjointUnion V) selectCT ∧
      (R.disjointUnion V).LinkConnected selectCT := by
  obtain ⟨s₀, hs₀⟩ := h
  obtain ⟨-, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
  subst hRL'
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  have hup : (testUnion p choices atoms V).UniquePartners selectCT :=
    test_vehicle_uniquePartners_withCuts hwf hR hV
  have hcorr : (testUnion p choices atoms V).DiagramsCorrect selectCT :=
    test_vehicle_diagramsCorrect_withCuts hwf hR hV
  have hentry : ∀ d : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (testUnion p choices atoms V)) selectCT,
      rayInjectiveExecution hMGU d = s₀ := fun d => (hs₀ _).mp ⟨d, rfl⟩
  let m₀ := conclusionOccWithCuts (choices := choices) (atoms := atoms) (Ψ := V) h0
  have hreach : ∀ o : (testUnion p choices atoms V).Occurrence,
      (testUnion p choices atoms V).LinkReach selectCT m₀.val o.val := fun o =>
    Classical.byContradiction fun hno =>
      componentClassOf_entry_ne_withCuts hMGU hwf hR hatoms hV hN h0 hno
        ((hentry _).trans (hentry _).symm)
  have hconn : (testUnion p choices atoms V).LinkConnected selectCT := fun i j hi hj =>
    (hreach ⟨i, hi⟩).symm.trans (hreach ⟨j, hj⟩)
  refine ⟨fun t l hw hcl => ?_, hconn⟩
  have hfin : FiniteEntries
      (rayInjectiveExecutionEntries hMGU (testUnion p choices atoms V) selectCT) :=
    ⟨[s₀], fun s hs => List.mem_singleton.mpr ((hs₀ s).mp hs)⟩
  refine (testUnion p choices atoms V).not_finiteEntries_of_closedWalk_of_diagramsCorrect hMGU
    hN hup hcorr hw hcl ⟨conclusionIndex p choices atoms 0, ?_, rootRayWithCuts h0, ?_⟩ hfin
  · exact (testUnion p choices atoms V).mem_component.mpr ⟨hN _ m₀.property, m₀.property,
      hconn _ _ t.tail_isSome m₀.property⟩
  · rw [rootRayWithCuts_value]
    exact PlainTerm.not_hasSelectedColour (plainTerm_located _ plainTerm_X)

/-- **ES2022 Cor 4.32's third point, cuts allowed, on sets of entries, for a structure with a
conclusion**: the switching graph is a tree exactly when the union's only entry is the star of
its uncoloured rays, `R ⊥^R V`. -/
theorem test_vehicle_tree_iff_orthogonalRoots_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h0 : 0 < p.conclusions.length) :
    (p.switching choices).forest = true ∧ (p.switching choices).connected = true ↔
      OrthogonalRoots hMGU selectCT R V := by
  rw [← dependencyAcyclic_iff_forest_withCuts hwf hR hV,
    ← linkConnected_iff_connected_withCuts hwf hR hV]
  constructor
  · rintro ⟨hacyc, hconn⟩
    obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
    obtain ⟨o⟩ := union_occurrence_of_live_withCuts hwf hR hV
      (live_ne_nil_of_conclusions (List.ne_nil_of_length_pos h0))
    refine ⟨N, hN, ?_⟩
    rw [union_roots_withCuts hR hV hN]
    exact test_vehicle_entries_eq_rootsStar_withCuts hMGU hwf hR hV hacyc o
      fun o' => hconn o.val o'.val o.property o'.property
  · rintro ⟨N, -, h⟩
    exact test_vehicle_dependency_of_singleEntry_withCuts hMGU hwf hR hV h0 ⟨_, h⟩

end Corollary

/-! ## ES2022 Thm 4.31 with cuts -/

section Theorem

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.31 (⇒), cuts allowed**: a well-formed, well-typed, MLL-correct structure
passes each of its tests. The union of a test and its vehicle has exactly one class, whose
entry is the star of the conclusions' roots. -/
theorem test_vehicle_entries_of_correctMLL_withCuts (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (hcorr : p.CorrectMLL = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) :
    ∃ N, (R.disjointUnion V).SupportBelow N ∧
      ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
        (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p := by
  obtain ⟨hlive, h⟩ := (correctMLL_iff_dependency_withCuts hwf hty).mp hcorr
  obtain ⟨hacyc, hconn⟩ := h choices R V hR hV
  obtain ⟨o⟩ := union_occurrence_of_live_withCuts hwf hR hV hlive
  exact test_vehicle_entries_of_connected_withCuts hMGU hwf hR hV hacyc o
    fun o' => hconn o.val o'.val o.property o'.property

/-- **ES2022 Thm 4.31 (⇐), counting classes, cuts allowed**: a well-formed, well-typed structure
with a live position, each of whose tests beside its vehicle has exactly one class, is
MLL-correct. A cycle of a switching graph gives infinitely many classes (#238), and two
components give two classes. -/
theorem correctMLL_of_singleClass_withCuts (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (hlive : p.live ≠ [])
    (h : ∀ (choices : List Bool) (R V : RawConstellation signature), p.test? choices = some R →
      p.testVehicle? = some V → (R.disjointUnion V).SingleClass selectCT) :
    p.CorrectMLL = true := by
  refine (correctMLL_iff_dependency_withCuts hwf hty).mpr ⟨hlive, fun choices R V hR hV => ?_⟩
  obtain ⟨hf, hc⟩ := (test_vehicle_tree_iff_singleClass_withCuts hwf hR hV hlive).mpr
    (h choices R V hR hV)
  exact ⟨(dependencyAcyclic_iff_forest_withCuts hwf hR hV).mpr hf,
    (linkConnected_iff_connected_withCuts hwf hR hV).mpr hc⟩

/-- **ES2022 Thm 4.31, counting classes, cuts allowed**: a well-formed, well-typed structure is
MLL-correct exactly when it has a live position and each of its tests beside its vehicle has
exactly one class, whose entry is the star of the conclusions' roots. -/
theorem correctMLL_iff_tests_withCuts (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature), p.test? choices = some R →
        p.testVehicle? = some V →
          ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
            (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p := by
  constructor
  · intro hcorr
    refine ⟨((correctMLL_iff_dependency_withCuts hwf hty).mp hcorr).1,
      fun choices R V hR hV => ?_⟩
    obtain ⟨-, -, hd⟩ := test_vehicle_entries_of_correctMLL_withCuts hMGU hwf hty hcorr hR hV
    exact hd
  · rintro ⟨hlive, h⟩
    exact correctMLL_of_singleClass_withCuts hwf hty hlive fun choices R V hR hV =>
      let ⟨d, hd, _⟩ := h choices R V hR hV
      ⟨d, hd⟩

/-- **ES2022 Thm 4.31 (⇐), on sets of entries, cuts allowed, for a structure with a
conclusion**: when each test beside the vehicle has exactly one entry, the structure is
MLL-correct. -/
theorem correctMLL_of_singleEntry_withCuts (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (h0 : 0 < p.conclusions.length)
    (h : ∀ (choices : List Bool) (R V : RawConstellation signature), p.test? choices = some R →
      p.testVehicle? = some V →
        SingleEntry (rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT)) :
    p.CorrectMLL = true :=
  (correctMLL_iff_dependency_withCuts hwf hty).mpr
    ⟨live_ne_nil_of_conclusions (List.ne_nil_of_length_pos h0), fun choices R V hR hV =>
      test_vehicle_dependency_of_singleEntry_withCuts hMGU hwf hR hV h0 (h choices R V hR hV)⟩

/-- **ES2022 Thm 4.31, on sets of entries, cuts allowed, for a structure with a conclusion**:
it is MLL-correct exactly when the execution of each test beside its vehicle has exactly one
entry, the star of the conclusions' roots. Without a conclusion this fails
(`test_vehicle_orthogonalRoots_of_conclusions_eq_nil`). -/
theorem correctMLL_iff_entries_withCuts (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) (h0 : 0 < p.conclusions.length) :
    p.CorrectMLL = true ↔
      ∀ (choices : List Bool) (R V : RawConstellation signature), p.test? choices = some R →
        p.testVehicle? = some V →
          ∀ s, rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT s ↔
            s = rootsStar p := by
  constructor
  · intro hcorr choices R V hR hV s
    obtain ⟨-, -, d, hd, hentry⟩ :=
      test_vehicle_entries_of_correctMLL_withCuts hMGU hwf hty hcorr hR hV
    constructor
    · rintro ⟨d', rfl⟩
      rw [hd d', hentry]
    · rintro rfl
      exact ⟨d, hentry⟩
  · intro h
    exact correctMLL_of_singleEntry_withCuts hMGU hwf hty h0 fun choices R V hR hV =>
      ⟨rootsStar p, h choices R V hR hV⟩

/-! ## Structures with no conclusion -/

/-- The star with no ray, two ways. -/
private theorem star_eq_of_count_zero {m m' : Nat} {f : Fin m → Term signature}
    {g : Fin m' → Term signature} (hm : m = 0) (hm' : m' = 0) :
    (Quotient.mk _ ⟨m, f⟩ : UnorderedAlphaStar signature) = Quotient.mk _ ⟨m', g⟩ := by
  subst hm hm'
  have hfg : f = g := funext fun i => Fin.elim0 i
  rw [hfg]

/-- **Without a conclusion, every class has the empty entry**, the star of the conclusions'
roots, whatever the switching graph: every ray is selected and has a partner, so a saturated
diagram has no free port. -/
theorem test_vehicle_entry_of_conclusions_eq_nil (hwf : p.WellFormed = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (hnil : p.conclusions = [])
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT) :
    rayInjectiveExecution hMGU d = rootsStar p := by
  have hsel : ∀ {k : Nat} (r : IndexedRay (R.disjointUnion V) k),
      HasSelectedColour selectCT r.value := by
    intro k r
    rcases union_ray_cases_withCuts hwf hR hV r with ⟨v, hv⟩ | ⟨κ, -, hκ⟩ | ⟨w, hw, -⟩
    · rw [hv]
      exact hasSelectedColour_colouredWith .c false _
    · rw [hκ]
      exact keyRay_selected κ
    · rw [hnil] at hw
      exact nomatch hw
  have hup : (R.disjointUnion V).UniquePartners selectCT :=
    test_vehicle_uniquePartners_withCuts hwf hR hV
  have hnone : ∀ q : {q : RayPort (presentedDiagramOver d.onRaw).diagram.presentation.graph //
      FreePort (presentedDiagramOver d.onRaw) q}, False := by
    intro q
    obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort q.val q.property.1
    obtain ⟨j, s', hd, -⟩ := hup r (hsel r)
    exact (rayInjectiveSaturated_iff_freePort_not_linkable _ d.onRaw_rayInjective).mp
      d.onRaw_saturated q.val q.property ⟨true, ⟨_, j, r, s', hd⟩, rfl, hr⟩
  refine (rayInjectiveExecution_cutMatched hMGU (presentedDiagramOver d.onRaw) d.onRaw_class
    (test_vehicle_oneVariable_withCuts hwf hR hV) (test_vehicle_cutMatched_withCuts hwf hR hV)
    (fun q => (hnone q).elim) (n := 0)
    ⟨fun i => Fin.elim0 i, fun q => (hnone q).elim, fun i => Fin.elim0 i,
      fun q => (hnone q).elim⟩).trans ?_
  exact star_eq_of_count_zero rfl (by unfold conclusionRoots; rw [List.length_map, hnil]; rfl)

/-- **A structure with no conclusion passes each of its tests in the set reading**, whatever
its switching graphs: when the union has a star, its only entry is the empty star, which is the
star of the conclusions' roots. -/
theorem test_vehicle_orthogonalRoots_of_conclusions_eq_nil (hwf : p.WellFormed = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (hnil : p.conclusions = [])
    (o : (R.disjointUnion V).Occurrence) : OrthogonalRoots hMGU selectCT R V := by
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  refine ⟨N, hN, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨d, rfl⟩
    rw [union_roots_withCuts hR hV hN]
    exact test_vehicle_entry_of_conclusions_eq_nil hMGU hwf hR hV hnil d
  · rintro rfl
    rw [union_roots_withCuts hR hV hN]
    exact ⟨_, test_vehicle_entry_of_conclusions_eq_nil hMGU hwf hR hV hnil
      ((R.disjointUnion V).componentClassOf hN (test_vehicle_uniquePartners_withCuts hwf hR hV)
        (test_vehicle_diagramsCorrect_withCuts hwf hR hV) o)⟩

end Theorem

/-! ## Without cuts

#237's statements for cut-free structures: the case `p.cuts = []` of those above, or read from
them. Renaming links (`ProofStructure.test_vehicle_equalLinked`) hold without cuts only. -/

/-- **Unique partners in a test beside its vehicle** (#202's `RawConstellation.UniquePartners`),
for `{±c} ∪ {±t}`, for a well-formed cut-free structure: the case `p.cuts = []` of
`test_vehicle_uniquePartners_withCuts`. -/
theorem test_vehicle_uniquePartners (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) : (Φ.disjointUnion Ψ).UniquePartners selectCT :=
  test_vehicle_uniquePartners_withCuts hwf hΦ hΨ

/-! ### The classes of a test beside its vehicle -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entry of a component that contains every conclusion's star is the star of the
conclusions' roots** `[p_{v₁}(X), …, p_{vₙ}(X)]`, for a cut-free structure: the case
`p.cuts = []` of `componentClassOf_entry_rootsStar_withCuts`. -/
theorem componentClass_entry_rootsStar (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion
      Ψ).SupportBelow N)
    (o : ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ).Occurrence)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length), conclusionIndex p choices atoms i ∈
      ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ).component selectCT
        N o.val) :
    rayInjectiveExecution hMGU (((RawConstellation.ofList (testStars p choices atoms)).disjointUnion
      Ψ).componentClass hN (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)) o) =
      rootsStar p := by
  rw [RawConstellation.componentClass_eq_componentClassOf]
  exact componentClassOf_entry_rootsStar_withCuts hMGU hwf hΦ hatoms hΨ hN o hall

end Classes

section Distinct

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entries of two components differ** when one contains the first conclusion's star and
the other does not: the first entry has the root `p_{v₀}(X)`, and every ray of the second is the
root of a conclusion whose star it contains. The case `p.cuts = []` of
`componentClassOf_entry_ne_withCuts`. -/
theorem componentClass_entry_ne (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : (testUnion p choices atoms Ψ).SupportBelow N)
    (_htree : ∀ o : (testUnion p choices atoms Ψ).Occurrence,
      (testUnion p choices atoms Ψ).TreeComponent selectCT N o.val)
    (h0 : 0 < p.conclusions.length) {o : (testUnion p choices atoms Ψ).Occurrence}
    (hsep : ¬ (testUnion p choices atoms Ψ).LinkReach selectCT (conclusionIndex p choices atoms 0)
      o.val) :
    rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClass hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
        (conclusionOcc hcut h0)) ≠
      rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClass hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
          o) := by
  rw [RawConstellation.componentClass_eq_componentClassOf,
    RawConstellation.componentClass_eq_componentClassOf]
  exact componentClassOf_entry_ne_withCuts hMGU hwf hΦ hatoms hΨ hN h0 hsep


/-- **The entry of each component's class is the star of the roots of the conclusions whose stars
it contains**: it is the star of the free rays of the component's diagram (#209), each of which
is a conclusion's root `p_{vᵢ}(X)` whose star lies in the component, and each such root is one of
them. -/
theorem componentClass_entry (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : (testUnion p choices atoms Ψ).SupportBelow N)
    (o : (testUnion p choices atoms Ψ).Occurrence) :
    rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClass hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)) o) =
      Quotient.mk _ (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ) o.property)).freeRayStar ∧
    (∀ k, ∃ (i : Nat) (hi : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o.val ∧
      (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ) o.property)).freeRayStar.2 k =
          located p.conclusions[i] X) ∧
    ∀ (i : Nat) (hi : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o.val →
        ∃ k, (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN
          (test_vehicle_uniquePartners hwf hcut hΦ hΨ) o.property)).freeRayStar.2 k =
            located p.conclusions[i] X := by
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  let δ := presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN hup
    o.property)
  refine ⟨rayInjectiveExecution_oneVariable_freeRayStar hMGU δ rfl
    (test_vehicle_oneVariable hcut hΦ hΨ) (test_vehicle_equalLinked hwf hcut hΦ hΨ), fun k => ?_,
    fun i hi hm => ?_⟩
  · obtain ⟨i, hi, hj, -, hv⟩ := freePort_root_withCuts hN hup o.property hatoms hΨ
      (δ.freePortOrder.forward k)
    refine ⟨i, hi, ?_, hv⟩
    rw [← hj]
    exact List.getElem_mem _
  · let q : {q // FreePort δ q} := ⟨_, rootPort_free_withCuts hN hup o.property hi hm⟩
    refine ⟨δ.freePortOrder.backward q, ?_⟩
    change δ.freeRayValue (δ.freePortOrder.forward (δ.freePortOrder.backward q)) = _
    rw [δ.freePortOrder.rightInv]
    exact δ.freeRayValue_eq q ((rootRayWithCuts hi).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm))) rfl

end Distinct

/-! ### The theorems, for a test and its vehicle -/

section Union

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {choices : List Bool} {Φ Ψ : RawConstellation signature}

/-- **ES2022 Cor 4.32 (first point, one direction), from the dependency graph**: when the
union of a test and its vehicle has an acyclic dependency graph, it has finitely many classes,
one for each component, so `Φ ⊥^fin Ψ` counting classes. -/
theorem test_vehicle_orthogonalFinClasses_of_acyclic (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) :
    OrthogonalFinClasses selectCT Φ Ψ :=
  let ⟨_, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  RawConstellation.finiteClasses_of_dependencyAcyclic hN
    (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)) hacyc

/-- **So `Φ ⊥^fin Ψ` on sets of entries too.** -/
theorem test_vehicle_orthogonalFin_of_acyclic (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) : OrthogonalFin hMGU selectCT Φ Ψ :=
  OrthogonalFinClasses.orthogonalFin hMGU selectCT
    (test_vehicle_orthogonalFinClasses_of_acyclic hwf hcut hΦ hΨ hacyc)

/-- **ES2022 Thm 4.31 (⇒), from the dependency graph**: when the union of a test and its vehicle
has an acyclic dependency graph in which one star reaches every star, it has exactly one class,
and its execution has exactly one entry, the star of the conclusions' roots
`[p_{v₁}(X), …, p_{vₙ}(X)]`. The case `p.cuts = []` of
`test_vehicle_entries_of_connected_withCuts`. -/
theorem test_vehicle_entries_of_connected (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    ∃ N, (Φ.disjointUnion Ψ).SupportBelow N ∧
      ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ.disjointUnion Ψ)) selectCT,
        (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p :=
  test_vehicle_entries_of_connected_withCuts hMGU hwf hΦ hΨ hacyc o hconn


/-- **ES2022 Thm 4.31's equation, from the dependency graph**: the execution of the union has
exactly one entry, `[p_{v₁}(X), …, p_{vₙ}(X)]`. The case `p.cuts = []` of
`test_vehicle_entries_eq_rootsStar_withCuts`. -/
theorem test_vehicle_entries_eq_rootsStar (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    ∀ s, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT s ↔ s = rootsStar p :=
  test_vehicle_entries_eq_rootsStar_withCuts hMGU hwf hΦ hΨ hacyc o hconn

/-- **`Φ ⊥^R Ψ`, counting classes** (thesis §69.4), when the union's dependency graph is acyclic
and one star reaches every star: the one class's entry is the star of the conclusions' roots,
which is `Roots(Φ ⊎ Ψ)`. The case `p.cuts = []` of
`test_vehicle_orthogonalRootsClasses_of_connected_withCuts`. -/
theorem test_vehicle_orthogonalRootsClasses_of_connected (hwf : p.WellFormed = true)
    (_hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalRootsClasses hMGU selectCT Φ Ψ :=
  test_vehicle_orthogonalRootsClasses_of_connected_withCuts hMGU hwf hΦ hΨ hacyc o hconn

/-- **`Φ ⊥^1 Ψ`, counting classes.** -/
theorem test_vehicle_orthogonalOneClasses_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalOneClasses selectCT Φ Ψ :=
  let ⟨_, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  RawConstellation.singleClass_of_reach hN (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
    (test_vehicle_treeComponent hacyc _) o hconn

/-- **`Φ ⊥^R Ψ`, on sets of entries.** -/
theorem test_vehicle_orthogonalRoots_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalRoots hMGU selectCT Φ Ψ :=
  OrthogonalRootsClasses.orthogonalRoots hMGU selectCT
    (test_vehicle_orthogonalRootsClasses_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn)

/-- **`Φ ⊥^1 Ψ`, on sets of entries.** -/
theorem test_vehicle_orthogonalOne_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalOne hMGU selectCT Φ Ψ :=
  OrthogonalRoots.orthogonalOne hMGU selectCT
    (test_vehicle_orthogonalRoots_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn)

/-- **The behaviour of the vehicle contains the test and its execution**, for `⊥^fin` and `⊥^1`,
on sets of entries and counting classes, when the union's dependency graph is acyclic and one star
reaches every star: the test by `Φ ⊥ Ψ` and symmetry, its execution by Lemma 5.2's instance for
tests (#204 on sets, #224 counting classes). -/
theorem test_vehicle_mem_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    (∀ O ∈ [OrthogonalFin hMGU selectCT, OrthogonalOne hMGU selectCT,
        OrthogonalFinClasses selectCT, OrthogonalOneClasses selectCT],
      PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ) Φ ∧
        PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU Φ selectCT)) := by
  have hfin := test_vehicle_orthogonalFin_of_acyclic hMGU hwf hcut hΦ hΨ hacyc
  have hone := test_vehicle_orthogonalOne_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn
  have hfinc := test_vehicle_orthogonalFinClasses_of_acyclic hwf hcut hΦ hΨ hacyc
  have honec := test_vehicle_orthogonalOneClasses_of_connected hwf hcut hΦ hΨ hacyc o hconn
  intro O hO
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
  rcases hO with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> rintro _ rfl
  · exact (orthogonalFin_comm hMGU selectCT _ _).mp hfin
  · exact (vehicle_test_orthogonalFin_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalFin_comm hMGU selectCT _ _).mp hfin)
  · exact (orthogonalOne_comm hMGU selectCT _ _).mp hone
  · exact (vehicle_test_orthogonalOne_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalOne_comm hMGU selectCT _ _).mp hone)
  · exact (orthogonalFinClasses_comm selectCT _ _).mp hfinc
  · exact (vehicle_test_orthogonalFinClasses_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalFinClasses_comm selectCT _ _).mp hfinc)
  · exact (orthogonalOneClasses_comm selectCT _ _).mp honec
  · exact (vehicle_test_orthogonalOneClasses_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalOneClasses_comm selectCT _ _).mp honec)

/-- **ES2022 Cor 4.32's MIX side, counting classes, from the dependency graph**: when the
union's dependency graph is acyclic and two stars do not reach each other, the union has at
least two classes, so neither `Φ ⊥^1 Ψ` nor `Φ ⊥^R Ψ` counting classes; `Φ ⊥^fin Ψ` still holds
(`test_vehicle_orthogonalFinClasses_of_acyclic`). -/
theorem test_vehicle_not_orthogonalOneClasses_of_disconnected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) {o o' : (Φ.disjointUnion Ψ).Occurrence}
    (hsep : ¬ (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    ¬ OrthogonalOneClasses selectCT Φ Ψ ∧ ¬ OrthogonalRootsClasses hMGU selectCT Φ Ψ := by
  obtain ⟨_, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  have h := RawConstellation.not_singleClass_of_not_reach hN
    (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
    (test_vehicle_treeComponent hacyc _) hsep
  exact ⟨h, fun ⟨_, _, d, hd, _⟩ => h ⟨d, hd⟩⟩

/-- **The same on sets of entries**, when the structure has a conclusion: the class of the first
conclusion's star has the root `p_{v₀}(X)` in its entry, and a class whose component does not
contain that star has not. A component may contain no conclusion's star: switching a par
detaches a premise's side, and the entry of such a component is the empty star. -/
theorem test_vehicle_not_orthogonalOne_of_disconnected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) {o o' : (Φ.disjointUnion Ψ).Occurrence}
    (hsep : ¬ (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) (hc : p.conclusions ≠ []) :
    ¬ OrthogonalOne hMGU selectCT Φ Ψ ∧ ¬ OrthogonalRoots hMGU selectCT Φ Ψ := by
  obtain ⟨-, atoms, hatoms, hΦL⟩ := test?_stars hΦ
  have hΦL' : Φ = RawConstellation.ofList (testStars p choices atoms) := hΦL
  subst hΦL'
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  have hlink : (testUnion p choices atoms Ψ).RenamingLinked selectCT :=
    RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)
  have htree : ∀ o : (testUnion p choices atoms Ψ).Occurrence,
      (testUnion p choices atoms Ψ).TreeComponent selectCT N o.val :=
    test_vehicle_treeComponent hacyc N
  have h0 : 0 < p.conclusions.length := List.length_pos_iff.mpr hc
  let m₀ := conclusionOcc (choices := choices) (atoms := atoms) (Ψ := Ψ) hcut h0
  -- one of the two stars is not reached from the first conclusion's star
  have hsep' : ∃ o'' : (testUnion p choices atoms Ψ).Occurrence,
      ¬ (testUnion p choices atoms Ψ).LinkReach selectCT m₀.val o''.val := by
    by_cases h₁ : (testUnion p choices atoms Ψ).LinkReach selectCT m₀.val o.val
    · by_cases h₂ : (testUnion p choices atoms Ψ).LinkReach selectCT m₀.val o'.val
      · exfalso
        apply hsep
        have e₁ := ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree m₀
          o).mpr h₁
        have e₂ := ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree m₀
          o').mpr h₂
        exact ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree o o').mp
          (e₁.symm.trans e₂)
      · exact ⟨o', h₂⟩
    · exact ⟨o, h₁⟩
  obtain ⟨o'', ho''⟩ := hsep'
  have hne := componentClass_entry_ne hMGU hwf hcut hΦ hatoms hΨ hN htree h0 ho''
  have hone :
      ¬ OrthogonalOne hMGU selectCT (RawConstellation.ofList (testStars p choices atoms)) Ψ := by
    rintro ⟨s₀, hs₀⟩
    exact hne (((hs₀ _).mp ⟨_, rfl⟩).trans ((hs₀ _).mp ⟨_, rfl⟩).symm)
  exact ⟨hone, fun h => hone (OrthogonalRoots.orthogonalOne hMGU selectCT h)⟩


/-- **The same with nothing assumed constructed**, for a well-typed structure (#222): for each
switching, the test and the vehicle exist, and if their union's dependency graph is acyclic with
one star reaching every star, its execution has exactly one entry, `[p_{v₁}(X), …, p_{vₙ}(X)]`. -/
theorem test_vehicle_entries_eq_rootsStar_of_wellTyped (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (DependencyAcyclic (Φ.disjointUnion Ψ) selectCT → ∀ o : (Φ.disjointUnion Ψ).Occurrence,
        (∀ o' : (Φ.disjointUnion Ψ).Occurrence,
          (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) →
            ∀ s, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT s ↔
              s = rootsStar p) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, fun hacyc o hconn =>
    test_vehicle_entries_eq_rootsStar hMGU hwf hcut hΦ hΨ hacyc o hconn⟩

end Union

end ProofStructure

end TranscendentalSyntax.MLL
