import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.DependencyCycles
import TranscendentalSyntax.ExecutionMatching
import TranscendentalSyntax.ProofStructureTestUnion

/-!
# The union of a test with cuts and its vehicle

ES2022 Thm 4.31 and Cor 4.32 for proof-structures with cuts. Def 4.27's test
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
  (`ProofStructure.union_unselected_withCuts`), and so are the uncoloured ones:
  `Roots(Φ ⊎ Ψ)` is `[p_{v₁}(X), …, p_{vₙ}(X)]` (`ProofStructure.union_roots_withCuts`). No
  free port is at a cut star (`ProofStructure.componentDiagram_freePort_not_cutStar`), so by
  #232 a class's entry is the star of its free rays, unchanged.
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

These results do not need a cut: they cover cut-free structures too.

Scope: ES2022 Defs 4.22–4.27, Lemma 4.28, Thm 4.31 and Cor 4.32 with cuts, on the ray-injective
reconstruction of execution, with `hMGU` for entries, for well-formed structures whose test and
vehicle are constructed, and well typed for the criterion. ES2022 identifies `CorrectMLL` with
MLL-certifiability through Thm 4.26, which it cites and which is not proved here. With cuts,
that needs a typing: `CertifiabilityExamples.untypedCorrect` (`Calibration`, #250) is well
formed and `CorrectMLL`, passes each test by the per-switching results here, which need no
typing, and has no typing, so it is not certifiable. Thm 4.31 holds counting classes, as its proof counts ("infinitely many closed diagrams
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

section TreeClasses

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **When every component is a tree and one star reaches all, there is one class**, its
component's, when every diagram is correct. -/
theorem RawConstellation.singleClass_of_reach_of_diagramsCorrect (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) (o : Φ.Occurrence)
    (hconn : ∀ o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val) : Φ.SingleClass B :=
  ⟨Φ.componentClassOf hN hup hcorr o, fun d => by
    obtain ⟨o', rfl⟩ := Φ.exists_eq_componentClassOf hN hup hcorr htree d
    exact ((Φ.componentClassOf_eq_iff hN hup hcorr htree o o').mpr (hconn o')).symm⟩

/-- **When every component is a tree, two stars that do not reach each other have two
classes**, when every diagram is correct. -/
theorem RawConstellation.not_singleClass_of_not_reach_of_diagramsCorrect (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {o o' : Φ.Occurrence}
    (hsep : ¬ Φ.LinkReach B o.val o'.val) : ¬ Φ.SingleClass B := by
  rintro ⟨d, hd⟩
  exact hsep ((Φ.componentClassOf_eq_iff hN hup hcorr htree o o').mp
    ((hd _).trans (hd _).symm))

end TreeClasses

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## Terms -/

private theorem hasVar_located' {x : Nat} (c : Fin n) {t : Term signature} (h : t.HasVar x) :
    (located c t).HasVar x :=
  ⟨⟨0, by show 0 < signature.arity (6 + 2 * c.val); rw [signature_arity_position]; decide⟩, h⟩

private theorem hasVar_colouredWith' {x : Nat} (k : Colour) (b : Bool) {t : Term signature}
    (h : t.HasVar x) : (colouredWith k b t).HasVar x :=
  ⟨⟨0, by cases k <;> exact Nat.one_pos⟩, h⟩

private theorem hasVar_zero_gX' : gX.HasVar 0 := ⟨⟨1, by decide⟩, rfl⟩

private theorem hasVar_zero_pathTerm' : ∀ π : List Branch, (pathTerm π).HasVar 0
  | [] => rfl
  | _ :: π => ⟨⟨1, by decide⟩, hasVar_zero_pathTerm' π⟩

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
    exact hasSelectedColour_c' false _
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
  · exact ⟨hasVar_colouredWith' _ _ (hasVar_located' v rfl),
      onlyX_colouredWith _ _ (onlyX_located v onlyX_X)⟩
  · cases κ with
    | c b v =>
        exact ⟨hasVar_colouredWith' _ _ (hasVar_located' v hasVar_zero_gX'),
          onlyX_colouredWith _ _ (onlyX_located v onlyX_gX)⟩
    | t b a =>
        obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
        rw [keyRay_t hcπ]
        exact ⟨hasVar_colouredWith' _ _ (hasVar_located' c (hasVar_zero_pathTerm' π)),
          onlyX_colouredWith _ _ (onlyX_located c (onlyX_pathTerm π))⟩
  · exact ⟨hasVar_located' w rfl, onlyX_located w onlyX_X⟩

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
      exact absurd (colouredWith_inj hi).2.1 (by decide)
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
        exact absurd (colouredWith_inj h).2.1 (by decide)
  · exfalso
    rw [hs] at hcut
    obtain ⟨w', x, h⟩ := hcut
    exact PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X)
      (h ▸ hasSelectedColour_c' false _)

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

/-! ## The free ports of a component, cuts allowed: the conclusions' roots -/

/-- **Every ray of a cut star is selected.** -/
theorem cutStar_selected (e : Edge n) (k : Fin (cutStar e).1) :
    HasSelectedColour selectCT ((cutStar e).2 k) := by
  change HasSelectedColour selectCT
    (if k.val = 0 then coloured false (located e.1 X) else coloured false (located e.2 X))
  split <;> exact hasSelectedColour_c' false _

/-- **Every ray of a cut star is coloured.** -/
theorem cutStar_hasColour (e : Edge n) (k : Fin (cutStar e).1) :
    ((cutStar e).2 k).hasColour = true := by
  change (if k.val = 0 then coloured false (located e.1 X)
    else coloured false (located e.2 X)).hasColour = true
  split <;> rfl

section Ports

variable {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
  {N o : Nat}

/-- **The `i`-th conclusion's star** is the test's star at `|prefix| + i`, cuts allowed: the cut
stars come after the conclusions'. -/
theorem testStars_getElem?_conclusion_withCuts {i : Nat} (hi : i < p.conclusions.length) :
    (testStars p choices atoms)[(testPrefix p choices atoms).length + i]? =
      some (conclusionTestStar p.conclusions[i]) := by
  change ((testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar) ++
    p.cuts.map cutStar)[(testPrefix p choices atoms).length + i]? = _
  rw [List.getElem?_append_left (by rw [List.length_append, List.length_map]; omega),
    List.getElem?_append_right (by omega),
    show (testPrefix p choices atoms).length + i - (testPrefix p choices atoms).length = i by omega,
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The `i`-th conclusion's star, in the union, cuts allowed. -/
theorem union_conclusion_withCuts {i : Nat} (hi : i < p.conclusions.length) :
    testUnion p choices atoms Ψ (conclusionIndex p choices atoms i) =
      some (conclusionTestStar p.conclusions[i]) := by
  unfold conclusionIndex testUnion
  rw [RawConstellation.disjointUnion_even]
  exact testStars_getElem?_conclusion_withCuts hi

/-- The `i`-th conclusion's star, as an occurrence of the union, cuts allowed. -/
def conclusionOccWithCuts {i : Nat} (hi : i < p.conclusions.length) :
    (testUnion p choices atoms Ψ).Occurrence :=
  ⟨conclusionIndex p choices atoms i, by rw [union_conclusion_withCuts hi]; rfl⟩

/-- **The `i`-th conclusion's root** `p_{vᵢ}(X)`, a ray of the union, cuts allowed. -/
def rootRayWithCuts {i : Nat} (hi : i < p.conclusions.length) :
    IndexedRay (testUnion p choices atoms Ψ) (conclusionIndex p choices atoms i) :=
  ⟨2, (conclusionTestStar p.conclusions[i]).2, union_conclusion_withCuts hi, ⟨1, by decide⟩⟩

theorem rootRayWithCuts_value {i : Nat} (hi : i < p.conclusions.length) :
    (rootRayWithCuts (choices := choices) (atoms := atoms) (Ψ := Ψ) hi).value =
      located p.conclusions[i] X :=
  rfl

/-- **The rays of a test with cuts beside its vehicle with no colour in `{±c} ∪ {±t}` are the
conclusions' roots**: the ray `p_{vᵢ}(X)` at position `1` of the `i`-th conclusion's star. The
cut stars' rays are coloured. -/
theorem union_unselected_withCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ) {j : Nat} (r : IndexedRay (testUnion p choices atoms Ψ) j)
    (h : ¬ HasSelectedColour selectCT r.value) :
    ∃ (i : Nat) (hi : i < p.conclusions.length), j = conclusionIndex p choices atoms i ∧
      r.index.val = 1 ∧ r.value = located p.conclusions[i] X := by
  have hsplit : testStars p choices atoms =
      (testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar) ++
        p.cuts.map cutStar := rfl
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hf : testUnion p choices atoms Ψ j = (testStars p choices atoms)[j / 2]? :=
      RawConstellation.disjointUnion_of_even _ _ hj
    by_cases h1 : j / 2 < (testPrefix p choices atoms).length
    · exfalso
      obtain ⟨st, hst⟩ : ∃ st, (testPrefix p choices atoms)[j / 2]? = some st :=
        ⟨_, List.getElem?_eq_getElem h1⟩
      have hL : (testStars p choices atoms)[j / 2]? = some st := by
        rw [hsplit, List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left h1]
        exact hst
      obtain ⟨k, hk, -⟩ := r.value_of_found (hf.trans hL)
      obtain ⟨k', b, u, hu⟩ := testPrefix_coloured hatoms st (List.mem_of_getElem? hst) k
      rw [hk, hu] at h
      exact h (hasSelectedColour_colouredWith k' b u)
    · by_cases h2 : j / 2 < (testPrefix p choices atoms).length + p.conclusions.length
      · have hi : j / 2 - (testPrefix p choices atoms).length < p.conclusions.length := by omega
        have hq : (testPrefix p choices atoms).length +
            (j / 2 - (testPrefix p choices atoms).length) = j / 2 := by omega
        have hL := testStars_getElem?_conclusion_withCuts (choices := choices) (atoms := atoms) hi
        rw [hq] at hL
        obtain ⟨k, hk, hkr⟩ := r.value_of_found (hf.trans hL)
        refine ⟨_, hi, by unfold conclusionIndex; omega, ?_⟩
        change r.value = (if k.val = 0 then coloured false (located _ gX) else located _ X) at hk
        by_cases hk0 : k.val = 0
        · rw [hk, ite_eq_left_iff.mpr (fun h' => absurd hk0 h')] at h
          exact absurd (hasSelectedColour_colouredWith .c false _) h
        · rw [hk, ite_eq_right_iff.mpr (fun h' => absurd h' hk0)]
          refine ⟨?_, rfl⟩
          have := k.isLt
          change k.val < 2 at this
          omega
      · exfalso
        by_cases h3 : j / 2 < (testPrefix p choices atoms).length + p.conclusions.length +
            p.cuts.length
        · have hm : j / 2 - ((testPrefix p choices atoms).length + p.conclusions.length) <
              p.cuts.length := by omega
          have hL : (testStars p choices atoms)[j / 2]? = some (cutStar
              p.cuts[j / 2 - ((testPrefix p choices atoms).length + p.conclusions.length)]) := by
            rw [hsplit, List.getElem?_append_right
              (by rw [List.length_append, List.length_map]; omega),
              List.length_append, List.length_map, List.getElem?_map, List.getElem?_eq_getElem hm]
            rfl
          obtain ⟨k, hk, -⟩ := r.value_of_found (hf.trans hL)
          rw [hk] at h
          exact h (cutStar_selected _ k)
        · have hlen : (testStars p choices atoms).length ≤ j / 2 := by
            rw [hsplit, List.length_append, List.length_append, List.length_map, List.length_map]
            omega
          rw [List.getElem?_eq_none hlen] at hf
          have := r.found
          rw [hf] at this
          cases this
  · exfalso
    obtain ⟨k, hk, -⟩ := r.value_of_found (st := ⟨r.count, r.star⟩) r.found
    have hΨj : Ψ (j / 2) = some ⟨r.count, r.star⟩ :=
      (RawConstellation.disjointUnion_of_odd _ _ hj).symm.trans r.found
    obtain ⟨c, π, hc⟩ := testVehicle?_star hΨ hΨj k
    rw [hk, hc] at h
    exact h (hasSelectedColour_colouredWith .t true _)

variable (hN : (testUnion p choices atoms Ψ).SupportBelow N)
  (hup : (testUnion p choices atoms Ψ).UniquePartners selectCT)
  (ho : (testUnion p choices atoms Ψ o).isSome)

/-- **The `i`-th conclusion's root is a free port** of the diagram of a component that contains
its star, cuts allowed. -/
theorem rootPort_free_withCuts {i : Nat} (hi : i < p.conclusions.length)
    (hm : conclusionIndex p choices atoms i ∈
      (testUnion p choices atoms Ψ).component selectCT N o) :
    FreePort (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho))
      ⟨(testUnion p choices atoms Ψ).componentVertex N o hm, 1⟩ :=
  ((testUnion p choices atoms Ψ).componentDiagram_freePort_iff hN hup ho
    ⟨(testUnion p choices atoms Ψ).componentVertex N o hm, 1⟩
    ((rootRayWithCuts hi).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm))) rfl).mpr
    fun h => PlainTerm.not_hasSelectedColour (plainTerm_located p.conclusions[i] plainTerm_X) h

/-- **Every free port of a component's diagram is a conclusion's root**, cuts allowed. -/
theorem freePort_root_withCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ)
    (q : {q : RayPort
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.graph //
      FreePort (presentedDiagramOver
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)) q}) :
    ∃ (i : Nat) (hi : i < p.conclusions.length),
      ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.map.vertex
        q.val.vertex = conclusionIndex p choices atoms i ∧
      q.val.position = 1 ∧
      (presentedDiagramOver
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue q =
        located p.conclusions[i] X := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver
    ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).rawRayAtAvailablePort
      q.val q.property.1
  have hsel := ((testUnion p choices atoms Ψ).componentDiagram_freePort_iff hN hup ho q.val r hr).mp
    q.property
  obtain ⟨i, hi, hj, hidx, hval⟩ := union_unselected_withCuts hatoms hΨ r hsel
  exact ⟨i, hi, hj, hr ▸ hidx,
    ((presentedDiagramOver
      ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue_eq
        q r hr).trans hval⟩

/-- **When a component contains every conclusion's star, its free ports are the conclusions'
roots, one for each conclusion**, cuts allowed. -/
noncomputable def rootPortsWithCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o) :
    IndexBijection (Fin (conclusionRoots p).length)
      {q : RayPort
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.graph //
        FreePort (presentedDiagramOver
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)) q} where
  forward i := ⟨⟨(testUnion p choices atoms Ψ).componentVertex N o
    (hall i.val lt_of_conclusionRoots), 1⟩,
      rootPort_free_withCuts hN hup ho lt_of_conclusionRoots _⟩
  backward q := ⟨((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex q.val.vertex / 2 - (testPrefix p choices atoms).length, by
    obtain ⟨i, hi, hj, -, -⟩ := freePort_root_withCuts hN hup ho hatoms hΨ q
    rw [hj]
    have h : (conclusionRoots p).length = p.conclusions.length := List.length_map _
    unfold conclusionIndex
    omega⟩
  leftInv i := by
    apply Fin.ext
    have hl : ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.map.vertex
        ((testUnion p choices atoms Ψ).componentVertex N o (hall i.val lt_of_conclusionRoots)) =
          conclusionIndex p choices atoms i.val :=
      (testUnion p choices atoms Ψ).componentVertex_label (hall i.val lt_of_conclusionRoots)
    show ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.map.vertex
        ((testUnion p choices atoms Ψ).componentVertex N o (hall i.val lt_of_conclusionRoots)) / 2 -
      (testPrefix p choices atoms).length = i.val
    rw [hl]
    unfold conclusionIndex
    omega
  rightInv q := by
    obtain ⟨i, hi, hj, hpos, -⟩ := freePort_root_withCuts hN hup ho hatoms hΨ q
    obtain ⟨⟨w, k⟩, hq⟩ := q
    change ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex w = conclusionIndex p choices atoms i at hj
    change k = 1 at hpos
    subst hpos
    apply Subtype.ext
    show (⟨(testUnion p choices atoms Ψ).componentVertex N o _, 1⟩ : RayPort _) = ⟨w, 1⟩
    congr 1
    apply (testUnion p choices atoms Ψ).component_vertex_inj
    have hl := (testUnion p choices atoms Ψ).componentVertex_label
      (hall (((testUnion p choices atoms Ψ).componentDiagram N o hN hup
        ho).presentation.map.vertex w / 2 - (testPrefix p choices atoms).length) (by
          rw [hj]
          unfold conclusionIndex
          omega))
    refine hl.trans ?_
    show _ = ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex w
    rw [hj]
    unfold conclusionIndex
    omega

/-- **The free ray of `rootPortsWithCuts` at `i` is the `i`-th conclusion's root.** -/
theorem freeRayValue_rootPorts_withCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o)
    (i : Fin (conclusionRoots p).length) :
    (presentedDiagramOver
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue
          ((rootPortsWithCuts hN hup ho hatoms hΨ hall).forward i) =
      (conclusionRoots p).get i := by
  refine ((presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
    ho)).freeRayValue_eq ((rootPortsWithCuts hN hup ho hatoms hΨ hall).forward i)
      ((rootRayWithCuts lt_of_conclusionRoots).relabel (congrArg (testUnion p choices atoms Ψ)
        ((testUnion p choices atoms Ψ).componentVertex_label (hall i.val lt_of_conclusionRoots))))
      rfl).trans ?_
  show located (p.conclusions[i.val]'lt_of_conclusionRoots) X = (conclusionRoots p).get i
  rw [List.get_eq_getElem]
  simp only [conclusionRoots, List.getElem_map]

end Ports

/-! ## The star of uncoloured rays, cuts allowed -/

/-- **The uncoloured rays of a test with cuts beside its vehicle are the conclusions' roots**,
in order, below any even bound past the test's stars: the cut stars' rays are coloured. -/
theorem union_rootRays_withCuts {choices : List Bool} {atoms : List (RawStar signature)}
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) {Ψ : RawConstellation signature}
    (hΨ : p.testVehicle? = some Ψ) {K : Nat} (hK : (testStars p choices atoms).length ≤ K) :
    ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ).rootRays (2 * K) =
      conclusionRoots p := by
  have hΨc : ∀ i, Ψ.uncolouredRaysAt i = [] := by
    intro i
    unfold RawConstellation.uncolouredRaysAt
    cases hi : Ψ i with
    | none => rfl
    | some st =>
        apply filter_starRays_eq_nil
        intro k
        obtain ⟨c, π, hc⟩ := testVehicle?_star hΨ hi k
        rw [hc]
        rfl
  have hsplit : testStars p choices atoms =
      (testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar) ++
        p.cuts.map cutStar := rfl
  rw [rootRays_disjointUnion_of_coloured hΨc, rootRays_ofList, List.take_of_length_le hK,
    hsplit, List.flatMap_append, List.flatMap_append]
  have hpre : (testPrefix p choices atoms).flatMap
      (fun s => (starRays s.1 s.2).filter fun t => !t.hasColour) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro st hst
    apply filter_starRays_eq_nil
    intro k
    obtain ⟨k', b, u, hu⟩ := testPrefix_coloured hatoms st hst k
    rw [hu]
    rfl
  have hcuts : (p.cuts.map cutStar).flatMap
      (fun s => (starRays s.1 s.2).filter fun t => !t.hasColour) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro st hst
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hst
    exact filter_starRays_eq_nil (cutStar_hasColour e)
  rw [hpre, hcuts, List.nil_append, List.append_nil, List.flatMap_map]
  unfold conclusionRoots
  induction p.conclusions with
  | nil => rfl
  | cons w ws ih =>
      rw [List.flatMap_cons, ih, List.map_cons]
      have hw : (starRays (conclusionTestStar w).1 (conclusionTestStar w).2).filter
          (fun t => !t.hasColour) = [located w X] := by
        change [coloured false (located w gX), located w X].filter (fun t => !t.hasColour) = _
        rw [List.filter_cons, List.filter_cons, List.filter_nil,
          PlainTerm.hasColour_eq_false (plainTerm_located w plainTerm_X)]
        rfl
      rw [hw]
      rfl

/-- **`Roots` of a test with cuts beside its vehicle is the star of the conclusions' roots**,
below any bound of its support. -/
theorem union_roots_withCuts {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) {N : Nat}
    (hN : (Φ.disjointUnion Ψ).SupportBelow N) : (Φ.disjointUnion Ψ).roots N = rootsStar p := by
  obtain ⟨-, atoms, hatoms, hΦL⟩ := test?_stars hΦ
  obtain ⟨M, -, hΨM⟩ := testVehicle?_stars hΨ
  have hΦL' : Φ = RawConstellation.ofList (testStars p choices atoms) := hΦL
  subst hΦL'
  have hK := union_supportBelow (L := testStars p choices atoms) (M := M)
  rw [← hΨM] at hK
  rw [RawConstellation.roots_eq_of_supportBelow hN hK]
  unfold RawConstellation.roots
  rw [union_rootRays_withCuts hatoms hΨ (by omega)]
  rfl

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
  exact hsel (hasSelectedColour_c' false _)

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

/-- A structure with a conclusion has a live position. -/
private theorem live_ne_nil_of_conclusions (h0 : 0 < p.conclusions.length) : p.live ≠ [] := by
  intro hnil
  have hc : p.conclusions = [] := by
    unfold conclusions
    rw [hnil]
    rfl
  rw [hc] at h0
  exact Nat.lt_irrefl 0 h0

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
    obtain ⟨o⟩ := union_occurrence_of_live_withCuts hwf hR hV (live_ne_nil_of_conclusions h0)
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
  (correctMLL_iff_dependency_withCuts hwf hty).mpr ⟨live_ne_nil_of_conclusions h0,
    fun choices R V hR hV =>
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
      exact hasSelectedColour_c' false _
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

end ProofStructure

end TranscendentalSyntax.MLL
