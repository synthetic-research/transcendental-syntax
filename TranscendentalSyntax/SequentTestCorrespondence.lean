import TranscendentalSyntax.ExecutionHeadRenaming
import TranscendentalSyntax.ProofStructureAxiomCut
import TranscendentalSyntax.ProofStructureTestNormalisation
import TranscendentalSyntax.SequentTests

/-!
# A structure's tests against its sequent's, up to the renaming of roots

ES2022 Prop 5.7 compares the test `Φ_S^{test(ϕ)}` of a cut-free proof-structure (Def 4.27)
with the test `Test(⊢ Γ)^ϕ` of a sequent (Def 5.4) beside adapters `Φ` (Def 5.6): "there
exists an MLL sequent ⊢ Γ and a constellation of adapters Φ such that
Ex(Φ_S^{test(ϕ)}) = Ex(Test(⊢ Γ)^ϕ ⊎ Φ)". Its proof takes the atoms' stars as the adapters
and says the rest "only differ by conjugation" (Def 5.5). Prop 5.9's proof then applies
Lemma 5.2 to `Test(⊢ Γ)^ϕ ⊎ Φ` against the vehicle `+t.Φ^ax_S`, its instance (i). This module
proves both for a cut-free well-formed structure, well typed with its conclusions labelled
by `Γ`, on the library's ray-injective execution (#135, PR (iii) of the plan in comment
6359709207).

- **The renaming `μ`** (`ProofStructure.testRenaming`, a #215 `HeadRenaming`): the symbol
  `p_v` of each live position and the symbol `q_w` of its name `w` (#216's `name?`) are
  exchanged, and every other symbol is kept. It is injective, since names are injective on
  live positions, and keeps arities, both families being unary.
- **Renaming a test's rays** (`ProofStructure.testRename`): inside a `c`-ray and at a root,
  `p_v` becomes `q_{name v}`; a `t`-ray `−t.addr_S(v, X)`, which faces the vehicle, is kept.
  Renamed, an atom's star is its adapter (`ProofStructure.atomTestStar?_rename`); a tensor or
  par link's stars are its conclusion's vertex stars, the premises being named by the
  conclusion's name extended by their side (`ProofStructure.name?_premise`,
  `ProofStructure.tensorTestStar_rename`, `ProofStructure.parTestStars_rename`); and a
  conclusion's star is its formula's (`ProofStructure.conclusionTestStar_rename`).
- **The order of the stars.** The structure's test lists its links' stars, the sequent's
  test its trees' vertices'. Both are the stars of pieces (`TestPiece`: a tensor vertex, a
  par vertex or a conclusion; `treeStars_eq_flatMap`, `ProofStructure.rest_rename`), each
  piece once (`nodup_sequentPieces`, `ProofStructure.nodup_structurePieces`), and the same
  pieces, through #216's correspondence of names (`ProofStructure.mem_structurePieces_iff`).
  So the renamed test is `Test(⊢ Γ)^ϕ ⊎ Φ` up to equivalence of presentations
  (`ProofStructure.renamedTest_presentationEquivalent`), for the switching of the
  structure's par links that `ϕ` gives (`ProofStructure.switchingOf`).
- **A recolouring up to `μ`** (`ProofStructure.test?_recolouringUpTo`, #215). Rays at the
  same positions link alike: `c`-rays at `v` and `v′` link exactly when `v = v′`, and so do
  their names (`ProofStructure.TestRayOf.dual_rename_iff`). Linked `c`-rays keep their
  equations' solutions (`sameLinkSolutions_cRays`). A ray that links nowhere is a `t`-ray,
  kept, or a root, renamed at its head, since every `c`-ray has its partner (#203).
- **Prop 5.7, up to the renaming of roots** (`ProofStructure.sequentTest_entries`): the
  entries of `Ex(Test(⊢ Γ)^ϕ ⊎ Φ)` are those of `Ex(Φ_S^{test(ϕ)})`, renamed by `μ`. So one has
  finitely many entries, or exactly one, when the other does
  (`ProofStructure.sequentTest_finiteEntries_iff`, `ProofStructure.sequentTest_singleEntry_iff`).
- **Lemma 5.2 in instance (i), as sets** (`ProofStructure.sequentTest_vehicle_entries`):
  `Ex(Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊎ Ψ)` and `Ex(Test(⊢ Γ)^ϕ ⊎ Φ ⊎ Ψ)` have the same entries, `Ψ` being
  the vehicle, by #195 as for the structure's test (#201): the renamed test is objective,
  renaming-linked, normalising and semantically separated
  (`ProofStructure.renamedTest_normalising`, `ProofStructure.renamedTest_renamesSelected`).
  So `Test(⊢ Γ)^ϕ ⊎ Φ ⊥ Ψ` exactly when `Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊥ Ψ`, for `⊥^fin` and `⊥^1`,
  either way round (`ProofStructure.sequentTest_vehicle_orthogonalFin_iff`,
  `ProofStructure.vehicle_sequentTest_orthogonalFin_iff`, and the same for `⊥^1`).
- **Instance (i) against instance (ii)** (`ProofStructure.sequentTest_test_vehicle_entries`):
  beside the vehicle too, the renaming is a recolouring up to `μ`, the vehicle's rays and the
  test's `t`-rays being kept (`ProofStructure.testVehicle_recolouringUpTo`). So
  `Test(⊢ Γ)^ϕ ⊎ Φ ⊥ Ψ` exactly when `Φ_S^{test(ϕ)} ⊥ Ψ`, for `⊥^fin` and `⊥^1`
  (`ProofStructure.sequentTest_test_orthogonalFin_iff`,
  `ProofStructure.sequentTest_test_orthogonalOne_iff`).

**Why only up to the renaming of roots.** Def 4.27 gives each conclusion `v` the star
`[−c.p_v(g·X), p_v(X)]`, whose root `p_v(X)` is uncoloured; the sequent's test has
`q_{(i, ε)}(X)` there. An adapter pairs rays "with opposite polarity" (Def 5.6), which an
uncoloured ray has not, so no adapter turns one root into the other; and Def 5.5's
conjugation asks only `D[µ(Φ)] ≃ D[Φ]`, which does not fix free rays. The entries therefore
correspond by `μ`, injectively, rather than being equal: Prop 5.7's equality holds up to
that renaming (#135, the note's first reading point). That is enough for `⊥^fin` and
`⊥^1`, which count entries.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for cut-free
well-formed proof-structures, well typed with their conclusions labelled by `Γ`, with
`SequentTests`' reading of Def 5.4 (only the axiom bullet's star is rejected). Equality is of
sets of entries. Not here: `⊥^R`, whose `Roots` would need the same renaming on both sides;
the readings that count classes; Prop 5.9 itself, whose other half is Cor 4.32 (§4.3's
Thm 4.31), not formalised; and structures with cuts.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Mapping the rays of a constellation -/

/-- Apply `f` to every ray of a star. -/
def RawStar.mapRays (f : Term σ → Term σ) (s : RawStar σ) : RawStar σ :=
  ⟨s.1, fun k => f (s.2 k)⟩

/-- Apply `f` to every ray of every star, keeping the occurrences. -/
def RawConstellation.mapRays (f : Term σ → Term σ) (Φ : RawConstellation σ) :
    RawConstellation σ :=
  fun i => (Φ i).map (RawStar.mapRays f)

/-- The stars keep their number of rays. -/
theorem RawConstellation.mapRays_shape (f : Term σ → Term σ) (Φ : RawConstellation σ) (i : Nat) :
    (Φ i).map Sigma.fst = ((Φ.mapRays f) i).map Sigma.fst := by
  unfold RawConstellation.mapRays
  cases Φ i <;> rfl

/-- The constellation of a list, its rays mapped. -/
theorem RawConstellation.mapRays_ofList (f : Term σ → Term σ) (L : List (RawStar σ)) :
    (RawConstellation.ofList L).mapRays f = RawConstellation.ofList (L.map (RawStar.mapRays f)) :=
  funext fun i => by
    show (L[i]?).map (RawStar.mapRays f) = (L.map (RawStar.mapRays f))[i]?
    rw [List.getElem?_map]

/-- **A ray of the mapped constellation is `f` of the ray at its position.** -/
theorem RawConstellation.mapRays_value {f : Term σ → Term σ} {Φ : RawConstellation σ} {i : Nat}
    (r : IndexedRay (Φ.mapRays f) i) (r₀ : IndexedRay Φ i) (h : r.index.val = r₀.index.val) :
    r.value = f r₀.value := by
  obtain ⟨m, star, found, k⟩ := r
  obtain ⟨m₀, star₀, found₀, k₀⟩ := r₀
  have hs : (some ⟨m, star⟩ : Option (RawStar σ)) = some ⟨m₀, fun k => f (star₀ k)⟩ := by
    rw [← found]
    show (Φ i).map (RawStar.mapRays f) = _
    rw [found₀]
    rfl
  injection hs with hs
  obtain ⟨rfl, hstar⟩ := Sigma.mk.inj hs
  obtain rfl := eq_of_heq hstar
  have hk : k = k₀ := Fin.ext h
  subst hk
  rfl

/-- **A ray of a union is a ray of one of its parts.** -/
theorem IndexedRay.disjointUnion_cases {Φ Ψ : RawConstellation σ} {k : Nat}
    (r : IndexedRay (Φ.disjointUnion Ψ) k) :
    (∃ r₀ : IndexedRay Φ (k / 2), r₀.value = r.value) ∨
      ∃ r₀ : IndexedRay Ψ (k / 2), r₀.value = r.value := by
  have hf := r.found
  unfold RawConstellation.disjointUnion at hf
  split at hf
  · exact .inl ⟨⟨r.count, r.star, hf, r.index⟩, rfl⟩
  · exact .inr ⟨⟨r.count, r.star, hf, r.index⟩, rfl⟩

/-- A ray of the left part, as a ray of the union. -/
def IndexedRay.inLeft {Φ : RawConstellation σ} (Ψ : RawConstellation σ) {j : Nat}
    (r : IndexedRay Φ j) : IndexedRay (Φ.disjointUnion Ψ) (2 * j) :=
  ⟨r.count, r.star, (RawConstellation.disjointUnion_even Φ Ψ j).trans r.found, r.index⟩

/-- Mapping the rays of a union maps those of each part. -/
theorem RawConstellation.mapRays_disjointUnion (f : Term σ → Term σ) (Φ Ψ : RawConstellation σ) :
    (Φ.disjointUnion Ψ).mapRays f = (Φ.mapRays f).disjointUnion (Ψ.mapRays f) :=
  funext fun k => by
    unfold RawConstellation.mapRays RawConstellation.disjointUnion
    split <;> rfl

/-- **Mapping rays that `f` fixes changes nothing.** -/
theorem RawConstellation.mapRays_eq_self {f : Term σ → Term σ} {Φ : RawConstellation σ}
    (h : ∀ {i : Nat} (r : IndexedRay Φ i), f r.value = r.value) : Φ.mapRays f = Φ :=
  funext fun i => by
    unfold RawConstellation.mapRays
    cases hi : Φ i with
    | none => rfl
    | some s =>
        obtain ⟨m, star⟩ := s
        exact congrArg some (congrArg (Sigma.mk m) (funext fun k => h ⟨m, star, hi, k⟩))

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Unary terms -/

/-- `f(t)`, for a unary plain symbol `f`. -/
def unaryApp (f : Nat) (t : Term signature) : Term signature :=
  .app (.plain f) (fun _ => t)

theorem located_eq_unaryApp (v : Fin n) (t : Term signature) :
    located v t = unaryApp (positionSymbol v.val) t :=
  rfl

theorem vertexTerm_eq_unaryApp (w : SequentVertex) (t : Term signature) :
    vertexTerm w t = unaryApp (sequentSymbol w.code) t :=
  rfl

/-- A position's symbol is unary. -/
theorem arity_positionSymbol (v : Nat) : signature.arity (positionSymbol v) = 1 := by
  show (if positionSymbol v = 1 then 2 else
    if positionSymbol v = 2 ∨ positionSymbol v = 3 ∨ positionSymbol v = 5 then 0 else 1) = 1
  unfold positionSymbol
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- **Renaming a head renames a unary application.** -/
theorem HeadRenaming.term_unaryApp (μ : HeadRenaming signature) (f : Nat) (t : Term signature) :
    μ.term (unaryApp f t) = unaryApp (μ.map f) t :=
  rfl

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## The renaming of a structure's positions into its sequent's vertices -/

/-- **The vertex naming a position**, `(0, [])` when it has none. -/
noncomputable def nameOf (p : ProofStructure n) (v : Fin n) : SequentVertex :=
  (p.name? v).getD (0, [])

theorem nameOf_eq {v : Fin n} {w : SequentVertex} (h : p.name? v = some w) : p.nameOf v = w := by
  unfold nameOf
  rw [h]
  rfl

/-- `f` is the symbol of a live position with a name. -/
def IsNamedPosition (p : ProofStructure n) (f : Nat) (v : Fin n) : Prop :=
  v ∈ p.live ∧ (p.name? v).isSome ∧ f = positionSymbol v.val

/-- `f` is the symbol of the name of a live position. -/
def IsNameSymbol (p : ProofStructure n) (f : Nat) (v : Fin n) : Prop :=
  v ∈ p.live ∧ (p.name? v).isSome ∧ f = sequentSymbol (p.nameOf v).code

open Classical in
/-- **The renaming of symbols**: the symbol `p_v` of a live position with a name `w` and
the symbol `q_w` of that name are exchanged; every other symbol is kept. -/
noncomputable def renameMap (p : ProofStructure n) (f : Nat) : Nat :=
  if h : ∃ v, p.IsNamedPosition f v then sequentSymbol (p.nameOf (Classical.choose h)).code
  else if h' : ∃ v, p.IsNameSymbol f v then positionSymbol (Classical.choose h').val
  else f

/-- No symbol is both a position's and a name's. -/
theorem not_isNamedPosition_of_isNameSymbol {f : Nat} {v v' : Fin n}
    (h : p.IsNameSymbol f v) : ¬ p.IsNamedPosition f v' := by
  rintro ⟨-, -, h'⟩
  exact positionSymbol_ne_sequentSymbol _ _ (h'.symm.trans h.2.2)

/-- A live position's symbol goes to its name's. -/
theorem renameMap_position {f : Nat} {v : Fin n} (h : p.IsNamedPosition f v) :
    p.renameMap f = sequentSymbol (p.nameOf v).code := by
  unfold renameMap
  split
  · next hex =>
      have hc := (Classical.choose_spec hex).2.2
      have : Classical.choose hex = v := Fin.ext (positionSymbol_injective (hc.symm.trans h.2.2))
      rw [this]
  · next hno => exact absurd ⟨v, h⟩ hno

/-- Names determine live positions, in a well-formed cut-free structure. -/
theorem eq_of_nameOf_eq (hwf : p.WellFormed = true) (hcf : p.cuts = []) {v v' : Fin n}
    (hv : v ∈ p.live) (hv' : v' ∈ p.live) (hs : (p.name? v).isSome) (hs' : (p.name? v').isSome)
    (h : p.nameOf v = p.nameOf v') : v = v' := by
  cases hn : p.name? v with
  | none => rw [hn] at hs; cases hs
  | some w =>
      cases hn' : p.name? v' with
      | none => rw [hn'] at hs'; cases hs'
      | some w' =>
          rw [nameOf_eq hn, nameOf_eq hn'] at h
          subst h
          exact name?_injective hwf hcf hv hv' hn hn'

/-- A name's symbol goes back to its position's. -/
theorem renameMap_name (hwf : p.WellFormed = true) (hcf : p.cuts = []) {f : Nat} {v : Fin n}
    (h : p.IsNameSymbol f v) : p.renameMap f = positionSymbol v.val := by
  have hnot : ¬ ∃ v, p.IsNamedPosition f v := fun ⟨v', h'⟩ =>
    not_isNamedPosition_of_isNameSymbol h h'
  unfold renameMap
  split
  · next hpos => exact absurd hpos hnot
  · split
    · next hex =>
        obtain ⟨hl, hs, hc⟩ := Classical.choose_spec hex
        have : Classical.choose hex = v :=
          eq_of_nameOf_eq hwf hcf hl h.1 hs h.2.1
            (SequentVertex.code_injective (sequentSymbol_injective (hc.symm.trans h.2.2)))
        rw [this]
    · next hno => exact absurd ⟨v, h⟩ hno

/-- Every other symbol is kept. -/
theorem renameMap_other {f : Nat} (h : ¬ ∃ v, p.IsNamedPosition f v)
    (h' : ¬ ∃ v, p.IsNameSymbol f v) : p.renameMap f = f := by
  unfold renameMap
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

/-- **The renaming of symbols is injective**, in a well-formed cut-free structure. -/
theorem renameMap_injective (hwf : p.WellFormed = true) (hcf : p.cuts = []) {f g : Nat}
    (h : p.renameMap f = p.renameMap g) : f = g := by
  by_cases hf : ∃ v, p.IsNamedPosition f v
  · obtain ⟨v, hv⟩ := hf
    rw [renameMap_position hv] at h
    by_cases hg : ∃ v, p.IsNamedPosition g v
    · obtain ⟨v', hv'⟩ := hg
      rw [renameMap_position hv'] at h
      have := eq_of_nameOf_eq hwf hcf hv.1 hv'.1 hv.2.1 hv'.2.1
        (SequentVertex.code_injective (sequentSymbol_injective h))
      subst this
      exact hv.2.2.trans hv'.2.2.symm
    · by_cases hg' : ∃ v, p.IsNameSymbol g v
      · obtain ⟨v', hv'⟩ := hg'
        rw [renameMap_name hwf hcf hv'] at h
        exact absurd h.symm (positionSymbol_ne_sequentSymbol _ _)
      · rw [renameMap_other hg hg'] at h
        exact absurd ⟨v, hv.1, hv.2.1, h.symm⟩ hg'
  · by_cases hf' : ∃ v, p.IsNameSymbol f v
    · obtain ⟨v, hv⟩ := hf'
      rw [renameMap_name hwf hcf hv] at h
      by_cases hg : ∃ v, p.IsNamedPosition g v
      · obtain ⟨v', hv'⟩ := hg
        rw [renameMap_position hv'] at h
        exact absurd h (positionSymbol_ne_sequentSymbol _ _)
      · by_cases hg' : ∃ v, p.IsNameSymbol g v
        · obtain ⟨v', hv'⟩ := hg'
          rw [renameMap_name hwf hcf hv'] at h
          have := Fin.ext (positionSymbol_injective h)
          subst this
          exact hv.2.2.trans hv'.2.2.symm
        · rw [renameMap_other hg hg'] at h
          exact absurd ⟨v, hv.1, hv.2.1, h.symm⟩ hg
    · rw [renameMap_other hf hf'] at h
      by_cases hg : ∃ v, p.IsNamedPosition g v
      · obtain ⟨v', hv'⟩ := hg
        rw [renameMap_position hv'] at h
        exact absurd ⟨v', hv'.1, hv'.2.1, h⟩ hf'
      · by_cases hg' : ∃ v, p.IsNameSymbol g v
        · obtain ⟨v', hv'⟩ := hg'
          rw [renameMap_name hwf hcf hv'] at h
          exact absurd ⟨v', hv'.1, hv'.2.1, h⟩ hf
        · rw [renameMap_other hg hg'] at h
          exact h

/-- **The renaming of symbols keeps arities**: positions' and names' symbols are unary. -/
theorem arity_renameMap (hwf : p.WellFormed = true) (hcf : p.cuts = []) (f : Nat) :
    signature.arity (p.renameMap f) = signature.arity f := by
  by_cases hf : ∃ v, p.IsNamedPosition f v
  · obtain ⟨v, hv⟩ := hf
    rw [renameMap_position hv, arity_sequentSymbol, hv.2.2, arity_positionSymbol]
  · by_cases hf' : ∃ v, p.IsNameSymbol f v
    · obtain ⟨v, hv⟩ := hf'
      rw [renameMap_name hwf hcf hv, arity_positionSymbol, hv.2.2, arity_sequentSymbol]
    · rw [renameMap_other hf hf']

/-- **The renaming of a structure's positions into its sequent's vertices** (`μ`), as a
renaming of heads (#215): `p_v ↦ q_{name v}` for each live position with a name, and back. -/
noncomputable def testRenaming (hwf : p.WellFormed = true) (hcf : p.cuts = []) :
    HeadRenaming signature where
  map := p.renameMap
  arity_map := arity_renameMap hwf hcf
  injective h := renameMap_injective hwf hcf h

theorem testRenaming_position (hwf : p.WellFormed = true) (hcf : p.cuts = []) {v : Fin n}
    (hv : v ∈ p.live) (hs : (p.name? v).isSome) :
    (testRenaming hwf hcf).map (positionSymbol v.val) = sequentSymbol (p.nameOf v).code :=
  renameMap_position ⟨hv, hs, rfl⟩


/-! ## The names of a test's positions -/

/-- **A conclusion is a root**: it is the premise of no tensor or par link. -/
theorem parent?_eq_none_of_conclusion {c : Fin n} (hc : c ∈ p.conclusions) :
    p.parent? c = none := by
  cases h : p.parent? c with
  | none => rfl
  | some wb =>
      obtain ⟨w, b⟩ := wb
      obtain ⟨l, hl, -, hlb⟩ := parent?_eq_some h
      have hu : p.useCount c = 0 := by simpa using (List.mem_filter.mp hc).2
      unfold useCount at hu
      rw [foldl_links c] at hu
      have hle : ∀ (ls : List (BinaryLink n)), l ∈ ls →
          0 < (ls.map fun l => (if l.left = c then 1 else 0) + (if l.right = c then 1 else 0)).sum := by
        intro ls
        induction ls with
        | nil => intro h; cases h
        | cons y ys ih =>
            intro hmem
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem
            · cases b <;> simp only [BinaryLink.premise] at hlb <;> simp only [hlb, ite_true] <;>
                split <;> omega
            · have := ih hmem
              omega
      have := hle _ hl
      omega

/-- The climb from a root stays there. -/
private theorem climb_root {v : Fin n} (h : p.parent? v = none) (fuel : Nat) (path : List Branch) :
    p.climb fuel v path = some (v, path) := by
  cases fuel <;> simp [climb, h]

/-- **A conclusion is named by its index, with the empty route.** -/
theorem name?_conclusion {c : Fin n} (hc : c ∈ p.conclusions) :
    p.name? c = some (p.conclusions.idxOf c, []) := by
  unfold name?
  rw [climb_root (parent?_eq_none_of_conclusion hc)]
  rfl

/-- The conclusion at the index of a conclusion is that conclusion. -/
private theorem idxOf_injective {l : List (Fin n)} {a b : Fin n} (ha : a ∈ l) (hb : b ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  have ha' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have hb' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  simp only [h] at ha'
  exact ha'.symm.trans hb'

/-- **The premises of a link are named by its conclusion's name, extended by their
side**, in a cut-free well-typed structure. -/
theorem name?_premise (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars)
    {w : SequentVertex} (h : p.name? l.principal = some w) (b : Branch) :
    p.name? (l.premise b) = some (w.1, w.2 ++ [b]) := by
  have hlive : l.principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  obtain ⟨B, hB, hBw⟩ := name?_isVertex hwf hcf hty hΓ hlive h
  have hlab : (label l.principal).premise b = some (label (l.premise b)) := by
    have hty' := hty
    simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty'
    rcases List.mem_append.mp hl with hl | hl
    · rw [hty'.1.1.2 l hl]
      cases b <;> rfl
    · rw [hty'.1.2 l hl]
      cases b <;> rfl
  have hv' : IsVertex Γ (w.1, w.2 ++ [b]) (label (l.premise b)) :=
    ⟨B, hB, by rw [Formula.at?_append, hBw, Option.bind_some, Formula.at?_singleton, hlab]⟩
  obtain ⟨v', hv'live, hv'name, -⟩ := exists_name?_of_isVertex hwf hty hΓ hv'
  suffices hv'eq : v' = l.premise b by
    rw [← hv'eq]
    exact hv'name
  have hn := h
  have hn' := hv'name
  unfold name? at hn hn'
  cases hc : p.climb n l.principal [] with
  | none => rw [hc] at hn; cases hn
  | some cπ =>
      cases hc' : p.climb n v' [] with
      | none => rw [hc'] at hn'; cases hn'
      | some cρ =>
          obtain ⟨c, π⟩ := cπ
          obtain ⟨c', ρ⟩ := cρ
          rw [hc] at hn
          rw [hc'] at hn'
          simp only [Option.map_some, Option.some.injEq] at hn hn'
          subst hn
          simp only [Prod.mk.injEq] at hn'
          obtain ⟨hidx, hρ⟩ := hn'
          obtain ⟨π₀, hπ₀, hroot, hd⟩ := climb_descend hwf n l.principal [] hc
          obtain ⟨ρ₀, hρ₀, hroot', hd'⟩ := climb_descend hwf n v' [] hc'
          rw [List.append_nil] at hπ₀ hρ₀
          have hcmem := mem_conclusions_of_root hcf (climb_live hwf n l.principal [] hlive hc) hroot
          have hcmem' := mem_conclusions_of_root hcf (climb_live hwf n v' [] hv'live hc') hroot'
          have hcc : c' = c := idxOf_injective hcmem' hcmem hidx
          subst hcc
          rw [← hρ₀, hρ, hπ₀, descend_append, hd, Option.bind_some] at hd'
          cases hi : p.introducer? l.principal with
          | none => exact absurd hi (introducer?_ne_none hl)
          | some l' =>
              obtain ⟨hl', hl'p⟩ := introducer?_spec hi
              have := principal_inj hwf hl' hl hl'p
              subst this
              simp only [descend, hi, Option.some.injEq] at hd'
              exact hd'.symm

/-! ## Renaming the rays of a test -/

/-- **The renaming of a test's rays**: inside a `c`-ray and at a plain root, rename the head
by `μ`; leave a `t`-ray as it is. So `±c.p_v(t) ↦ ±c.q_{name v}(t)` and
`p_v(t) ↦ q_{name v}(t)`, while `−t.addr_S(v, X)`, which faces the vehicle, keeps the
structure's symbols. -/
noncomputable def testRename (μ : HeadRenaming signature) : Term signature → Term signature
  | .app (.colour b f h) args =>
      if f = Colour.c.symbol then .app (.colour b f h) (fun i => μ.term (args i))
      else .app (.colour b f h) args
  | t => μ.term t

theorem testRename_coloured (μ : HeadRenaming signature) (b : Bool) (u : Term signature) :
    testRename μ (coloured b u) = coloured b (μ.term u) := by
  rfl

theorem testRename_t (μ : HeadRenaming signature) (b : Bool) (u : Term signature) :
    testRename μ (colouredWith .t b u) = colouredWith .t b u := by
  rfl

theorem testRename_unaryApp (μ : HeadRenaming signature) (f : Nat) (t : Term signature) :
    testRename μ (unaryApp f t) = unaryApp (μ.map f) t :=
  rfl

/-- `±c.p_v(t)` becomes `±c.q_{name v}(t)`, for a live position with a name. -/
theorem testRename_cLocated (hwf : p.WellFormed = true) (hcf : p.cuts = []) {v : Fin n}
    (hv : v ∈ p.live) (hs : (p.name? v).isSome) (b : Bool) (t : Term signature) :
    testRename (testRenaming hwf hcf) (coloured b (located v t)) =
      coloured b (vertexTerm (p.nameOf v) t) := by
  rw [testRename_coloured, located_eq_unaryApp, HeadRenaming.term_unaryApp,
    testRenaming_position hwf hcf hv hs]
  rfl

/-- The root `p_v(t)` becomes `q_{name v}(t)`. -/
theorem testRename_located (hwf : p.WellFormed = true) (hcf : p.cuts = []) {v : Fin n}
    (hv : v ∈ p.live) (hs : (p.name? v).isSome) (t : Term signature) :
    testRename (testRenaming hwf hcf) (located v t) = vertexTerm (p.nameOf v) t := by
  rw [located_eq_unaryApp, testRename_unaryApp, testRenaming_position hwf hcf hv hs]
  rfl

end ProofStructure

theorem RawStar.mapRays_unaryStar (f : Term signature → Term signature) (t : Term signature) :
    RawStar.mapRays f (unaryStar t) = unaryStar (f t) :=
  rfl

theorem RawStar.mapRays_binaryStar (f : Term signature → Term signature) (t u : Term signature) :
    RawStar.mapRays f (binaryStar t u) = binaryStar (f t) (f u) := by
  refine congrArg (Sigma.mk 2) (funext fun i => ?_)
  show f (if i.val = 0 then t else u) = if i.val = 0 then f t else f u
  split <;> rfl

theorem RawStar.mapRays_ternaryStar (f : Term signature → Term signature) (t u w : Term signature) :
    RawStar.mapRays f (ternaryStar t u w) = ternaryStar (f t) (f u) (f w) := by
  refine congrArg (Sigma.mk 3) (funext fun i => ?_)
  show f (if i.val = 0 then t else if i.val = 1 then u else w) =
    if i.val = 0 then f t else if i.val = 1 then f u else f w
  split
  · rfl
  · split <;> rfl

namespace ProofStructure

variable {p : ProofStructure n}

/-- An atom with an address is live. -/
theorem live_of_address (hwf : p.WellFormed = true) {v c : Fin n} {ρ : List Branch}
    (ha : p.address? v = some (c, ρ)) : v ∈ p.live := by
  have hatom : p.IsAtom v = true := by
    unfold address? at ha
    split at ha
    · assumption
    · cases ha
  unfold IsAtom at hatom
  obtain ⟨e, he, hev⟩ := List.any_eq_true.mp hatom
  have hlive := ((wellFormed_iff p).mp hwf).2.1 e he
  simp only [Bool.or_eq_true, beq_iff_eq] at hev
  rcases hev with h | h
  · exact h ▸ hlive.1
  · exact h ▸ hlive.2

/-- **An atom's star, renamed, is its adapter** (Prop 5.7's `[−t.p_v(t), +c.q_A(x)]`). -/
theorem atomTestStar?_rename (hwf : p.WellFormed = true) (hcf : p.cuts = []) (v : Fin n) :
    (p.atomTestStar? v).map (RawStar.mapRays (testRename (testRenaming hwf hcf))) =
      p.adapter? v := by
  unfold atomTestStar? adapter?
  cases ha : p.address? v with
  | none => rfl
  | some cρ =>
      obtain ⟨c, ρ⟩ := cρ
      have hname := name?_of_address ha
      have hs : (p.name? v).isSome := by rw [hname]; rfl
      show some (RawStar.mapRays (testRename (testRenaming hwf hcf))
          (binaryStar (colouredWith .t false (located c (pathTerm ρ)))
            (colouredWith .c true (located v gX)))) =
        some (adapterStar c ρ (p.conclusions.idxOf c, ρ))
      rw [RawStar.mapRays_binaryStar, testRename_t,
        show colouredWith .c true (located v gX) = coloured true (located v gX) from rfl,
        testRename_cLocated hwf hcf (live_of_address hwf ha) hs, nameOf_eq hname]
      rfl

/-- **A tensor link's star, renamed, is its conclusion's vertex star.** -/
theorem tensorTestStar_rename (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {l : BinaryLink n} (hl : l ∈ p.tensors) :
    RawStar.mapRays (testRename (testRenaming hwf hcf)) (tensorTestStar l) =
      tensorVertexStar (p.nameOf l.principal).1 (p.nameOf l.principal).2 := by
  have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_left _ hl
  have hlive := ((wellFormed_iff p).mp hwf).2.2.1 l hl'
  have hs := name?_isSome hwf hty hlive.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hL : p.name? l.left = some (w.1, w.2 ++ [.left]) := name?_premise hwf hcf hty hΓ hl' hw .left
  have hR : p.name? l.right = some (w.1, w.2 ++ [.right]) :=
    name?_premise hwf hcf hty hΓ hl' hw .right
  have hsL : (p.name? l.left).isSome := by
    rw [hL]
    rfl
  have hsR : (p.name? l.right).isSome := by
    rw [hR]
    rfl
  unfold tensorTestStar tensorVertexStar
  rw [RawStar.mapRays_ternaryStar, testRename_cLocated hwf hcf hlive.2.1 hsL,
    testRename_cLocated hwf hcf hlive.2.2 hsR, testRename_cLocated hwf hcf hlive.1 hs,
    nameOf_eq hw, nameOf_eq hL, nameOf_eq hR]
  rfl

/-- **A par link's stars, renamed, are its conclusion's vertex stars**, for one switching. -/
theorem parTestStars_rename (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {l : BinaryLink n} (hl : l ∈ p.pars) (right : Bool) :
    (parTestStars l right).map (RawStar.mapRays (testRename (testRenaming hwf hcf))) =
      parVertexStars (p.nameOf l.principal).1 (p.nameOf l.principal).2 right := by
  have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_right _ hl
  have hlive := ((wellFormed_iff p).mp hwf).2.2.1 l hl'
  have hs := name?_isSome hwf hty hlive.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hL : p.name? l.left = some (w.1, w.2 ++ [.left]) := name?_premise hwf hcf hty hΓ hl' hw .left
  have hR : p.name? l.right = some (w.1, w.2 ++ [.right]) :=
    name?_premise hwf hcf hty hΓ hl' hw .right
  have hsL : (p.name? l.left).isSome := by
    rw [hL]
    rfl
  have hsR : (p.name? l.right).isSome := by
    rw [hR]
    rfl
  unfold parTestStars parVertexStars
  cases right
  · simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil]
    rw [RawStar.mapRays_binaryStar, RawStar.mapRays_unaryStar,
      testRename_cLocated hwf hcf hlive.2.1 hsL, testRename_cLocated hwf hcf hlive.1 hs,
      testRename_cLocated hwf hcf hlive.2.2 hsR, nameOf_eq hw, nameOf_eq hL, nameOf_eq hR]
    rfl
  · simp only [ite_true, List.map_cons, List.map_nil]
    rw [RawStar.mapRays_binaryStar, RawStar.mapRays_unaryStar,
      testRename_cLocated hwf hcf hlive.2.1 hsL, testRename_cLocated hwf hcf hlive.1 hs,
      testRename_cLocated hwf hcf hlive.2.2 hsR, nameOf_eq hw, nameOf_eq hL, nameOf_eq hR]
    rfl

/-- **A conclusion's star, renamed, is its formula's conclusion star.** -/
theorem conclusionTestStar_rename (hwf : p.WellFormed = true) (hcf : p.cuts = []) {v : Fin n}
    (hv : v ∈ p.conclusions) :
    RawStar.mapRays (testRename (testRenaming hwf hcf)) (conclusionTestStar v) =
      conclusionVertexStar (p.conclusions.idxOf v) := by
  have hlive : v ∈ p.live := (List.mem_filter.mp hv).1
  have hname := name?_conclusion hv
  have hs : (p.name? v).isSome := by rw [hname]; rfl
  unfold conclusionTestStar conclusionVertexStar
  rw [RawStar.mapRays_binaryStar, testRename_cLocated hwf hcf hlive hs,
    testRename_located hwf hcf hlive hs, nameOf_eq hname]
  rfl

end ProofStructure

/-! ## The vertex stars of a structure and of its sequent, up to order -/

/-- **A piece of a sequent's test**: a tensor vertex, a par vertex, or the conclusion of a
formula. -/
inductive TestPiece where
  | tensor (w : SequentVertex)
  | par (w : SequentVertex)
  | concl (i : Nat)
  deriving DecidableEq

/-- **The stars of a piece**, for a switching of the par vertices. -/
def TestPiece.stars (ϕ : SequentVertex → Bool) : TestPiece → List (RawStar signature)
  | .tensor w => [tensorVertexStar w.1 w.2]
  | .par w => parVertexStars w.1 w.2 (ϕ w)
  | .concl i => [conclusionVertexStar i]

/-- The piece of a vertex labelled by a compound formula. -/
def pieceOf (w : SequentVertex) : Formula → Option TestPiece
  | .tensor _ _ => some (.tensor w)
  | .par _ _ => some (.par w)
  | _ => none

/-- **The pieces of a formula's tree** below the vertex `(i, π)`. -/
def treePieces (i : Nat) : Formula → List Branch → List TestPiece
  | .atom _, _ => []
  | .negAtom _, _ => []
  | .tensor a b, π => .tensor (i, π) ::
      (treePieces i a (π ++ [.left]) ++ treePieces i b (π ++ [.right]))
  | .par a b, π => .par (i, π) ::
      (treePieces i a (π ++ [.left]) ++ treePieces i b (π ++ [.right]))

/-- **A formula's tree stars are its pieces' stars.** -/
theorem treeStars_eq_flatMap (ϕ : SequentVertex → Bool) (i : Nat) :
    ∀ (A : Formula) (π : List Branch),
      treeStars ϕ i A π = (treePieces i A π).flatMap (TestPiece.stars ϕ)
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, π => by
      rw [treeStars, treePieces, List.flatMap_cons, List.flatMap_append,
        ← treeStars_eq_flatMap ϕ i a, ← treeStars_eq_flatMap ϕ i b]
      rfl
  | .par a b, π => by
      rw [treeStars, treePieces, List.flatMap_cons, List.flatMap_append,
        ← treeStars_eq_flatMap ϕ i a, ← treeStars_eq_flatMap ϕ i b]
      rfl

/-- **The pieces of a sequent's test**: those of each formula's tree, then each formula's
conclusion. -/
def sequentPieces (Γ : List Formula) : List TestPiece :=
  (Γ.zipIdx.flatMap fun ai => treePieces ai.2 ai.1 []) ++ (List.range Γ.length).map .concl

/-- **A sequent's test is the constellation of its pieces' stars.** -/
theorem sequentTest_eq_flatMap (Γ : List Formula) (ϕ : SequentVertex → Bool) :
    sequentTest Γ ϕ = RawConstellation.ofList ((sequentPieces Γ).flatMap (TestPiece.stars ϕ)) := by
  unfold sequentTest sequentPieces
  rw [List.flatMap_append, List.flatMap_assoc, List.flatMap_map, List.map_eq_flatMap]
  have h : (fun ai : Formula × Nat => treeStars ϕ ai.2 ai.1 []) =
      fun ai => (treePieces ai.2 ai.1 []).flatMap (TestPiece.stars ϕ) :=
    funext fun ai => treeStars_eq_flatMap ϕ ai.2 ai.1 []
  rw [h]
  rfl

/-- **The pieces of a formula's tree**: the compound subformulas, at their routes. -/
theorem mem_treePieces (i : Nat) : ∀ (A : Formula) (π : List Branch) (x : TestPiece),
    x ∈ treePieces i A π ↔ ∃ ρ B, A.at? ρ = some B ∧ pieceOf (i, π ++ ρ) B = some x
  | .atom a, π, x => by
      simp only [treePieces, List.not_mem_nil, false_iff, not_exists, not_and]
      intro ρ B hB
      cases ρ with
      | nil =>
          simp only [Formula.at?_nil, Option.some.injEq] at hB
          subst hB
          simp [pieceOf]
      | cons _ _ => simp [Formula.at?] at hB
  | .negAtom a, π, x => by
      simp only [treePieces, List.not_mem_nil, false_iff, not_exists, not_and]
      intro ρ B hB
      cases ρ with
      | nil =>
          simp only [Formula.at?_nil, Option.some.injEq] at hB
          subst hB
          simp [pieceOf]
      | cons _ _ => simp [Formula.at?] at hB
  | .tensor a b, π, x => by
      simp only [treePieces, List.mem_cons, List.mem_append, mem_treePieces i a,
        mem_treePieces i b]
      constructor
      · rintro (rfl | ⟨ρ, B, hB, hx⟩ | ⟨ρ, B, hB, hx⟩)
        · exact ⟨[], _, Formula.at?_nil _, by simp [pieceOf]⟩
        · exact ⟨.left :: ρ, B, hB, by simpa using hx⟩
        · exact ⟨.right :: ρ, B, hB, by simpa using hx⟩
      · rintro ⟨ρ, B, hB, hx⟩
        match ρ, hB, hx with
        | [], hB, hx =>
            simp only [Formula.at?_nil, Option.some.injEq] at hB
            subst hB
            simp only [pieceOf, List.append_nil, Option.some.injEq] at hx
            exact .inl hx.symm
        | .left :: ρ, hB, hx => exact .inr (.inl ⟨ρ, B, hB, by simpa using hx⟩)
        | .right :: ρ, hB, hx => exact .inr (.inr ⟨ρ, B, hB, by simpa using hx⟩)
  | .par a b, π, x => by
      simp only [treePieces, List.mem_cons, List.mem_append, mem_treePieces i a,
        mem_treePieces i b]
      constructor
      · rintro (rfl | ⟨ρ, B, hB, hx⟩ | ⟨ρ, B, hB, hx⟩)
        · exact ⟨[], _, Formula.at?_nil _, by simp [pieceOf]⟩
        · exact ⟨.left :: ρ, B, hB, by simpa using hx⟩
        · exact ⟨.right :: ρ, B, hB, by simpa using hx⟩
      · rintro ⟨ρ, B, hB, hx⟩
        match ρ, hB, hx with
        | [], hB, hx =>
            simp only [Formula.at?_nil, Option.some.injEq] at hB
            subst hB
            simp only [pieceOf, List.append_nil, Option.some.injEq] at hx
            exact .inl hx.symm
        | .left :: ρ, hB, hx => exact .inr (.inl ⟨ρ, B, hB, by simpa using hx⟩)
        | .right :: ρ, hB, hx => exact .inr (.inr ⟨ρ, B, hB, by simpa using hx⟩)

/-- The vertex of a piece of a tree. -/
def TestPiece.vertex? : TestPiece → Option SequentVertex
  | .tensor w => some w
  | .par w => some w
  | .concl _ => none

theorem pieceOf_vertex? {w : SequentVertex} {B : Formula} {x : TestPiece}
    (h : pieceOf w B = some x) : x.vertex? = some w := by
  cases B <;> simp only [pieceOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- `(A, i)` is in `Γ.zipIdx` exactly when `A` is the `i`-th formula of `Γ`. -/
theorem mem_zipIdx_iff {Γ : List Formula} {A : Formula} {i : Nat} :
    (A, i) ∈ Γ.zipIdx ↔ Γ[i]? = some A := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_zipIdx] at hk
    cases hΓ : Γ[k]? with
    | none => simp [hΓ] at hk
    | some B =>
        simp only [hΓ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, hki⟩ := hk
        simp only [Nat.zero_add] at hki
        subst hki
        exact hΓ
  · intro h
    exact ⟨i, by rw [List.getElem?_zipIdx, h]; simp⟩

/-- **The pieces of a sequent's test**: the compound vertices of its syntax hypergraph, and
its formulas' conclusions. -/
theorem mem_sequentPieces {Γ : List Formula} {x : TestPiece} :
    x ∈ sequentPieces Γ ↔
      (∃ w B, IsVertex Γ w B ∧ pieceOf w B = some x) ∨ ∃ i < Γ.length, x = .concl i := by
  unfold sequentPieces
  rw [List.mem_append, List.mem_flatMap, List.mem_map]
  apply or_congr
  · constructor
    · rintro ⟨⟨A, i⟩, hAi, hx⟩
      obtain ⟨ρ, B, hB, hpx⟩ := (mem_treePieces i A [] x).mp hx
      exact ⟨(i, ρ), B, ⟨A, mem_zipIdx_iff.mp hAi, hB⟩, by simpa using hpx⟩
    · rintro ⟨⟨i, ρ⟩, B, ⟨A, hA, hB⟩, hx⟩
      exact ⟨(A, i), mem_zipIdx_iff.mpr hA, (mem_treePieces i A [] x).mpr ⟨ρ, B, hB, by simpa using hx⟩⟩
  · constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, List.mem_range.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, List.mem_range.mpr hi, rfl⟩

/-- **A formula's tree has each piece once**, at routes extending `π`. -/
theorem nodup_treePieces (i : Nat) : ∀ (A : Formula) (π : List Branch),
    (treePieces i A π).Nodup
  | .atom _, _ => List.nodup_nil
  | .negAtom _, _ => List.nodup_nil
  | .tensor a b, π => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nodup_treePieces i a _,
        nodup_treePieces i b _, ?_⟩⟩
      · intro hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces i a _ _).mp hx
          have := pieceOf_vertex? hpx
          simp only [TestPiece.vertex?, Option.some.injEq, Prod.mk.injEq] at this
          have h := congrArg List.length this.2
          simp only [List.length_append, List.length_singleton] at h
          omega
        · obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces i b _ _).mp hx
          have := pieceOf_vertex? hpx
          simp only [TestPiece.vertex?, Option.some.injEq, Prod.mk.injEq] at this
          have h := congrArg List.length this.2
          simp only [List.length_append, List.length_singleton] at h
          omega
      · intro x hx y hy hxy
        subst hxy
        obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces i a _ _).mp hx
        obtain ⟨ρ', B', -, hpx'⟩ := (mem_treePieces i b _ _).mp hy
        have h₁ := pieceOf_vertex? hpx
        rw [pieceOf_vertex? hpx'] at h₁
        simp at h₁
  | .par a b, π => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nodup_treePieces i a _,
        nodup_treePieces i b _, ?_⟩⟩
      · intro hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces i a _ _).mp hx
          have := pieceOf_vertex? hpx
          simp only [TestPiece.vertex?, Option.some.injEq, Prod.mk.injEq] at this
          have h := congrArg List.length this.2
          simp only [List.length_append, List.length_singleton] at h
          omega
        · obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces i b _ _).mp hx
          have := pieceOf_vertex? hpx
          simp only [TestPiece.vertex?, Option.some.injEq, Prod.mk.injEq] at this
          have h := congrArg List.length this.2
          simp only [List.length_append, List.length_singleton] at h
          omega
      · intro x hx y hy hxy
        subst hxy
        obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces i a _ _).mp hx
        obtain ⟨ρ', B', -, hpx'⟩ := (mem_treePieces i b _ _).mp hy
        have h₁ := pieceOf_vertex? hpx
        rw [pieceOf_vertex? hpx'] at h₁
        simp at h₁

/-- **A sequent's test has each piece once.** -/
theorem nodup_sequentPieces (Γ : List Formula) : (sequentPieces Γ).Nodup := by
  unfold sequentPieces
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · -- the trees: each has its pieces once, and different formulas have different indices
    have key : ∀ (L : List (Formula × Nat)), L.Pairwise (fun a b => a.2 ≠ b.2) →
        (L.flatMap fun ai => treePieces ai.2 ai.1 []).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons ai L ih =>
          rw [List.flatMap_cons]
          obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hL
          refine List.nodup_append.mpr ⟨nodup_treePieces _ _ _, ih htail, ?_⟩
          intro x hx y hy hxy
          subst hxy
          obtain ⟨bj, hbj, hy⟩ := List.mem_flatMap.mp hy
          obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces _ _ _ _).mp hx
          obtain ⟨ρ', B', -, hpy⟩ := (mem_treePieces _ _ _ _).mp hy
          have h₁ := pieceOf_vertex? hpx
          rw [pieceOf_vertex? hpy] at h₁
          simp only [Option.some.injEq, Prod.mk.injEq] at h₁
          exact hhead bj hbj h₁.1.symm
    refine key _ ?_
    have hnd : (Γ.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    exact List.pairwise_map.mp hnd
  · exact List.pairwise_map.mpr (List.nodup_range.imp fun hne heq => hne (by injection heq))
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨ai, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨ρ, B, -, hpx⟩ := (mem_treePieces _ _ _ _).mp hx
    have := pieceOf_vertex? hpx
    simp [TestPiece.vertex?] at this

namespace ProofStructure

variable {p : ProofStructure n}

/-- **The pieces of a structure's test**, its atoms set aside: its tensor and par links,
named by their conclusions, and its conclusions, by their index. -/
noncomputable def structurePieces (p : ProofStructure n) : List TestPiece :=
  p.tensors.map (fun l => .tensor (p.nameOf l.principal)) ++
    p.pars.map (fun l => .par (p.nameOf l.principal)) ++
      p.conclusions.map (fun v => .concl (p.conclusions.idxOf v))

/-- A list in which no two entries share a value of `g` has them pairwise apart. -/
private theorem pairwise_ne_of_filter {α β : Type} [DecidableEq β] (g : α → β) :
    ∀ {ls : List α}, (∀ a ∈ ls, (ls.filter fun x => g x == g a).length ≤ 1) →
      ls.Pairwise (fun x y => g x ≠ g y)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      refine List.pairwise_cons.mpr ⟨fun y hy hxy => ?_, pairwise_ne_of_filter g fun a ha => ?_⟩
      · have hx := h x (List.mem_cons_self ..)
        have hy' : y ∈ xs.filter (fun z => g z == g x) :=
          List.mem_filter.mpr ⟨hy, by simp [hxy]⟩
        have hpos := List.length_pos_of_mem hy'
        simp only [List.filter_cons, beq_self_eq_true, ite_true, List.length_cons] at hx
        omega
      · have ha' := h a (List.mem_cons_of_mem _ ha)
        rw [List.filter_cons] at ha'
        split at ha' <;> (try simp only [List.length_cons] at ha') <;> omega

/-- **Different tensor and par links have different conclusions**, under Def 4.1. -/
theorem pairwise_principal_ne (hwf : p.WellFormed = true) :
    (p.tensors ++ p.pars).Pairwise (fun l l' => l.principal ≠ l'.principal) := by
  refine pairwise_ne_of_filter (fun l : BinaryLink n => l.principal) fun l hl => ?_
  have hlive : l.principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  have hc := (((wellFormed_iff p).mp hwf).2.2.2.2 l.principal hlive).1
  unfold introCount at hc
  rw [List.filter_append, List.length_append]
  omega

/-- **An atom is labelled by an atomic formula**, in a well-typed structure. -/
theorem isAtomic_of_isAtom {label : Fin n → Formula} (hty : p.WellTyped label = true) {v : Fin n}
    (h : p.IsAtom v = true) : (label v).IsAtomic = true := by
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  obtain ⟨e, he, hev⟩ := List.any_eq_true.mp h
  obtain ⟨hat, hdual⟩ := hty.1.1.1 e he
  simp only [Bool.or_eq_true, beq_iff_eq] at hev
  rcases hev with rfl | rfl
  · exact hat
  · rw [hdual]
    cases h₁ : label e.1 <;> simp_all [Formula.IsAtomic, Formula.dual]

/-- **The pieces of a structure's test.** -/
theorem mem_structurePieces {x : TestPiece} :
    x ∈ structurePieces p ↔ (∃ l ∈ p.tensors, x = .tensor (p.nameOf l.principal)) ∨
      (∃ l ∈ p.pars, x = .par (p.nameOf l.principal)) ∨
        ∃ v ∈ p.conclusions, x = .concl (p.conclusions.idxOf v) := by
  unfold structurePieces
  simp only [List.mem_append, List.mem_map, or_assoc]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact .inl ⟨l, hl, rfl⟩
    · exact .inr (.inl ⟨l, hl, rfl⟩)
    · exact .inr (.inr ⟨v, hv, rfl⟩)
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact .inl ⟨l, hl, rfl⟩
    · exact .inr (.inl ⟨l, hl, rfl⟩)
    · exact .inr (.inr ⟨v, hv, rfl⟩)

/-- **A structure's test has each piece once**, in a well-formed cut-free well-typed
structure: links have distinct conclusions, and positions distinct names. -/
theorem nodup_structurePieces (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    (structurePieces p).Nodup := by
  have hpr := pairwise_principal_ne hwf
  have hnamed : ∀ l ∈ p.tensors ++ p.pars, l.principal ∈ p.live ∧ (p.name? l.principal).isSome :=
    fun l hl => let hlive := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
      ⟨hlive, name?_isSome hwf hty hlive⟩
  have hname_ne : ∀ l ∈ p.tensors ++ p.pars, ∀ l' ∈ p.tensors ++ p.pars,
      l.principal ≠ l'.principal → p.nameOf l.principal ≠ p.nameOf l'.principal :=
    fun l hl l' hl' hne heq => hne (eq_of_nameOf_eq hwf hcf (hnamed l hl).1 (hnamed l' hl').1
      (hnamed l hl).2 (hnamed l' hl').2 heq)
  have hT : (p.tensors.map fun l => TestPiece.tensor (p.nameOf l.principal)).Nodup := by
    refine List.pairwise_map.mpr ?_
    have hsub : p.tensors.Pairwise (fun l l' => l.principal ≠ l'.principal) :=
      hpr.sublist (List.sublist_append_left _ _)
    exact List.Pairwise.imp_of_mem (fun hl hl' hne heq =>
      hname_ne _ (List.mem_append_left _ hl) _ (List.mem_append_left _ hl') hne
        (by injection heq)) hsub
  have hP : (p.pars.map fun l => TestPiece.par (p.nameOf l.principal)).Nodup := by
    refine List.pairwise_map.mpr ?_
    have hsub : p.pars.Pairwise (fun l l' => l.principal ≠ l'.principal) :=
      hpr.sublist (List.sublist_append_right _ _)
    exact List.Pairwise.imp_of_mem (fun hl hl' hne heq =>
      hname_ne _ (List.mem_append_right _ hl) _ (List.mem_append_right _ hl') hne
        (by injection heq)) hsub
  have hC : (p.conclusions.map fun v => TestPiece.concl (p.conclusions.idxOf v)).Nodup := by
    refine List.pairwise_map.mpr ?_
    have hnd : p.conclusions.Nodup :=
      List.Nodup.sublist List.filter_sublist ((wellFormed_iff p).mp hwf).1
    exact List.Pairwise.imp_of_mem (fun hv hv' hne heq =>
      hne (idxOf_injective hv hv' (by injection heq))) hnd
  unfold structurePieces
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hT, hP, ?_⟩, hC, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l', -, h⟩ := List.mem_map.mp hy
    cases h
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨l, -, h⟩ := List.mem_map.mp hx
      cases h
    · obtain ⟨l, -, h⟩ := List.mem_map.mp hx
      cases h

/-- **A structure's test and its sequent's have the same pieces**, in a cut-free well-typed
structure: the tensor and par links correspond to the tensor and par vertices through names,
and the conclusions to the formulas. -/
theorem mem_structurePieces_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (x : TestPiece) :
    x ∈ structurePieces p ↔ x ∈ sequentPieces Γ := by
  have hty' := hty
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty'
  rw [mem_structurePieces, mem_sequentPieces]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_left _ hl
      have hlive := (((wellFormed_iff p).mp hwf).2.2.1 l hl').1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (name?_isSome hwf hty hlive)
      refine .inl ⟨w, label l.principal, name?_isVertex hwf hcf hty hΓ hlive hw, ?_⟩
      rw [hty'.1.1.2 l hl, nameOf_eq hw]
      rfl
    · have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_right _ hl
      have hlive := (((wellFormed_iff p).mp hwf).2.2.1 l hl').1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (name?_isSome hwf hty hlive)
      refine .inl ⟨w, label l.principal, name?_isVertex hwf hcf hty hΓ hlive hw, ?_⟩
      rw [hty'.1.2 l hl, nameOf_eq hw]
      rfl
    · refine .inr ⟨p.conclusions.idxOf v, ?_, rfl⟩
      rw [← hΓ, List.length_map]
      exact List.idxOf_lt_length_iff.mpr hv
  · rintro (⟨w, B, hw, hx⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨v, hv, hvw, hvB⟩ := exists_name?_of_isVertex hwf hty hΓ hw
      cases hi : p.introducer? v with
      | none =>
          have hat := isAtomic_of_isAtom hty (isAtom_of_introducer?_eq_none hwf hv hi)
          rw [hvB] at hat
          cases B <;> simp [Formula.IsAtomic, pieceOf] at hat hx
      | some l =>
          obtain ⟨hl, hlv⟩ := introducer?_spec hi
          rcases List.mem_append.mp hl with hlt | hlp
          · have hlab := hty'.1.1.2 l hlt
            rw [hlv, hvB] at hlab
            subst hlab
            simp only [pieceOf, Option.some.injEq] at hx
            exact .inl ⟨l, hlt, by rw [← hx, hlv, nameOf_eq hvw]⟩
          · have hlab := hty'.1.2 l hlp
            rw [hlv, hvB] at hlab
            subst hlab
            simp only [pieceOf, Option.some.injEq] at hx
            exact .inr (.inl ⟨l, hlp, by rw [← hx, hlv, nameOf_eq hvw]⟩)
    · have hlen : i < p.conclusions.length := by
        rw [← hΓ, List.length_map] at hi
        exact hi
      refine .inr (.inr ⟨p.conclusions[i], List.getElem_mem hlen, ?_⟩)
      have hnd : p.conclusions.Nodup :=
        List.Nodup.sublist List.filter_sublist ((wellFormed_iff p).mp hwf).1
      rw [hnd.idxOf_getElem i hlen]

/-- **So the pieces of a structure's test are those of its sequent's, in another order.** -/
theorem structurePieces_perm (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) : (structurePieces p).Perm (sequentPieces Γ) := by
  refine List.perm_iff_count.mpr fun x => ?_
  rw [(nodup_structurePieces hwf hcf hty).count, (nodup_sequentPieces Γ).count]
  by_cases hx : x ∈ structurePieces p
  · simp [hx, (mem_structurePieces_iff hwf hcf hty hΓ x).mp hx]
  · have hx' : x ∉ sequentPieces Γ := fun h => hx ((mem_structurePieces_iff hwf hcf hty hΓ x).mpr h)
    simp [hx, hx']

/-- `flatMap` with functions that agree on the list. -/
private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
        flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Pairing a list with its image. -/
private theorem zip_map_self {α β : Type} (g : α → β) :
    ∀ l : List α, l.zip (l.map g) = l.map fun x => (x, g x)
  | [] => rfl
  | x :: l => by simp [zip_map_self g l]

/-- **The switching of a structure's par links** that the switching `ϕ` of its sequent's par
vertices gives, through names. -/
noncomputable def switchingOf (p : ProofStructure n) (ϕ : SequentVertex → Bool) : List Bool :=
  p.pars.map fun l => ϕ (p.nameOf l.principal)

/-- **The stars of a structure's test other than its atoms', renamed, are its pieces'
stars**: the vertex stars of its links' conclusions and its conclusions' stars. -/
theorem rest_rename (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    (p.tensors.map tensorTestStar ++
        (p.pars.zip (p.switchingOf ϕ)).flatMap (fun lc => parTestStars lc.1 lc.2) ++
        p.conclusions.map conclusionTestStar).map
        (RawStar.mapRays (testRename (testRenaming hwf hcf))) =
      (structurePieces p).flatMap (TestPiece.stars ϕ) := by
  unfold structurePieces switchingOf
  rw [List.map_append, List.map_append, List.flatMap_append, List.flatMap_append,
    List.flatMap_map, List.flatMap_map, List.flatMap_map, List.map_map, List.map_map,
    List.map_flatMap, zip_map_self, List.flatMap_map]
  congr 1
  congr 1
  · rw [List.map_eq_flatMap]
    exact flatMap_congr_mem fun l hl => by
      rw [Function.comp_apply, tensorTestStar_rename hwf hcf hty hΓ hl]
      rfl
  · exact flatMap_congr_mem fun l hl => parTestStars_rename hwf hcf hty hΓ hl _
  · rw [List.map_eq_flatMap]
    exact flatMap_congr_mem fun v hv => by
      rw [Function.comp_apply, conclusionTestStar_rename hwf hcf hv]
      rfl

/-! ## The rays of a cut-free test, and their links -/

/-- **A ray of the test of a cut-free structure**: `−t.p_c(π·X)`, a `c`-ray `±c.p_v(g·X)` at a
live position, or the root `p_v(X)` of a live position. -/
def TestRayOf (p : ProofStructure n) (r : Term signature) : Prop :=
  (∃ (c : Fin n) (π : List Branch), r = colouredWith .t false (located c (pathTerm π))) ∨
    (∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r = coloured b (located v gX)) ∨
      ∃ v : Fin n, v ∈ p.live ∧ r = located v X

private theorem testRayOf_c {b : Bool} {v : Fin n} (hv : v ∈ p.live) :
    p.TestRayOf (coloured b (located v gX)) :=
  .inr (.inl ⟨b, v, hv, rfl⟩)

/-- **Every ray of the test of a well-formed cut-free structure is one of these.** -/
theorem test?_testRayOf (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) {i : Nat}
    (r : IndexedRay Φ i) : p.TestRayOf r.value := by
  obtain ⟨-, atoms, hatoms, hΦ⟩ := test?_stars h
  subst hΦ
  obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray r
  rw [hk]
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
  simp only [List.mem_append, hcut, List.map_nil, List.not_mem_nil, or_false] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · obtain ⟨v, -, hvs⟩ := List.exists_of_mapM_eq_some hatoms s hs
    unfold atomTestStar? at hvs
    cases ha : p.address? v with
    | none => simp [ha] at hvs
    | some cπ =>
        obtain ⟨c, π⟩ := cπ
        have hs' : binaryStar (colouredWith .t false (located c (pathTerm π)))
            (colouredWith .c true (located v gX)) = s := by simpa [ha] using hvs
        subst hs'
        change p.TestRayOf (if k.val = 0 then _ else _)
        split
        · exact .inl ⟨c, π, rfl⟩
        · exact testRayOf_c (live_of_address hwf ha)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    have hlive := hlinks l (List.mem_append_left _ hl)
    change p.TestRayOf (if k.val = 0 then _ else if k.val = 1 then _ else _)
    split
    · exact testRayOf_c hlive.2.1
    · split
      · exact testRayOf_c hlive.2.2
      · exact testRayOf_c hlive.1
  · obtain ⟨⟨l, c⟩, hlc, hs⟩ := List.mem_flatMap.mp hs
    have hl := List.of_mem_zip hlc |>.1
    have hlive := hlinks l (List.mem_append_right _ hl)
    unfold parTestStars at hs
    cases c
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · change p.TestRayOf (if k.val = 0 then _ else _)
        split
        · exact testRayOf_c hlive.2.1
        · exact testRayOf_c hlive.1
      · exact testRayOf_c hlive.2.2
    · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact testRayOf_c hlive.2.1
      · change p.TestRayOf (if k.val = 0 then _ else _)
        split
        · exact testRayOf_c hlive.2.2
        · exact testRayOf_c hlive.1
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    have hlive : v ∈ p.live := (List.mem_filter.mp hv).1
    change p.TestRayOf (if k.val = 0 then _ else _)
    split
    · exact testRayOf_c hlive
    · exact .inr (.inr ⟨v, hlive, rfl⟩)

/-- These rays are #198's test rays. -/
theorem TestRayOf.testRay {r : Term signature} (h : p.TestRayOf r) : TestRay r := by
  rcases h with ⟨c, π, rfl⟩ | ⟨b, v, -, rfl⟩ | ⟨v, -, rfl⟩
  · exact Or.inl ⟨_, plainTerm_located c (plainTerm_pathTerm π), rfl⟩
  · exact Or.inr (Or.inl ⟨b, _, plainTerm_located v plainTerm_gX, rfl⟩)
  · exact Or.inr (Or.inr (plainTerm_located v plainTerm_X))

/-- **What the renaming does to a test's rays**: a `t`-ray is kept, and a `c`-ray or a root
is moved to its position's name. -/
theorem TestRayOf.rename (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r : Term signature}
    (h : p.TestRayOf r) :
    ((∃ (c : Fin n) (π : List Branch), r = colouredWith .t false (located c (pathTerm π))) ∧
        testRename (testRenaming hwf hcf) r = r) ∨
      (∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r = coloured b (located v gX) ∧
        testRename (testRenaming hwf hcf) r = coloured b (vertexTerm (p.nameOf v) gX)) ∨
      ∃ v : Fin n, v ∈ p.live ∧ r = located v X ∧
        testRename (testRenaming hwf hcf) r = vertexTerm (p.nameOf v) X := by
  rcases h with ⟨c, π, rfl⟩ | ⟨b, v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact .inl ⟨⟨c, π, rfl⟩, testRename_t _ _ _⟩
  · exact .inr (.inl ⟨b, v, hv, rfl,
      testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv) b gX⟩)
  · exact .inr (.inr ⟨v, hv, rfl, testRename_located hwf hcf hv (name?_isSome hwf hty hv) X⟩)

/-- The renamed rays are test rays too. -/
theorem TestRayOf.testRay_rename (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r : Term signature}
    (h : p.TestRayOf r) : TestRay (testRename (testRenaming hwf hcf) r) := by
  rcases h.rename hwf hcf hty with ⟨-, he⟩ | ⟨b, v, -, -, he⟩ | ⟨v, -, -, he⟩
  · rw [he]
    exact h.testRay
  · rw [he]
    exact Or.inr (Or.inl ⟨b, _, PlainTerm.app _ _ fun _ => plainTerm_gX, rfl⟩)
  · rw [he]
    exact Or.inr (Or.inr (PlainTerm.app _ _ fun _ => plainTerm_X))

end ProofStructure

/-- The symbol under the head of a term, when the head has an argument. -/
private def innerSym : Term signature → Nat
  | .var _ => 0
  | .app h args =>
      if hpos : 0 < h.arity then
        match args ⟨0, hpos⟩ with
        | .var _ => 0
        | .app h' _ => h'.underlying
      else 0

/-- **`±c.f(g·X)` and `∓c.f(g·X)` are dual for `{±c}`**, for a unary plain symbol `f`. -/
theorem dual_unary_c (b : Bool) (f : Nat) :
    Dual selectC (coloured b (unaryApp f gX)) (coloured (!b) (unaryApp f gX)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun _ => X, ?_⟩
  show coloured b (unaryApp f (Term.subst (fun _ => X) (Term.rename (fun x => 2 * x) gX))) =
    coloured (!!b) (unaryApp f (Term.subst (fun _ => X)
      (Term.opposite (Term.rename (fun x => 2 * x + 1) gX))))
  rw [Bool.not_not, PlainTerm.opposite_eq (PlainTerm.rename _ plainTerm_gX),
    Term.subst_rename, Term.subst_rename]

/-- **Two such rays dual for `{±c}` have opposite signs and one symbol.** -/
theorem eq_of_dual_unary_c {b b' : Bool} {f f' : Nat}
    (h : Dual selectC (coloured b (unaryApp f gX)) (coloured b' (unaryApp f' gX))) :
    b' = !b ∧ f' = f := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hf := congrArg innerSym hθ
  change f = f' at hf
  change Term.app (.colour b Colour.c.symbol Colour.c.colourable) _ =
    Term.app (.colour (!b') Colour.c.symbol Colour.c.colourable) _ at hθ
  injection hθ with hhead
  injection hhead with hb
  refine ⟨?_, hf.symm⟩
  cases b <;> cases b' <;> simp_all

/-- A `t`-ray or a plain ray has no colour in `{±c}`. -/
private theorem not_selectC_of_t {a : Term signature} (ha : PlainTerm a) :
    ¬ HasSelectedColour selectC (colouredWith .t false a) := by
  rintro (hc | ⟨_, hi⟩)
  · change Colour.t.symbol = Colour.c.symbol at hc
    exact absurd hc (by decide)
  · exact PlainTerm.not_hasSelectedColour ha hi

namespace ProofStructure

variable {p : ProofStructure n}

/-- A ray of a test that is not a `c`-ray, and its renaming, have no colour in `{±c}`. -/
private theorem TestRayOf.not_selectC (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r : Term signature}
    (h : p.TestRayOf r) (hnc : ¬ ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r = coloured b (located v gX)) :
    ¬ HasSelectedColour selectC r ∧ ¬ HasSelectedColour selectC (testRename (testRenaming hwf hcf) r) := by
  rcases h.rename hwf hcf hty with ⟨⟨c, π, rfl⟩, he⟩ | ⟨b, v, hv, hr, -⟩ | ⟨v, -, rfl, he⟩
  · rw [he]
    exact ⟨not_selectC_of_t (plainTerm_located c (plainTerm_pathTerm π)),
      not_selectC_of_t (plainTerm_located c (plainTerm_pathTerm π))⟩
  · exact absurd ⟨b, v, hv, hr⟩ hnc
  · rw [he]
    exact ⟨PlainTerm.not_hasSelectedColour (plainTerm_located v plainTerm_X),
      PlainTerm.not_hasSelectedColour (PlainTerm.app _ _ fun _ => plainTerm_X)⟩

/-- **Two rays of a test are dual for `{±c}` exactly when their renamings are**: `c`-rays at
positions `v`, `v′` link when `v = v′` and the signs are opposite, and so do their renamings,
as names are injective; no other ray links. -/
theorem TestRayOf.dual_rename_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r s : Term signature}
    (hr : p.TestRayOf r) (hs : p.TestRayOf s) :
    Dual selectC (testRename (testRenaming hwf hcf) r) (testRename (testRenaming hwf hcf) s) ↔
      Dual selectC r s := by
  by_cases hrc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r = coloured b (located v gX)
  · by_cases hsc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ s = coloured b (located v gX)
    · obtain ⟨b, v, hv, rfl⟩ := hrc
      obtain ⟨b', v', hv', rfl⟩ := hsc
      have hn := name?_isSome hwf hty hv
      have hn' := name?_isSome hwf hty hv'
      rw [testRename_cLocated hwf hcf hv hn, testRename_cLocated hwf hcf hv' hn',
        vertexTerm_eq_unaryApp, vertexTerm_eq_unaryApp, located_eq_unaryApp, located_eq_unaryApp]
      constructor
      · intro h
        obtain ⟨hb, hf⟩ := eq_of_dual_unary_c h
        have hvv : v' = v := eq_of_nameOf_eq hwf hcf hv' hv hn' hn
          (SequentVertex.code_injective (sequentSymbol_injective hf))
        subst hb hvv
        exact dual_unary_c b _
      · intro h
        obtain ⟨hb, hf⟩ := eq_of_dual_unary_c h
        have hvv : v' = v := Fin.ext (positionSymbol_injective hf)
        subst hb hvv
        exact dual_unary_c b _
    · have hns := hs.not_selectC hwf hcf hty hsc
      exact ⟨fun h => absurd h.2.1 hns.2, fun h => absurd h.2.1 hns.1⟩
  · have hnr := hr.not_selectC hwf hcf hty hrc
    exact ⟨fun h => absurd h.1 hnr.2, fun h => absurd h.1 hnr.1⟩

/-- **And for all colours**: inside a test nothing links for `t`. -/
theorem TestRayOf.dual_rename_iff_selectCT (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r s : Term signature}
    (hr : p.TestRayOf r) (hs : p.TestRayOf s) :
    Dual selectCT (testRename (testRenaming hwf hcf) r) (testRename (testRenaming hwf hcf) s) ↔
      Dual selectCT r s :=
  ⟨fun h => Dual.mono (fun _ _ h => Or.inl h) ((hr.dual_rename_iff hwf hcf hty hs).mp
      (TestRay.dual_selectC (hr.testRay_rename hwf hcf hty) (hs.testRay_rename hwf hcf hty) h)),
    fun h => Dual.mono (fun _ _ h => Or.inl h) ((hr.dual_rename_iff hwf hcf hty hs).mpr
      (TestRay.dual_selectC hr.testRay hs.testRay h))⟩

end ProofStructure

/-- **Two `c`-rays on one unary symbol keep their link's solutions when that symbol is
renamed**: both equations say `g·X` at one vertex is `g·X` at the other. -/
theorem sameLinkSolutions_cRays (b b' c c' : Bool) {f f' : Nat} (hf : signature.arity f = 1)
    (hf' : signature.arity f' = 1) :
    SameLinkSolutions (coloured b (unaryApp f gX)) (coloured b' (unaryApp f gX))
      (coloured c (unaryApp f' gX)) (coloured c' (unaryApp f' gX)) := by
  intro V v w θ
  have key : ∀ (g : Nat), signature.arity g = 1 → ∀ (d d' : Bool),
      ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (Term.underlying (coloured d (unaryApp g gX))),
        ScopedTerm.fromTerm w (Term.underlying (coloured d' (unaryApp g gX)))⟩ ↔
      ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v gX, ScopedTerm.fromTerm w gX⟩ := by
    intro g hg d d'
    show ScopedEquation.Satisfied θ
        ⟨.app (.plain Colour.c.symbol) (fun _ => .app (.plain g)
          (fun _ => ScopedTerm.fromTerm v (Term.underlying gX))),
          .app (.plain Colour.c.symbol) (fun _ => .app (.plain g)
          (fun _ => ScopedTerm.fromTerm w (Term.underlying gX)))⟩ ↔ _
    rw [ScopedEquation.satisfied_app_iff, PlainTerm.underlying_eq plainTerm_gX]
    constructor
    · intro H
      have H0 := H ⟨0, by decide⟩
      rw [ScopedEquation.satisfied_app_iff] at H0
      exact H0 ⟨0, by show 0 < signature.arity g; omega⟩
    · intro H _
      rw [ScopedEquation.satisfied_app_iff]
      intro _
      exact H
  exact (key f hf b b').trans (key f' hf' c c').symm

namespace ProofStructure

variable {p : ProofStructure n}

/-- **ES2022 Prop 5.7's conjugation, made precise: a structure's test, renamed, is a
recolouring of it up to `μ`** (#215). Rays at the same positions link alike, as names are
injective; linked `c`-rays keep their equations' solutions; and a ray that links nowhere is a
`t`-ray, kept, or a root, renamed at its head. -/
theorem test?_recolouringUpTo (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    {R : RawConstellation signature} (h : p.test? choices = some R) :
    R.RecolouringUpTo (R.mapRays (testRename (testRenaming hwf hcf))) selectCT selectCT
      (testRenaming hwf hcf) where
  shape := RawConstellation.mapRays_shape _ R
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact ((test?_testRayOf hwf hcf h r).dual_rename_iff_selectCT hwf hcf hty
      (test?_testRayOf hwf hcf h s)).symm
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    have hrt := test?_testRayOf hwf hcf h r
    have hst := test?_testRayOf hwf hcf h s
    have hd' := TestRay.dual_selectC hrt.testRay hst.testRay hd
    by_cases hrc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r.value = coloured b (located v gX)
    · by_cases hsc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ s.value = coloured b (located v gX)
      · obtain ⟨b, v, hv, hrv⟩ := hrc
        obtain ⟨b', v', hv', hsv⟩ := hsc
        rw [hrv, hsv] at hd' ⊢
        rw [located_eq_unaryApp, located_eq_unaryApp] at hd'
        obtain ⟨-, hvv⟩ := eq_of_dual_unary_c hd'
        have hvv' : v' = v := Fin.ext (positionSymbol_injective hvv)
        subst hvv'
        rw [testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv),
          testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv), located_eq_unaryApp,
          vertexTerm_eq_unaryApp]
        exact sameLinkSolutions_cRays b b' b b' (arity_positionSymbol _) (arity_sequentSymbol _)
      · exact absurd hd'.2.1 (hst.not_selectC hwf hcf hty hsc).1
    · exact absurd hd'.1 (hrt.not_selectC hwf hcf hty hrc).1
  unlinkable r r' hr hnot := by
    rw [RawConstellation.mapRays_value r' r hr.symm]
    rcases (test?_testRayOf hwf hcf h r).rename hwf hcf hty with
      ⟨⟨c, π, hrv⟩, he⟩ | ⟨b, v, hv, hrv, -⟩ | ⟨v, hv, hrv, he⟩
    · rw [he, hrv]
      rfl
    · exfalso
      have hsel : HasSelectedColour selectC r.value := by
        rw [hrv]
        exact Or.inl rfl
      obtain ⟨j, s, hd, -⟩ := test?_uniquePartners hwf hcf h r hsel
      exact hnot j s (Dual.mono (fun _ _ h => Or.inl h) hd)
    · rw [hrv]
      rfl
  unlinkable_app r _ := by
    rcases test?_testRayOf hwf hcf h r with ⟨c, π, hrv⟩ | ⟨b, v, -, hrv⟩ | ⟨v, -, hrv⟩ <;>
      exact ⟨_, _, hrv⟩

/-- `mapM` on a list, with each entry's result mapped. -/
private theorem mapM_map_of_forall {α β : Type} {f g : α → Option β} {h : β → β} :
    ∀ {L : List α} {L' : List β}, L.mapM f = some L' → (∀ a ∈ L, (f a).map h = g a) →
      L.mapM g = some (L'.map h)
  | [], L', hf, _ => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hf
      subst hf
      rfl
  | a :: L, L', hf, hg => by
      obtain ⟨b, bs, hb, hbs, rfl⟩ := List.mapM_cons_eq_some.mp hf
      have hga : g a = some (h b) := by
        rw [← hg a (List.mem_cons_self ..), hb]
        rfl
      exact List.mapM_cons_eq_some.mpr ⟨h b, bs.map h, hga,
        mapM_map_of_forall hbs fun a' ha' => hg a' (List.mem_cons_of_mem _ ha'), rfl⟩

/-- **The renamed test is the sequent's test beside the adapters**, up to the order of the
stars: the atoms' stars become the adapters, and the other stars become the sequent's test,
in another order. -/
theorem renamedTest_presentationEquivalent (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) :
    (R.mapRays (testRename (testRenaming hwf hcf))).PresentationEquivalent
      ((sequentTest Γ ϕ).disjointUnion A) := by
  obtain ⟨-, atoms, hatoms, hR'⟩ := test?_stars hR
  subst hR'
  unfold adapters? at hA
  rw [mapM_map_of_forall hatoms fun v _ => atomTestStar?_rename hwf hcf v, Option.map_some,
    Option.some.injEq] at hA
  subst hA
  rw [RawConstellation.mapRays_ofList, sequentTest_eq_flatMap]
  have hstars : (atoms ++ p.tensors.map tensorTestStar ++
      (p.pars.zip (p.switchingOf ϕ)).flatMap (fun lc => parTestStars lc.1 lc.2) ++
      p.conclusions.map conclusionTestStar ++ p.cuts.map cutStar).map
        (RawStar.mapRays (testRename (testRenaming hwf hcf))) =
      atoms.map (RawStar.mapRays (testRename (testRenaming hwf hcf))) ++
        (structurePieces p).flatMap (TestPiece.stars ϕ) := by
    rw [hcf, ← rest_rename hwf hcf hty hΓ ϕ]
    simp only [List.map_nil, List.append_nil, List.map_append, List.append_assoc]
  rw [hstars]
  obtain ⟨e⟩ := RawConstellation.ofList_perm
    (List.Perm.flatMap_right (TestPiece.stars ϕ) (structurePieces_perm hwf hcf hty hΓ))
  exact ⟨(RawConstellation.ofListAppend _ _).trans ((RawConstellation.disjointUnion_comm _ _).trans
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl _)))⟩

/-! ## ES2022 Prop 5.7, up to the renaming of roots -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Prop 5.7, up to the renaming of roots**: for a cut-free well-typed structure,
whose conclusions are labelled by `Γ`, a switching `ϕ` of `ST(⊢ Γ)` and its switching of the
structure's par links, the entries of the execution of `Test(⊢ Γ)^ϕ ⊎ Φ_adapters` are those of
the structure's test `Φ_S^{test(ϕ)}`, renamed by `μ`. The roots `p_v(X)` become `q_{name v}(X)`;
no adapter can bridge them, since they are uncoloured. -/
theorem sequentTest_entries (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧
        UnorderedAlphaStar.mapHeads (testRenaming hwf hcf) t = s := by
  obtain ⟨e⟩ := renamedTest_presentationEquivalent hwf hcf hty hΓ ϕ hR hA
  rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU e]
  exact rayInjectiveExecutionEntries_recolourUpTo hMGU (test?_recolouringUpTo hwf hcf hty hR) s

/-- **So the two executions have finitely many entries together.** -/
theorem sequentTest_finiteEntries_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) :
    FiniteEntries (rayInjectiveExecutionEntries hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) ↔
      FiniteEntries (rayInjectiveExecutionEntries hMGU R selectCT) :=
  finiteEntries_image_iff (UnorderedAlphaStar.mapHeads_injective _)
    (sequentTest_entries hMGU hwf hcf hty hΓ ϕ hR hA)

/-- **And exactly one entry together.** -/
theorem sequentTest_singleEntry_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) :
    SingleEntry (rayInjectiveExecutionEntries hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU R selectCT) :=
  singleEntry_image_iff (UnorderedAlphaStar.mapHeads_injective _)
    (sequentTest_entries hMGU hwf hcf hty hΓ ϕ hR hA)

/-! ## The renamed test meets #195's hypotheses -/

end ProofStructure

/-- A ray of the mapped constellation, with the ray it comes from. -/
theorem RawConstellation.mapRays_ray {f : Term signature → Term signature}
    {Φ : RawConstellation signature} {i : Nat} (r : IndexedRay (Φ.mapRays f) i) :
    ∃ r₀ : IndexedRay Φ i, r₀.index.val = r.index.val ∧ r.value = f r₀.value :=
  ⟨r.across fun j => (RawConstellation.mapRays_shape f Φ j).symm, rfl,
    RawConstellation.mapRays_value r _ rfl⟩

namespace ProofStructure

variable {p : ProofStructure n}

section Hypotheses

variable (hwf : p.WellFormed = true) (hcf : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {choices : List Bool} {R : RawConstellation signature}
  (hR : p.test? choices = some R)

include hwf hcf hty hR in
/-- The renamed test's rays are test rays. -/
theorem renamedTest_testRay {i : Nat}
    (r : IndexedRay (R.mapRays (testRename (testRenaming hwf hcf))) i) : TestRay r.value := by
  obtain ⟨r₀, -, hr⟩ := RawConstellation.mapRays_ray r
  rw [hr]
  exact (test?_testRayOf hwf hcf hR r₀).testRay_rename hwf hcf hty

include hwf hcf hty hR in
/-- **The renamed test is objective.** -/
theorem renamedTest_objective : (R.mapRays (testRename (testRenaming hwf hcf))).Objective :=
  fun r => (renamedTest_testRay hwf hcf hty hR r).objective

include hwf hcf hty hR in
/-- **Inside the renamed test, all colours and `{±c}` give the same links.** -/
theorem renamedTest_sameLinks :
    (R.mapRays (testRename (testRenaming hwf hcf))).SameLinks selectCT selectC :=
  fun r s => ⟨TestRay.dual_selectC (renamedTest_testRay hwf hcf hty hR r)
    (renamedTest_testRay hwf hcf hty hR s), Dual.mono fun _ _ h => Or.inl h⟩

include hwf hcf hty hR in
/-- **The renamed test is renaming-linked for `{±c}`**: two linked rays are
`±c.q_w(g·X)` and `∓c.q_w(g·X)`, with equal colour-erased terms. -/
theorem renamedTest_renamingLinked :
    (R.mapRays (testRename (testRenaming hwf hcf))).RenamingLinked selectC := by
  intro i j s s' hd
  obtain ⟨s₀, -, hs⟩ := RawConstellation.mapRays_ray s
  obtain ⟨s₀', -, hs'⟩ := RawConstellation.mapRays_ray s'
  have h₀ := test?_testRayOf hwf hcf hR s₀
  have h₀' := test?_testRayOf hwf hcf hR s₀'
  rw [hs, hs'] at hd ⊢
  have hd₀ := (h₀.dual_rename_iff hwf hcf hty h₀').mp hd
  by_cases hrc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ s₀.value = coloured b (located v gX)
  · by_cases hsc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ s₀'.value = coloured b (located v gX)
    · obtain ⟨b, v, hv, hrv⟩ := hrc
      obtain ⟨b', v', hv', hsv⟩ := hsc
      rw [hrv, hsv, located_eq_unaryApp, located_eq_unaryApp] at hd₀
      obtain ⟨-, hvv⟩ := eq_of_dual_unary_c hd₀
      have hvv' : v' = v := Fin.ext (positionSymbol_injective hvv)
      subst hvv'
      refine ⟨VariablePermutation.identity, ?_⟩
      rw [hrv, hsv, testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv),
        testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv)]
      exact (Term.rename_id _).symm
    · exact absurd hd₀.2.1 (h₀'.not_selectC hwf hcf hty hsc).1
  · exact absurd hd₀.1 (h₀.not_selectC hwf hcf hty hrc).1

include hwf hcf hty hR in
/-- **Every ray of the renamed test has the one variable `X`.** -/
theorem renamedTest_selectedAtMostOneVariable :
    (R.mapRays (testRename (testRenaming hwf hcf))).SelectedAtMostOneVariable selectT := by
  intro i r _ x y hx hy
  obtain ⟨r₀, -, hr⟩ := RawConstellation.mapRays_ray r
  have honly : OnlyX r.value := by
    rw [hr]
    rcases (test?_testRayOf hwf hcf hR r₀).rename hwf hcf hty with
      ⟨⟨c, π, hrv⟩, he⟩ | ⟨b, v, -, -, he⟩ | ⟨v, -, -, he⟩
    · rw [he, hrv]
      exact onlyX_colouredWith .t false (onlyX_located c (onlyX_pathTerm π))
    · rw [he]
      exact onlyX_colouredWith .c b (onlyX_app fun _ => onlyX_gX)
    · rw [he]
      exact onlyX_app fun _ => onlyX_X
  rw [honly x hx, honly y hy]

include hwf hcf hty hR in
/-- **The renamed test has unique partners for `{±c}`**, as the test has (#203): its links
are the test's, moved to names. -/
theorem renamedTest_uniquePartners :
    (R.mapRays (testRename (testRenaming hwf hcf))).UniquePartners selectC := by
  intro i r hsel
  obtain ⟨r₀, hr₀i, hr⟩ := RawConstellation.mapRays_ray r
  have h₀ := test?_testRayOf hwf hcf hR r₀
  have hsel₀ : HasSelectedColour selectC r₀.value := by
    by_cases hrc : ∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r₀.value = coloured b (located v gX)
    · obtain ⟨b, v, -, hrv⟩ := hrc
      rw [hrv]
      exact Or.inl rfl
    · rw [hr] at hsel
      exact absurd hsel (h₀.not_selectC hwf hcf hty hrc).2
  obtain ⟨j, s₀, hd₀, huniq⟩ := test?_uniquePartners hwf hcf hR r₀ hsel₀
  let s := s₀.across (RawConstellation.mapRays_shape (testRename (testRenaming hwf hcf)) R)
  have hs : s.value = testRename (testRenaming hwf hcf) s₀.value :=
    RawConstellation.mapRays_value s s₀ rfl
  refine ⟨j, s, ?_, fun j' s' hd' => ?_⟩
  · rw [hr, hs]
    exact (h₀.dual_rename_iff hwf hcf hty (test?_testRayOf hwf hcf hR s₀)).mpr hd₀
  · obtain ⟨s₀', hs₀'i, hs'⟩ := RawConstellation.mapRays_ray s'
    rw [hr, hs'] at hd'
    obtain ⟨hj, hidx⟩ := huniq j' s₀'
      ((h₀.dual_rename_iff hwf hcf hty (test?_testRayOf hwf hcf hR s₀')).mp hd')
    exact ⟨hj, hs₀'i.symm.trans hidx⟩

include hwf hcf hty hR in
/-- **The renamed test is normalising for `{±c}`** (H2), by #202. -/
theorem renamedTest_normalising :
    (R.mapRays (testRename (testRenaming hwf hcf))).Normalising selectC := by
  obtain ⟨N, hN⟩ := test?_supportBelow hR
  refine RawConstellation.UniquePartners.normalising (N := N) (fun i hi => hN i ?_)
    (renamedTest_uniquePartners hwf hcf hty hR) (renamedTest_renamingLinked hwf hcf hty hR)
  unfold RawConstellation.mapRays at hi
  cases hRi : R i with
  | none => rw [hRi] at hi; cases hi
  | some _ => rfl

include hwf hcf hty hR in
/-- **H1′ for the renamed test** (#197), with `A = {±t}` and `B = {±c}`, by #199. -/
theorem renamedTest_renamesSelected :
    (R.mapRays (testRename (testRenaming hwf hcf))).RenamesSelected selectT selectC :=
  RawConstellation.RenamingLinked.renamesSelected (renamedTest_renamingLinked hwf hcf hty hR)
    (renamedTest_selectedAtMostOneVariable hwf hcf hty hR)

end Hypotheses

/-! ## Lemma 5.2 in Prop 5.9's instance (i) -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for the renamed test against the vehicle**, as sets: by #195,
as for the structure's test (#201). -/
theorem renamedTest_vehicle_entries (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (R.mapRays (testRename (testRenaming hwf hcf)))
          selectCT).disjointUnion V) selectCT =
      rayInjectiveExecutionEntries hMGU
        ((R.mapRays (testRename (testRenaming hwf hcf))).disjointUnion V) selectCT := by
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  have h195 := rayInjectiveExecutionEntries_expansion_disjointUnion hMGU
    (renamedTest_objective hwf hcf hty hR) (vehicleWith?_objective hV) selectT_opClosed
    selectC_opClosed (fun b f ht hc => selectC_selectT_disjoint b f hc ht)
    (renamedTest_renamesSelected hwf hcf hty hR) (renamedTest_normalising hwf hcf hty hR)
    (testVehicle?_noSelectedRay hV)
  rw [hswap] at h195
  exact (rayInjectiveExecutionEntries_presentationEquiv hMGU
    ((rayInjectiveExecutionRaw_reselect hMGU (renamedTest_sameLinks hwf hcf hty hR)).disjointUnion
      (RawConstellation.PresentationEquiv.refl V))).trans h195

/-- **Lemma 5.2's identity in Prop 5.9's instance (i), as sets**: for a cut-free well-typed
structure with conclusions labelled by `Γ`, a switching `ϕ` of `ST(⊢ Γ)`, the adapters `Φ` and
the vehicle `Ψ = +t.Φ^ax_S`, `Ex(Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊎ Ψ)` and `Ex(Test(⊢ Γ)^ϕ ⊎ Φ ⊎ Ψ)` have the
same entries. -/
theorem sequentTest_vehicle_entries (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT).disjointUnion V)
        selectCT =
      rayInjectiveExecutionEntries hMGU (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V)
        selectCT := by
  obtain ⟨e⟩ := renamedTest_presentationEquivalent hwf hcf hty hΓ ϕ hR hA
  obtain ⟨e'⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT) e
  rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU
      (e'.disjointUnion (RawConstellation.PresentationEquiv.refl V)),
    ← rayInjectiveExecutionEntries_presentationEquiv hMGU
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl V))]
  exact renamedTest_vehicle_entries hMGU hwf hcf hty hR hV

/-- **Lemma 5.2 for `⊥^fin` in Prop 5.9's instance (i), on sets**:
`Test(⊢ Γ)^ϕ ⊎ Φ ⊥^fin Ψ` exactly when `Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊥^fin Ψ`. -/
theorem sequentTest_vehicle_orthogonalFin_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalFin hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalFin hMGU selectCT
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V := by
  unfold OrthogonalFin
  rw [sequentTest_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV]

/-- **Lemma 5.2 for `⊥^1` in Prop 5.9's instance (i), on sets.** -/
theorem sequentTest_vehicle_orthogonalOne_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalOne hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalOne hMGU selectCT
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V := by
  unfold OrthogonalOne
  rw [sequentTest_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV]

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^fin`. -/
theorem vehicle_sequentTest_orthogonalFin_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalFin hMGU selectCT V ((sequentTest Γ ϕ).disjointUnion A) ↔
      OrthogonalFin hMGU selectCT V
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) := by
  rw [orthogonalFin_comm hMGU selectCT V, orthogonalFin_comm hMGU selectCT V]
  exact sequentTest_vehicle_orthogonalFin_iff hMGU hwf hcf hty hΓ ϕ hR hA hV

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^1`. -/
theorem vehicle_sequentTest_orthogonalOne_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalOne hMGU selectCT V ((sequentTest Γ ϕ).disjointUnion A) ↔
      OrthogonalOne hMGU selectCT V
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) := by
  rw [orthogonalOne_comm hMGU selectCT V, orthogonalOne_comm hMGU selectCT V]
  exact sequentTest_vehicle_orthogonalOne_iff hMGU hwf hcf hty hΓ ϕ hR hA hV

/-! ## Beside the vehicle: instance (i) against instance (ii) -/

/-- **A ray of a test or of the vehicle it faces**: a ray of the test, or `+t.a` with `a`
plain. -/
def TestOrVehicleRay (p : ProofStructure n) (r : Term signature) : Prop :=
  p.TestRayOf r ∨ ∃ a, PlainTerm a ∧ r = colouredWith .t true a

/-- A `c`-ray and a `t`-ray of the vehicle are never dual, either way. -/
private theorem not_dual_c_t (S : Bool → Nat → Prop) (b : Bool) (u a : Term signature) :
    ¬ Dual S (coloured b u) (colouredWith .t true a) ∧ ¬ Dual S (colouredWith .t true a) (coloured b u) := by
  constructor
  · rintro ⟨-, -, θ, hθ⟩
    change Term.app (.colour b Colour.c.symbol Colour.c.colourable) _ =
      Term.app (.colour (!true) Colour.t.symbol Colour.t.colourable) _ at hθ
    injection hθ with hh
    injection hh with _ hc
    exact absurd hc (by decide)
  · rintro ⟨-, -, θ, hθ⟩
    change Term.app (.colour true Colour.t.symbol Colour.t.colourable) _ =
      Term.app (.colour (!b) Colour.c.symbol Colour.c.colourable) _ at hθ
    injection hθ with hh
    injection hh with _ hc
    exact absurd hc (by decide)

/-- A plain ray is dual to nothing, for any selection. -/
private theorem not_dual_plain_left {S : Bool → Nat → Prop} {r s : Term signature}
    (hr : PlainTerm r) : ¬ Dual S r s :=
  fun h => PlainTerm.not_hasSelectedColour hr h.1

private theorem not_dual_plain_right {S : Bool → Nat → Prop} {r s : Term signature}
    (hs : PlainTerm s) : ¬ Dual S r s :=
  fun h => PlainTerm.not_hasSelectedColour hs h.2.1

/-- **What links in a test beside its vehicle, for all colours**: two `c`-rays of the test at
one position with opposite signs, or two rays that the renaming keeps. -/
theorem TestOrVehicleRay.dual_cases (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r s : Term signature}
    (hr : p.TestOrVehicleRay r) (hs : p.TestOrVehicleRay s) (hd : Dual selectCT r s) :
    (∃ (b : Bool) (v : Fin n), v ∈ p.live ∧ r = coloured b (located v gX) ∧
        s = coloured (!b) (located v gX)) ∨
      (testRename (testRenaming hwf hcf) r = r ∧ testRename (testRenaming hwf hcf) s = s) := by
  rcases hr with hrt | ⟨a, ha, rfl⟩
  · rcases hs with hst | ⟨a', ha', rfl⟩
    · have hd' := TestRay.dual_selectC hrt.testRay hst.testRay hd
      rcases hrt.rename hwf hcf hty with ⟨⟨c, π, rfl⟩, he⟩ | ⟨b, v, hv, rfl, -⟩ | ⟨v, -, rfl, -⟩
      · exact absurd hd'.1 (not_selectC_of_t (plainTerm_located c (plainTerm_pathTerm π)))
      · rcases hst.rename hwf hcf hty with ⟨⟨c', π', rfl⟩, -⟩ | ⟨b', v', -, rfl, -⟩ |
          ⟨v', -, rfl, -⟩
        · exact absurd hd'.2.1 (not_selectC_of_t (plainTerm_located c' (plainTerm_pathTerm π')))
        · rw [located_eq_unaryApp, located_eq_unaryApp] at hd'
          obtain ⟨hb, hvv⟩ := eq_of_dual_unary_c hd'
          have hvv' : v' = v := Fin.ext (positionSymbol_injective hvv)
          subst hb hvv'
          exact .inl ⟨b, _, hv, rfl, rfl⟩
        · exact absurd hd (not_dual_plain_right (plainTerm_located v' plainTerm_X))
      · exact absurd hd (not_dual_plain_left (plainTerm_located v plainTerm_X))
    · rcases hrt.rename hwf hcf hty with ⟨-, he⟩ | ⟨b, v, -, rfl, -⟩ | ⟨v, -, rfl, -⟩
      · exact .inr ⟨he, testRename_t _ _ _⟩
      · exact absurd hd (not_dual_c_t _ b _ a').1
      · exact absurd hd (not_dual_plain_left (plainTerm_located v plainTerm_X))
  · rcases hs with hst | ⟨a', -, rfl⟩
    · rcases hst.rename hwf hcf hty with ⟨-, he⟩ | ⟨b, v, -, rfl, -⟩ | ⟨v, -, rfl, -⟩
      · exact .inr ⟨testRename_t _ _ _, he⟩
      · exact absurd hd (not_dual_c_t _ b _ a).2
      · exact absurd hd (not_dual_plain_right (plainTerm_located v plainTerm_X))
    · exact .inr ⟨testRename_t _ _ _, testRename_t _ _ _⟩

/-- **Rays of a test beside its vehicle are dual exactly when their renamings are.** -/
theorem TestOrVehicleRay.dual_rename_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {r s : Term signature}
    (hr : p.TestOrVehicleRay r) (hs : p.TestOrVehicleRay s) :
    Dual selectCT (testRename (testRenaming hwf hcf) r) (testRename (testRenaming hwf hcf) s) ↔
      Dual selectCT r s := by
  rcases hr with hrt | ⟨a, ha, rfl⟩
  · rcases hs with hst | ⟨a', ha', rfl⟩
    · exact hrt.dual_rename_iff_selectCT hwf hcf hty hst
    · rw [testRename_t]
      rcases hrt.rename hwf hcf hty with ⟨-, he⟩ | ⟨b, v, -, rfl, he⟩ | ⟨v, -, rfl, he⟩
      · rw [he]
      · rw [he]
        exact ⟨fun h => absurd h (not_dual_c_t _ b _ a').1,
          fun h => absurd h (not_dual_c_t _ b _ a').1⟩
      · rw [he]
        exact ⟨fun h => absurd h (not_dual_plain_left (PlainTerm.app _ _ fun _ => plainTerm_X)),
          fun h => absurd h (not_dual_plain_left (plainTerm_located v plainTerm_X))⟩
  · rw [testRename_t]
    rcases hs with hst | ⟨a', -, rfl⟩
    · rcases hst.rename hwf hcf hty with ⟨-, he⟩ | ⟨b, v, -, rfl, he⟩ | ⟨v, -, rfl, he⟩
      · rw [he]
      · rw [he]
        exact ⟨fun h => absurd h (not_dual_c_t _ b _ a).2,
          fun h => absurd h (not_dual_c_t _ b _ a).2⟩
      · rw [he]
        exact ⟨fun h => absurd h (not_dual_plain_right (PlainTerm.app _ _ fun _ => plainTerm_X)),
          fun h => absurd h (not_dual_plain_right (plainTerm_located v plainTerm_X))⟩
    · rw [testRename_t]

/-- **Every ray of a test beside its vehicle is one of these.** -/
theorem testVehicle_testOrVehicleRay (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (R.disjointUnion V) k) :
    p.TestOrVehicleRay r.value := by
  rcases IndexedRay.disjointUnion_cases r with ⟨r₀, hr₀⟩ | ⟨r₀, hr₀⟩
  · rw [← hr₀]
    exact .inl (test?_testRayOf hwf hcf hR r₀)
  · rw [← hr₀]
    exact .inr (vehicleWith?_rays hV r₀)

/-- **The structure's test beside the vehicle, renamed, is a recolouring of it up to `μ`**:
the vehicle's rays and the test's `t`-rays are kept, and they are what links across. -/
theorem testVehicle_recolouringUpTo (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).RecolouringUpTo
      ((R.disjointUnion V).mapRays (testRename (testRenaming hwf hcf))) selectCT selectCT
      (testRenaming hwf hcf) where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact ((testVehicle_testOrVehicleRay hwf hcf hR hV r).dual_rename_iff hwf hcf hty
      (testVehicle_testOrVehicleRay hwf hcf hR hV s)).symm
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    rcases (testVehicle_testOrVehicleRay hwf hcf hR hV r).dual_cases hwf hcf hty
      (testVehicle_testOrVehicleRay hwf hcf hR hV s) hd with ⟨b, v, hv, hrv, hsv⟩ | ⟨he, he'⟩
    · rw [hrv, hsv, testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv),
        testRename_cLocated hwf hcf hv (name?_isSome hwf hty hv), located_eq_unaryApp,
        vertexTerm_eq_unaryApp]
      exact sameLinkSolutions_cRays b (!b) b (!b) (arity_positionSymbol _) (arity_sequentSymbol _)
    · rw [he, he']
      exact SameLinkSolutions.of_underlying rfl rfl
  unlinkable r r' hr hnot := by
    rw [RawConstellation.mapRays_value r' r hr.symm]
    rcases IndexedRay.disjointUnion_cases r with ⟨r₀, hr₀⟩ | ⟨r₀, hr₀⟩
    · rw [← hr₀]
      rcases (test?_testRayOf hwf hcf hR r₀).rename hwf hcf hty with
        ⟨⟨c, π, hrv⟩, he⟩ | ⟨b, v, hv, hrv, -⟩ | ⟨v, hv, hrv, he⟩
      · rw [he, hrv]
        rfl
      · exfalso
        have hsel : HasSelectedColour selectC r₀.value := by
          rw [hrv]
          exact Or.inl rfl
        obtain ⟨j, s₀, hd, -⟩ := test?_uniquePartners hwf hcf hR r₀ hsel
        refine hnot (2 * j) (s₀.inLeft V) ?_
        rw [← hr₀]
        exact Dual.mono (fun _ _ h => Or.inl h) hd
      · rw [hrv]
        rfl
    · rw [← hr₀]
      obtain ⟨a, -, ha⟩ := vehicleWith?_rays hV r₀
      rw [ha, testRename_t]
      rfl
  unlinkable_app r _ := by
    rcases testVehicle_testOrVehicleRay hwf hcf hR hV r with hrt | ⟨a, -, ha⟩
    · rcases hrt with ⟨c, π, hrv⟩ | ⟨b, v, -, hrv⟩ | ⟨v, -, hrv⟩ <;> exact ⟨_, _, hrv⟩
    · exact ⟨_, _, ha⟩

/-- **The renaming keeps the vehicle**: its rays are `t`-rays. -/
theorem testVehicle_mapRays (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {R V : RawConstellation signature} (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).mapRays (testRename (testRenaming hwf hcf)) =
      (R.mapRays (testRename (testRenaming hwf hcf))).disjointUnion V := by
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_eq_self (Φ := V)
    fun r => by
      obtain ⟨a, -, ha⟩ := vehicleWith?_rays hV r
      rw [ha, testRename_t]]

/-- **Beside the vehicle, the sequent's test with its adapters executes as the structure's
test does, up to `μ`**: the entries of `Ex(Test(⊢ Γ)^ϕ ⊎ Φ ⊎ Ψ)` are those of
`Ex(Φ_S^{test(ϕ)} ⊎ Ψ)`, renamed. -/
theorem sequentTest_test_vehicle_entries (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V)
        selectCT s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT t ∧
        UnorderedAlphaStar.mapHeads (testRenaming hwf hcf) t = s := by
  obtain ⟨e⟩ := renamedTest_presentationEquivalent hwf hcf hty hΓ ϕ hR hA
  rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl V)), ← testVehicle_mapRays hwf hcf hV]
  exact rayInjectiveExecutionEntries_recolourUpTo hMGU
    (testVehicle_recolouringUpTo hwf hcf hty hR hV) s

/-- **So the sequent's test with its adapters is `⊥^fin` to the vehicle exactly when the
structure's test is**: Prop 5.9's passage from instance (ii) to instance (i), through
Prop 5.7. -/
theorem sequentTest_test_orthogonalFin_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalFin hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalFin hMGU selectCT R V :=
  finiteEntries_image_iff (UnorderedAlphaStar.mapHeads_injective _)
    (sequentTest_test_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV)

/-- **And `⊥^1` to the vehicle exactly when the structure's test is.** -/
theorem sequentTest_test_orthogonalOne_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalOne hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalOne hMGU selectCT R V :=
  singleEntry_image_iff (UnorderedAlphaStar.mapHeads_injective _)
    (sequentTest_test_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV)

end ProofStructure

end TranscendentalSyntax.MLL
