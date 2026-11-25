import TranscendentalSyntax.DependencyContractionLift
import TranscendentalSyntax.LocatedOneClassSoundness
import TranscendentalSyntax.LocatedSwitchingBridge

/-!
# Orthogonality of partial partitions, and the partition theorem for MLL formulas

Partial partitions of the leaf sites of MLL formulas (the address sites of their atoms,
`formulaSites`), their orthogonality, the witness partitions `W(C)` of a formula, and the
partition theorem (`partition_tree`). Syntax and combinatorics only: no execution, behaviour,
orthogonality of constellations or basis. Acyclicity is the library's `DependencyAcyclic`, read on
a constellation built from the two partitions, so that the library's contraction lemmas apply.

- **Partial partitions** (`Part`, `IsPart`). A partition is its block relation, a symmetric and
  transitive relation on `StableSite`; its domain is the sites `x` with `P x x`, which may be any
  set of sites, the empty one included. Blocks are non-empty by construction. The one block `{ℓ}`
  is `single`, the union of partitions on apart domains `union`, and `fuse` fuses one block of
  each of two partitions.
- **The bipartite incidence multigraph `G(P, Q)`** is the dependency graph of the incidence
  constellation `incidence N P Q`: one star per block, indexed by the key of a canonical member of
  the block (`canon`, `blockIndex`, chosen by Hilbert's `ε` from the block alone), with the ray
  `+ℓ(X)` at the position `ℓ.key` for each site `ℓ` of a block of `P`, `−ℓ(X)` for `Q`, and padding
  at the other positions below `N`. Its links are the sites in both domains, each between its two
  blocks, parallel links kept (`incidence_dual`). A site in one domain only is a ray with no
  partner.
- **Orthogonality** (`Tree N P Q`): `G(P, Q)` is acyclic (`Forest`: `DependencyAcyclic`, no closed
  non-backtracking walk of positive length, so a double link is a cycle), connected (`Connected`:
  any two sites of the domains are joined through blocks, `BlockPath`), and has a vertex. The
  orthogonal of a family `𝒮` of partitions is `Orth N 𝒮`: the `P` with `Tree N W P` for every
  `W ∈ 𝒮`. Orthogonality is symmetric (`Tree.symm`).
- **The witness partitions `W(C)`** (`Wit C w`): one block at a literal, the union at `⊗`, and at
  `⅋` the fusion of the block of any site of one side with the block of any site of the other.

**The partition theorem** (`partition_tree`). For every MLL formula `C` at the address `w`, with
`N` bounding the keys of its sites (`keys_bounded` gives one), every `P ∈ W(C)^⊥` and
`Q ∈ W(C^⊥)^⊥` whose domains lie in the sites of `C`, not both empty, are orthogonal. By induction
on `C` (`partitionTheorem_all`):
- **lemma 1, literals** (`partitionTheorem_literal`): any two partitions of one site, not both
  empty, are orthogonal, with no hypothesis of orthogonality;
- **lemma 2, the tests of `A ⅋ B` split by sides** (`par_orth_split`): a block of
  `P ∈ W(A ⅋ B)^⊥` meeting both sides would meet a fused block twice, a double link (`par_split`,
  `no_double`), and each side of `P` is orthogonal to the witness partitions of its side (`glue`,
  from lemma 3 and `comp_fuse`);
- **lemma 3, composition** (`tree_compose`, `tree_of_compose`): with `X` on a set of sites `L₁`
  and `Y` off it, `G(Q, X ∪ Y)` is a tree exactly when `H(Q, Y) = G(Q, Y)` is a forest, the
  contraction `Q ∘ Y` (`comp`, a block for each component of `H(Q, Y)`) has no empty block
  (`NoEmpty`), and `G(Q ∘ Y, X)` is a tree. Acyclicity goes both ways through the library's
  contraction of tree components (`compContraction`, `Contraction.dependencyAcyclic`,
  `Contraction.dependencyAcyclic_of_lifts`); connectivity is argued on sites
  (`connected_compose`, `connected_of_compose`, `noEmpty_of_connected`);
- **the `⅋` step** (`partitionTheorem_par`), from lemmas 2 and 3 and the statements for `A` and
  `B`, and **the `⊗` step** as the `⅋` step of the duals (`partitionTheorem_dual`).

**Sources.** Orthogonality of partitions, where two partitions of one set are orthogonal when
their bipartite incidence multigraph is connected and acyclic, is Danos and Regnier's (*The
structure of multiplicatives*, Arch. Math. Logic 28, 1989), as presented by Acclavio and Maieli
(*Generalized connectives for multiplicative linear logic*, CSL 2020, LIPIcs, 6:1–6:16,
doi 10.4230/LIPIcs.CSL.2020.6); the Danos–Regnier paper itself has not been read for this module.
Acclavio–Maieli define orthogonality (Def 2), types (Def 4), the organisation of a rule (Def 24),
the pretype (Def 35) and the organisation of a formula, over all its derivations from the premise
sequents (Def 37). They prove `O(F) = ⌊P•⌋^⊥` (Prop 46) and that `O_C` is a type (Cor 48), and cite
Maieli (APAL 2019), not read for this module either, for `O_C = O_{C^⊥}^⊥`.

**What is classical, and what is new.** On total partitions, with both domains all the sites of
`C`, `partition_tree` amounts to the orthogonality of the organisations of `C^⊥` and `C`, which is
classical. Indeed, given that `W(C)` and `O_C` have the same orthogonal (below; not proved here),
`O_C = O_{C^⊥}^⊥` gives `W(C)^⊥ = O_C^⊥ = O_{C^⊥}` and `W(C^⊥)^⊥ = O_{C^⊥}^⊥ = O_C`. New here:
the extension to partial partitions (domains inside the sites of `C`, possibly different and
possibly empty, but not both empty), the derivation-indexed form (`DerivationPartitions`,
`links_tree`), and the Lean proofs. The proof arose in #58's C3 (V0) experiment.

**The witness partitions are not all the organisations.** Every witness partition is an
organisation of `C` (by hand), but from four leaves on not every organisation is a witness
partition: in `(a₀ ⅋ a₁) ⅋ (a₂ ⊗ a₃)`, the organisation `⟨[0,2],[1,3]⟩` is not one
(`PartitionOrthogonalityExamples.cross_not_wit`, in `Calibration`, proves that half). The two
families have the same orthogonal: this was checked by computation for every formula with at most
six leaves and argued by hand, outside the library, and is not proved here. The theorem is stated
for `W(C)`, the smaller family, so that its hypotheses `P ∈ W(C)^⊥` and `Q ∈ W(C^⊥)^⊥` ask the
least.

**Scope and what is not proved.**
- `N` bounds the keys of the sites, so that every site has its position in the stars. It is an
  encoding parameter: `keys_bounded` gives one for every formula.
- `Forest` is the library's acyclicity of the incidence constellation. That `Tree` agrees with
  "connected, with no cycle" in the usual sense for every finite multigraph is not formalised.
  One direction is formalised, under hypotheses, in `PartitionTreeGraph`:
  `Tree.isTree_kernelGraph` proves `Tree N P Q → (kernelGraph L f g).IsTree`, a tree of
  `LocallyColouredGraphs` (an edge, no cycle, connected), when `P` and `Q` are the kernels of
  namings `f` and `g` on the sites of a list `L` without repetition, so with that common domain,
  and `N` bounds the keys of those sites. The converse is not formalised, and neither is the
  unrestricted case of partial partitions with different domains.
- `N` must bound the keys: below them a ray has no position and its link is lost
  (`PartitionOrthogonalityExamples.double_tree_below_keys`).
- Lemma 2 is proved in the direction used: `W(A ⅋ B)^⊥` is contained in the unions of a partition
  in `W(A)^⊥` and one in `W(B)^⊥`. The converse is not formalised.
- The count `#links = #stars − 1` of a tree is in `PartitionTreeCount` (`tree_count`), for
  partitions of sites whose keys are below `N`.
-/

namespace TranscendentalSyntax.MLL.SitePartition

open SourceStellar

/-! ## A. Partial partitions of sites -/

section Parts

/-- **A partial partition of the sites**, by its block relation: `P x y` when `x` and `y` lie in
one block. Its domain is the sites `x` with `P x x`. -/
abbrev Part : Type := StableSite → StableSite → Prop

/-- **The block relation is symmetric and transitive.** -/
structure IsPart (P : Part) : Prop where
  symm : ∀ {x y : StableSite}, P x y → P y x
  trans : ∀ {x y z : StableSite}, P x y → P y z → P x z

theorem IsPart.left {P : Part} (hP : IsPart P) {x y : StableSite} (h : P x y) : P x x :=
  hP.trans h (hP.symm h)

theorem IsPart.right {P : Part} (hP : IsPart P) {x y : StableSite} (h : P x y) : P y y :=
  hP.trans (hP.symm h) h

/-- **Two partitions on apart domains.** -/
def DomApart (P Q : Part) : Prop := ∀ x : StableSite, P x x → Q x x → False

/-- **The one block `{ℓ}`.** -/
def single (ℓ : StableSite) : Part := fun x y => x = ℓ ∧ y = ℓ

/-- **The union of two partitions.** -/
def union (P Q : Part) : Part := fun x y => P x y ∨ Q x y

/-- **The fusion of `P`'s block of `a` with `Q`'s block of `b`**, the other blocks kept. -/
def fuse (P Q : Part) (a b : StableSite) : Part :=
  fun x y => P x y ∨ Q x y ∨ (P x a ∧ Q y b) ∨ (Q x b ∧ P y a)

theorem isPart_single (ℓ : StableSite) : IsPart (single ℓ) :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩, fun ⟨h₁, _⟩ ⟨_, h₂⟩ => ⟨h₁, h₂⟩⟩

theorem isPart_union {P Q : Part} (hP : IsPart P) (hQ : IsPart Q) (hPQ : DomApart P Q) :
    IsPart (union P Q) := by
  refine ⟨fun h => h.elim (fun h => .inl (hP.symm h)) (fun h => .inr (hQ.symm h)), ?_⟩
  rintro x y z (h | h) (h' | h')
  · exact .inl (hP.trans h h')
  · exact (hPQ y (hP.right h) (hQ.left h')).elim
  · exact (hPQ y (hP.left h') (hQ.right h)).elim
  · exact .inr (hQ.trans h h')

theorem isPart_fuse {P Q : Part} (hP : IsPart P) (hQ : IsPart Q) (hPQ : DomApart P Q)
    (a b : StableSite) : IsPart (fuse P Q a b) := by
  refine ⟨?_, ?_⟩
  · rintro x y (h | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact .inl (hP.symm h)
    · exact .inr (.inl (hQ.symm h))
    · exact .inr (.inr (.inr ⟨h₂, h₁⟩))
    · exact .inr (.inr (.inl ⟨h₂, h₁⟩))
  · have nPQ : ∀ {u v w : StableSite}, P u v → Q v w → False := fun h h' =>
      hPQ _ (hP.right h) (hQ.left h')
    have nQP : ∀ {u v w : StableSite}, Q u v → P v w → False := fun h h' =>
      hPQ _ (hP.left h') (hQ.right h)
    rintro x y z (h | h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (h' | h' | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩)
    · exact .inl (hP.trans h h')
    · exact (nPQ h h').elim
    · exact .inr (.inr (.inl ⟨hP.trans h h₁', h₂'⟩))
    · exact (nPQ h h₁').elim
    · exact (nQP h h').elim
    · exact .inr (.inl (hQ.trans h h'))
    · exact (nQP h h₁').elim
    · exact .inr (.inr (.inr ⟨hQ.trans h h₁', h₂'⟩))
    · exact (nQP (hQ.symm h₂) h').elim
    · exact .inr (.inr (.inl ⟨h₁, hQ.trans (hQ.symm h') h₂⟩))
    · exact (nQP (hQ.symm h₂) h₁').elim
    · exact .inl (hP.trans h₁ (hP.symm h₂'))
    · exact .inr (.inr (.inr ⟨h₁, hP.trans (hP.symm h') h₂⟩))
    · exact (nPQ (hP.symm h₂) h').elim
    · exact .inr (.inl (hQ.trans h₁ (hQ.symm h₂')))
    · exact (nPQ (hP.symm h₂) h₁').elim

end Parts

/-! ## B. Canonical representatives -/

section Canon

instance : Nonempty StableSite := ⟨.address (0, [])⟩

/-- **The site with key `i`**, if there is one (`StableSite.key` is injective). -/
noncomputable def siteOf (i : Nat) : StableSite := Classical.epsilon fun ℓ : StableSite => ℓ.key = i

theorem siteOf_key (ℓ : StableSite) : siteOf ℓ.key = ℓ :=
  StableSite.key_injective (Classical.epsilon_spec (p := fun x : StableSite => x.key = ℓ.key)
    ⟨ℓ, rfl⟩)

/-- **The canonical member of `ℓ`'s block**, chosen from the block alone. -/
noncomputable def canon (P : Part) (ℓ : StableSite) : StableSite := Classical.epsilon fun x => P x ℓ

/-- **The index of `ℓ`'s block**: the key of its canonical member. -/
noncomputable def blockIndex (P : Part) (ℓ : StableSite) : Nat := (canon P ℓ).key

theorem canon_spec {P : Part} {ℓ : StableSite} (h : P ℓ ℓ) : P (canon P ℓ) ℓ :=
  Classical.epsilon_spec (p := fun x => P x ℓ) ⟨ℓ, h⟩

/-- **Two blocks with the same members have the same canonical member**, in any partitions. -/
theorem canon_congr {P P' : Part} {ℓ ℓ' : StableSite} (h : ∀ x, P x ℓ ↔ P' x ℓ') :
    canon P ℓ = canon P' ℓ' := by
  have e : (fun x => P x ℓ) = (fun x => P' x ℓ') := funext fun x => propext (h x)
  unfold canon
  rw [e]

theorem canon_eq {P : Part} (hP : IsPart P) {ℓ ℓ' : StableSite} (h : P ℓ ℓ') :
    canon P ℓ = canon P ℓ' :=
  canon_congr fun _ => ⟨fun hx => hP.trans hx h, fun hx => hP.trans hx (hP.symm h)⟩

theorem blockIndex_eq {P : Part} (hP : IsPart P) {ℓ ℓ' : StableSite} (h : P ℓ ℓ') :
    blockIndex P ℓ = blockIndex P ℓ' :=
  congrArg StableSite.key (canon_eq hP h)

theorem rel_of_blockIndex {P : Part} (hP : IsPart P) {ℓ ℓ' : StableSite} (h : P ℓ ℓ)
    (h' : P ℓ' ℓ') (e : blockIndex P ℓ = blockIndex P ℓ') : P ℓ ℓ' := by
  have e' : canon P ℓ = canon P ℓ' := StableSite.key_injective e
  have a := canon_spec h
  have b := canon_spec h'
  rw [e'] at a
  exact hP.trans (hP.symm a) b

theorem blockIndex_congr {P P' : Part} {ℓ ℓ' : StableSite} (h : ∀ x, P x ℓ ↔ P' x ℓ') :
    blockIndex P ℓ = blockIndex P' ℓ' :=
  congrArg StableSite.key (canon_congr h)

end Canon

/-! ## C. The incidence constellation of two partitions

One star per block, with the ray `±ℓ(X)` at the position `ℓ.key` for each site `ℓ` of the block
(`N` bounds the keys), and the uncoloured padding `X` at the other positions. The blocks of `P`
are positive at even stars, those of `Q` negative at odd ones, so the links are the sites in both
domains. -/

section Constellation

open Classical in
/-- **The star of the block with index `m`.** -/
noncomputable def blockStar (N : Nat) (P : Part) (b : Bool) (m : Nat) : RawStar signature :=
  ⟨N, fun i => if P (siteOf i.val) (siteOf i.val) ∧ blockIndex P (siteOf i.val) = m ∧
      (siteOf i.val).key = i.val then stableRay b (siteOf i.val) else X⟩

open Classical in
/-- **One star per block of `P`**, of sign `b`. -/
noncomputable def blockStars (N : Nat) (P : Part) (b : Bool) : RawConstellation signature :=
  fun m => if ∃ ℓ, P ℓ ℓ ∧ blockIndex P ℓ = m then some (blockStar N P b m) else none

/-- **The incidence constellation of `P` and `Q`**: the blocks of `P` positive at even stars,
those of `Q` negative at odd ones. Its dependency graph is the bipartite incidence multigraph
`G(P, Q)` of the two partitions, with one link per site in both domains. -/
noncomputable def incidence (N : Nat) (P Q : Part) : RawConstellation signature :=
  (blockStars N P true).disjointUnion (blockStars N Q false)

variable {N : Nat} {P Q : Part}

theorem blockStars_ray {ℓ : StableSite} (hl : P ℓ ℓ) (hN : ℓ.key < N) (b : Bool) :
    (blockStars N P b).rayRef (blockIndex P ℓ) ℓ.key = some (stableRay b ℓ) := by
  have h : ∃ ℓ', P ℓ' ℓ' ∧ blockIndex P ℓ' = blockIndex P ℓ := ⟨ℓ, hl, rfl⟩
  unfold RawConstellation.rayRef blockStars
  simp only [h, ↓reduceIte, blockStar, hN, ↓reduceDIte, siteOf_key, hl, true_and]

/-- **Every selected ray of the stars of `P`** is the ray of a site at its block's star. -/
theorem blockStars_sel {b : Bool} {m i : Nat} {x : Term signature} {A : Bool → Nat → Prop}
    (h : (blockStars N P b).rayRef m i = some x) (hs : HasSelectedColour A x) :
    ∃ ℓ, P ℓ ℓ ∧ m = blockIndex P ℓ ∧ i = ℓ.key ∧ x = stableRay b ℓ := by
  unfold RawConstellation.rayRef blockStars at h
  by_cases hm : ∃ ℓ, P ℓ ℓ ∧ blockIndex P ℓ = m
  · simp only [hm, ↓reduceIte, blockStar] at h
    by_cases hi : i < N
    · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
      split at h
      · rename_i hc
        exact ⟨siteOf i, hc.1, hc.2.1.symm, hc.2.2.symm, h.symm⟩
      · subst h
        exact hs.elim
    · simp only [hi, ↓reduceDIte, reduceCtorEq] at h
  · simp only [hm, ↓reduceIte, reduceCtorEq] at h

theorem blockStars_lt {b : Bool} {m i : Nat} {x : Term signature}
    (h : (blockStars N P b).rayRef m i = some x) : i < N := by
  unfold RawConstellation.rayRef blockStars at h
  by_cases hm : ∃ ℓ, P ℓ ℓ ∧ blockIndex P ℓ = m
  · simp only [hm, ↓reduceIte, blockStar] at h
    by_cases hi : i < N
    · exact hi
    · simp only [hi, ↓reduceDIte, reduceCtorEq] at h
  · simp only [hm, ↓reduceIte, reduceCtorEq] at h

theorem incidence_lt {n i : Nat} {x : Term signature}
    (h : (incidence N P Q).rayRef n i = some x) : i < N := by
  unfold incidence at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · exact blockStars_lt h
  · exact blockStars_lt h

theorem incidence_left {ℓ : StableSite} (hl : P ℓ ℓ) (hN : ℓ.key < N) :
    (incidence N P Q).rayRef (2 * blockIndex P ℓ) ℓ.key = some (stableRay true ℓ) := by
  unfold incidence
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * blockIndex P ℓ % 2 = 0 by omega, ↓reduceIte,
    show 2 * blockIndex P ℓ / 2 = blockIndex P ℓ by omega]
  exact blockStars_ray hl hN true

theorem incidence_right {ℓ : StableSite} (hl : Q ℓ ℓ) (hN : ℓ.key < N) :
    (incidence N P Q).rayRef (2 * blockIndex Q ℓ + 1) ℓ.key = some (stableRay false ℓ) := by
  unfold incidence
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * blockIndex Q ℓ + 1) % 2 = 1 by omega,
    show (2 * blockIndex Q ℓ + 1) / 2 = blockIndex Q ℓ by omega]
  exact blockStars_ray hl hN false

/-- **Every selected ray of the incidence constellation** is the ray of a site at its block's
star, positive for `P`, negative for `Q`. -/
theorem incidence_sel {n i : Nat} {x : Term signature} {A : Bool → Nat → Prop}
    (h : (incidence N P Q).rayRef n i = some x) (hs : HasSelectedColour A x) :
    ∃ ℓ, i = ℓ.key ∧ ((P ℓ ℓ ∧ n = 2 * blockIndex P ℓ ∧ x = stableRay true ℓ) ∨
      (Q ℓ ℓ ∧ n = 2 * blockIndex Q ℓ + 1 ∧ x = stableRay false ℓ)) := by
  unfold incidence at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨ℓ, hl, hm, hi, hx⟩ := blockStars_sel h hs
    exact ⟨ℓ, hi, .inl ⟨hl, by omega, hx⟩⟩
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨ℓ, hl, hm, hi, hx⟩ := blockStars_sel h hs
    exact ⟨ℓ, hi, .inr ⟨hl, by omega, hx⟩⟩

/-- **Two rays of a site, one in each partition, are dual.** -/
theorem dual_site {A : Bool → Nat → Prop} {ℓ : StableSite} (h₁ : A true ℓ.colour)
    (h₂ : A false ℓ.colour) : Dual A (stableRay true ℓ) (stableRay false ℓ) :=
  dual_stableRay_iff.mpr ⟨h₁, h₂, rfl, rfl⟩

/-- **The same, for the selection of the stable sites.** -/
theorem dual_site_stable (ℓ : StableSite) :
    Dual selectStable (stableRay true ℓ) (stableRay false ℓ) :=
  dual_site ⟨ℓ, rfl⟩ ⟨ℓ, rfl⟩

/-- **The links of the incidence constellation**: one per site in both domains, between the
site's block of `P` and its block of `Q`. -/
theorem incidence_dual {a b : Nat × Nat} {v w : Term signature} {A : Bool → Nat → Prop}
    (ha : (incidence N P Q).rayRef a.1 a.2 = some v)
    (hb : (incidence N P Q).rayRef b.1 b.2 = some w) (hd : Dual A v w) :
    ∃ ℓ, P ℓ ℓ ∧ Q ℓ ℓ ∧
      ((a = (2 * blockIndex P ℓ, ℓ.key) ∧ b = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧
          v = stableRay true ℓ ∧ w = stableRay false ℓ) ∨
        (a = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧ b = (2 * blockIndex P ℓ, ℓ.key) ∧
          v = stableRay false ℓ ∧ w = stableRay true ℓ)) := by
  obtain ⟨ℓ, hi, hℓ⟩ := incidence_sel ha hd.1
  obtain ⟨ℓ', hi', hℓ'⟩ := incidence_sel hb hd.2.1
  rcases hℓ with ⟨hl, hn, rfl⟩ | ⟨hl, hn, rfl⟩ <;>
    rcases hℓ' with ⟨hl', hn', rfl⟩ | ⟨hl', hn', rfl⟩
  · exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)
  · obtain ⟨-, -, -, rfl⟩ := dual_stableRay_iff.mp hd
    exact ⟨ℓ, hl, hl', .inl ⟨Prod.ext hn hi, Prod.ext hn' hi', rfl, rfl⟩⟩
  · obtain ⟨-, -, -, rfl⟩ := dual_stableRay_iff.mp hd
    exact ⟨ℓ, hl', hl, .inr ⟨Prod.ext hn hi, Prod.ext hn' hi', rfl, rfl⟩⟩
  · exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)

/-- **The two rays of a link**: a site in both domains, below `N`. -/
theorem incidence_dual_lt {a b : Nat × Nat} {v w : Term signature} {A : Bool → Nat → Prop}
    (ha : (incidence N P Q).rayRef a.1 a.2 = some v)
    (hb : (incidence N P Q).rayRef b.1 b.2 = some w) (hd : Dual A v w) :
    ∃ ℓ, P ℓ ℓ ∧ Q ℓ ℓ ∧ ℓ.key < N ∧
      ((a = (2 * blockIndex P ℓ, ℓ.key) ∧ b = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧
          v = stableRay true ℓ ∧ w = stableRay false ℓ) ∨
        (a = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧ b = (2 * blockIndex P ℓ, ℓ.key) ∧
          v = stableRay false ℓ ∧ w = stableRay true ℓ)) := by
  obtain ⟨ℓ, hl, hl', H⟩ := incidence_dual ha hb hd
  have hN : ℓ.key < N := by
    rcases H with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact incidence_lt ha
  exact ⟨ℓ, hl, hl', hN, H⟩

end Constellation

/-! ## D. Acyclicity along a relabelling -/

section Relabel

variable {σ' : Signature} {R R' : RawConstellation σ'} {B : Bool → Nat → Prop}

/-- **Acyclicity along a relabelling of references** (the library's `Contraction` with no internal
colour): linked references go to linked references, star by star, injectively on rays with
partners. -/
theorem acyclic_map (f : Nat × Nat → Nat × Nat)
    (hl : ∀ (a b : Nat × Nat) (v w : Term σ'), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual B v w →
        ∃ v' w', R'.rayRef (f a).1 (f a).2 = some v' ∧ R'.rayRef (f b).1 (f b).2 = some w' ∧
          Dual B v' w')
    (hsame : ∀ a b : Nat × Nat, a.1 = b.1 → (f a).1 = (f b).1)
    (hinj : ∀ (a b a₀ b₀ : Nat × Nat) (v w v₀ w₀ : Term σ'), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → R.rayRef a₀.1 a₀.2 = some v₀ → R.rayRef b₀.1 b₀.2 = some w₀ →
        Dual B v v₀ → Dual B w w₀ → f a = f b → a = b)
    (hacyc : DependencyAcyclic R' B) : DependencyAcyclic R B :=
  have hI : ∀ {v : Term σ'}, ¬ HasSelectedColour (fun _ _ => False) v :=
    not_hasSelectedColour_none
  Contraction.dependencyAcyclic (I := fun _ _ => False) (f := f) (c := fun a => (f a).1)
    { closed := fun _ _ _ _ _ _ _ hv => absurd hv hI
      internal_acyclic := fun t => absurd t.link.dual.1 hI
      link := fun a b v w ha hb hd _ => hl a b v w ha hb hd
      star := fun _ _ _ _ _ => rfl
      same := fun a b _ _ _ _ _ _ h => hsame a b h
      inside := fun _ _ _ _ _ _ _ hv => absurd hv hI
      inj := fun a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' _ _ h =>
        hinj a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' h } hacyc

end Relabel

/-! ## E. Trees of two partitions -/

section Trees

/-- **The bipartite incidence multigraph `G(P, Q)` is a forest**: its incidence constellation has
no closed non-backtracking walk of positive length (`DependencyAcyclic`), so a double link is a
cycle. -/
def Forest (N : Nat) (P Q : Part) : Prop := DependencyAcyclic (incidence N P Q) selectStable

/-- **Two sites joined through blocks of `P` and `Q`.** -/
inductive BlockPath (P Q : Part) : StableSite → StableSite → Prop
  | left {x y : StableSite} : P x y → BlockPath P Q x y
  | right {x y : StableSite} : Q x y → BlockPath P Q x y
  | trans {x y z : StableSite} : BlockPath P Q x y → BlockPath P Q y z → BlockPath P Q x z

/-- **A site of either domain.** -/
def Dom (P Q : Part) (x : StableSite) : Prop := P x x ∨ Q x x

/-- **The bipartite incidence multigraph is connected**: any two sites of the domains are
joined. -/
def Connected (P Q : Part) : Prop :=
  ∀ x y : StableSite, Dom P Q x → Dom P Q y → BlockPath P Q x y

/-- **`P` and `Q` are orthogonal**: their bipartite incidence multigraph is a tree, with at least
one vertex. On partitions of one set, this is Danos–Regnier's orthogonality (Acclavio–Maieli,
CSL 2020, Def 2), with acyclicity read as `Forest`; here the domains may differ, and a site in one
domain only is no edge. -/
structure Tree (N : Nat) (P Q : Part) : Prop where
  forest : Forest N P Q
  connected : Connected P Q
  nonempty : ∃ x, Dom P Q x

/-- **The orthogonal of a family `S` of partitions**: the partitions orthogonal to each of its
members. -/
def Orth (N : Nat) (S : Part → Prop) (P : Part) : Prop := ∀ W, S W → Tree N W P

variable {N : Nat} {P Q P' Q' : Part}

theorem BlockPath.swap {x y : StableSite} (h : BlockPath P Q x y) : BlockPath Q P x y := by
  induction h with
  | left h => exact .right h
  | right h => exact .left h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem BlockPath.symm (hP : IsPart P) (hQ : IsPart Q) {x y : StableSite}
    (h : BlockPath P Q x y) : BlockPath P Q y x := by
  induction h with
  | left h => exact .left (hP.symm h)
  | right h => exact .right (hQ.symm h)
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem BlockPath.dom (hP : IsPart P) (hQ : IsPart Q) {x y : StableSite}
    (h : BlockPath P Q x y) : Dom P Q x ∧ Dom P Q y := by
  induction h with
  | left h => exact ⟨.inl (hP.left h), .inl (hP.right h)⟩
  | right h => exact ⟨.inr (hQ.left h), .inr (hQ.right h)⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

theorem BlockPath.refl {x : StableSite} (h : Dom P Q x) : BlockPath P Q x x :=
  h.elim .left .right

/-- **Joining along steps that are joined elsewhere.** -/
theorem BlockPath.lift (h₁ : ∀ x y, P x y → BlockPath P' Q' x y)
    (h₂ : ∀ x y, Q x y → BlockPath P' Q' x y) {x y : StableSite} (h : BlockPath P Q x y) :
    BlockPath P' Q' x y := by
  induction h with
  | left h => exact h₁ _ _ h
  | right h => exact h₂ _ _ h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem forest_symm (h : Forest N P Q) : Forest N Q P := by
  refine acyclic_map (R := incidence N Q P) (R' := incidence N P Q)
    (fun a => (if a.1 % 2 = 0 then a.1 + 1 else a.1 - 1, a.2)) ?_ ?_ ?_ h
  · intro a b v w ha hb hd
    obtain ⟨ℓ, hl, hl', hN, H⟩ := incidence_dual_lt ha hb hd
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · refine ⟨_, _, ?_, ?_, (dual_site_stable ℓ).symm⟩
      · simp only [show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte]
        exact incidence_right hl hN
      · simp only [show (2 * blockIndex P ℓ + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show 2 * blockIndex P ℓ + 1 - 1 = 2 * blockIndex P ℓ by omega]
        exact incidence_left hl' hN
    · refine ⟨_, _, ?_, ?_, dual_site_stable ℓ⟩
      · simp only [show (2 * blockIndex P ℓ + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show 2 * blockIndex P ℓ + 1 - 1 = 2 * blockIndex P ℓ by omega]
        exact incidence_left hl' hN
      · simp only [show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte]
        exact incidence_right hl hN
  · intro a b h
    simp only [h]
  · intro a b _ _ _ _ _ _ _ _ _ _ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    refine Prod.ext ?_ h₂
    split at h₁ <;> split at h₁ <;> omega

theorem connected_symm (h : Connected P Q) : Connected Q P := fun x y hx hy =>
  (h x y (hx.symm) (hy.symm)).swap

/-- **Orthogonality is symmetric.** -/
theorem Tree.symm (h : Tree N P Q) : Tree N Q P :=
  ⟨forest_symm h.forest, connected_symm h.connected, let ⟨x, hx⟩ := h.nonempty; ⟨x, hx.symm⟩⟩

end Trees

/-! ## F. Composition: contracting the components of `H(Q, Y)`

The sites split into `L₁` and the rest. `Q` is a partition of sites of both kinds, `X` one of
sites of `L₁`, `Y` one of the others. `H(Q, Y)` is the bipartite incidence multigraph of `Q` and
`Y`; `Q ∘ Y` (`comp`) has one block per component of `H(Q, Y)`: the sites of `L₁` in its blocks of
`Q`. Contracting the components of `H(Q, Y)` in `G(Q, X ∪ Y)` gives `G(Q ∘ Y, X)`. -/

section Compose

/-- **The data of a composition**: three partitions, `X` on `L₁` and `Y` off it. -/
structure Setting (L₁ : StableSite → Prop) (Q X Y : Part) : Prop where
  q : IsPart Q
  x : IsPart X
  y : IsPart Y
  xl : ∀ ℓ, X ℓ ℓ → L₁ ℓ
  yl : ∀ ℓ, Y ℓ ℓ → ¬ L₁ ℓ

/-- **The contracted partition `Q ∘ Y`**: the sites of `L₁` in `Q`'s domain, two of them in one
block when they are joined through `Q` and `Y`. -/
def comp (Q Y : Part) (L₁ : StableSite → Prop) : Part :=
  fun x y => L₁ x ∧ Q x x ∧ L₁ y ∧ Q y y ∧ BlockPath Q Y x y

/-- **Every component of `H(Q, Y)` meets `L₁` in `Q`'s domain**: `Q ∘ Y` has no empty block. -/
def NoEmpty (Q Y : Part) (L₁ : StableSite → Prop) : Prop :=
  ∀ z, Dom Q Y z → ∃ x, L₁ x ∧ Q x x ∧ BlockPath Q Y x z

/-- **The internal colours of the contraction**: those of the sites outside `L₁`. -/
def inner (L₁ : StableSite → Prop) : Bool → Nat → Prop :=
  fun _ f => ∃ ℓ : StableSite, ¬ L₁ ℓ ∧ f = ℓ.colour

/-- **The canonical member of `z`'s component in `Q ∘ Y`.** -/
noncomputable def compRep (Q Y : Part) (L₁ : StableSite → Prop) (z : StableSite) : StableSite :=
  Classical.epsilon fun x => L₁ x ∧ Q x x ∧ BlockPath Q Y x z

/-- **The references of external rays in the contraction**: a ray of a block of `Q` moves to its
block of `Q ∘ Y`; the others stay. -/
noncomputable def compRef (Q Y : Part) (L₁ : StableSite → Prop) (a : Nat × Nat) : Nat × Nat :=
  if a.1 % 2 = 0 then (2 * blockIndex (comp Q Y L₁) (siteOf a.2), a.2) else a

open Classical in
/-- **The stars of the contraction**: a block of `Q`, and a block of `Y`, go to its component's
block of `Q ∘ Y`; a block of `X` stays. -/
noncomputable def compStar (Q Y : Part) (L₁ : StableSite → Prop) (a : Nat × Nat) : Nat :=
  if a.1 % 2 = 0 ∨ ¬ L₁ (siteOf a.2) then 2 * (compRep Q Y L₁ (siteOf a.2)).key else a.1

variable {N : Nat} {L₁ : StableSite → Prop} {Q X Y : Part}

theorem epsilon_congr {p q : StableSite → Prop} (h : ∀ x, p x ↔ q x) :
    Classical.epsilon p = Classical.epsilon q := by
  rw [show p = q from funext fun x => propext (h x)]

theorem Setting.apart (S : Setting L₁ Q X Y) : DomApart X Y :=
  fun ℓ hx hy => S.yl ℓ hy (S.xl ℓ hx)

theorem Setting.part_union (S : Setting L₁ Q X Y) : IsPart (union X Y) :=
  isPart_union S.x S.y S.apart

theorem Setting.union_left (S : Setting L₁ Q X Y) {x y : StableSite} (h : union X Y x y)
    (hx : L₁ x) : X x y :=
  h.elim id fun h => (S.yl x (S.y.left h) hx).elim

theorem Setting.union_right (S : Setting L₁ Q X Y) {x y : StableSite} (h : union X Y x y)
    (hx : ¬ L₁ x) : Y x y :=
  h.elim (fun h => (hx (S.xl x (S.x.left h))).elim) id

theorem Setting.blockIndex_x (S : Setting L₁ Q X Y) {ℓ : StableSite} (h : X ℓ ℓ) :
    blockIndex (union X Y) ℓ = blockIndex X ℓ :=
  blockIndex_congr fun _ =>
    ⟨fun h' => h'.elim id fun h'' => (S.yl ℓ (S.y.right h'') (S.xl ℓ h)).elim, fun h' => .inl h'⟩

theorem Setting.blockIndex_y (S : Setting L₁ Q X Y) {ℓ : StableSite} (h : Y ℓ ℓ) :
    blockIndex (union X Y) ℓ = blockIndex Y ℓ :=
  blockIndex_congr fun _ =>
    ⟨fun h' => h'.elim (fun h'' => (S.yl ℓ h (S.xl ℓ (S.x.right h''))).elim) id, fun h' => .inr h'⟩

theorem inner_ray {b : Bool} {ℓ : StableSite} :
    HasSelectedColour (inner L₁) (stableRay b ℓ) ↔ ¬ L₁ ℓ := by
  rw [hasSelectedColour_stableRay]
  constructor
  · rintro ⟨ℓ', h, e⟩
    rwa [StableSite.colour_injective e]
  · intro h
    exact ⟨ℓ, h, rfl⟩

theorem isPart_comp (hQ : IsPart Q) (hY : IsPart Y) : IsPart (comp Q Y L₁) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₃, h₄, h₁, h₂, h₅.symm hQ hY⟩,
    fun ⟨h₁, h₂, _, _, h₅⟩ ⟨_, _, h₃, h₄, h₅'⟩ => ⟨h₁, h₂, h₃, h₄, .trans h₅ h₅'⟩⟩

theorem compRep_congr (hQ : IsPart Q) (hY : IsPart Y) {z z' : StableSite}
    (h : BlockPath Q Y z z') : compRep Q Y L₁ z = compRep Q Y L₁ z' :=
  epsilon_congr fun _ => ⟨fun ⟨a, b, c⟩ => ⟨a, b, c.trans h⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, c.trans (h.symm hQ hY)⟩⟩

theorem compRep_spec {z : StableSite} (h : ∃ x, L₁ x ∧ Q x x ∧ BlockPath Q Y x z) :
    L₁ (compRep Q Y L₁ z) ∧ Q (compRep Q Y L₁ z) (compRep Q Y L₁ z) ∧
      BlockPath Q Y (compRep Q Y L₁ z) z :=
  Classical.epsilon_spec (p := fun x => L₁ x ∧ Q x x ∧ BlockPath Q Y x z) h

theorem canon_comp {z : StableSite} (hz : L₁ z) (hq : Q z z) :
    canon (comp Q Y L₁) z = compRep Q Y L₁ z :=
  epsilon_congr fun _ => ⟨fun ⟨a, b, _, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, hz, hq, c⟩⟩

theorem comp_self {z : StableSite} (hz : L₁ z) (hq : Q z z) : comp Q Y L₁ z z :=
  ⟨hz, hq, hz, hq, .left hq⟩

/-- **The vertex of `H(Q, Y)` at a site**: its block of `Q` if it has one, else its block of
`Y`. -/
noncomputable def compVertex (Q X Y : Part) (z : StableSite) : Nat := by
  classical
  exact if Q z z then 2 * blockIndex Q z else 2 * blockIndex (union X Y) z + 1

theorem compVertex_q {z : StableSite} (h : Q z z) :
    compVertex Q X Y z = 2 * blockIndex Q z := by
  unfold compVertex; simp [h]

theorem compVertex_y {z : StableSite} (h : ¬ Q z z) :
    compVertex Q X Y z = 2 * blockIndex (union X Y) z + 1 := by
  unfold compVertex; simp [h]

/-- **Sites joined through `Q` and `Y` have their vertices joined by internal links.** -/
theorem compVertex_joined (S : Setting L₁ Q X Y) (hN : ∀ ℓ, Dom Q Y ℓ → ℓ.key < N)
    {z z' : StableSite} (h : BlockPath Q Y z z') :
    InternallyJoined (incidence N Q (union X Y)) selectStable (inner L₁) (compVertex Q X Y z)
      (compVertex Q X Y z') := by
  -- the link at a site of `Q`'s and `Y`'s domains, from the `Q` end and from the `Y` end
  have up : ∀ {y : StableSite}, Q y y → Y y y →
      InternalStep (incidence N Q (union X Y)) selectStable (inner L₁) (2 * blockIndex Q y)
        (2 * blockIndex (union X Y) y + 1) := fun {y} hq hy =>
    ⟨(2 * blockIndex Q y, y.key), (2 * blockIndex (union X Y) y + 1, y.key), _, _, rfl, rfl,
      incidence_left hq (hN y (.inl hq)), incidence_right (.inr hy) (hN y (.inl hq)),
      dual_site_stable y, inner_ray.mpr (S.yl y hy)⟩
  have down : ∀ {y : StableSite}, Q y y → Y y y →
      InternalStep (incidence N Q (union X Y)) selectStable (inner L₁)
        (2 * blockIndex (union X Y) y + 1) (2 * blockIndex Q y) := fun {y} hq hy =>
    ⟨(2 * blockIndex (union X Y) y + 1, y.key), (2 * blockIndex Q y, y.key), _, _, rfl, rfl,
      incidence_right (.inr hy) (hN y (.inl hq)), incidence_left hq (hN y (.inl hq)),
      (dual_site_stable y).symm, inner_ray.mpr (S.yl y hy)⟩
  -- a site of `Y`'s domain reaches its block of `Y`, and back
  have toY : ∀ {y : StableSite}, Y y y →
      InternallyJoined (incidence N Q (union X Y)) selectStable (inner L₁) (compVertex Q X Y y)
        (2 * blockIndex (union X Y) y + 1) := fun {y} hy => by
    by_cases hq : Q y y
    · rw [compVertex_q hq]; exact .single (up hq hy)
    · rw [compVertex_y hq]; exact .refl _
  have ofY : ∀ {y : StableSite}, Y y y →
      InternallyJoined (incidence N Q (union X Y)) selectStable (inner L₁)
        (2 * blockIndex (union X Y) y + 1) (compVertex Q X Y y) := fun {y} hy => by
    by_cases hq : Q y y
    · rw [compVertex_q hq]; exact .single (down hq hy)
    · rw [compVertex_y hq]; exact .refl _
  induction h with
  | @left x y h =>
      rw [compVertex_q (S.q.left h), compVertex_q (S.q.right h), blockIndex_eq S.q h]
      exact .refl _
  | @right x y h =>
      have e : blockIndex (union X Y) x = blockIndex (union X Y) y :=
        blockIndex_eq S.part_union (.inr h)
      exact (toY (S.y.left h)).trans (e ▸ ofY (S.y.right h))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The contraction of the components of `H(Q, Y)`**, as the library's `Contraction`. -/
theorem compContraction (S : Setting L₁ Q X Y) (hf : Forest N Q Y) :
    Contraction (incidence N Q (union X Y)) selectStable (inner L₁) (incidence N (comp Q Y L₁) X)
      selectStable (compRef Q Y L₁) (compStar Q Y L₁) where
  closed := by
    intro a b v w ha hb hd hI
    obtain ⟨ℓ, -, -, -, H⟩ := incidence_dual_lt ha hb hd
    rcases H with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;> exact inner_ray.mpr (inner_ray.mp hI)
  internal_acyclic := by
    refine DependencyAcyclic.of_linkedRefs (R' := incidence N Q Y) (S' := selectStable) ?_ hf
    intro a b v w ha hb hd
    obtain ⟨ℓ, hq, hu, hN, H⟩ := incidence_dual_lt ha hb hd
    have hI : ¬ L₁ ℓ := by
      rcases H with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> exact inner_ray.mp hd.1
    have hy : Y ℓ ℓ := S.union_right hu hI
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · exact ⟨_, _, incidence_left hq hN, by rw [S.blockIndex_y hy]; exact incidence_right hy hN,
        dual_site_stable ℓ⟩
    · exact ⟨_, _, by rw [S.blockIndex_y hy]; exact incidence_right hy hN, incidence_left hq hN,
        (dual_site_stable ℓ).symm⟩
  link := by
    intro a b v w ha hb hd hI
    obtain ⟨ℓ, hq, hu, hN, H⟩ := incidence_dual_lt ha hb hd
    have hl : L₁ ℓ := by
      rcases H with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;>
        exact Classical.byContradiction fun h => hI (inner_ray.mpr h)
    have hx : X ℓ ℓ := S.union_left hu hl
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · refine ⟨_, _, ?_, ?_, dual_site_stable ℓ⟩
      · simp only [compRef, show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte, siteOf_key]
        exact incidence_left (comp_self hl hq) hN
      · simp only [compRef, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega,
          ↓reduceIte]
        rw [S.blockIndex_x hx]
        exact incidence_right hx hN
    · refine ⟨_, _, ?_, ?_, (dual_site_stable ℓ).symm⟩
      · simp only [compRef, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega,
          ↓reduceIte]
        rw [S.blockIndex_x hx]
        exact incidence_right hx hN
      · simp only [compRef, show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte, siteOf_key]
        exact incidence_left (comp_self hl hq) hN
  star := by
    intro a v ha hs hI
    obtain ⟨ℓ, hi, H⟩ := incidence_sel ha hs
    obtain ⟨n, i⟩ := a
    simp only at hi H ⊢
    subst hi
    rcases H with ⟨hq, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
    · have hl : L₁ ℓ := Classical.byContradiction fun h => hI (inner_ray.mpr h)
      simp only [compRef, compStar, show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte,
        siteOf_key, true_or]
      rw [blockIndex, canon_comp hl hq]
    · have hl : L₁ ℓ := Classical.byContradiction fun h => hI (inner_ray.mpr h)
      simp only [compRef, compStar, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega,
        ↓reduceIte, siteOf_key, hl, not_true_eq_false, or_self]
  same := by
    intro a b v w ha hb hv' hw e
    obtain ⟨ℓ, hi, H⟩ := incidence_sel ha hv'
    obtain ⟨ℓ', hi', H'⟩ := incidence_sel hb hw
    obtain ⟨n, i⟩ := a
    obtain ⟨n', i'⟩ := b
    simp only at hi hi' H H' e ⊢
    subst hi hi' e
    rcases H with ⟨hq, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ <;>
      rcases H' with ⟨hq', e', rfl⟩ | ⟨hu', e', rfl⟩
    · have hqq : Q ℓ ℓ' := rel_of_blockIndex S.q hq hq' (by omega)
      simp only [compStar, show 2 * blockIndex Q ℓ % 2 = 0 by omega, true_or, ↓reduceIte,
        siteOf_key]
      rw [compRep_congr S.q S.y (.left hqq)]
    · omega
    · omega
    · have huu : union X Y ℓ ℓ' := rel_of_blockIndex S.part_union hu hu' (by omega)
      by_cases hl : L₁ ℓ
      · have hxx : X ℓ ℓ' := S.union_left huu hl
        have hl' : L₁ ℓ' := S.xl ℓ' (S.x.right hxx)
        simp only [compStar, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega,
          ↓reduceIte, siteOf_key, hl, hl', not_true_eq_false, or_self]
      · have hyy : Y ℓ ℓ' := S.union_right huu hl
        have hl' : ¬ L₁ ℓ' := S.yl ℓ' (S.y.right hyy)
        simp only [compStar, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega,
          ↓reduceIte, siteOf_key, hl, hl', not_false_eq_true, or_true]
        rw [compRep_congr S.q S.y (.right hyy)]
  inside := by
    intro a b v w ha hb hd hI
    obtain ⟨ℓ, -, -, -, H⟩ := incidence_dual_lt ha hb hd
    have hl : ¬ L₁ ℓ := by
      rcases H with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> exact inner_ray.mp hI
    rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;>
      simp only [compStar, siteOf_key, hl, not_false_eq_true, or_true, ↓reduceIte]
  inj := by
    intro a b a₀ b₀ v w v₀ w₀ ha hb _ _ hd hd' _ _ e
    obtain ⟨ℓ, hi, H⟩ := incidence_sel ha hd.1
    obtain ⟨ℓ', hi', H'⟩ := incidence_sel hb hd'.1
    obtain ⟨n, i⟩ := a
    obtain ⟨n', i'⟩ := b
    simp only at hi hi' H H'
    subst hi hi'
    have e2 : ℓ.key = ℓ'.key := by
      have := congrArg Prod.snd e
      unfold compRef at this
      split at this <;> split at this <;> exact this
    have hℓ : ℓ = ℓ' := StableSite.key_injective e2
    subst hℓ
    rcases H with ⟨hq, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ <;>
      rcases H' with ⟨hq', rfl, -⟩ | ⟨hu', rfl, -⟩
    · rfl
    · have := congrArg Prod.fst e
      simp only [compRef, show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte,
        show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega] at this
      omega
    · have := congrArg Prod.fst e
      simp only [compRef, show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte,
        show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega] at this
      omega
    · rfl

/-- **Every link of `G(Q ∘ Y, X)` lifts** to an external link of `G(Q, X ∪ Y)`. -/
theorem compContraction_lifts (S : Setting L₁ Q X Y) :
    Contraction.Lifts (incidence N Q (union X Y)) selectStable (inner L₁)
      (incidence N (comp Q Y L₁) X) selectStable (compRef Q Y L₁) := by
  intro a' b' v' w' ha hb hd
  obtain ⟨ℓ, ⟨hl, hq, -⟩, hx, hN, H⟩ := incidence_dual_lt ha hb hd
  have hu : union X Y ℓ ℓ := .inl hx
  have e₁ : compRef Q Y L₁ (2 * blockIndex Q ℓ, ℓ.key) =
      (2 * blockIndex (comp Q Y L₁) ℓ, ℓ.key) := by
    simp only [compRef, show 2 * blockIndex Q ℓ % 2 = 0 by omega, ↓reduceIte, siteOf_key]
  have e₂ : compRef Q Y L₁ (2 * blockIndex (union X Y) ℓ + 1, ℓ.key) =
      (2 * blockIndex X ℓ + 1, ℓ.key) := by
    simp only [compRef, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    rw [S.blockIndex_x hx]
  rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact ⟨_, _, _, _, incidence_left hq hN, incidence_right hu hN, dual_site_stable ℓ,
      fun h => inner_ray.mp h hl, e₁, e₂⟩
  · exact ⟨_, _, _, _, incidence_right hu hN, incidence_left hq hN, (dual_site_stable ℓ).symm,
      fun h => inner_ray.mp h hl, e₂, e₁⟩

/-- **Each component of `H(Q, Y)` is connected by internal links.** -/
theorem compContraction_connected (S : Setting L₁ Q X Y) (hN : ∀ ℓ, Dom Q Y ℓ → ℓ.key < N) :
    Contraction.Connected (incidence N Q (union X Y)) selectStable (inner L₁)
      (compStar Q Y L₁) := by
  intro a b v w ha hb hv hw hIv hIw e
  obtain ⟨ℓ, hi, H⟩ := incidence_sel ha hv
  obtain ⟨ℓ', hi', H'⟩ := incidence_sel hb hw
  obtain ⟨n, i⟩ := a
  obtain ⟨n', i'⟩ := b
  simp only at hi hi' H H' e ⊢
  subst hi hi'
  have hl : L₁ ℓ := by
    rcases H with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact Classical.byContradiction fun h => hIv (inner_ray.mpr h)
  have hl' : L₁ ℓ' := by
    rcases H' with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact Classical.byContradiction fun h => hIw (inner_ray.mpr h)
  rcases H with ⟨hq, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩ <;>
    rcases H' with ⟨hq', rfl, rfl⟩ | ⟨hu', rfl, rfl⟩
  · simp only [compStar, show 2 * blockIndex Q ℓ % 2 = 0 by omega,
      show 2 * blockIndex Q ℓ' % 2 = 0 by omega, true_or, ↓reduceIte, siteOf_key] at e
    have er : compRep Q Y L₁ ℓ = compRep Q Y L₁ ℓ' := StableSite.key_injective (by omega)
    have j₁ := (compRep_spec (Y := Y) ⟨ℓ, hl, hq, .left hq⟩).2.2
    have j₂ := (compRep_spec (Y := Y) ⟨ℓ', hl', hq', .left hq'⟩).2.2
    rw [er] at j₁
    have := compVertex_joined S hN ((j₁.symm S.q S.y).trans j₂)
    rwa [compVertex_q hq, compVertex_q hq'] at this
  · simp only [compStar, show 2 * blockIndex Q ℓ % 2 = 0 by omega, true_or, ↓reduceIte,
      siteOf_key, show (2 * blockIndex (union X Y) ℓ' + 1) % 2 ≠ 0 by omega, hl',
      not_true_eq_false, or_self] at e
    omega
  · simp only [compStar, show 2 * blockIndex Q ℓ' % 2 = 0 by omega, true_or, ↓reduceIte,
      siteOf_key, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega, hl,
      not_true_eq_false, or_self] at e
    omega
  · simp only [compStar, show (2 * blockIndex (union X Y) ℓ + 1) % 2 ≠ 0 by omega,
      show (2 * blockIndex (union X Y) ℓ' + 1) % 2 ≠ 0 by omega, ↓reduceIte, siteOf_key, hl, hl',
      not_true_eq_false, or_self] at e
    rw [e]
    exact .refl _

/-- **Lemma 3, acyclicity**: `G(Q, X ∪ Y)` is a forest exactly when `H(Q, Y)` and `G(Q ∘ Y, X)`
are. Contracting the components of `H(Q, Y)` keeps acyclicity both ways (the library's
`Contraction.dependencyAcyclic` and `Contraction.dependencyAcyclic_of_lifts`). -/
theorem forest_compose (S : Setting L₁ Q X Y) (hN : ∀ ℓ, Dom Q Y ℓ → ℓ.key < N) :
    Forest N Q (union X Y) ↔ Forest N Q Y ∧ Forest N (comp Q Y L₁) X := by
  constructor
  · intro h
    have hf : Forest N Q Y := by
      refine DependencyAcyclic.of_sameRefs (fun a b v w ha hb hd => ?_) h
      obtain ⟨ℓ, hq, hy, hN', H⟩ := incidence_dual_lt ha hb hd
      have hu : union X Y ℓ ℓ := .inr hy
      rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
      · exact ⟨_, _, incidence_left hq hN',
          by rw [← S.blockIndex_y hy]; exact incidence_right hu hN', dual_site_stable ℓ⟩
      · exact ⟨_, _, by rw [← S.blockIndex_y hy]; exact incidence_right hu hN',
          incidence_left hq hN', (dual_site_stable ℓ).symm⟩
    exact ⟨hf, (compContraction S hf).dependencyAcyclic_of_lifts (compContraction_lifts S)
      (compContraction_connected S hN) h⟩
  · rintro ⟨hf, hf'⟩
    exact (compContraction S hf).dependencyAcyclic hf'

/-- **A projection of a site `z` of `G(Q, X ∪ Y)` to `G(Q ∘ Y, X)`**: a site of `z`'s block of
`X`, or a site of `L₁` in `Q`'s domain joined to `z` through `Q` and `Y`. -/
def Proj (Q X Y : Part) (L₁ : StableSite → Prop) (z u : StableSite) : Prop :=
  (X z z ∧ X z u) ∨ (Dom Q Y z ∧ L₁ u ∧ Q u u ∧ BlockPath Q Y z u)

theorem proj_dom (S : Setting L₁ Q X Y) {z u : StableSite} (h : Proj Q X Y L₁ z u) :
    Dom (comp Q Y L₁) X u :=
  h.elim (fun ⟨_, h⟩ => .inr (S.x.right h)) (fun ⟨_, hl, hq, _⟩ => .inl (comp_self hl hq))

/-- **Two projections of one site are joined** in `G(Q ∘ Y, X)`. -/
theorem proj_joined (S : Setting L₁ Q X Y) {z u u' : StableSite} (h : Proj Q X Y L₁ z u)
    (h' : Proj Q X Y L₁ z u') : BlockPath (comp Q Y L₁) X u u' := by
  rcases h with ⟨hz, hu⟩ | ⟨hd, hl, hq, hj⟩ <;>
    rcases h' with ⟨hz', hu'⟩ | ⟨hd', hl', hq', hj'⟩
  · exact .right (S.x.trans (S.x.symm hu) hu')
  · have hlz := S.xl z hz
    have hqz : Q z z := hd'.elim id fun hy => (S.yl z hy hlz).elim
    exact .trans (.right (S.x.symm hu)) (.left ⟨hlz, hqz, hl', hq', hj'⟩)
  · have hlz := S.xl z hz'
    have hqz : Q z z := hd.elim id fun hy => (S.yl z hy hlz).elim
    exact .trans (.left ⟨hl, hq, hlz, hqz, hj.symm S.q S.y⟩) (.right hu')
  · exact .left ⟨hl, hq, hl', hq', (hj.symm S.q S.y).trans hj'⟩

theorem proj_exists (S : Setting L₁ Q X Y) (hne : NoEmpty Q Y L₁) {z : StableSite}
    (h : Dom Q (union X Y) z) : ∃ u, Proj Q X Y L₁ z u := by
  rcases h with hq | hx | hy
  · obtain ⟨x, hl, hqx, hj⟩ := hne z (.inl hq)
    exact ⟨x, .inr ⟨.inl hq, hl, hqx, hj.symm S.q S.y⟩⟩
  · exact ⟨z, .inl ⟨hx, hx⟩⟩
  · obtain ⟨x, hl, hqx, hj⟩ := hne z (.inr hy)
    exact ⟨x, .inr ⟨.inr hy, hl, hqx, hj.symm S.q S.y⟩⟩

theorem proj_step (S : Setting L₁ Q X Y) (hne : NoEmpty Q Y L₁) {z w : StableSite}
    (h : Q z w ∨ union X Y z w) : ∃ u, Proj Q X Y L₁ z u ∧ Proj Q X Y L₁ w u := by
  rcases h with h | h | h
  · obtain ⟨x, hl, hqx, hj⟩ := hne z (.inl (S.q.left h))
    exact ⟨x, .inr ⟨.inl (S.q.left h), hl, hqx, hj.symm S.q S.y⟩,
      .inr ⟨.inl (S.q.right h), hl, hqx,
        (BlockPath.left (S.q.symm h)).trans (hj.symm S.q S.y)⟩⟩
  · exact ⟨z, .inl ⟨S.x.left h, S.x.left h⟩, .inl ⟨S.x.right h, S.x.symm h⟩⟩
  · obtain ⟨x, hl, hqx, hj⟩ := hne z (.inr (S.y.left h))
    exact ⟨x, .inr ⟨.inr (S.y.left h), hl, hqx, hj.symm S.q S.y⟩,
      .inr ⟨.inr (S.y.right h), hl, hqx,
        (BlockPath.right (S.y.symm h)).trans (hj.symm S.q S.y)⟩⟩

/-- **Sites joined in `G(Q, X ∪ Y)` have joined projections.** -/
theorem proj_main (S : Setting L₁ Q X Y) (hne : NoEmpty Q Y L₁) {z w : StableSite}
    (h : BlockPath Q (union X Y) z w) :
    ∀ u v, Proj Q X Y L₁ z u → Proj Q X Y L₁ w v → BlockPath (comp Q Y L₁) X u v := by
  induction h with
  | left h =>
      intro u v hu hv
      obtain ⟨t, ht, ht'⟩ := proj_step S hne (.inl h)
      exact (proj_joined S hu ht).trans (proj_joined S ht' hv)
  | right h =>
      intro u v hu hv
      obtain ⟨t, ht, ht'⟩ := proj_step S hne (.inr h)
      exact (proj_joined S hu ht).trans (proj_joined S ht' hv)
  | trans _ h₂ ih₁ ih₂ =>
      intro u v hu hv
      obtain ⟨t, ht⟩ := proj_exists S hne (h₂.dom S.q S.part_union).1
      exact (ih₁ u t hu ht).trans (ih₂ t v ht hv)

/-- **Lemma 3, connectivity (⇐)**: with no empty block, `G(Q ∘ Y, X)` connected makes
`G(Q, X ∪ Y)` connected. -/
theorem connected_of_compose (S : Setting L₁ Q X Y) (hne : NoEmpty Q Y L₁)
    (hc : Connected (comp Q Y L₁) X) : Connected Q (union X Y) := by
  intro x y hx hy
  obtain ⟨u, hu⟩ := proj_exists S hne hx
  obtain ⟨v, hv⟩ := proj_exists S hne hy
  have lift : ∀ {a b : StableSite}, BlockPath (comp Q Y L₁) X a b →
      BlockPath Q (union X Y) a b := fun h =>
    h.lift (fun _ _ h => h.2.2.2.2.lift (fun _ _ h => .left h) (fun _ _ h => .right (.inr h)))
      (fun _ _ h => .right (.inl h))
  have back : ∀ {z w : StableSite}, Proj Q X Y L₁ z w → BlockPath Q (union X Y) z w := fun h =>
    h.elim (fun ⟨_, h⟩ => .right (.inl h))
      (fun ⟨_, _, _, hj⟩ => hj.lift (fun _ _ h => .left h) (fun _ _ h => .right (.inr h)))
  exact ((back hu).trans (lift (hc u v (proj_dom S hu) (proj_dom S hv)))).trans
    ((back hv).symm S.q S.part_union)

/-- **Lemma 3, connectivity (⇒)**: `G(Q, X ∪ Y)` connected, with no empty block, makes
`G(Q ∘ Y, X)` connected. -/
theorem connected_compose (S : Setting L₁ Q X Y) (hc : Connected Q (union X Y))
    (hne : NoEmpty Q Y L₁) : Connected (comp Q Y L₁) X := by
  intro x y hx hy
  have self : ∀ {z : StableSite}, Dom (comp Q Y L₁) X z →
      Proj Q X Y L₁ z z ∧ Dom Q (union X Y) z := fun {z} h =>
    h.elim (fun ⟨hl, hq, _⟩ => ⟨.inr ⟨.inl hq, hl, hq, .left hq⟩, .inl hq⟩)
      (fun hx => ⟨.inl ⟨hx, hx⟩, .inr (.inl hx)⟩)
  exact proj_main S hne (hc x y (self hx).2 (self hy).2) x y (self hx).1 (self hy).1

/-- **No empty block, from connectivity**: if `G(Q, X ∪ Y)` is connected and has a site of `X`,
or one of `L₁` in `Q`'s domain, every component of `H(Q, Y)` meets `L₁` in `Q`'s domain. A
component that did not would have no link to the rest. -/
theorem noEmpty_of_connected (S : Setting L₁ Q X Y) (hc : Connected Q (union X Y))
    (hx : ∃ x, X x x ∨ (L₁ x ∧ Q x x)) : NoEmpty Q Y L₁ := by
  let K : StableSite → Prop := fun z =>
    Dom Q Y z ∧ ¬ ∃ x, L₁ x ∧ Q x x ∧ BlockPath Q Y x z
  have inv : ∀ {z w : StableSite}, BlockPath Q (union X Y) z w →
      (K z ↔ K w) ∧ (K z → BlockPath Q Y z w) := by
    intro z w h
    induction h with
    | @left z w h =>
        have hj : BlockPath Q Y z w := .left h
        exact ⟨⟨fun ⟨_, hn⟩ => ⟨.inl (S.q.right h),
            fun ⟨x, a, b, c⟩ => hn ⟨x, a, b, c.trans (hj.symm S.q S.y)⟩⟩,
          fun ⟨_, hn⟩ => ⟨.inl (S.q.left h), fun ⟨x, a, b, c⟩ => hn ⟨x, a, b, c.trans hj⟩⟩⟩,
          fun _ => hj⟩
    | @right z w h =>
        rcases h with h | h
        · have notK : ∀ {y : StableSite}, X y y → ¬ K y := fun {y} hy ⟨hd, hn⟩ => by
            have hl := S.xl y hy
            have hq : Q y y := hd.elim id fun h' => (S.yl y h' hl).elim
            exact hn ⟨y, hl, hq, .left hq⟩
          exact ⟨⟨fun k => (notK (S.x.left h) k).elim, fun k => (notK (S.x.right h) k).elim⟩,
            fun k => (notK (S.x.left h) k).elim⟩
        · have hj : BlockPath Q Y z w := .right h
          exact ⟨⟨fun ⟨_, hn⟩ => ⟨.inr (S.y.right h),
              fun ⟨x, a, b, c⟩ => hn ⟨x, a, b, c.trans (hj.symm S.q S.y)⟩⟩,
            fun ⟨_, hn⟩ => ⟨.inr (S.y.left h), fun ⟨x, a, b, c⟩ => hn ⟨x, a, b, c.trans hj⟩⟩⟩,
            fun _ => hj⟩
    | trans _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1, fun k => (ih₁.2 k).trans (ih₂.2 (ih₁.1.mp k))⟩
  intro z hz
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨x₀, hx₀⟩ := hx
  have hd₀ : Dom Q (union X Y) x₀ := hx₀.elim (fun h => .inr (.inl h)) (fun h => .inl h.2)
  have hdz : Dom Q (union X Y) z := hz.elim .inl (fun h => .inr (.inr h))
  have k₀ : K x₀ := (inv (hc z x₀ hdz hd₀)).1.mp ⟨hz, hn⟩
  apply k₀.2
  rcases hx₀ with h | ⟨hl, hq⟩
  · have hl := S.xl x₀ h
    have hq : Q x₀ x₀ := k₀.1.elim id fun hy => (S.yl x₀ hy hl).elim
    exact ⟨x₀, hl, hq, .left hq⟩
  · exact ⟨x₀, hl, hq, .left hq⟩

/-- **Lemma 3 (⇒).** If `G(Q, X ∪ Y)` is a tree with a site of `X`, or one of `L₁` in `Q`'s
domain, then `H(Q, Y)` is a forest, `Q ∘ Y` has no empty block, and `G(Q ∘ Y, X)` is a tree. -/
theorem tree_compose (S : Setting L₁ Q X Y) (hN : ∀ ℓ, Dom Q Y ℓ → ℓ.key < N)
    (ht : Tree N Q (union X Y)) (hx : ∃ x, X x x ∨ (L₁ x ∧ Q x x)) :
    Forest N Q Y ∧ NoEmpty Q Y L₁ ∧ Tree N (comp Q Y L₁) X := by
  obtain ⟨hf, hf'⟩ := (forest_compose S hN).mp ht.forest
  have hne := noEmpty_of_connected S ht.connected hx
  refine ⟨hf, hne, hf', connected_compose S ht.connected hne, ?_⟩
  obtain ⟨x, h⟩ := hx
  exact ⟨x, h.elim .inr (fun ⟨hl, hq⟩ => .inl (comp_self hl hq))⟩

/-- **Lemma 3 (⇐).** If `H(Q, Y)` is a forest, `Q ∘ Y` has no empty block and `G(Q ∘ Y, X)` is a
tree, then `G(Q, X ∪ Y)` is a tree. -/
theorem tree_of_compose (S : Setting L₁ Q X Y) (hN : ∀ ℓ, Dom Q Y ℓ → ℓ.key < N)
    (hf : Forest N Q Y) (hne : NoEmpty Q Y L₁) (ht : Tree N (comp Q Y L₁) X) :
    Tree N Q (union X Y) := by
  refine ⟨(forest_compose S hN).mpr ⟨hf, ht.forest⟩, connected_of_compose S hne ht.connected,
    ?_⟩
  obtain ⟨x, h⟩ := ht.nonempty
  exact ⟨x, h.elim (fun hc => .inl hc.2.1) (fun hx => .inr (.inl hx))⟩

end Compose

/-! ## G. The witness partitions of a formula -/

section Witnesses

/-- **The witness partitions `W(C)` of `C` at `w`**: one block at a literal; unions at `⊗`; at
`⅋`, the fusion of the block of any site of one side with the block of any site of the other.
They are organisations of `C` in Acclavio–Maieli's sense (CSL 2020, Def 37), by hand, but from
four leaves on not every organisation is one (see the module header). -/
def Wit : Formula → SequentVertex → Part → Prop
  | .atom _, w => fun W => W = single (.address w)
  | .negAtom _, w => fun W => W = single (.address w)
  | .tensor a b, w => fun W => ∃ W₁ W₂, Wit a (child w .left) W₁ ∧ Wit b (child w .right) W₂ ∧
      W = union W₁ W₂
  | .par a b, w => fun W => ∃ W₁ W₂ x y, Wit a (child w .left) W₁ ∧ Wit b (child w .right) W₂ ∧
      W₁ x x ∧ W₂ y y ∧ W = fuse W₁ W₂ x y

/-- **A formula has a leaf site.** -/
theorem formulaSites_nonempty : ∀ (C : Formula) (w : SequentVertex), ∃ ℓ, formulaSites C w ℓ
  | .atom _, w => ⟨.address w, rfl⟩
  | .negAtom _, w => ⟨.address w, rfl⟩
  | .tensor a _, w => let ⟨ℓ, h⟩ := formulaSites_nonempty a (child w .left); ⟨ℓ, .inl h⟩
  | .par a _, w => let ⟨ℓ, h⟩ := formulaSites_nonempty a (child w .left); ⟨ℓ, .inl h⟩

/-- **A witness partition is a partition of exactly the sites of `C`.** -/
theorem wit_basic : ∀ {C : Formula} {w : SequentVertex} {W : Part}, Wit C w W →
    IsPart W ∧ (∀ ℓ, W ℓ ℓ → formulaSites C w ℓ) ∧ (∀ ℓ, formulaSites C w ℓ → W ℓ ℓ)
  | .atom _, _, _, rfl => ⟨isPart_single _, fun _ h => h.1, fun _ h => ⟨h, h⟩⟩
  | .negAtom _, _, _, rfl => ⟨isPart_single _, fun _ h => h.1, fun _ h => ⟨h, h⟩⟩
  | .tensor a b, w, _, ⟨_, _, h₁, h₂, rfl⟩ => by
      obtain ⟨p₁, d₁, c₁⟩ := wit_basic h₁
      obtain ⟨p₂, d₂, c₂⟩ := wit_basic h₂
      refine ⟨isPart_union p₁ p₂ fun ℓ h h' =>
          formulaSites_apart a b w ℓ (d₁ ℓ h) (d₂ ℓ h'), fun ℓ h => ?_, fun ℓ h => ?_⟩
      · exact h.elim (fun h => .inl (d₁ ℓ h)) (fun h => .inr (d₂ ℓ h))
      · exact h.elim (fun h => .inl (c₁ ℓ h)) (fun h => .inr (c₂ ℓ h))
  | .par a b, w, _, ⟨_, _, _, _, h₁, h₂, _, _, rfl⟩ => by
      obtain ⟨p₁, d₁, c₁⟩ := wit_basic h₁
      obtain ⟨p₂, d₂, c₂⟩ := wit_basic h₂
      refine ⟨isPart_fuse p₁ p₂ (fun ℓ h h' =>
          formulaSites_apart a b w ℓ (d₁ ℓ h) (d₂ ℓ h')) _ _, fun ℓ h => ?_, fun ℓ h => ?_⟩
      · rcases h with h | h | ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl (d₁ ℓ h)
        · exact .inr (d₂ ℓ h)
        · exact .inl (d₁ ℓ (p₁.left h))
        · exact .inr (d₂ ℓ (p₂.left h))
      · exact h.elim (fun h => .inl (c₁ ℓ h)) (fun h => .inr (.inl (c₂ ℓ h)))

/-- **A formula has a witness partition.** -/
theorem wit_nonempty : ∀ (C : Formula) (w : SequentVertex), ∃ W, Wit C w W
  | .atom _, _ => ⟨_, rfl⟩
  | .negAtom _, _ => ⟨_, rfl⟩
  | .tensor a b, w => by
      obtain ⟨W₁, h₁⟩ := wit_nonempty a (child w .left)
      obtain ⟨W₂, h₂⟩ := wit_nonempty b (child w .right)
      exact ⟨_, W₁, W₂, h₁, h₂, rfl⟩
  | .par a b, w => by
      obtain ⟨W₁, h₁⟩ := wit_nonempty a (child w .left)
      obtain ⟨W₂, h₂⟩ := wit_nonempty b (child w .right)
      obtain ⟨x, hx⟩ := formulaSites_nonempty a (child w .left)
      obtain ⟨y, hy⟩ := formulaSites_nonempty b (child w .right)
      exact ⟨_, W₁, W₂, x, y, h₁, h₂, (wit_basic h₁).2.2 x hx, (wit_basic h₂).2.2 y hy, rfl⟩

/-- **A witness partition has a block.** -/
theorem wit_site {C : Formula} {w : SequentVertex} {W : Part} (h : Wit C w W) : ∃ ℓ, W ℓ ℓ :=
  let ⟨ℓ, hℓ⟩ := formulaSites_nonempty C w
  ⟨ℓ, (wit_basic h).2.2 ℓ hℓ⟩

end Witnesses

/-! ## H. Lemma 2: tests of `A ⅋ B` split by sides -/

section ParSplit

/-- **Two links between the same two stars close a cycle.** -/
theorem no_double {σ' : Signature} {Φ : RawConstellation σ'} {A : Bool → Nat → Prop}
    (hac : DependencyAcyclic Φ A) {i j p q p' q' : Nat} {x y x' y' : Term σ'}
    (hx : Φ.rayRef i p = some x) (hy : Φ.rayRef j p' = some y) (hd : Dual A x y)
    (hx' : Φ.rayRef i q = some x') (hy' : Φ.rayRef j q' = some y') (hd' : Dual A x' y')
    (hpq : p ≠ q) : False := by
  obtain ⟨r1, i1, v1⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨r2, -, v2⟩ := RawConstellation.exists_ray_of_rayRef hy
  obtain ⟨r3, i3, v3⟩ := RawConstellation.exists_ray_of_rayRef hx'
  obtain ⟨r4, -, v4⟩ := RawConstellation.exists_ray_of_rayRef hy'
  let e1 : DependencyEdge Φ A := ⟨i, j, r1, r2, by rw [v1, v2]; exact hd⟩
  let e2 : DependencyEdge Φ A := ⟨i, j, r3, r4, by rw [v3, v4]; exact hd'⟩
  let t : DependencyDart Φ A := ⟨e1, false⟩
  let u : DependencyDart Φ A := ⟨e2, true⟩
  have w : DependencyWalk t u := .cons rfl (fun hrev => by
    have := hrev.2.2.2
    change r3.index.val = r1.index.val at this
    omega) (.single u)
  exact hac t u w rfl

variable {N : Nat}

theorem union_comm (X Y : Part) : union X Y = union Y X :=
  funext fun _ => funext fun _ => propext Or.comm

theorem fuse_comm (W₁ W₂ : Part) (a b : StableSite) : fuse W₁ W₂ a b = fuse W₂ W₁ b a :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h =>
        h.elim (fun h => .inr (.inr (.inr h))) fun h => .inr (.inr (.inl h)),
      fun h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h =>
        h.elim (fun h => .inr (.inr (.inr h))) fun h => .inr (.inr (.inl h))⟩

/-- **A block meeting both sides of a `⅋`** would meet the fused block of a suitable fusion
twice: a double link, so no tree. -/
theorem par_split {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) {P : Part} (hP : IsPart P)
    (ho : Orth N (Wit (.par A B) w) P) {x y : StableSite} (hxy : P x y)
    (hx : formulaSites A (child w .left) x) (hy : formulaSites B (child w .right) y) : False := by
  obtain ⟨WA, hWA⟩ := wit_nonempty A (child w .left)
  obtain ⟨WB, hWB⟩ := wit_nonempty B (child w .right)
  obtain ⟨pA, dA, cA⟩ := wit_basic hWA
  obtain ⟨pB, dB, cB⟩ := wit_basic hWB
  have ha := cA x hx
  have hb := cB y hy
  have hF : Wit (.par A B) w (fuse WA WB x y) := ⟨WA, WB, x, y, hWA, hWB, ha, hb, rfl⟩
  have pF : IsPart (fuse WA WB x y) :=
    isPart_fuse pA pB (fun ℓ h h' => formulaSites_apart A B w ℓ (dA ℓ h) (dB ℓ h')) x y
  have hac := (ho _ hF).forest
  have e₁ : blockIndex (fuse WA WB x y) y = blockIndex (fuse WA WB x y) x :=
    blockIndex_eq pF (pF.symm (.inr (.inr (.inl ⟨ha, hb⟩))))
  have e₂ : blockIndex P y = blockIndex P x := blockIndex_eq hP (hP.symm hxy)
  have hNx := hN x (.inl hx)
  have hNy := hN y (.inr hy)
  have hne : x.key ≠ y.key := fun e =>
    formulaSites_apart A B w x hx (StableSite.key_injective e ▸ hy)
  have r₁ := incidence_left (Q := P) (show fuse WA WB x y x x from .inl ha) hNx
  have r₂ := incidence_right (P := fuse WA WB x y) (hP.left hxy) hNx
  have r₃ := incidence_left (Q := P) (show fuse WA WB x y y y from .inr (.inl hb)) hNy
  have r₄ := incidence_right (P := fuse WA WB x y) (hP.right hxy) hNy
  rw [e₁] at r₃
  rw [e₂] at r₄
  exact no_double hac r₁ r₂ (dual_site_stable x) r₃ r₄ (dual_site_stable y) hne

/-- **The contraction of a fusion against a partition of the other side** gives back the first
witness: `fuse W₁ W₂ a b ∘ P_B = W₁`, when `W₁` lies in `L₁` and `W₂`, `P_B` outside it. -/
theorem comp_fuse {L₁ : StableSite → Prop} {W₁ W₂ PB : Part} (h₁ : IsPart W₁) (h₂ : IsPart W₂)
    (hW₁ : ∀ ℓ, W₁ ℓ ℓ → L₁ ℓ) (hW₂ : ∀ ℓ, W₂ ℓ ℓ → ¬ L₁ ℓ) (hPB : ∀ ℓ, PB ℓ ℓ → ¬ L₁ ℓ)
    (hPBp : IsPart PB) {a b : StableSite} :
    comp (fuse W₁ W₂ a b) PB L₁ = W₁ := by
  -- sites on the far side of `a`'s block: that block, or outside `L₁`
  let S₁ : StableSite → Prop := fun z => W₁ z a ∨ ¬ L₁ z
  have inv : ∀ {z u : StableSite}, BlockPath (fuse W₁ W₂ a b) PB z u →
      (S₁ z ↔ S₁ u) ∧ (¬ S₁ z → W₁ z u) := by
    intro z u h
    induction h with
    | @left z u h =>
        rcases h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
        · have lz := hW₁ z (h₁.left h)
          have lu := hW₁ u (h₁.right h)
          refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, fun _ => h⟩
          · rcases hs with hs | hs
            · exact .inl (h₁.trans (h₁.symm h) hs)
            · exact (hs lz).elim
          · rcases hs with hs | hs
            · exact .inl (h₁.trans h hs)
            · exact (hs lu).elim
        · exact ⟨⟨fun _ => .inr (hW₂ u (h₂.right h)), fun _ => .inr (hW₂ z (h₂.left h))⟩,
            fun hn => (hn (.inr (hW₂ z (h₂.left h)))).elim⟩
        · exact ⟨⟨fun _ => .inr (hW₂ u (h₂.left h')), fun _ => .inl h⟩,
            fun hn => (hn (.inl h)).elim⟩
        · exact ⟨⟨fun _ => .inl h', fun _ => .inr (hW₂ z (h₂.left h))⟩,
            fun hn => (hn (.inr (hW₂ z (h₂.left h)))).elim⟩
    | @right z u h =>
        exact ⟨⟨fun _ => .inr (hPB u (hPBp.right h)), fun _ => .inr (hPB z (hPBp.left h))⟩,
          fun hn => (hn (.inr (hPB z (hPBp.left h)))).elim⟩
    | trans _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1, fun hn => h₁.trans (ih₁.2 hn) (ih₂.2 fun h => hn (ih₁.1.mpr h))⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨lx, fx, ly, -, hj⟩
    have wx : W₁ x x := by
      rcases fx with h | h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact (hW₂ x h lx).elim
      · exact h₁.left h
      · exact (hW₂ x (h₂.left h) lx).elim
    by_cases hs : S₁ x
    · have hsy := (inv hj).1.mp hs
      rcases hs with hs | hs
      · rcases hsy with hsy | hsy
        · exact h₁.trans hs (h₁.symm hsy)
        · exact (hsy ly).elim
      · exact (hs lx).elim
    · exact (inv hj).2 hs
  · intro h
    exact ⟨hW₁ x (h₁.left h), .inl (h₁.left h), hW₁ y (h₁.right h), .inl (h₁.right h),
      .left (.inl h)⟩

/-- **Gluing at the fused block (lemma 2's second half, one direction)**: if
`G(fuse W₁ W₂ a b, P_A ∪ P_B)` is a tree, so is `G(W₁, P_A)`. Lemma 3 with `Q` the fusion,
contracting `H(fuse, P_B)`. -/
theorem glue {L₁ : StableSite → Prop} {W₁ W₂ PA PB : Part} (h₁ : IsPart W₁) (h₂ : IsPart W₂)
    (hPA : IsPart PA) (hPB : IsPart PB) (hW₁ : ∀ ℓ, W₁ ℓ ℓ → L₁ ℓ) (hW₂ : ∀ ℓ, W₂ ℓ ℓ → ¬ L₁ ℓ)
    (hPAL : ∀ ℓ, PA ℓ ℓ → L₁ ℓ) (hPBL : ∀ ℓ, PB ℓ ℓ → ¬ L₁ ℓ) {a b : StableSite} (ha : W₁ a a)
    (hN : ∀ ℓ, Dom (fuse W₁ W₂ a b) PB ℓ → ℓ.key < N)
    (ht : Tree N (fuse W₁ W₂ a b) (union PA PB)) : Tree N W₁ PA := by
  have pF : IsPart (fuse W₁ W₂ a b) :=
    isPart_fuse h₁ h₂ (fun ℓ h h' => hW₂ ℓ h' (hW₁ ℓ h)) a b
  have S : Setting L₁ (fuse W₁ W₂ a b) PA PB := ⟨pF, hPA, hPB, hPAL, hPBL⟩
  have := (tree_compose S hN ht ⟨a, .inr ⟨hW₁ a ha, .inl ha⟩⟩).2.2
  rwa [comp_fuse h₁ h₂ hW₁ hW₂ hPBL hPB] at this

/-- **Lemma 2**: a partition of the sites of `A ⅋ B` in `W(A ⅋ B)^⊥` is the union of one of the
sites of `A` in `W(A)^⊥` and one of the sites of `B` in `W(B)^⊥`. Its blocks do not meet both sides
(`par_split`), and each side is orthogonal to the witness partitions of its side (`glue`). -/
theorem par_orth_split {N : Nat} {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) {P : Part} (hP : IsPart P)
    (hPd : ∀ ℓ, P ℓ ℓ → formulaSites (.par A B) w ℓ) (hPo : Orth N (Wit (.par A B) w) P) :
    ∃ PA PB, IsPart PA ∧ (∀ ℓ, PA ℓ ℓ → formulaSites A (child w .left) ℓ) ∧
      Orth N (Wit A (child w .left)) PA ∧ IsPart PB ∧
      (∀ ℓ, PB ℓ ℓ → formulaSites B (child w .right) ℓ) ∧ Orth N (Wit B (child w .right)) PB ∧
      P = union PA PB := by
  have hap : ∀ ℓ, formulaSites A (child w .left) ℓ → formulaSites B (child w .right) ℓ → False :=
    formulaSites_apart A B w
  have split : ∀ {x y : StableSite}, P x y →
      (formulaSites A (child w .left) x ∧ formulaSites A (child w .left) y) ∨
        (formulaSites B (child w .right) x ∧ formulaSites B (child w .right) y) := by
    intro x y h
    rcases hPd x (hP.left h) with hx | hx <;> rcases hPd y (hP.right h) with hy | hy
    · exact .inl ⟨hx, hy⟩
    · exact (par_split hN hP hPo h hx hy).elim
    · exact (par_split hN hP hPo (hP.symm h) hy hx).elim
    · exact .inr ⟨hx, hy⟩
  let PA : Part := fun x y => P x y ∧ formulaSites A (child w .left) x
  let PB : Part := fun x y => P x y ∧ formulaSites B (child w .right) x
  have hPAB : P = union PA PB := funext fun x => funext fun y => propext
    ⟨fun h => (split h).elim (fun hh => .inl ⟨h, hh.1⟩) (fun hh => .inr ⟨h, hh.1⟩),
      fun h => h.elim (·.1) (·.1)⟩
  have pA : IsPart PA :=
    ⟨fun ⟨h, hx⟩ => ⟨hP.symm h, ((split h).resolve_right fun hh => hap _ hx hh.1).2⟩,
      fun ⟨h, hx⟩ ⟨h', _⟩ => ⟨hP.trans h h', hx⟩⟩
  have pB : IsPart PB :=
    ⟨fun ⟨h, hx⟩ => ⟨hP.symm h, ((split h).resolve_left fun hh => hap _ hh.1 hx).2⟩,
      fun ⟨h, hx⟩ ⟨h', _⟩ => ⟨hP.trans h h', hx⟩⟩
  have dA : ∀ ℓ, PA ℓ ℓ → formulaSites A (child w .left) ℓ := fun _ h => h.2
  have dB : ∀ ℓ, PB ℓ ℓ → formulaSites B (child w .right) ℓ := fun _ h => h.2
  -- `P_A ∈ W(A)^⊥` and `P_B ∈ W(B)^⊥`, by gluing at the fused block
  have glued : ∀ {WA WB : Part}, Wit A (child w .left) WA → Wit B (child w .right) WB →
      ∃ a b, WA a a ∧ WB b b ∧ Tree N (fuse WA WB a b) (union PA PB) ∧
        ∀ ℓ, fuse WA WB a b ℓ ℓ → formulaSites (.par A B) w ℓ := by
    intro WA WB hWA hWB
    obtain ⟨a, ha⟩ := wit_site hWA
    obtain ⟨b, hb⟩ := wit_site hWB
    have hF : Wit (.par A B) w (fuse WA WB a b) := ⟨WA, WB, a, b, hWA, hWB, ha, hb, rfl⟩
    have ht := hPo _ hF
    rw [hPAB] at ht
    exact ⟨a, b, ha, hb, ht, (wit_basic hF).2.1⟩
  have oA : Orth N (Wit A (child w .left)) PA := by
    intro WA hWA
    obtain ⟨WB, hWB⟩ := wit_nonempty B (child w .right)
    obtain ⟨pWA, dWA, -⟩ := wit_basic hWA
    obtain ⟨pWB, dWB, -⟩ := wit_basic hWB
    obtain ⟨a, b, ha, -, ht, hF⟩ := glued hWA hWB
    exact glue (L₁ := formulaSites A (child w .left)) pWA pWB pA pB dWA
      (fun ℓ h h' => hap ℓ h' (dWB ℓ h)) dA (fun ℓ h h' => hap ℓ h' h.2) ha
      (fun ℓ h => h.elim (fun h => hN ℓ (hF ℓ h)) (fun h => hN ℓ (hPd ℓ h.1))) ht
  have oB : Orth N (Wit B (child w .right)) PB := by
    intro WB hWB
    obtain ⟨WA, hWA⟩ := wit_nonempty A (child w .left)
    obtain ⟨pWA, dWA, -⟩ := wit_basic hWA
    obtain ⟨pWB, dWB, -⟩ := wit_basic hWB
    obtain ⟨a, b, -, hb, ht, hF⟩ := glued hWA hWB
    rw [fuse_comm, union_comm] at ht
    rw [fuse_comm] at hF
    exact glue (L₁ := formulaSites B (child w .right)) pWB pWA pB pA dWB
      (fun ℓ h h' => hap ℓ (dWA ℓ h) h') dB (fun ℓ h h' => hap ℓ h.2 h') hb
      (fun ℓ h => h.elim (fun h => hN ℓ (hF ℓ h)) (fun h => hN ℓ (hPd ℓ h.1))) ht
  exact ⟨PA, PB, pA, dA, oA, pB, dB, oB, hPAB⟩

end ParSplit

/-! ## I. The partition theorem -/

section Theorem

/-- **At most one link: a forest.** A walk of two traversals through one link goes back, and one
traversal joins a positive star to a negative one. -/
theorem forest_of_subsingleton {N : Nat} {P Q : Part}
    (h : ∀ ℓ ℓ', P ℓ ℓ → Q ℓ ℓ → P ℓ' ℓ' → Q ℓ' ℓ' → ℓ = ℓ') : Forest N P Q := by
  have refs : ∀ d : DependencyDart (incidence N P Q) selectStable, ∃ ℓ, P ℓ ℓ ∧ Q ℓ ℓ ∧
      ((d.tailRef = (2 * blockIndex P ℓ, ℓ.key) ∧
          d.headRef = (2 * blockIndex Q ℓ + 1, ℓ.key)) ∨
        (d.tailRef = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧
          d.headRef = (2 * blockIndex P ℓ, ℓ.key))) := fun d => by
    obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
    obtain ⟨ℓ, hp, hq, H⟩ := incidence_dual hv hw hd
    exact ⟨ℓ, hp, hq, H.elim (fun ⟨a, b, _⟩ => .inl ⟨a, b⟩) (fun ⟨a, b, _⟩ => .inr ⟨a, b⟩)⟩
  intro t l w hcl
  cases w with
  | single =>
      obtain ⟨ℓ, -, -, H⟩ := refs t
      have e₁ : t.tail = t.tailRef.1 := rfl
      have e₂ : t.head = t.headRef.1 := rfl
      rcases H with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at e₁ <;> rw [b] at e₂ <;> simp only at e₁ e₂ <;>
        omega
  | @cons _ u _ chain forward _ =>
      obtain ⟨ℓ, hp, hq, H⟩ := refs t
      obtain ⟨ℓ', hp', hq', H'⟩ := refs u
      obtain rfl := h ℓ ℓ' hp hq hp' hq'
      have c : u.tailRef.1 = t.headRef.1 := chain
      apply forward
      rw [DependencyDart.reverses_iff]
      rcases H with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases H' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [a', b] at c <;> simp only at c
      · omega
      · exact ⟨a'.trans b.symm, b'.trans a.symm⟩
      · exact ⟨a'.trans b.symm, b'.trans a.symm⟩
      · omega

/-- **A bound on the keys of a formula's sites**, as `partition_tree` asks. -/
theorem keys_bounded : ∀ (C : Formula) (w : SequentVertex),
    ∃ N, ∀ ℓ, formulaSites C w ℓ → ℓ.key < N
  | .atom _, w => ⟨(StableSite.address w).key + 1, fun ℓ h => by subst h; omega⟩
  | .negAtom _, w => ⟨(StableSite.address w).key + 1, fun ℓ h => by subst h; omega⟩
  | .tensor a b, w => by
      obtain ⟨N₁, h₁⟩ := keys_bounded a (child w .left)
      obtain ⟨N₂, h₂⟩ := keys_bounded b (child w .right)
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩
  | .par a b, w => by
      obtain ⟨N₁, h₁⟩ := keys_bounded a (child w .left)
      obtain ⟨N₂, h₂⟩ := keys_bounded b (child w .right)
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩

/-- **The partition theorem for `C` at `w`**, as a statement: with `N` bounding the keys of `C`'s
sites, every `P ∈ W(C)^⊥` and `Q ∈ W(C^⊥)^⊥` on `C`'s sites, not both empty, are orthogonal. -/
def PartitionTheorem (N : Nat) (C : Formula) (w : SequentVertex) : Prop :=
  (∀ ℓ, formulaSites C w ℓ → ℓ.key < N) → ∀ P Q : Part, IsPart P → IsPart Q →
    (∀ ℓ, P ℓ ℓ → formulaSites C w ℓ) → (∀ ℓ, Q ℓ ℓ → formulaSites C w ℓ) →
    Orth N (Wit C w) P → Orth N (Wit C.dual w) Q → (∃ ℓ, Dom P Q ℓ) → Tree N P Q

/-- **A formula and its dual have the same leaf sites.** -/
theorem sites_dual : ∀ (C : Formula) (w : SequentVertex),
    formulaSites C.dual w = formulaSites C w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      show sitesUnion _ _ = sitesUnion _ _
      rw [sites_dual a, sites_dual b]
  | .par a b, w => by
      show sitesUnion _ _ = sitesUnion _ _
      rw [sites_dual a, sites_dual b]

theorem wit_dual_basic {C : Formula} {w : SequentVertex} {W : Part} (h : Wit C.dual w W) :
    IsPart W ∧ (∀ ℓ, W ℓ ℓ → formulaSites C w ℓ) := by
  have := wit_basic h
  rw [sites_dual] at this
  exact ⟨this.1, this.2.1⟩

/-- **Lemma 1, literals**: on one site, any two partitions, not both empty, are orthogonal. -/
theorem partitionTheorem_literal {N : Nat} {C : Formula} {w : SequentVertex}
    (hC : ∀ ℓ, formulaSites C w ℓ → ℓ = .address w) : PartitionTheorem N C w := by
  intro _ P Q _ _ hPd hQd _ _ hne
  refine ⟨forest_of_subsingleton fun ℓ ℓ' h _ h' _ =>
    (hC ℓ (hPd ℓ h)).trans (hC ℓ' (hPd ℓ' h')).symm, fun x y hx hy => ?_, hne⟩
  have ex : x = .address w := hx.elim (fun h => hC x (hPd x h)) (fun h => hC x (hQd x h))
  have ey : y = .address w := hy.elim (fun h => hC y (hPd y h)) (fun h => hC y (hQd y h))
  obtain rfl : x = y := ex.trans ey.symm
  exact BlockPath.refl hx

/-- **The statement for `C` is the statement for `C^⊥`**, as orthogonality is symmetric and
`C^⊥⊥ = C`. -/
theorem partitionTheorem_dual {N : Nat} {C : Formula} {w : SequentVertex}
    (h : PartitionTheorem N C w) : PartitionTheorem N C.dual w := by
  intro hN P Q hP hQ hPd hQd hPo hQo hne
  rw [sites_dual] at hN hPd hQd
  rw [Formula.dual_dual] at hQo
  exact (h hN Q P hQ hP hQd hPd hQo hPo (let ⟨ℓ, h⟩ := hne; ⟨ℓ, h.symm⟩)).symm

/-- **The `⅋` step**: from the statement for `A` and for `B`, the statement for `A ⅋ B`. Lemma 2
splits `P`; lemma 3 moves `Q`'s orthogonality to `A` against each `Y_B`, then to `B` against
`P_A`. -/
theorem partitionTheorem_par {N : Nat} {A B : Formula} {w : SequentVertex}
    (hA : PartitionTheorem N A (child w .left)) (hB : PartitionTheorem N B (child w .right)) :
    PartitionTheorem N (.par A B) w := by
  intro hN P Q hP hQ hPd hQd hPo hQo _
  have hap : ∀ ℓ, formulaSites A (child w .left) ℓ → formulaSites B (child w .right) ℓ → False :=
    formulaSites_apart A B w
  have hNA : ∀ ℓ, formulaSites A (child w .left) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inl h)
  have hNB : ∀ ℓ, formulaSites B (child w .right) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr h)
  -- (a) lemma 2: `P` splits by sides, `P_A ∈ W(A)^⊥` and `P_B ∈ W(B)^⊥`
  obtain ⟨PA, PB, pA, dA, oA, pB, dB, oB, rfl⟩ := par_orth_split hN hP hPd hPo
  -- (b) for each `Y_B`: lemma 3 against every `Y_A`, the statement for `A`, lemma 3 back
  have stepB : ∀ {YB : Part}, Wit B.dual (child w .right) YB →
      NoEmpty Q YB (formulaSites A (child w .left)) ∧ Tree N Q (union PA YB) := by
    intro YB hYB
    obtain ⟨pYB, dYB⟩ := wit_dual_basic hYB
    have hNq : ∀ ℓ, Dom Q YB ℓ → ℓ.key < N := fun ℓ h =>
      h.elim (fun h => hN ℓ (hQd ℓ h)) (fun h => hNB ℓ (dYB ℓ h))
    have each : ∀ {YA : Part}, Wit A.dual (child w .left) YA →
        Forest N Q YB ∧ NoEmpty Q YB (formulaSites A (child w .left)) ∧
          Tree N (comp Q YB (formulaSites A (child w .left))) YA := by
      intro YA hYA
      obtain ⟨pYA, dYA⟩ := wit_dual_basic hYA
      obtain ⟨ℓ, hℓ⟩ := wit_site hYA
      exact tree_compose ⟨hQ, pYA, pYB, dYA, fun ℓ h h' => hap ℓ h' (dYB ℓ h)⟩ hNq
        (hQo _ ⟨YA, YB, hYA, hYB, rfl⟩).symm ⟨ℓ, .inl hℓ⟩
    obtain ⟨YA₀, hYA₀⟩ := wit_nonempty A.dual (child w .left)
    obtain ⟨hf, hne, -⟩ := each hYA₀
    obtain ⟨y₀, hy₀⟩ := wit_site hYB
    obtain ⟨x₀, lx₀, qx₀, -⟩ := hne y₀ (.inr hy₀)
    have ht := hA hNA PA _ pA (isPart_comp hQ pYB) dA (fun _ h => h.1) oA
      (fun YA hYA => (each hYA).2.2.symm) ⟨x₀, .inr (comp_self lx₀ qx₀)⟩
    exact ⟨hne, tree_of_compose ⟨hQ, pA, pYB, dA, fun ℓ h h' => hap ℓ h' (dYB ℓ h)⟩ hNq hf hne
      ht.symm⟩
  -- (c) lemma 3 against every `Y_B` with `P_A` contracted, the statement for `B`, lemma 3 back
  have hNq' : ∀ ℓ, Dom Q PA ℓ → ℓ.key < N := fun ℓ h =>
    h.elim (fun h => hN ℓ (hQd ℓ h)) (fun h => hNA ℓ (dA ℓ h))
  have each' : ∀ {YB : Part}, Wit B.dual (child w .right) YB →
      Forest N Q PA ∧ NoEmpty Q PA (formulaSites B (child w .right)) ∧
        Tree N (comp Q PA (formulaSites B (child w .right))) YB := by
    intro YB hYB
    obtain ⟨pYB, dYB⟩ := wit_dual_basic hYB
    obtain ⟨ℓ, hℓ⟩ := wit_site hYB
    have ht := (stepB hYB).2
    rw [union_comm] at ht
    exact tree_compose ⟨hQ, pYB, pA, dYB, fun ℓ h h' => hap ℓ (dA ℓ h) h'⟩ hNq' ht
      ⟨ℓ, .inl hℓ⟩
  obtain ⟨YB₀, hYB₀⟩ := wit_nonempty B.dual (child w .right)
  obtain ⟨hf, hne, -⟩ := each' hYB₀
  -- `Q` has a site, by `(b)`
  obtain ⟨y₀, hy₀⟩ := wit_site hYB₀
  obtain ⟨q₀, -, hq₀, -⟩ := (stepB hYB₀).1 y₀ (.inr hy₀)
  obtain ⟨x₀, lx₀, qx₀, -⟩ := hne q₀ (.inl hq₀)
  have ht := hB hNB PB _ pB (isPart_comp hQ pA) dB (fun _ h => h.1) oB
    (fun YB hYB => (each' hYB).2.2.symm) ⟨x₀, .inr (comp_self lx₀ qx₀)⟩
  have hfin := tree_of_compose ⟨hQ, pB, pA, dB, fun ℓ h h' => hap ℓ (dA ℓ h) h'⟩ hNq' hf hne
    ht.symm
  rw [union_comm]
  exact hfin.symm

/-- **The partition theorem, for every formula**, by induction: literals by lemma 1, `⅋` by
`partitionTheorem_par`, `⊗` as the `⅋` step of the duals (`partitionTheorem_dual`). -/
theorem partitionTheorem_all (N : Nat) :
    ∀ (C : Formula) (w : SequentVertex), PartitionTheorem N C w
  | .atom _, _ => partitionTheorem_literal fun _ h => h
  | .negAtom _, _ => partitionTheorem_literal fun _ h => h
  | .par a b, _ => partitionTheorem_par (partitionTheorem_all N a _) (partitionTheorem_all N b _)
  | .tensor a b, w => by
      have h := partitionTheorem_dual (partitionTheorem_par (w := w)
        (partitionTheorem_dual (partitionTheorem_all N a (child w .left)))
        (partitionTheorem_dual (partitionTheorem_all N b (child w .right))))
      rwa [show (Formula.par a.dual b.dual).dual = .tensor a b by
        simp only [Formula.dual, Formula.dual_dual]] at h

/-- **The partition theorem.** For every MLL formula `C` at the address `w`, with `N` bounding the
keys of its sites: if `P` is orthogonal to every witness partition of `C` and `Q` to every one of
`C^⊥`, both with their domains in the sites of `C` and not both empty, then `P` and `Q` are
orthogonal: their bipartite incidence multigraph is a tree (`Tree`: acyclic, connected, with a
vertex). -/
theorem partition_tree {N : Nat} {C : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P) (hQ : IsPart Q)
    (hPd : ∀ ℓ, P ℓ ℓ → formulaSites C w ℓ) (hQd : ∀ ℓ, Q ℓ ℓ → formulaSites C w ℓ)
    (hPo : Orth N (Wit C w) P) (hQo : Orth N (Wit C.dual w) Q) (hne : ∃ ℓ, Dom P Q ℓ) :
    Tree N P Q :=
  partitionTheorem_all N C w hN P Q hP hQ hPd hQd hPo hQo hne

end Theorem

end TranscendentalSyntax.MLL.SitePartition
