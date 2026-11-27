import Experiments.LocalisedStellar.LinearTests
import TranscendentalSyntax.PartitionForestCount

/-!
# The localised stellar model: the pairings of linear members, and the fibres of the forgetful map

**Linearity of variables does not imply binarity of stars.** A linear member pairs its leaves
(`pairPart`: two leaves in one block when one star carries one variable at both), and groups the
pairs into stars (`starPartition`). The pairing of a linear member is a linking: each leaf has
exactly one other leaf in its block, of the opposite sign and on the same atom
(`pairPart_linking`). The pairing refines the grouping (`pairPart_le_starPartition`). The
forgetful map keeps the pairing and forgets the grouping.

**The image, in Lean** (`linMember_pairing_forest`): the pairing of a linear member is a forest
with every member of the dual witness family, since splitting each star into its pairs refines a
tree to a forest (`SitePartition.forest_mono`). That this makes the pairing an MLL+MIX proof net
(acyclic in every switching) is a hand step, not proved here (#58 issuecomment-7199501107).

**The fibres** (`linMember_iff_forest_count`): a G-shaped constellation with linear classes is a
linear member exactly when its grouping is a forest with every member of the dual witness family
and has `k⊗ + 1` blocks. The proof is Euler's formula for two partitions
(`SitePartition.tree_iff_forest_count`, in the main library's `PartitionForestCount`): `G(W, P)`
has the `n` leaves as links and `(n - k⊗) + #blocks(P)` vertices. So over a pairing, the groupings
that the tree condition admits are those with `k⊗ + 1` groups that create no cycle with any member
of the family. With no tensor, every sign-tested member has one star
(`starCount_eq_one_of_noTensor`).

**An example** (`fusedStar_splitStars_same_pairPart`): at `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, the fused
linear star and the two binary stars have the same pairing (`pairPart_splitStars`); the first is a
linear member (`fusedStar_linMember`) and the second is not a member (`splitStars_not_placed`).

**Not in Lean** (by hand, #58 issuecomment-7199501107 and issuecomment-7201809465):
- the other inclusion of the image: every MLL+MIX proof net is the pairing of a linear member
  (Fleury–Retoré's sequentialisation for MLL+MIX, then MIX by axiom fusion in G_lin,
  `GLinProvCF.mix` of `LocalisedStellar.LinearCalculus`, and the pairing of the resulting net);
- the compositional correspondence of the forgetful map: that the pairing of a composite is the
  composite of the pairings;
- the criterion for the groupings that keep acyclicity with one member `W` of the family (the
  bipartite graph of the groups and the components of `G(W, pairing)`, one edge per pair, is a
  forest).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.LinearTests`, `LocalisedStellar.VariableMembers`, `LocalisedStellar.GNetCells`,
`LocalisedStellar.MemberCount` and `LocalisedStellar.FusedWires`, through their theorems, and of
the main library's `PartitionForestCount`, `PartitionTreeCount`, `CellNetPartitions` and
`DerivationPartitions`.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/LinearPairings.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for
these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- Euler's formula for two partitions, the probe's section `Euler`, is the main library's
  `PartitionForestCount`, in `SitePartition`, where the probe's `ForestHyp` is `ForestCountHyp`;
- one name: the probe's `review19_example` is `fusedStar_splitStars_same_pairPart`, a name that
  states it;
- not ported, as no promoted result uses it: `isPart_pairPart`, that the pairing is a partition;
- the imports: `LocalisedStellar.LinearTests` and the main library's `PartitionForestCount`, both
  used, where the probe imported its `Probe.LinearComposition`, of which the module uses
  nothing;
- the docstring of `linMember_pairing_forest` no longer calls the image MLL+MIX-correct in Lean:
  that step is by hand; the header is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Forest Dom Orth DualWitFamily blockCount edgeCount forest_mono
  siteCount_congr tree_count tree_iff_forest_count dualWitFamily_basic)

open Classical

/-! ## The pairing of a constellation -/

section Pairing

variable {Θ : Placement} {Ψ Φ : RawConstellation signature}

/-- **The pairing of a constellation**: two leaves in one block when one star carries one variable
at both. For a linear member, its blocks are pairs of a positive and a negative leaf. -/
def pairPart (Ψ : RawConstellation signature) : Part :=
  fun x y => ∃ (k p p' : Nat) (b b' : Bool) (z : Nat),
    Ψ.rayRef k p = some (siteRay b x (.var z)) ∧ Ψ.rayRef k p' = some (siteRay b' y (.var z))

/-- **The pairing refines the grouping**: a class is in one star. -/
theorem pairPart_le_starPartition (hv : VariableSide Θ Ψ) {x y : StableSite}
    (h : pairPart Ψ x y) : starPartition Ψ (placedSign Θ) x y := by
  obtain ⟨k, p, p', b, b', z, h₁, h₂⟩ := h
  obtain ⟨-, -, rfl⟩ := hv.side.rayRef_siteRay h₁
  obtain ⟨-, -, rfl⟩ := hv.side.rayRef_siteRay h₂
  exact ⟨k, ⟨p, _, h₁⟩, ⟨p', _, h₂⟩⟩

/-- **The pairing of a linear member is a linking**: each leaf has exactly one other leaf in its
block, of the opposite sign and on the same atom. -/
theorem pairPart_linking (hv : VariableSide Θ Ψ)
    (hc : VariableClasses Θ Ψ) (hl : LinClasses Ψ) {x : StableSite} (hx : placedSites Θ x) :
    ∃ y, y ≠ x ∧ pairPart Ψ x y ∧ placedSign Θ y = !placedSign Θ x ∧
      (∃ i, PlacedAtom Θ x i ∧ PlacedAtom Θ y i) ∧ ∀ y', pairPart Ψ x y' → y' = x ∨ y' = y := by
  obtain ⟨k, p, t, hk⟩ := hv.cover x hx
  obtain ⟨z, rfl⟩ := hv.vars hk
  obtain ⟨p', y, hy, huniq⟩ := hl hk
  obtain ⟨-, -, hsy⟩ := hv.side.rayRef_siteRay hy
  have hyx : y ≠ x := fun e => by
    subst e
    have := (ray_unique hv hk hy).2.2.1
    cases h : placedSign Θ y <;> rw [h] at this <;> simp at this
  refine ⟨y, hyx, ⟨k, p, p', _, _, z, hk, hy⟩, hsy.symm, (hc hk hy).1, fun y' hxy' => ?_⟩
  obtain ⟨k₁, q, q', c, c', z₁, h₁, h₂⟩ := hxy'
  obtain ⟨rfl, rfl, -, e⟩ := ray_unique hv hk h₁
  obtain rfl := Term.var.inj e
  rcases huniq h₂ with rfl | rfl
  · exact .inl (siteRay_inj (Option.some.inj (h₂.symm.trans hk))).2.1
  · exact .inr (siteRay_inj (Option.some.inj (h₂.symm.trans hy))).2.1

/-- **The pairing of a linear member is a forest with every member of the dual witness
family**, since it refines the member's grouping, which is a tree with each (`forest_mono`). That
this makes the pairing an MLL+MIX proof net (acyclic in every switching) is a hand step, not
proved here. -/
theorem linMember_pairing_forest (hΘ : PlacedApart Θ) (h : LinMember Θ Φ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part} (hW : DualWitFamily Θ W) :
    Forest N W (pairPart (erasePlain Φ)) := by
  have hv := (variableSide_of_signTested hΘ h.1).1
  exact forest_mono (dualWitFamily_basic hΘ hW).1 (isPart_starPartition ⟨hv.side.uniq⟩)
    (fun _ _ h => h) (fun _ _ h => pairPart_le_starPartition hv h) (hv.tree N hN W hW).forest

end Pairing

/-! ## The fibres: which groupings the tree condition admits -/

section Fibres

variable {Θ : Placement} {Ψ : RawConstellation signature}

/-- **The links of `G(W, P)`**: every leaf, for a member `W` of the dual witness family and the
star partition of a constellation holding every leaf. -/
theorem edgeCount_dualWitFamily (hΘ : PlacedApart Θ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part} (hW : DualWitFamily Θ W)
    (hcov : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Ψ (placedSign Θ) k ℓ) :
    edgeCount N W (starPartition Ψ (placedSign Θ)) = placedLeafCount Θ := by
  rw [← siteCount_placedSites Θ hΘ hN]
  refine siteCount_congr fun x _ => ⟨fun h => (dualWitFamily_basic hΘ hW).2.1 x h.1, fun hx => ?_⟩
  obtain ⟨k, hk⟩ := hcov x hx
  exact ⟨(dualWitFamily_basic hΘ hW).2.2 x hx, starPartition_self hk⟩

/-- **The fibre criterion**: a G-shaped constellation with linear classes (every G-net condition
but the tree condition) is a linear member exactly when, for every bound of the keys, its
grouping is a forest with every member of the dual witness family and has `k⊗ + 1` blocks. By
Euler's formula (`tree_iff_forest_count`): `G(W, P)` has the `n` leaves as links and
`(n - k⊗) + #blocks(P)` vertices. -/
theorem linMember_iff_forest_count (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (hG : GShape Θ Ψ)
    (hl : LinClasses Ψ) :
    LinMember Θ Ψ ↔ ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
      (∀ W, DualWitFamily Θ W → Forest N W (starPartition Ψ (placedSign Θ))) ∧
        blockCount N (starPartition Ψ (placedSign Θ)) = placedTensors Θ + 1 := by
  have hloc : Located (placedSites Θ) Ψ := hG.side.universe hG.support.choose_spec |>.2
  have hP : IsPart (starPartition Ψ (placedSign Θ)) := isPart_starPartition ⟨hG.side.uniq⟩
  have hdom : ∀ {N : Nat}, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → ∀ {W : Part},
      DualWitFamily Θ W → ∀ x, Dom W (starPartition Ψ (placedSign Θ)) x → x.key < N :=
    fun hN W hW x hx => hN x (hx.elim (fun h => (dualWitFamily_basic hΘ hW).2.1 x h)
      (fun h => hloc.mem_of_starPartition h))
  have count : ∀ {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part},
      DualWitFamily Θ W →
        (edgeCount N W (starPartition Ψ (placedSign Θ)) + 1 =
            blockCount N W + blockCount N (starPartition Ψ (placedSign Θ)) ↔
          blockCount N (starPartition Ψ (placedSign Θ)) = placedTensors Θ + 1) := by
    intro N hN W hW
    rw [edgeCount_dualWitFamily hΘ hN hW hG.cover]
    have := (dualWitFamily_facts hW hΘ hN).2.2
    omega
  constructor
  · intro h N hN
    have hv := (variableSide_of_signTested hΘ h.1).1
    rw [hG.erased] at hv
    obtain ⟨W₀, hW₀⟩ := SitePartition.exists_dualWitFamily Θ
    refine ⟨fun W hW => (hv.tree N hN W hW).forest, ?_⟩
    have ht := hv.tree N hN W₀ hW₀
    exact (count hN hW₀).mp (tree_count (dualWitFamily_basic hΘ hW₀).1 hP (hdom hN hW₀) ht)
  · intro h
    have htree : ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
        Orth N (DualWitFamily Θ) (starPartition Ψ (placedSign Θ)) := by
      intro N hN W hW
      obtain ⟨hf, hc⟩ := h N hN
      obtain ⟨c₀, hc₀⟩ := SitePartition.formulaSites_nonempty (Θ.head hne).1 (Θ.head hne).2
      refine (tree_iff_forest_count (dualWitFamily_basic hΘ hW).1 hP (hdom hN hW)).mpr
        ⟨hf W hW, ⟨c₀, .inl ((dualWitFamily_basic hΘ hW).2.2 c₀
          ⟨Θ.head hne, List.head_mem hne, hc₀⟩)⟩, (count hN hW).mpr hc⟩
    have hv : VariableSide Θ Ψ := ⟨hG.support, hG.side, hG.cover, hG.vars, hG.holds, htree⟩
    have hs : SignTested Θ Ψ := by
      have := signTested_of_variableSide (Φ := Ψ) hΘ (by rw [hG.erased]; exact hv)
        (by rw [hG.erased]; exact hG.classes) (by rw [hG.erased]; exact hG.polar)
      exact this
    exact ⟨hs, by rw [hG.erased]; exact @hl⟩

end Fibres

/-! ## Placements with no tensor, and an example of two groupings of one pairing -/

section Example

variable {Θ : Placement} {Φ : RawConstellation signature} {i j : Nat}

/-- **With no tensor, every sign-tested member has one star** (`member_count`: `m + d = k⊗ + 1`,
with no missing leaf). So over any pairing, the only grouping the tree condition admits is the
one star of all the pairs. -/
theorem starCount_eq_one_of_noTensor (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (h0 : placedTensors Θ = 0) (h : SignTested Θ Φ) {M : Nat} (hM : Φ.SupportBelow M) :
    starCount M Φ = 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hc := member_count hΘ hne h.1 hM hN
  rw [missingCount_eq_zero hΘ (isAdmissibleArrow_of_signTest hΘ h.1 h.2) N, h0] at hc
  omega

/-- **The fused star has linear classes**: `x` at the leaves of `Xᵢ` and `Xᵢ^⊥`, `y` at those of
`Xⱼ` and `Xⱼ^⊥`, each once with each sign. -/
theorem fusedStar_linClasses : LinClasses fusedStar := by
  intro k p b ℓ z hr
  obtain ⟨rfl, hp, e⟩ := fusedStar_rayRef.mp hr
  have uniq : ∀ {q : Nat} {b' : Bool} {ℓ'' : StableSite} {z' : Nat},
      fusedStar.rayRef 0 q = some (siteRay b' ℓ'' (.var z')) →
        (z' = 0 ∧ (q = 0 ∨ q = 1)) ∨ (z' = 1 ∧ (q = 2 ∨ q = 3)) := by
    intro q b' ℓ'' z' hq
    obtain ⟨-, hq', e''⟩ := fusedStar_rayRef.mp hq
    rcases fusedRay_cases hq' with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;>
      rw [e3] at e'' <;> obtain ⟨-, -, ez'⟩ := siteRay_inj e'' <;>
      obtain rfl := (Term.var.inj ez').symm
    · exact .inl ⟨rfl, .inl rfl⟩
    · exact .inl ⟨rfl, .inr rfl⟩
    · exact .inr ⟨rfl, .inl rfl⟩
    · exact .inr ⟨rfl, .inr rfl⟩
  rcases fusedRay_cases hp with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
    rw [e'] at e <;> obtain ⟨rfl, rfl, ez⟩ := siteRay_inj e <;>
    obtain rfl := (Term.var.inj ez).symm
  · refine ⟨1, rootSite 1, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd h (by omega)
  · refine ⟨0, rootSite 0, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact .inr h
    · exact .inl h
    · exact absurd h (by omega)
  · refine ⟨3, rootSite 3, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact absurd h (by omega)
    · exact .inl h
    · exact .inr h
  · refine ⟨2, rootSite 2, fusedStar_rayRef_of (by omega), fun {q b' ℓ''} hq => ?_⟩
    rcases uniq hq with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact absurd h (by omega)
    · exact .inr h
    · exact .inl h

/-- **The fused star is a linear member** of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`: sign-tested
(`fusedStar_signTestedAt`), with linear classes. -/
theorem fusedStar_linMember (i j : Nat) :
    LinMember (rootPlacement (fusedSequent i j) 0) fusedStar := by
  refine ⟨(fusedStar_signTestedAt i j).2, ?_⟩
  rw [erasePlain_eq_self_of_not_plain fun k p x hx => by
    obtain ⟨-, hp, rfl⟩ := fusedStar_rayRef.mp hx
    rcases fusedRay_cases hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      exact siteRay_not_plain]
  exact @fusedStar_linClasses

/-- **The two binary stars with the fused star's pairing**: `[+0(x), −1(x)]` and
`[+2(y), −3(y)]`. -/
def splitStars : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (fusedRay 0) (fusedRay 1),
    binaryStar (fusedRay 2) (fusedRay 3)]

theorem splitStars_rayRef {k p : Nat} {x : Term signature} :
    splitStars.rayRef k p = some x ↔
      (k = 0 ∧ p < 2 ∧ x = fusedRay p) ∨ (k = 1 ∧ p < 2 ∧ x = fusedRay (p + 2)) := by
  unfold splitStars RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    match k, h with
    | 0, h =>
        simp only [List.getElem?_cons_zero, binaryStar] at h
        by_cases hp : p < 2
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          refine .inl ⟨rfl, hp, ?_⟩
          rw [← h]
          rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
        · simp [hp] at h
    | 1, h =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, binaryStar] at h
        by_cases hp : p < 2
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          refine .inr ⟨rfl, hp, ?_⟩
          rw [← h]
          rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
        · simp [hp] at h
    | k + 2, h => simp at h
  · rintro (⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩)
    · simp only [List.getElem?_cons_zero, binaryStar, hp, ↓reduceDIte, Option.some.injEq]
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, binaryStar, hp, ↓reduceDIte,
        Option.some.injEq]
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl

/-- **The two binary stars have the fused star's pairing.** -/
theorem pairPart_splitStars : pairPart splitStars = pairPart fusedStar := by
  funext x y
  apply propext
  constructor
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    rcases splitStars_rayRef.mp h₁ with ⟨rfl, hp, e₁⟩ | ⟨rfl, hp, e₁⟩ <;>
      rcases splitStars_rayRef.mp h₂ with ⟨hk, hp', e₂⟩ | ⟨hk, hp', e₂⟩ <;>
      try (exact absurd hk (by omega))
    · exact ⟨0, p, p', b, b', z, by rw [e₁]; exact fusedStar_rayRef_of (by omega),
        by rw [e₂]; exact fusedStar_rayRef_of (by omega)⟩
    · exact ⟨0, p + 2, p' + 2, b, b', z, by rw [e₁]; exact fusedStar_rayRef_of (by omega),
        by rw [e₂]; exact fusedStar_rayRef_of (by omega)⟩
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    obtain ⟨rfl, hp, e₁⟩ := fusedStar_rayRef.mp h₁
    obtain ⟨-, hp', e₂⟩ := fusedStar_rayRef.mp h₂
    have var : ∀ {q : Nat} {c : Bool} {ℓ : StableSite}, q < 4 →
        fusedRay q = siteRay c ℓ (.var z) → (z = 0 ∧ q < 2) ∨ (z = 1 ∧ 2 ≤ q) := by
      intro q c ℓ hq e
      rcases fusedRay_cases hq with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;>
        rw [e3] at e <;> obtain ⟨-, -, ez⟩ := siteRay_inj e <;>
        obtain rfl := (Term.var.inj ez).symm
      · exact .inl ⟨rfl, by omega⟩
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr ⟨rfl, by omega⟩
      · exact .inr ⟨rfl, by omega⟩
    rcases var hp e₁.symm with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
      rcases var hp' e₂.symm with ⟨hz, hq'⟩ | ⟨hz, hq'⟩ <;> try (exact absurd hz (by omega))
    · exact ⟨0, p, p', b, b', 0, splitStars_rayRef.mpr (.inl ⟨rfl, hq, e₁⟩),
        splitStars_rayRef.mpr (.inl ⟨rfl, hq', e₂⟩)⟩
    · refine ⟨1, p - 2, p' - 2, b, b', 1, splitStars_rayRef.mpr (.inr ⟨rfl, by omega, ?_⟩),
        splitStars_rayRef.mpr (.inr ⟨rfl, by omega, ?_⟩)⟩
      · rw [show p - 2 + 2 = p by omega]
        exact e₁
      · rw [show p' - 2 + 2 = p' by omega]
        exact e₂

theorem splitStars_supportBelow : splitStars.SupportBelow 2 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simpa using this

theorem starCount_splitStars : starCount 2 splitStars = 2 := by
  unfold starCount
  rw [SitePartition.keyCount_succ, SitePartition.keyCount_succ, SitePartition.keyCount]
  have h0 : (splitStars 0).isSome = true := RawConstellation.ofList_isSome_iff.mpr (by simp)
  have h1 : (splitStars 1).isSome = true := RawConstellation.ofList_isSome_iff.mpr (by simp)
  simp [h0, h1]

/-- **The two binary stars are not a member** of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`: a member there has one
star more than its missing leaves, and the placement has no tensor (`member_count`). -/
theorem splitStars_not_placed (i j : Nat) :
    ¬ placed (rootPlacement (fusedSequent i j) 0) splitStars := by
  intro h
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (rootPlacement (fusedSequent i j) 0)
  have hne : rootPlacement (fusedSequent i j) 0 ≠ [] := List.cons_ne_nil _ _
  have hc := member_count (rootPlacement_apart _ 0) hne h splitStars_supportBelow hN
  rw [starCount_splitStars] at hc
  have h0 : placedTensors (rootPlacement (fusedSequent i j) 0) = 0 := rfl
  omega

/-- **Two groupings of one pairing**: at `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, the fused linear star and the two
binary stars have the same pairing; the first is a linear member and the second is not a member.
-/
theorem fusedStar_splitStars_same_pairPart (i j : Nat) :
    pairPart splitStars = pairPart fusedStar ∧
      LinMember (rootPlacement (fusedSequent i j) 0) fusedStar ∧
        ¬ placed (rootPlacement (fusedSequent i j) 0) splitStars :=
  ⟨pairPart_splitStars, fusedStar_linMember i j, splitStars_not_placed i j⟩

end Example

end TranscendentalSyntax.MLL.LocalisedStellar
