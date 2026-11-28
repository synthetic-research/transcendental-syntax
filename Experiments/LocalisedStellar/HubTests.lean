import Experiments.LocalisedStellar.AdmissibleShape

/-!
# The localised stellar model: hub tests with any payloads, for Theorem D2

**The hub tree** (`hubTree Θ Q N f e`): M2.9's colour tree of a partition `Q` of the leaves
(`LocalisedStellar.ErasedSeparation`, `LeafPart`), with any plain payload `f ℓ` at each leaf in
place of a constant, and possibly one extra ray `∓ℓ₀(g)` of the tests' sign in the star of `ℓ₀`'s
block (`e = some (ℓ₀, g)`), at the position `N`. It has one star per block of `Q`, indexed by the
block (`blockIndex`): at the position `ℓ.key < N` of each leaf `ℓ` of the block, the ray of the
tests' sign at `ℓ` with the payload `f ℓ`; at the position `N`, the extra ray (`hubExtra`); the
plain padding `X` elsewhere (`hubStar`). Despite its name, which follows M2.9's colour tree,
`hubTree` is a constellation, a test: what is a tree is the dependency graph of its union with a
side whose star partition forms a `Tree` with `Q`.

Agent D's hub tests `T(P, H, s)` are the hub trees of the partition `oneBlockPart Θ H` (the block
`H` and singletons): `f ℓ` a fresh variable (`.var ℓ.key`), or a ground term. The extra ray replaces
D's H3 trick in the separating test (`LocalisedStellar.AdmissibleSeparation`).
- It is in `𝒰ᵒ_L` (`hubTree_universe`): every ray has the tests' sign or is plain, so it has no
  link.
- With no extra ray it is a test side (`hubTree_testSide`), and its star partition for the tests'
  signs is `Q` (`starPartition_hubTree`).

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The frame with a shaped side.** For `V` a shaped side (`ShapedSide Θ V`, the erasure of an
admissible-shaped constellation), the frame is `frame V T`, the union `V ⊎ T` of the model's
`LocalisedStellar.TestFrames`.
- Its links are frame links: `V`'s ray at a leaf `ℓ` and the tree's ray at `ℓ`, when their payloads
  unify (the model's `frameLink_of_linkedRefs`). It is weakly site-matched, with at most one partner
  and bounded support (`hub_frame_facts`), and site-matched when every pair unifies
  (`hub_siteMatched`).
- **One family solves the links** (`hub_linksSolved`): a substitution `μ k` for each star of `V`,
  and at the tree's stars the substitution sending the fresh variable of `ℓ` to `V`'s payload at
  `ℓ` under `μ` of the star holding `ℓ` (`hubFamily`, `starOfLeaf`). A fresh variable takes any
  value; a ground payload must be met by `μ`.

**The verdicts**, the headlines, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each
with its exact hypotheses. The first three take the placement `Θ`, the partition `Q`, the bound `N`,
the payloads `f` and the side `V` implicitly, and these hypotheses: `hQ : LeafPart Θ Q` (`Q` a
partition whose domain is exactly the leaves), `hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N`,
`hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ)`, `hv : ShapedSide Θ V` and
`hu : ∀ ℓ k, HoldsSite V (placedSign Θ) k ℓ → Unifiable (leafPayload V (placedSign Θ) ℓ) (f ℓ)`
(each payload of `V` unifies with the tree's at its leaf).
- `orthogonal_hub`, one class. Further hypotheses: `ht : Tree N (starPartition V (placedSign Θ)) Q`,
  `hne : ∃ k, (V k).isSome` and a solving family
  `hκ : (frame V (hubTree Θ Q N f none)).LinksSolvedBySubstitutions selectStable κ`. Conclusion:
  `Orthogonal (placedSites Θ) (hubTree Θ Q N f none) V`. M2.9's `LeafPart.orthogonal_colourTree`
  with any payloads, through the main library's `singleClass_of_solvedTreeBySubstitutions`.
- `not_orthogonal_hub_of_doubleLink`, a double link. Further hypotheses: a solving family `hκ` as
  above, `hxy : x ≠ y`, `hQxy : Q x y` and `hP : starPartition V (placedSign Θ) x y` (two leaves
  in one block of `Q` and in one star of `V`). Conclusion:
  `¬ Orthogonal (placedSites Θ) (hubTree Θ Q N f none) V`: a closed walk of two distinct links,
  hence infinitely many classes (M2.9's `LeafPart.not_orthogonal_colourTree`; the main library's
  `RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect`).
- `noClass_hub`, no class. Further hypotheses: `ht` as above, `hk : (V k).isSome`,
  `hg : ∀ ℓ, HoldsSite V (placedSign Θ) k ℓ → Term.Ground (f ℓ)` and
  `hnot : ¬ ∃ α, ∀ ℓ, HoldsSite V (placedSign Θ) k ℓ →
  Term.subst α (leafPayload V (placedSign Θ) ℓ) = f ℓ` (the tree's payloads at the leaves of the
  star `k` are ground and not jointly an instance of `k`'s). Conclusion:
  `(frame V (hubTree Θ Q N f none)).NoClass selectStable`: a class would solve the links of `k` with
  one substitution (the model's `exists_centre_substitution`).
- `not_singleClass_hub_of_not_reach`, two stars that do not reach each other. Despite its name, it
  is stated for any constellation `Φ`, not only for a hub frame. Hypotheses:
  `hN : Φ.SupportBelow M`, `hone : Φ.AtMostOnePartner selectStable`, a solving family
  `hκ : Φ.LinksSolvedBySubstitutions selectStable κ`, `hac : DependencyAcyclic Φ selectStable` and,
  for two stars `o` and `o'`, `hr : ¬ Φ.LinkReach selectStable o.val o'.val`. Conclusion:
  `¬ Φ.SingleClass selectStable` (the main library's
  `RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`). It is renamed
  from the probe's `not_singleClass_of_not_reach`, since the main library has
  `SourceStellar.RawConstellation.not_singleClass_of_not_reach`, a different statement.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. The tests are drawn from the universe `𝒰ᵒ_L` of the leaves
(`Universe (placedSites Θ)`), and orthogonality is the model's `Orthogonal`: the union in `𝒰ᵒ_L`
with exactly one correct saturated class, for the site colours. Any placement: no apartness and no
nonemptiness are asked. No most general unifiers are used: no `hMGU` appears.

**What is not claimed.**
- Anything about sides that are not shaped sides, or tests that are not hub trees.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- ES2022 Def 5.1's orthogonalities: `Orthogonal` is the model's relative one-class orthogonality,
  not ES2022's, which takes orthogonals among all constellations with all colours.
- A result of the sources: the hub tests are #58's research.

**The public surface.** The four verdicts above and the supporting declarations, all public, as the
promotion's map keeps them: `hubExtra`, `hubStar`, `hubTree`, `hubTree_isSome`, `hubTree_rayRef_eq`,
`hubTree_ray`, `hubTree_extra`, `hubTree_rayRef`, `hubTree_siteRay`, `hubTree_sign`,
`hubTree_supportBelow`, `hubTree_located`, `hubTree_testSide`, `holdsSite_hubTree_iff`,
`starPartition_hubTree`, `hubTree_holds`, `hubTree_universe`, `hub_frame_facts`, `hub_siteMatched`,
`starOfLeaf`, `starOfLeaf_eq`, `hubFamily`, `hubFamily_even`, `hubFamily_odd`, `hub_linksSolved`,
`orthogonal_of_frame`, `singleClass_frame_of_orthogonal`, `universe_frame_of_orthogonal` and
`hub_uniquePartners`. No declaration of the module is private.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
`orthogonal_of_frame`, `singleClass_frame_of_orthogonal` and `universe_frame_of_orthogonal` hold for
any frame, and `not_singleClass_hub_of_not_reach` for any constellation, but their uses are the hub
tests, so they stay here, as the promotion's map places them.

**The records** (#58). The hub tests are agent D's, by hand (issuecomment-7224838632, §1). Agent L1
proved them in Lean with any payloads, with the extra ray in place of D's H3 trick, for Theorem D2
(issuecomment-7227598704). They generalise M2.9's colour trees (issuecomment-7202126526). Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** All 33 declarations of the probe `Probe/PayloadTrees.lean` of
branch `research/c3-r00-products` at 408998d (blob cdfccca, unchanged since its one commit,
64ea936), with their statements and proofs unchanged but for the names: the probe's namespace
`MLL.ProbeR00` is the model's, `MLL.LocalisedStellar`; the probe's `payloadAt` is `leafPayload`
(`LocalisedStellar.AdmissibleShape`); and `not_singleClass_of_not_reach` is
`not_singleClass_hub_of_not_reach`. Its uses of the probe's copy of `Term.subst_of_ground` are the
main library's (`TermVariables`). The module header is new; the probe's header named a
`hub_weakSiteMatched`, which is `hub_frame_facts`.

**Imports.** The module imports `LocalisedStellar.AdmissibleShape`, which owns `ShapedSide` and
`leafPayload` with its lemmas. Every other module that owns a declaration the proofs use is in its
import closure, so the build needs no other import: in the model, `ErasedSeparation` (`LeafPart`),
`ColourTests` (`exists_centre_substitution`), `TestFrames` (the frames), `StarPartitions` (the star
partitions and site matching) and `Core`; in the main library, the partitions of
`PartitionOrthogonality`, the executions and dependency graphs below them, and the terms.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest BlockPath Dom blockIndex siteOf siteOf_key canon_spec
  rel_of_blockIndex blockIndex_eq)

open Classical

/-! ## The hub tree -/

section HubTree

variable {Θ : Placement} {Q : Part} {N : Nat} {f : StableSite → Term signature}
  {e : Option (StableSite × Term signature)}

/-- **The extra ray of the star of the block with index `m`**: `∓ℓ₀(g)` when `e = some (ℓ₀, g)` and
`ℓ₀`'s block has the index `m`, the padding `X` otherwise. -/
noncomputable def hubExtra (Θ : Placement) (Q : Part) (e : Option (StableSite × Term signature))
    (m : Nat) : Term signature :=
  match e with
  | some (ℓ₀, g) => if blockIndex Q ℓ₀ = m then siteRay (!placedSign Θ ℓ₀) ℓ₀ g else X
  | none => X

/-- **The star of the block with index `m`**: at the position `ℓ.key < N` of each leaf `ℓ` of the
block, the ray of the tests' sign at `ℓ` with the payload `f ℓ`; at the position `N`, the extra ray;
the plain padding `X` elsewhere. -/
noncomputable def hubStar (Θ : Placement) (Q : Part) (N : Nat) (f : StableSite → Term signature)
    (e : Option (StableSite × Term signature)) (m : Nat) : RawStar signature :=
  ⟨N + 1, fun i => if Q (siteOf i.val) (siteOf i.val) ∧ blockIndex Q (siteOf i.val) = m ∧
      (siteOf i.val).key = i.val ∧ i.val < N then
    siteRay (!placedSign Θ (siteOf i.val)) (siteOf i.val) (f (siteOf i.val))
    else if i.val = N then hubExtra Θ Q e m else X⟩

/-- **The hub tree**: one star per block of `Q`. -/
noncomputable def hubTree (Θ : Placement) (Q : Part) (N : Nat) (f : StableSite → Term signature)
    (e : Option (StableSite × Term signature)) : RawConstellation signature :=
  fun m => if ∃ ℓ, Q ℓ ℓ ∧ blockIndex Q ℓ = m then some (hubStar Θ Q N f e m) else none

theorem hubTree_isSome {m : Nat} :
    (hubTree Θ Q N f e m).isSome ↔ ∃ ℓ, Q ℓ ℓ ∧ blockIndex Q ℓ = m := by
  unfold hubTree
  by_cases h : ∃ ℓ, Q ℓ ℓ ∧ blockIndex Q ℓ = m
  · simp only [h, ↓reduceIte, Option.isSome_some]
  · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]

theorem hubTree_rayRef_eq {m i : Nat} (hm : ∃ ℓ, Q ℓ ℓ ∧ blockIndex Q ℓ = m) :
    (hubTree Θ Q N f e).rayRef m i = if h : i < N + 1 then some ((hubStar Θ Q N f e m).2 ⟨i, h⟩)
      else none := by
  unfold RawConstellation.rayRef hubTree
  simp only [hm, ↓reduceIte]
  rfl

/-- **The ray of a leaf**, at its block's star and its key. -/
theorem hubTree_ray {ℓ : StableSite} (hl : Q ℓ ℓ) (hN : ℓ.key < N) :
    (hubTree Θ Q N f e).rayRef (blockIndex Q ℓ) ℓ.key =
      some (siteRay (!placedSign Θ ℓ) ℓ (f ℓ)) := by
  rw [hubTree_rayRef_eq ⟨ℓ, hl, rfl⟩, dite_eq_left (by omega)]
  simp only [hubStar, siteOf_key, hl, hN, and_self, ↓reduceIte]

/-- **The extra ray**, at the star of its site's block and the position `N`. -/
theorem hubTree_extra {ℓ₀ : StableSite} {g : Term signature} (hl : Q ℓ₀ ℓ₀) :
    (hubTree Θ Q N f (some (ℓ₀, g))).rayRef (blockIndex Q ℓ₀) N =
      some (siteRay (!placedSign Θ ℓ₀) ℓ₀ g) := by
  rw [hubTree_rayRef_eq ⟨ℓ₀, hl, rfl⟩, dite_eq_left (by omega)]
  simp only [hubStar, Nat.lt_irrefl, and_false, ↓reduceIte, hubExtra]

/-- **Every ray is the padding, the ray of a leaf, or the extra ray.** -/
theorem hubTree_rayRef {m i : Nat} {x : Term signature}
    (h : (hubTree Θ Q N f e).rayRef m i = some x) :
    x = X ∨ (∃ ℓ, Q ℓ ℓ ∧ m = blockIndex Q ℓ ∧ i = ℓ.key ∧ ℓ.key < N ∧
        x = siteRay (!placedSign Θ ℓ) ℓ (f ℓ)) ∨
      (∃ ℓ₀ g, e = some (ℓ₀, g) ∧ m = blockIndex Q ℓ₀ ∧ i = N ∧
        x = siteRay (!placedSign Θ ℓ₀) ℓ₀ g) := by
  by_cases hm : ∃ ℓ, Q ℓ ℓ ∧ blockIndex Q ℓ = m
  · rw [hubTree_rayRef_eq hm] at h
    by_cases hi : i < N + 1
    · rw [dite_eq_left hi] at h
      simp only [hubStar, Option.some.injEq] at h
      split at h
      · rename_i hc
        exact .inr (.inl ⟨siteOf i, hc.1, hc.2.1.symm, hc.2.2.1.symm, by rw [hc.2.2.1]; exact hc.2.2.2,
          h.symm⟩)
      · split at h
        · rename_i hiN
          rcases e with _ | ⟨ℓ₀, g⟩
          · exact .inl h.symm
          · simp only [hubExtra] at h
            by_cases hb : blockIndex Q ℓ₀ = m
            · rw [ite_eq_left hb] at h
              exact .inr (.inr ⟨ℓ₀, g, rfl, hb.symm, hiN, h.symm⟩)
            · rw [ite_eq_right hb] at h
              exact .inl h.symm
        · exact .inl h.symm
    · rw [dite_eq_right hi] at h
      cases h
  · unfold RawConstellation.rayRef hubTree at h
    simp only [hm, ↓reduceIte, reduceCtorEq] at h

/-- **A site ray of the hub tree without an extra ray** is the ray of a leaf. -/
theorem hubTree_siteRay {m i : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (hubTree Θ Q N f none).rayRef m i = some (siteRay b ℓ t)) :
    Q ℓ ℓ ∧ m = blockIndex Q ℓ ∧ i = ℓ.key ∧ b = !placedSign Θ ℓ ∧ t = f ℓ := by
  rcases hubTree_rayRef h with e | ⟨ℓ', hl, hm, hi, -, e⟩ | ⟨ℓ₀, g, he, -⟩
  · have hp : PlainTerm (siteRay b ℓ t) := by rw [e]; exact PlainTerm.var 0
    exact absurd hp siteRay_not_plain
  · obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
    exact ⟨hl, hm, hi, rfl, rfl⟩
  · cases he

/-- **Every site ray has the tests' sign**, with the extra ray or without. -/
theorem hubTree_sign {m i : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (hubTree Θ Q N f e).rayRef m i = some (siteRay b ℓ t)) : b = !placedSign Θ ℓ := by
  rcases hubTree_rayRef h with e | ⟨ℓ', -, -, -, -, e⟩ | ⟨ℓ₀, g, -, -, -, e⟩
  · have hp : PlainTerm (siteRay b ℓ t) := by rw [e]; exact PlainTerm.var 0
    exact absurd hp siteRay_not_plain
  · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    rfl
  · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    rfl

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hQ hN in
/-- **The hub tree has bounded support**: a block's index is the key of a leaf. -/
theorem hubTree_supportBelow : (hubTree Θ Q N f e).SupportBelow N := fun m hm => by
  obtain ⟨ℓ, hl, rfl⟩ := hubTree_isSome.mp hm
  exact hN _ (hQ.dom _ (IsPart.left hQ.part (canon_spec hl)))

include hQ in
/-- **The hub tree is located at the leaves**, with plain payloads and an extra ray at a leaf. -/
theorem hubTree_located (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ))
    (he : ∀ ℓ₀ g, e = some (ℓ₀, g) → placedSites Θ ℓ₀ ∧ PlainTerm g) :
    Located (placedSites Θ) (hubTree Θ Q N f e) := by
  intro m i x hx
  rcases hubTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, -, rfl⟩ | ⟨ℓ₀, g, hg, -, -, rfl⟩
  · exact .inr (PlainTerm.var 0)
  · exact .inl ⟨_, _, _, hQ.dom ℓ hl, hf ℓ (hQ.dom ℓ hl), rfl⟩
  · obtain ⟨h₁, h₂⟩ := he ℓ₀ g hg
    exact .inl ⟨_, _, _, h₁, h₂, rfl⟩

include hQ in
/-- **Without an extra ray, the hub tree is a test side**: one ray of the tests' sign at each leaf,
and none of the members' sign. -/
theorem hubTree_testSide (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ)) :
    TestSide (hubTree Θ Q N f none) (placedSites Θ) (placedSign Θ) where
  loc := hubTree_located hQ hf fun _ _ h => by cases h
  uniq := fun {ℓ k p k' p' t t'} h h' => by
    obtain ⟨-, rfl, rfl, -⟩ := hubTree_siteRay h
    obtain ⟨-, rfl, rfl, -⟩ := hubTree_siteRay h'
    rfl
  free := fun {ℓ k p k' p' t s} _ h' => by
    have e := hubTree_sign h'
    cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e

include hN in
/-- **A leaf is held by its block's star, and by no other.** -/
theorem holdsSite_hubTree_iff (hd : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ) {m : Nat} {ℓ : StableSite} :
    HoldsSite (hubTree Θ Q N f none) (fun ℓ => !placedSign Θ ℓ) m ℓ ↔
      Q ℓ ℓ ∧ m = blockIndex Q ℓ := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hl, rfl, -⟩ := hubTree_siteRay h
    exact ⟨hl, rfl⟩
  · rintro ⟨hl, rfl⟩
    exact ⟨ℓ.key, _, hubTree_ray hl (hN ℓ (hd ℓ hl))⟩

include hQ hN in
/-- **The star partition of the hub tree is `Q`.** -/
theorem starPartition_hubTree :
    starPartition (hubTree Θ Q N f none) (fun ℓ => !placedSign Θ ℓ) = Q := by
  funext x y
  apply propext
  rw [starPartition]
  constructor
  · rintro ⟨m, hx, hy⟩
    obtain ⟨hlx, rfl⟩ := (holdsSite_hubTree_iff hN hQ.dom).mp hx
    obtain ⟨hly, e⟩ := (holdsSite_hubTree_iff hN hQ.dom).mp hy
    exact rel_of_blockIndex hQ.part hlx hly e
  · intro hxy
    exact ⟨blockIndex Q x, (holdsSite_hubTree_iff hN hQ.dom).mpr ⟨hQ.part.left hxy, rfl⟩,
      (holdsSite_hubTree_iff hN hQ.dom).mpr ⟨hQ.part.right hxy, blockIndex_eq hQ.part hxy⟩⟩

include hQ hN in
/-- **Every star of the hub tree holds a leaf.** -/
theorem hubTree_holds {m : Nat} (hm : (hubTree Θ Q N f none m).isSome) :
    ∃ ℓ, HoldsSite (hubTree Θ Q N f none) (fun ℓ => !placedSign Θ ℓ) m ℓ := by
  obtain ⟨ℓ, hl, rfl⟩ := hubTree_isSome.mp hm
  exact ⟨ℓ, (holdsSite_hubTree_iff hN hQ.dom).mpr ⟨hl, rfl⟩⟩

include hQ hN in
/-- **The hub tree is in the universe**: every ray has the tests' sign or is plain, so no two rays
are linked. -/
theorem hubTree_universe (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ))
    (he : ∀ ℓ₀ g, e = some (ℓ₀, g) → placedSites Θ ℓ₀ ∧ PlainTerm g) :
    Universe (placedSites Θ) (hubTree Θ Q N f e) := by
  have hloc := hubTree_located (N := N) hQ hf he
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hdl => ?_)
    (hubTree_supportBelow hQ hN), hloc⟩
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ :=
    dual_located (hloc _ _ _ hx) (hloc _ _ _ hy) hdl
  have e₁ := hubTree_sign hx
  have e₂ := hubTree_sign hy
  rw [e₁] at e₂
  cases hs : placedSign Θ ℓ <;> rw [hs] at e₂ <;> simp at e₂

end HubTree

/-! ## The frame of a shaped side and a hub tree -/

section Frame

variable {Θ : Placement} {Q : Part} {N : Nat} {f : StableSite → Term signature}
  {V : RawConstellation signature}

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
  (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ))

include hQ hN hf in
/-- **The frame of a shaped side and a hub tree**: weakly site-matched, with at most one partner and
bounded support. -/
theorem hub_frame_facts (hv : ShapedSide Θ V) :
    WeakSiteMatched V (hubTree Θ Q N f none) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N ∧
      (frame V (hubTree Θ Q N f none)).AtMostOnePartner selectStable ∧
        ∃ M, (frame V (hubTree Θ Q N f none)).SupportBelow M := by
  have hT := hubTree_testSide (N := N) hQ hf
  obtain ⟨M, hM⟩ := hv.support
  refine ⟨⟨⟨hv.side.uniq⟩, ⟨hT.uniq⟩, fun h => ?_, fun h => hN _ (hv.holds_site h),
    fun ⟨_, _, h⟩ => hN _ (hT.loc.rayRef_siteRay h).2⟩, frame_atMostOnePartner hv.side hT,
    ⟨_, ProofStructure.supportBelow_disjointUnion hM (hubTree_supportBelow hQ hN)⟩⟩
  rcases frameLink_of_linkedRefs hv.side hT h with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ |
    ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
  · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inr ⟨rfl, rfl⟩⟩

include hQ hN hf in
/-- **When every payload unifies with the tree's, the frame is site-matched.** -/
theorem hub_siteMatched (hv : ShapedSide Θ V)
    (hu : ∀ ℓ k, HoldsSite V (placedSign Θ) k ℓ →
      Unifiable (leafPayload V (placedSign Θ) ℓ) (f ℓ)) :
    SiteMatched V (hubTree Θ Q N f none) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N := by
  obtain ⟨H, -, -⟩ := hub_frame_facts hQ hN hf hv
  have hT := hubTree_testSide (N := N) hQ hf
  refine ⟨H.uniqueA, H.uniqueB, H.links, fun {ℓ k p k' p' t t'} hvr htr => ?_, H.keyA, H.keyB⟩
  obtain ⟨-, -, -, -, rfl⟩ := hubTree_siteRay htr
  have e := leafPayload_eq ⟨hv.side.uniq⟩ hvr
  exact frame_dual hv.side hT hvr htr (e ▸ hu ℓ k ⟨p, t, hvr⟩)

/-- **The star of `V` holding a leaf**, chosen. -/
noncomputable def starOfLeaf (V : RawConstellation signature) (s : StableSite → Bool)
    (ℓ : StableSite) : Nat :=
  Classical.epsilon fun k => HoldsSite V s k ℓ

theorem starOfLeaf_eq (hv : ShapedSide Θ V) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite V (placedSign Θ) k ℓ) : starOfLeaf V (placedSign Θ) ℓ = k :=
  AtMostOneRayPerSite.star_eq ⟨hv.side.uniq⟩
    (Classical.epsilon_spec (p := fun k => HoldsSite V (placedSign Θ) k ℓ) ⟨k, h⟩) h

/-- **The family of a hub frame**: `μ k` at the star `2k` of `V`; at the tree's stars, the fresh
variable of the leaf `ℓ` (its key) to `V`'s payload at `ℓ` under `μ` of the star holding `ℓ`. -/
noncomputable def hubFamily (Θ : Placement) (V : RawConstellation signature)
    (μ : Nat → Nat → Term signature) : Nat → Nat → Term signature :=
  fun n => if n % 2 = 0 then μ (n / 2) else fun z =>
    Term.subst (μ (starOfLeaf V (placedSign Θ) (siteOf z))) (leafPayload V (placedSign Θ) (siteOf z))

theorem hubFamily_even (Θ : Placement) (V : RawConstellation signature)
    (μ : Nat → Nat → Term signature) (k : Nat) : hubFamily Θ V μ (2 * k) = μ k := by
  show (if 2 * k % 2 = 0 then μ (2 * k / 2) else _) = _
  rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem hubFamily_odd (Θ : Placement) (V : RawConstellation signature)
    (μ : Nat → Nat → Term signature) (k z : Nat) :
    hubFamily Θ V μ (2 * k + 1) z = Term.subst (μ (starOfLeaf V (placedSign Θ) (siteOf z)))
      (leafPayload V (placedSign Θ) (siteOf z)) := by
  show (if (2 * k + 1) % 2 = 0 then μ ((2 * k + 1) / 2) else _) z = _
  rw [ite_eq_right (by omega)]

include hQ hf in
/-- **One family solves the links of the hub frame**, when the tree's payload at each leaf is the
fresh variable `.var ℓ.key` or ground, and `μ` meets the ground ones wherever they are linked. -/
theorem hub_linksSolved (hv : ShapedSide Θ V) {μ : Nat → Nat → Term signature}
    (hfv : ∀ ℓ, placedSites Θ ℓ → f ℓ = .var ℓ.key ∨ Term.Ground (f ℓ))
    (hμ : ∀ ℓ k, Term.Ground (f ℓ) → HoldsSite V (placedSign Θ) k ℓ →
      Unifiable (leafPayload V (placedSign Θ) ℓ) (f ℓ) →
        Term.subst (μ k) (leafPayload V (placedSign Θ) ℓ) = f ℓ) :
    (frame V (hubTree Θ Q N f none)).LinksSolvedBySubstitutions selectStable
      (hubFamily Θ V μ) := by
  have hT := hubTree_testSide (N := N) hQ hf
  -- the equation of one frame link, at `ℓ`
  have value : ∀ {ℓ k p k' p' w t}, V.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ w) →
      (hubTree Θ Q N f none).rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ t) →
      Unifiable w t →
      Term.subst (hubFamily Θ V μ (2 * k)) (Term.underlying (siteRay (placedSign Θ ℓ) ℓ w)) =
        Term.subst (hubFamily Θ V μ (2 * k' + 1))
          (Term.underlying (siteRay (!placedSign Θ ℓ) ℓ t)) := by
    intro ℓ k p k' p' w t hvr htr hwt
    obtain ⟨hl, -, -, -, rfl⟩ := hubTree_siteRay htr
    have hw := (hv.side.rayRef_siteRay hvr).1
    have hℓ := hQ.dom ℓ hl
    have ew := leafPayload_eq ⟨hv.side.uniq⟩ hvr
    rw [subst_underlying_siteRay _ _ _ hw, subst_underlying_siteRay _ _ _ (hf ℓ hℓ)]
    congr 1
    funext _
    rw [hubFamily_even]
    rcases hfv ℓ hℓ with hx | hg
    · rw [hx]
      show Term.subst (μ k) w = hubFamily Θ V μ (2 * k' + 1) ℓ.key
      rw [hubFamily_odd, siteOf_key, starOfLeaf_eq hv ⟨p, w, hvr⟩, ew]
    · rw [Term.subst_of_ground hg, ← ew]
      exact hμ ℓ k hg ⟨p, w, hvr⟩ (ew ▸ hwt)
  intro i j r s hd
  have hl : (frame V (hubTree Θ Q N f none)).LinkedRefs selectStable (i, r.index.val)
      (j, s.index.val) := ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
  have side : ∀ {a : Nat} {q : IndexedRay (frame V (hubTree Θ Q N f none)) a} {n m : Nat}
      {x : Term signature}, (a, q.index.val) = (n, m) →
        (frame V (hubTree Θ Q N f none)).rayRef n m = some x → a = n ∧ q.value = x := by
    intro a q n m x e hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, hm⟩ := e
    have := q.rayRef_eq
    rw [hm, hx] at this
    exact ⟨rfl, (Option.some.inj this).symm⟩
  rcases frameLink_of_linkedRefs hv.side hT hl with
    ⟨ℓ, k, p, k', p', w, t, hA, hB, hwt, e₁, e₂⟩ | ⟨ℓ, k, p, k', p', w, t, hA, hB, hwt, e₁, e₂⟩
  · obtain ⟨rfl, hrv⟩ := side e₁ (ProofStructure.rayRef_even hA)
    obtain ⟨rfl, hsv⟩ := side e₂ (rayRef_odd hB)
    rw [hrv, hsv]
    exact value hA hB hwt
  · obtain ⟨rfl, hrv⟩ := side e₂ (rayRef_odd hB)
    obtain ⟨rfl, hsv⟩ := side e₁ (ProofStructure.rayRef_even hA)
    rw [hrv, hsv]
    exact (value hA hB hwt).symm

end Frame

/-! ## The verdicts -/

section Verdicts

variable {Θ : Placement} {Q : Part} {N : Nat} {f : StableSite → Term signature}
  {V : RawConstellation signature}

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
  (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ))

/-- **Orthogonality is one class in the universe, in either order of the union.** -/
theorem orthogonal_of_frame {L : StableSite → Prop} {T Ψ : RawConstellation signature}
    (hu : Universe L (frame Ψ T)) (hs : (frame Ψ T).SingleClass selectStable) :
    Orthogonal L T Ψ :=
  have e := RawConstellation.disjointUnion_comm Ψ T
  ⟨hu.of_equiv (fun _ h => h) e, hs.of_presentationEquiv e⟩

theorem singleClass_frame_of_orthogonal {L : StableSite → Prop} {T Ψ : RawConstellation signature}
    (h : Orthogonal L T Ψ) : (frame Ψ T).SingleClass selectStable :=
  h.2.of_presentationEquiv (RawConstellation.disjointUnion_comm T Ψ)

theorem universe_frame_of_orthogonal {L : StableSite → Prop} {T Ψ : RawConstellation signature}
    (h : Orthogonal L T Ψ) : Universe L (frame Ψ T) :=
  h.1.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_comm T Ψ)

include hQ hN hf in
/-- **A tree of partitions and a solving family: one class, so orthogonality.** -/
theorem orthogonal_hub (hv : ShapedSide Θ V)
    (hu : ∀ ℓ k, HoldsSite V (placedSign Θ) k ℓ →
      Unifiable (leafPayload V (placedSign Θ) ℓ) (f ℓ))
    (ht : Tree N (starPartition V (placedSign Θ)) Q) (hne : ∃ k, (V k).isSome)
    {κ : Nat → Nat → Term signature}
    (hκ : (frame V (hubTree Θ Q N f none)).LinksSolvedBySubstitutions selectStable κ) :
    Orthogonal (placedSites Θ) (hubTree Θ Q N f none) V := by
  have H := hub_siteMatched hQ hN hf hv hu
  obtain ⟨-, hone, M, hsupp⟩ := hub_frame_facts hQ hN hf hv
  have hT := hubTree_testSide (N := N) hQ hf
  have hst := starPartition_hubTree (f := f) hQ hN
  have hac : DependencyAcyclic (frame V (hubTree Θ Q N f none)) selectStable :=
    H.dependencyAcyclic (by rw [hst]; exact ht.forest)
  have hreach := H.linkReach (by rw [hst]; exact ht.connected) hv.holds
    (fun _ hm => hubTree_holds hQ hN hm)
  obtain ⟨k, hk⟩ := hne
  have ho : ((frame V (hubTree Θ Q N f none)) (2 * k)).isSome := by
    show (V.disjointUnion _ (2 * k)).isSome
    rw [RawConstellation.disjointUnion_even]
    exact hk
  have hsc := singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho⟩⟩ hreach hκ
  exact orthogonal_of_frame ⟨⟨⟨M, hsupp⟩, hone, hsc.finiteClasses⟩,
    frame_located hv.side hT⟩ hsc

include hQ hN hf in
/-- **Every ray with a colour has exactly one partner**, in a site-matched hub frame. -/
theorem hub_uniquePartners (hv : ShapedSide Θ V)
    (H : SiteMatched V (hubTree Θ Q N f none) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N) :
    (frame V (hubTree Θ Q N f none)).UniquePartners selectStable := by
  obtain ⟨-, hone, -⟩ := hub_frame_facts hQ hN hf hv
  intro i r hr
  have hx := r.rayRef_eq
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · obtain ⟨ℓ, w, hℓ, -, e⟩ := hv.side.isSiteRay hx
    rw [e] at hx
    have hT := hubTree_ray (Θ := Θ) (f := f) (e := none) (hQ.cover ℓ hℓ) (hN ℓ hℓ)
    obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := V) hT)
    have hd : Dual selectStable r.value s.value := by
      rw [e, hs]
      exact H.dual hx hT
    exact ⟨_, s, hd, fun j' s' hd' => by
      obtain ⟨e₁, e₂⟩ := hone r s s' hd hd'
      exact ⟨e₁.symm, e₂.symm⟩⟩
  · rcases hubTree_rayRef hx with e | ⟨ℓ, hl, -, -, -, e⟩ | ⟨ℓ₀, g, he, -⟩
    · exact absurd (e ▸ hr) (PlainTerm.not_hasSelectedColour (PlainTerm.var 0))
    · obtain ⟨k, p, t, hk⟩ := hv.cover ℓ (hQ.dom ℓ hl)
      obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef
        (ProofStructure.rayRef_even (Ψ := hubTree Θ Q N f none) hk)
      have hd : Dual selectStable r.value s.value := by
        rw [e, hs]
        exact (H.dual hk (hubTree_ray (Θ := Θ) (f := f) (e := none) hl
          (hN ℓ (hQ.dom ℓ hl)))).symm
      exact ⟨_, s, hd, fun j' s' hd' => by
        obtain ⟨e₁, e₂⟩ := hone r s s' hd hd'
        exact ⟨e₁.symm, e₂.symm⟩⟩
    · cases he

include hQ hN hf in
/-- **A double link: infinitely many classes, so no orthogonality.** Two leaves in one star of `V`
and in one block of `Q` give a closed walk of two distinct links; with a family solving the links,
every diagram is correct. -/
theorem not_orthogonal_hub_of_doubleLink (hv : ShapedSide Θ V)
    (hu : ∀ ℓ k, HoldsSite V (placedSign Θ) k ℓ →
      Unifiable (leafPayload V (placedSign Θ) ℓ) (f ℓ))
    {κ : Nat → Nat → Term signature}
    (hκ : (frame V (hubTree Θ Q N f none)).LinksSolvedBySubstitutions selectStable κ)
    {x y : StableSite} (hxy : x ≠ y) (hQxy : Q x y)
    (hP : starPartition V (placedSign Θ) x y) :
    ¬ Orthogonal (placedSites Θ) (hubTree Θ Q N f none) V := by
  intro ho
  have H := hub_siteMatched hQ hN hf hv hu
  obtain ⟨-, -, M, hsupp⟩ := hub_frame_facts hQ hN hf hv
  obtain ⟨k, ⟨px, tx, hx⟩, ⟨py, ty, hy⟩⟩ := hP
  have hlx := hQ.part.left hQxy
  have hly := hQ.part.right hQxy
  have hTx := hubTree_ray (Θ := Θ) (f := f) (e := none) hlx (hN x (hQ.dom x hlx))
  have hTy := hubTree_ray (Θ := Θ) (f := f) (e := none) hly (hN y (hQ.dom y hly))
  rw [← blockIndex_eq hQ.part hQxy] at hTy
  obtain ⟨rx, -, hrx⟩ := RawConstellation.exists_ray_of_rayRef
    (ProofStructure.rayRef_even (Ψ := hubTree Θ Q N f none) hx)
  obtain ⟨sx, hsx₁, hsx⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := V) hTx)
  obtain ⟨ry, -, hry⟩ := RawConstellation.exists_ray_of_rayRef
    (ProofStructure.rayRef_even (Ψ := hubTree Θ Q N f none) hy)
  obtain ⟨sy, hsy₁, hsy⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := V) hTy)
  let ex : DependencyEdge (frame V (hubTree Θ Q N f none)) selectStable :=
    ⟨_, _, rx, sx, by rw [hrx, hsx]; exact H.dual hx hTx⟩
  let ey : DependencyEdge (frame V (hubTree Θ Q N f none)) selectStable :=
    ⟨_, _, ry, sy, by rw [hry, hsy]; exact H.dual hy hTy⟩
  have hw : DependencyWalk (⟨ex, false⟩ : DependencyDart _ _) ⟨ey, true⟩ := by
    refine .cons rfl (fun hrev => hxy ?_) (.single _)
    have e := hrev.2.1
    simp only [DependencyDart.tailPosition, DependencyDart.headPosition, ↓reduceIte] at e
    exact StableSite.key_injective (hsx₁.symm.trans (e.symm.trans hsy₁))
  exact RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect hsupp
    (hub_uniquePartners hQ hN hf hv H)
    (RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect hκ) hw rfl
    (universe_frame_of_orthogonal ho).1.2.2

include hQ hN hf in
/-- **No class**: when the tree's payloads at the leaves of a star `k` of `V` are ground, and not
jointly an instance of the star's payloads there, a class would solve the links of `k` with one
substitution. -/
theorem noClass_hub (hv : ShapedSide Θ V)
    (hu : ∀ ℓ k, HoldsSite V (placedSign Θ) k ℓ →
      Unifiable (leafPayload V (placedSign Θ) ℓ) (f ℓ))
    (ht : Tree N (starPartition V (placedSign Θ)) Q) {k : Nat} (hk : (V k).isSome)
    (hg : ∀ ℓ, HoldsSite V (placedSign Θ) k ℓ → Term.Ground (f ℓ))
    (hnot : ¬ ∃ α : Nat → Term signature, ∀ ℓ, HoldsSite V (placedSign Θ) k ℓ →
      Term.subst α (leafPayload V (placedSign Θ) ℓ) = f ℓ) :
    (frame V (hubTree Θ Q N f none)).NoClass selectStable := by
  have H := hub_siteMatched hQ hN hf hv hu
  obtain ⟨-, hone, -⟩ := hub_frame_facts hQ hN hf hv
  have hst := starPartition_hubTree (f := f) hQ hN
  have hreach := H.linkReach (by rw [hst]; exact ht.connected) hv.holds
    (fun _ hm => hubTree_holds hQ hN hm)
  intro d
  have hk' : ((frame V (hubTree Θ Q N f none)) (2 * k)).isSome := by
    show (V.disjointUnion _ (2 * k)).isSome
    rw [RawConstellation.disjointUnion_even]
    exact hk
  obtain ⟨o, rfl, α, hα⟩ := exists_centre_substitution hone d (fun o => o = 2 * k)
    (fun o' => ⟨2 * k, rfl, hreach o' ⟨_, hk'⟩⟩)
  refine hnot ⟨α, fun ℓ hℓ => ?_⟩
  obtain ⟨p, hp⟩ := leafPayload_spec ⟨hv.side.uniq⟩ hℓ
  have hℓ' := hv.holds_site hℓ
  have hT := hubTree_ray (Θ := Θ) (f := f) (e := none) (hQ.cover ℓ hℓ') (hN ℓ hℓ')
  obtain ⟨β, e⟩ := hα p _ _ _ _ (ProofStructure.rayRef_even hp) (rayRef_odd hT) (H.dual hp hT)
  have := subst_underlying_siteRay_inj (hv.side.rayRef_siteRay hp).1 (hf ℓ hℓ') e
  rwa [Term.subst_of_ground (hg ℓ hℓ)] at this

/-- **Two stars that do not reach each other**: with a family solving the links and no cycle, not
one class. -/
theorem not_singleClass_hub_of_not_reach {Φ : RawConstellation signature} {M : Nat}
    (hN : Φ.SupportBelow M) (hone : Φ.AtMostOnePartner selectStable)
    {κ : Nat → Nat → Term signature} (hκ : Φ.LinksSolvedBySubstitutions selectStable κ)
    (hac : DependencyAcyclic Φ selectStable) {o o' : Φ.Occurrence}
    (hr : ¬ Φ.LinkReach selectStable o.val o'.val) : ¬ Φ.SingleClass selectStable := fun h =>
  hr (((hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mp h).2 o o')

end Verdicts

end TranscendentalSyntax.MLL.LocalisedStellar
