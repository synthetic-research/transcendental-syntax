import Probe.PolycategoryPairing

/-!
# Probe (research only, #58 C3): Theorem E, abstractly, a conservation principle (track D)

Track D. Every result is [Lean]. It formalises the first part of Theorem E of the emergence note
(`lit/emergence-theorem.md`, #58 issuecomment-7163673518), at the level of partitions of sites:
no formulas, no polarity and no interaction in its first step. The counting is track P's, reused:
`blockCount_two` (`Probe/PolycategoryPairing.lean`) and `tree_count`
(`Probe/PolycategoryTreeCount.lean`), the probe forms of `main`'s `SitePartition` statements.

**Binary emergence** (`binary_emergence`), pure counting: for a partition `P` of sites with keys
below `N`, if every block has at least two sites and `2 · |P| = n`, then every block has exactly
two.

**The count from one tree** (`count_of_tree`): if `G(P, Q)` is a tree (`Tree N P Q`), every site is
in both domains, and `Q` has `n − k` blocks, then `P` has `k + 1`: the tree has `n` edges, so
`n + 1 = |P| + |Q|`.

**Theorem E, abstract** (`theoremE_binary`, `theoremE_pairs`).
- Hypotheses: one partition `Q`, standing for a switching or witness partition, with `n − k⊗`
  blocks; `Tree N P Q`; coverage, every site of `Q` in `P`'s domain, and no other site in it; no
  singleton block in `P` (S1); and `n = 2(k⊗ + 1)` (Z).
- Conclusion: every block of `P` has exactly two sites, and there are `k⊗ + 1` of them.
- With a labelling of the sites by an involutive type (literals and `Formula.dual`, for instance),
  if every two-site block has dual labels (S2), every block is a dual pair.
- **One partition suffices for the binary conclusion**: the refinement over Theorem E (ii) of the
  note, whose proof-net conclusion (Danos–Regnier correctness) needs a tree against **every**
  switching partition. That conclusion is not stated here.

**Not here.** The general Euler identity `δ = E(P) + 2(c − 1) − 2β₁` stays a hand result: it
needs multigraph theory that the review defers. The necessity witnesses of the note's §3 are not
built.

Scope: abstract partitions of `StableSite`; no model, no `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeEmergence

open SitePartition (Part IsPart Tree Dom)
open ProbeMultiplicative (blockCount blockCount_two tree_count siteCount siteCount_congr)

variable {P Q : Part} {N : Nat}

/-- **Binary emergence**: if every block has at least two sites and twice the number of blocks is
the number of sites, every block has exactly two sites. -/
theorem binary_emergence (hP : IsPart P) (hN : ∀ x, P x x → x.key < N)
    (h2 : ∀ x, P x x → ∃ y, P x y ∧ y ≠ x)
    (hc : 2 * blockCount N P = siteCount N fun x => P x x) :
    ∀ x y z, P x y → P x z → y ≠ x → z ≠ x → y = z := by
  intro x y z hy hz hyx hzx
  refine Classical.byContradiction fun hyz => ?_
  have := (blockCount_two hP hN h2).2.1 ⟨x, y, z, hy, hz, hyx, hzx, hyz⟩
  omega

/-- **The count from one tree**: if `G(P, Q)` is a tree, every site is in both domains and `Q` has
`n − k` blocks, then `P` has `k + 1`. -/
theorem count_of_tree (hP : IsPart P) (hQ : IsPart Q) (hN : ∀ x, Dom P Q x → x.key < N)
    (hboth : ∀ x, P x x ↔ Q x x) (ht : Tree N P Q) {k : Nat}
    (hk : blockCount N Q + k = siteCount N fun x => Q x x) : blockCount N P = k + 1 := by
  have e := tree_count hP hQ hN ht
  have hE : siteCount N (fun x => P x x ∧ Q x x) = siteCount N (fun x => Q x x) :=
    siteCount_congr fun x _ => ⟨fun h => h.2, fun h => ⟨(hboth x).mpr h, h⟩⟩
  have hE' : siteCount N (fun x => P x x ∧ Q x x) + 1 = blockCount N P + blockCount N Q := e
  omega

/-- **Theorem E, abstract**: a tree against one partition with `n − k⊗` blocks, coverage, no
singleton (S1) and `n = 2(k⊗ + 1)` (Z) force every block to have exactly two sites, `k⊗ + 1`
blocks in all. -/
theorem theoremE_binary (hP : IsPart P) (hQ : IsPart Q) (hN : ∀ x, Dom P Q x → x.key < N)
    (ht : Tree N P Q) {kt : Nat} (hk : blockCount N Q + kt = siteCount N fun x => Q x x)
    (hcov : ∀ x, Q x x → P x x) (hsub : ∀ x, P x x → Q x x)
    (hS1 : ∀ x, P x x → ∃ y, P x y ∧ y ≠ x)
    (hZ : (siteCount N fun x => Q x x) = 2 * (kt + 1)) :
    blockCount N P = kt + 1 ∧ ∀ x y z, P x y → P x z → y ≠ x → z ≠ x → y = z := by
  have hboth : ∀ x, P x x ↔ Q x x := fun x => ⟨hsub x, hcov x⟩
  have hc := count_of_tree hP hQ hN hboth ht hk
  have hn : (siteCount N fun x => P x x) = siteCount N fun x => Q x x :=
    siteCount_congr fun x _ => hboth x
  refine ⟨hc, binary_emergence hP (fun x hx => hN x (.inl hx)) hS1 ?_⟩
  omega

/-- **With polarity**: if moreover every two-site block has dual labels (S2), every block is a
dual pair: two sites, with dual labels. -/
theorem theoremE_pairs {α : Type} (dual : α → α) (lab : StableSite → α) (hP : IsPart P)
    (hQ : IsPart Q) (hN : ∀ x, Dom P Q x → x.key < N) (ht : Tree N P Q) {kt : Nat}
    (hk : blockCount N Q + kt = siteCount N fun x => Q x x) (hcov : ∀ x, Q x x → P x x)
    (hsub : ∀ x, P x x → Q x x) (hS1 : ∀ x, P x x → ∃ y, P x y ∧ y ≠ x)
    (hS2 : ∀ x y, P x y → y ≠ x → (∀ z, P x z → z = x ∨ z = y) → lab y = dual (lab x))
    (hZ : (siteCount N fun x => Q x x) = 2 * (kt + 1)) :
    ∀ x, P x x → ∃ y, y ≠ x ∧ P x y ∧ (∀ z, P x z → z = x ∨ z = y) ∧ lab y = dual (lab x) := by
  have hb := (theoremE_binary hP hQ hN ht hk hcov hsub hS1 hZ).2
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hS1 x hx
  have hblock : ∀ z, P x z → z = x ∨ z = y := fun z hz =>
    (Classical.em (z = x)).elim .inl fun hzx => .inr (hb x z y hz hy hzx hyx)
  exact ⟨y, hyx, hy, hblock, hS2 x y hy hyx hblock⟩

end TranscendentalSyntax.MLL.ProbeEmergence
