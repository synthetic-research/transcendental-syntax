import Probe.PayloadTrees

/-!
# Research probe (#58, C3), review 29: Theorem D2, pass/fail separation on admissible arrows

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

**Theorem D2** (agent D, §3; `d2a`, `d2b`, `d2_admissible`). For a nonempty apart placement `Θ`
with leaves `L`, two admissible-shaped constellations are `~E` exactly when every test of `𝒰ᵒ_L` is
orthogonal to both or to neither; and when they are not `~E`, some test of `𝒰ᵒ_L` is passed by the
first and failed by the second, and another the other way round. This holds for admissible arrows
(`d2_admissible`), which are admissible-shaped (`admissibleShaped_of_isAdmissibleArrow`).

**The separating test** (`exists_test_of_not_erasedEquivalent`): for `Φ₁ ≁E Φ₂`, a test of `𝒰ᵒ_L`
passed by `Φ₂` and failed by `Φ₁`. With `P₁`, `P₂` the star partitions and `t`, `t′` the payload
tuples of a block, the cases, each a hub test (`Probe.PayloadTrees`):
- **(α) `P₁ a b` and not `P₂ a b`**: the hub of `P₂`'s transversal through `a` and `b`, with fresh
  variables (D's case α, M2.9's case 1). `Φ₂` gives a tree; `Φ₁` a double link.
- **(δ) `P₁ ⊊ P₂`**: the hub of a transversal of `P₂` through `a`, where `P₂ a b` and not `P₁ a b`.
  `Φ₂` gives a tree; in `Φ₁`, the star of `b` meets no hub ray and is cut off: two classes. **New:**
  D's case α asks for equal star counts so that neither partition refines the other; this test
  needs none.
- **(H3) `P₁ = P₂`, and at a leaf `ℓ₀` of a block, `t ℓ₀` is not an instance of `t′ ℓ₀`**: the
  hub with fresh variables and one extra ray `∓ℓ₀(g)`, `g` a generic ground instance of `t ℓ₀`.
  `Φ₁`'s ray at `ℓ₀` has two partners, so `Φ₁ ⊎ T` leaves `𝒰ᵒ_L`; `Φ₂`'s does not link `g`
  (Lemma G), and the extra ray changes no class (a link correspondence). **Replaces D's H3 trick**,
  which put a ray of the members' sign in the hub and a pendant beside it.
- **(γ) at a leaf `ℓ₀`, `t′ ℓ₀` is not an instance of `t ℓ₀`**: the ground `t′ ℓ₀ θ` at `ℓ₀` alone.
  `Φ₂` gives a solved tree; `Φ₁`'s link at `ℓ₀` is missing, a bridge of the tree, so two classes
  (main's `DependencyAcyclic.not_linkReach_of_omitted_link`). D's case γ.
- **(β) every coordinate an instance of the other, and `t′` not jointly an instance of `t`**: the
  ground `t′θ` on the block. `Φ₂` gives a solved tree; `Φ₁` no class (Lemma G). D's case β.
- **(flip) `t′` jointly an instance of `t`, not conversely**: `blank ⊎` the hub with the ground `tθ`
  on the block. `Φ₁ ⊎` the hub is a solved tree, so with the blank two classes; `Φ₂ ⊎` the hub has
  no class (Lemma G), so with the blank exactly one. **Replaces D's cycle trick**, which needed a
  component with no class beside one with a single class.
By Fact 0, the cases are exhaustive (`erasedEquivalent_iff_blocks`, with mutual instances being
variants).

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar
open SitePartition (Part IsPart Tree Forest BlockPath Dom blockIndex siteOf siteOf_key canon
  canon_spec canon_eq rel_of_blockIndex blockIndex_eq forest_mono)

open Classical

/-! ## Transversals through a leaf -/

section Transversals

variable {Θ : Placement} {P : Part} {a : StableSite}

/-- **A transversal of `P` through `a`**: `a`, and the canonical member of every block of a leaf
that does not hold `a`. -/
def transversalAt (Θ : Placement) (P : Part) (a : StableSite) : StableSite → Prop :=
  fun x => x = a ∨ (placedSites Θ x ∧ canon P x = x ∧ ¬ P x a)

theorem transversalAt_site (ha : placedSites Θ a) {x : StableSite}
    (h : transversalAt Θ P a x) : placedSites Θ x := by
  rcases h with rfl | ⟨h, -⟩
  · exact ha
  · exact h

/-- **Every leaf's block meets the transversal.** -/
theorem exists_transversalAt (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    {z : StableSite} (hz : placedSites Θ z) : ∃ x, transversalAt Θ P a x ∧ P x z := by
  by_cases hza : P z a
  · exact ⟨a, .inl rfl, hP.symm hza⟩
  have hc : P (canon P z) z := canon_spec ((hdom z).mpr hz)
  exact ⟨canon P z, .inr ⟨(hdom _).mp (hP.left hc), canon_eq hP hc,
    fun h => hza (hP.trans (hP.symm hc) h)⟩, hc⟩

/-- **The transversal meets each block at most once.** -/
theorem transversalAt_unique (hP : IsPart P) {x y : StableSite} (hx : transversalAt Θ P a x)
    (hy : transversalAt Θ P a y) (hxy : P x y) : x = y := by
  rcases hx with rfl | ⟨-, hcx, hxa⟩ <;> rcases hy with rfl | ⟨-, hcy, hya⟩
  · rfl
  · exact absurd (hP.symm hxy) hya
  · exact absurd hxy hxa
  · rw [← hcx, ← hcy]
    exact canon_eq hP hxy

/-- **The hub partition of `P` through `a`**: the transversal as one block, every other leaf
alone. -/
def hubPart (Θ : Placement) (P : Part) (a : StableSite) : Part :=
  oneBlockPart Θ (transversalAt Θ P a)

theorem leafPart_hubPart (ha : placedSites Θ a) : LeafPart Θ (hubPart Θ P a) :=
  leafPart_oneBlockPart fun _ h => transversalAt_site ha h

/-- **`P` is a tree with its hub partition.** -/
theorem tree_hubPart {N : Nat} (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) : Tree N P (hubPart Θ P a) :=
  tree_oneBlockPart hP hdom hN (fun _ hz => exists_transversalAt hP hdom hz)
    (fun _ _ hx hy hxy => transversalAt_unique hP hx hy hxy) ⟨a, .inl rfl⟩

end Transversals

/-! ## The star partition of a shaped side -/

section ShapedPartition

variable {Θ : Placement} {V : RawConstellation signature}

theorem ShapedSide.isPart (hv : ShapedSide Θ V) : IsPart (starPartition V (placedSign Θ)) :=
  isPart_starPartition ⟨hv.side.uniq⟩

theorem ShapedSide.dom (hv : ShapedSide Θ V) :
    ∀ ℓ, starPartition V (placedSign Θ) ℓ ℓ ↔ placedSites Θ ℓ :=
  fun ℓ => ⟨fun ⟨_, h, _⟩ => hv.holds_site h, fun h => let ⟨k, hk⟩ := hv.cover ℓ h; ⟨k, hk, hk⟩⟩

theorem ShapedSide.payload_plain (hv : ShapedSide Θ V) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite V (placedSign Θ) k ℓ) : PlainTerm (payloadAt V (placedSign Θ) ℓ) := by
  obtain ⟨p, hp⟩ := payloadAt_spec ⟨hv.side.uniq⟩ h
  exact (hv.side.rayRef_siteRay hp).1

/-- **Every leaf has a plain payload.** -/
theorem ShapedSide.payload_plain' (hv : ShapedSide Θ V) {ℓ : StableSite}
    (h : placedSites Θ ℓ) : PlainTerm (payloadAt V (placedSign Θ) ℓ) :=
  let ⟨_, hk⟩ := hv.cover ℓ h
  hv.payload_plain hk

theorem ShapedSide.exists_star (hv : ShapedSide Θ V) {ℓ : StableSite} (h : placedSites Θ ℓ) :
    ∃ k, (V k).isSome :=
  let ⟨k, hk⟩ := hv.cover ℓ h
  ⟨k, holds_isSome hk⟩

end ShapedPartition

/-! ## The hub with fresh variables -/

section VarHub

variable {Θ : Placement} {Q : Part} {N : Nat} {V : RawConstellation signature}

/-- **Fresh variables**: the variable `ℓ.key` at each leaf `ℓ`. -/
def varPay : StableSite → Term signature := fun ℓ => .var ℓ.key

theorem unifiable_var_right (t : Term signature) (z : Nat) : Unifiable t (.var z) :=
  (unifiable_var z t).symm

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

theorem varPay_plain : ∀ ℓ, placedSites Θ ℓ → PlainTerm (varPay ℓ) := fun _ _ => .var _

include hQ in
/-- **The family of the fresh hub**: the identity at every star of `V`. -/
theorem varHub_linksSolved (hv : ShapedSide Θ V) :
    (frame V (hubTree Θ Q N varPay none)).LinksSolvedBySubstitutions selectStable
      (hubFamily Θ V fun _ => Term.var) :=
  hub_linksSolved hQ varPay_plain hv (fun _ _ => .inl rfl) fun _ _ hg => absurd hg id

include hQ hN in
theorem varHub_siteMatched (hv : ShapedSide Θ V) :
    SiteMatched V (hubTree Θ Q N varPay none) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N :=
  hub_siteMatched hQ hN varPay_plain hv fun _ _ _ => unifiable_var_right _ _

include hQ hN in
/-- **A tree with `Q`: `V` passes the fresh hub of `Q`.** -/
theorem orthogonal_varHub (hv : ShapedSide Θ V) (ht : Tree N (starPartition V (placedSign Θ)) Q) :
    Orthogonal (placedSites Θ) (hubTree Θ Q N varPay none) V := by
  obtain ⟨x, hx⟩ := ht.nonempty
  have hxl : placedSites Θ x := hx.elim (fun h => (hv.dom x).mp h) (fun h => hQ.dom x h)
  exact orthogonal_hub hQ hN varPay_plain hv (fun _ _ _ => unifiable_var_right _ _) ht
    (hv.exists_star hxl) (varHub_linksSolved hQ hv)

include hQ hN in
/-- **A double link: `V` fails the fresh hub.** -/
theorem not_orthogonal_varHub_of_doubleLink (hv : ShapedSide Θ V) {x y : StableSite} (hxy : x ≠ y)
    (hQxy : Q x y) (hP : starPartition V (placedSign Θ) x y) :
    ¬ Orthogonal (placedSites Θ) (hubTree Θ Q N varPay none) V :=
  not_orthogonal_hub_of_doubleLink hQ hN varPay_plain hv (fun _ _ _ => unifiable_var_right _ _)
    (varHub_linksSolved hQ hv) hxy hQxy hP

include hQ hN in
/-- **Partitions that are not connected: `V` fails the fresh hub**: one class with a solving family
would make every star reach every star (main's
`RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions`), and
connectivity goes up to the partitions (main's `SiteMatched.connected`). No forest is needed. -/
theorem not_orthogonal_varHub_of_not_connected (hv : ShapedSide Θ V)
    (hc : ¬ SitePartition.Connected (starPartition V (placedSign Θ)) Q) :
    ¬ Orthogonal (placedSites Θ) (hubTree Θ Q N varPay none) V := by
  intro ho
  have H := varHub_siteMatched hQ hN hv
  obtain ⟨-, hone, M, hsupp⟩ := hub_frame_facts hQ hN varPay_plain hv
  have hst := starPartition_hubTree (f := varPay) hQ hN
  have hsc := singleClass_frame_of_orthogonal ho
  have hreach := hone.linkReach_of_singleClass_of_linksSolvedBySubstitutions hsupp
    (varHub_linksSolved hQ hv) hsc
  have hcon := H.connected hreach
  rw [hst] at hcon
  exact hc hcon

end VarHub

end TranscendentalSyntax.MLL.ProbeR00
