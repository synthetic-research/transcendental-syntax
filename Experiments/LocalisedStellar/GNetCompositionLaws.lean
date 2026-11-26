import Experiments.LocalisedStellar.GNetStaticComposition

/-!
# The localised stellar model: the laws of static composition of G-nets

**The G-nets up to presentation are a `∗`-polycategory with units, statically**
(`netP_rightStarUnits`): `NetP`, with static composition (`netCompP`), relocation (`netActP`) and
the static identities (`netIdentP`) of `LocalisedStellar.GNetStaticComposition`, satisfies
Shulman's Definition 7.2 for `X = {0} × N`, with units, as transcribed in
`LocalisedStellar.StarPolycategoryLaws` (`RightStarPolycategoryUnits`). Every law is an equality
of classes up to presentation, proved on blocks from the laws of fusion: each side is one fusion of
the operands' blocks, moved to their final places, along the cuts' wires, and uniqueness concludes
(`BlocksPresEquiv.of_isFusion`).
- **The action** is functorial (`netActP_refl`, `netActP_trans`, in
  `LocalisedStellar.GNetStaticComposition`).
- **Equivariance** (2.7, `netCompP_equivariance`): F3 moves the composite by the induced
  permutation (`equivariance_blocks`); the roots of each operand land where equivariance puts them.
- **The clause on composites** (`netCompP_composites`): the dual composite fuses the same blocks
  along the same wires, read the other way round (`composites_blocks`, `isFusion_swap`).
- **The units** (`netCompP_unit_left`, `netCompP_unit_right`): F6 on the identity derivation's
  blocks, which are its η-blocks (`identDeriv_blocks`, from `links_etaExpansion`), against a G-net
  that holds each leaf of the cut formula once with its literal's sign (`cells_count`,
  `cells_sign`, from the covering of its cells).
- **Sequential and parallel associativity** (2.4)–(2.6) (`netCompP_assoc_after`,
  `netCompP_assoc_before`, `netCompP_parallel_out_ba`, `netCompP_parallel_out_ab`,
  `netCompP_parallel_in_ab`, `netCompP_parallel_in_ba`): a composite with a composite operand is
  one fusion along both cuts (`isFusion_nestRight`, `isFusion_nestLeft`: F3 twice, F4, F1, F2).
  Both interfaces are sent to fresh roots past the conclusion (`fresh`), the inner one before it is
  moved under the outer naming, so a nested interface never meets an outer root and F7 is not
  needed. The two sides then fuse the same moved blocks (`perm_rot`, …) along the same wires.

The root maps are in closed form (`cutLeftAddr`, `cutRightAddr` and `blockRoot` of
`LocalisedStellar.GStaticNetsWithCuts`, and `fresh`; the namings by `permAddr_leftNames`,
`permAddr_rightNames` and `permAddr_swap`), and each identity of root maps is checked region by
region by `omega` (the local tactic `addr`).

**The laws** are `fusionLaws`, which takes no hypothesis (`LocalisedStellar.StaticFusionLaws`), and
no theorem here takes Theorem W: `netIdentP` holds it. Closure stays a parameter (`hC : FuseClosed`,
`hA : ActClosed`), instantiated by `fuseClosed` and `actClosed`.

**Independence.** Static: no execution, no interpretation and no `hMGU`. The module imports
`LocalisedStellar.GNetStaticComposition` only. The stellar `∗`-polycategory of G-nets up to `~E`
(`gnetArrows_rightStarUnits`, `LocalisedStellar.GNetStarPolycategory`) comes from the sign-tested
arrows through execution; the agreement of the two is package 8's PR 8H.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNetStaticComposition`, through its definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryFusionClosure.lean` from its tools for fusion on (after the laws of the action),
but for `derivArrowsS_rightStarUnits` (package 8's PR 8G), of branch `research/c3-v0-multiplicative`
at a415129, unchanged but for these:
- the names:
  - `compP`, `actP` and `identP` are `netCompP`, `netActP` and `netIdentP`, in every name made from
    them (`netCompP_equivariance`, `netCompP_composites`, `netCompP_unit_left`,
    `netCompP_unit_right`, `netCompP_assoc_after`, `netCompP_assoc_before` and the four
    `netCompP_parallel_…`);
  - the probe's namespace `FusionClosure` is `GNetStaticComposition`, as in
    `LocalisedStellar.GNetStaticComposition`;
  - `bpe_of_isFusion` is `BlocksPresEquiv.of_isFusion`, and `blk_fuse`, `blk_act`, `blk_act_ofEq`,
    `stars_of_blk`, `pe_refl` and `bpe_*` are `LocalisedStellar.GNetStaticComposition`'s and
    `LocalisedStellar.GStaticNetsWithCuts`' names;
  - `cutLeft_bound` and `cutRight_bound` are `cutLeftAddr_bound` and `cutRightAddr_bound`, after
    `cutLeftAddr` and `cutRightAddr` (below);
  - `isFusion_fuseCut` and `mem_rootPlacement` are `isFusion_fuseCut_fresh` and
    `mem_rootPlacement_of_mem`: with the namespace opened, the probe's names would collide with
    `LocalisedStellar.StaticFusion`'s `isFusion_fuseCut`, another statement, and the library's
    `mem_rootPlacement`, a variant;
  - `WireLink` is `BlockWireLink`, and `main`'s names of the lemmas used;
- the laws are discharged: the 28 theorems that took `hF : FusionLaws` take nothing, and their
  proofs use `fusionLaws`;
- Theorem W is discharged: `netCompP_unit_left`, `netCompP_unit_right` and `netP_rightStarUnits`
  take no `hW`, since `netIdentP` holds it;
- the probe's copies of lemmas that `main` has are not ported, and their uses call `main`'s:
  `cutLeft`, `cutRight`, `IsLeaf`, `blockRoot`, `permAddr_eq`, `permAddr_leftNames`,
  `permAddr_rightNames`, `cutWires_map`, the root lemmas of `cutLeft` and `cutRight`, and
  `blockRoot_lt`, `blockRoot_mid₁`, `blockRoot_mid₂` and `blockRoot_ge` are
  `LocalisedStellar.GStaticNetsWithCuts`' `cutLeftAddr`, `cutRightAddr`, `LeafOf`, `blockRoot`,
  … (literally the same statements and definitions); `cutWires_dual` and `atEnd_cutWires` are
  `LocalisedStellar.StaticFusionLaws`' `cutWires_dual` and `StaticFusion.atEnd_cutWires`; the
  helpers that `LocalisedStellar.GStaticNetsWithCuts` took from the probe (`blocksHold_map_move`,
  `IsFusion.hold`, `endsNodup_cutWires_of_root_ne`, …) are its kept copies; and core's
  `List.zipIdx_map_snd` is used for the probe's `map_snd_zipIdx`;
- `BlocksPresEquiv.of_isFusion` comes before the namespace, which uses it: it uses nothing of this
  module, and closing the namespace around it would end the local tactics' scope;
- not ported: `perm_same` and `perm_swap12`, which nothing uses, and the local tactic `pair_omega`,
  which only the replaced lemmas used;
- docstrings no longer cite research labels; the lines over 100 characters are rewrapped; the header
  is new.

**Scope.** G-nets at root placements, up to presentation of their stars. MLL without units in the
logic; the units here are the identities of the `∗`-polycategory. No semantics is stated here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar GNetStaticComposition

/-- Resolve the conditions of `if`s by `omega`. -/
local macro "ite_omega" : tactic =>
  `(tactic| simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, true_or,
    or_true, false_or, or_false])

/-- **Two fusions of the same blocks along the same wires present each other** (F1, uniqueness). -/
theorem BlocksPresEquiv.of_isFusion {W W' : List Wire} {bs bs' out out' : List Block}
    (h : IsFusion W bs out) (h' : IsFusion W' bs' out') (hW : ∀ w, w ∈ W ↔ w ∈ W')
    (hb : bs.Perm bs') : BlocksPresEquiv out out' :=
  fusionLaws.unique W' bs' out out' ((isFusion_congr_wires hW bs' out).1
    (fusionLaws.perm W bs bs' out hb h)) h'

namespace GNetStaticComposition

/-! ## Tools: blocks, wires and the definition of fusion -/

section FusionTools

theorem eqvGen'_lift {α : Type} {r r' : α → α → Prop} (h : ∀ a b, r a b → EqvGen' r' a b)
    {a b : α} : EqvGen' r a b → EqvGen' r' a b
  | .rel hab => h _ _ hab
  | .refl a => .refl a
  | .symm hab => .symm (eqvGen'_lift h hab)
  | .trans hab hbc => .trans (eqvGen'_lift h hab) (eqvGen'_lift h hbc)

theorem eqvGen'_flip {α : Type} {r r' : α → α → Prop} (h : ∀ a b, r a b ↔ r' b a) :
    EqvGen' r = EqvGen' r' := by
  funext a b
  apply propext
  exact ⟨eqvGen'_lift fun x y hxy => .symm (.rel ((h x y).1 hxy)),
    eqvGen'_lift fun x y hxy => .symm (.rel ((h y x).2 hxy))⟩

/-- **A fusion does not depend on the orientation of its wires.** -/
theorem isFusion_swap {W : List Wire} {bs out : List Block} :
    IsFusion (W.map Prod.swap) bs out ↔ IsFusion W bs out := by
  have hA : ∀ u, AtEnd (W.map Prod.swap) u ↔ AtEnd W u := fun u => by
    simp only [AtEnd, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, h.symm⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨_, ⟨w, hw, rfl⟩, h.symm⟩
  have hL : ∀ a c, BlockWireLink bs (W.map Prod.swap) a c ↔ BlockWireLink bs W c a := fun a c => by
    simp only [BlockWireLink, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, b₁, b₂, h₁, h₂, e₁, e₂⟩
      exact ⟨w, hw, b₂, b₁, h₂, h₁, e₂, e₁⟩
    · rintro ⟨w, hw, b₁, b₂, h₁, h₂, e₁, e₂⟩
      exact ⟨_, ⟨w, hw, rfl⟩, b₂, b₁, h₂, h₁, e₂, e₁⟩
  have hE : EqvGen' (BlockWireLink bs (W.map Prod.swap)) = EqvGen' (BlockWireLink bs W)
    := eqvGen'_flip hL
  have hJ : BlockJoin bs (W.map Prod.swap) = BlockJoin bs W := by
    unfold BlockJoin
    exact eqvGen'_flip fun k k' => ⟨fun ⟨z, z', h⟩ => ⟨z', z, (hL _ _).1 h⟩,
      fun ⟨z, z', h⟩ => ⟨z', z, (hL _ _).2 h⟩⟩
  have hC : compEntries bs (W.map Prod.swap) = compEntries bs W := by
    funext f ν i
    simp only [compEntries]
    refine CellNets.flatMap_congr_mem fun k _ => ?_
    congr 1
    refine List.filter_congr fun c _ => ?_
    simp only [Bool.not_eq_eq_eq_not, Bool.not_not, decide_eq_decide]
    exact hA _
  simp only [IsFusion, hJ, hE, hC]

theorem atEnd_cutWires_root {A : Formula} {X Y : Nat} {u : SequentVertex}
    (h : AtEnd (cutWires A (X, []) (Y, [])) u) : u.1 = X ∨ u.1 = Y := by
  obtain ⟨π, -, h | h⟩ := StaticFusion.atEnd_cutWires.1 h <;> subst h
  · exact .inl rfl
  · exact .inr rfl

theorem cutWires_swap (A : Formula) (w v : SequentVertex) :
    (cutWires A w v).map Prod.swap = cutWires A v w := by
  simp only [cutWires, List.map_map]
  rfl

/-- **The ends of two cuts at four distinct roots are distinct.** -/
theorem endsNodup_cutWires_append (A B : Formula) {X₀ X₁ Y₀ Y₁ : Nat} (hX : X₀ ≠ X₁)
    (hY : Y₀ ≠ Y₁) (h₀₀ : X₀ ≠ Y₀) (h₀₁ : X₀ ≠ Y₁) (h₁₀ : X₁ ≠ Y₀) (h₁₁ : X₁ ≠ Y₁) :
    EndsNodup (cutWires A (X₀, []) (X₁, []) ++ cutWires B (Y₀, []) (Y₁, [])) := by
  unfold EndsNodup
  rw [List.flatMap_append, List.nodup_append]
  refine ⟨endsNodup_cutWires_of_root_ne A hX, endsNodup_cutWires_of_root_ne B hY, ?_⟩
  intro a ha b hb e
  subst e
  simp only [cutWires, List.flatMap_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  obtain ⟨π, -, ha⟩ := ha
  obtain ⟨π', -, hb⟩ := hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha] at hb <;>
    simp only [Prod.mk.injEq] at hb <;> omega

end FusionTools

/-! ## Root maps in closed form -/

section ClosedForms

/-- **A relocation, with a cut's interface `c`, `c + 1` sent to the roots `X₀`, `X₁`.** -/
def fresh (ρ : SequentVertex → SequentVertex) (c X₀ X₁ : Nat) (u : SequentVertex) : SequentVertex :=
  if u.1 < c then ρ u else if u.1 = c then (X₀, u.2) else (X₁, u.2)

variable {j : Nat} {π : List Branch}

theorem fresh_lt {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat} (h : j < c) :
    fresh ρ c X₀ X₁ (j, π) = ρ (j, π) := by
  simp only [fresh]; ite_omega
theorem fresh_at₀ {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat} (h : j = c) :
    fresh ρ c X₀ X₁ (j, π) = (X₀, π) := by
  simp only [fresh]; ite_omega
theorem fresh_at₁ {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat} (h : j = c + 1) :
    fresh ρ c X₀ X₁ (j, π) = (X₁, π) := by
  simp only [fresh]; ite_omega

/-- **`fresh` is injective below the interface**, when the relocation is, and avoids the new
roots. -/
theorem fresh_injBelow {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat}
    (hρ : ∀ u v, u.1 < c → v.1 < c → ρ u = ρ v → u = v) (hX : X₀ ≠ X₁)
    (havoid : ∀ u, u.1 < c → (ρ u).1 ≠ X₀ ∧ (ρ u).1 ≠ X₁) :
    ∀ u v, u.1 < c + 2 → v.1 < c + 2 → fresh ρ c X₀ X₁ u = fresh ρ c X₀ X₁ v → u = v := by
  rintro ⟨i, π⟩ ⟨i', π'⟩ hi hi' h
  simp only at hi hi'
  have a := havoid (i, π)
  have a' := havoid (i', π')
  simp only at a a'
  rcases (by omega : i < c ∨ i = c ∨ i = c + 1) with h₁ | h₁ | h₁ <;>
    rcases (by omega : i' < c ∨ i' = c ∨ i' = c + 1) with h₂ | h₂ | h₂ <;>
    simp (disch := omega) only [fresh_lt, fresh_at₀, fresh_at₁] at h
  · exact hρ _ _ h₁ h₂ h
  · exact absurd (congrArg Prod.fst h) (a h₁).1
  · exact absurd (congrArg Prod.fst h) (a h₁).2
  · exact absurd (congrArg Prod.fst h).symm (a' h₂).1
  · simp only [Prod.mk.injEq] at h
    rw [h₁, h₂, h.2]
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1 hX
  · exact absurd (congrArg Prod.fst h).symm (a' h₂).2
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1.symm hX
  · simp only [Prod.mk.injEq] at h
    rw [h₁, h₂, h.2]

/-- **The root map of `ListIso.swap`.** -/
theorem permAddr_swap (P X Y R : List Formula) (v : SequentVertex) :
    permAddr (ListIso.swap P X Y R).pos v = (blockRoot P.length X.length Y.length v.1, v.2) := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq]
  simp only [ListIso.swap, List.map_append, List.zipIdx_map_snd]
  congr 1
  simp only [blockRoot]
  by_cases h₁ : j < P.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_range' h₁]
    ite_omega
    simp
  by_cases h₂ : j < P.length + X.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_range' (by simp; omega)]
    ite_omega
    simp only [List.length_range', Option.getD_some]
    omega
  by_cases h₃ : j < P.length + X.length + Y.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_range' (by simp; omega)]
    ite_omega
    simp only [List.length_append, List.length_range', Option.getD_some]
    omega
  by_cases h₄ : j < P.length + X.length + Y.length + R.length
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_range' (by simp; omega)]
    ite_omega
    simp only [List.length_append, List.length_range', Option.getD_some]
    omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    ite_omega
    rfl

end ClosedForms

/-- Evaluate root maps region by region, the regions decided by `omega`, then compare. -/
local macro "addr" : tactic => `(tactic| ((try simp (disch := omega) only [cutLeftAddr_lt,
  cutLeftAddr_at,
  cutLeftAddr_gt, cutRightAddr_lt, cutRightAddr_at, cutRightAddr_gt, fresh_lt, fresh_at₀, fresh_at₁,
  blockRoot_lt, blockRoot_mid₁, blockRoot_mid₂, blockRoot_ge, ite_eq_left, ite_eq_right,
  ite_true, ite_false,
  Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and,
  reduceCtorEq, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false,
  false_implies]) <;> (try omega)))

/-! ## Leaves -/

section Leaves

/-- **Every address held by the blocks is a leaf of `Γ`.** -/
def HoldsLeaves (Γ : List Formula) (bs : List Block) : Prop :=
  ∀ u, BlocksHold bs u → LeafOf Γ u

theorem HoldsLeaves.lt {Γ : List Formula} {bs : List Block} (h : HoldsLeaves Γ bs)
    {u : SequentVertex} (hu : BlocksHold bs u) : u.1 < Γ.length :=
  (h u hu).lt

theorem HoldsLeaves.congr {Γ Γ' : List Formula} (e : Γ = Γ') {bs : List Block}
    (h : HoldsLeaves Γ bs) : HoldsLeaves Γ' bs :=
  e ▸ h

theorem mem_leafRoutes_tensor {a b : Formula} {π : List Branch} :
    π ∈ (Formula.tensor a b).leafRoutes ↔
      (∃ ρ ∈ a.leafRoutes, π = .left :: ρ) ∨ ∃ ρ ∈ b.leafRoutes, π = .right :: ρ := by
  simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
  exact or_congr (exists_congr fun _ => and_congr_right' eq_comm)
    (exists_congr fun _ => and_congr_right' eq_comm)

theorem mem_leafRoutes_par {a b : Formula} {π : List Branch} :
    π ∈ (Formula.par a b).leafRoutes ↔
      (∃ ρ ∈ a.leafRoutes, π = .left :: ρ) ∨ ∃ ρ ∈ b.leafRoutes, π = .right :: ρ := by
  simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
  exact or_congr (exists_congr fun _ => and_congr_right' eq_comm)
    (exists_congr fun _ => and_congr_right' eq_comm)

/-- **A literal of a formula is at one of its leaf routes.** -/
theorem literalAt_route : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LiteralAt C w ℓ L v → ∃ π ∈ C.leafRoutes, v = (w.1, w.2 ++ π)
  | .atom _, w, _, _, _, ⟨_, hv, _⟩ => ⟨[], by simp [Formula.leafRoutes], by rw [hv]; simp⟩
  | .negAtom _, w, _, _, _, ⟨_, hv, _⟩ => ⟨[], by simp [Formula.leafRoutes], by rw [hv]; simp⟩
  | .tensor _ _, w, _, _, _, h => by
      rcases h with h | h
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.left :: π, mem_leafRoutes_tensor.2 (.inl ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.right :: π, mem_leafRoutes_tensor.2 (.inr ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩
  | .par _ _, w, _, _, _, h => by
      rcases h with h | h
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.left :: π, mem_leafRoutes_par.2 (.inl ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.right :: π, mem_leafRoutes_par.2 (.inr ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩

theorem mem_rootPlacement_of_mem : ∀ {Γ : List Formula} {k : Nat} {C : Formula} {w : SequentVertex},
    (C, w) ∈ rootPlacement Γ k → ∃ j, Γ[j]? = some C ∧ w = (k + j, [])
  | [], _, _, _, h => by cases h
  | A :: Γ, k, C, w, h => by
      rcases List.mem_cons.1 h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨0, rfl, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := mem_rootPlacement_of_mem h
        exact ⟨j + 1, hj, by simp; omega⟩

/-- **The blocks of the cells of a G-net hold leaves of the roots.** -/
theorem holdsLeaves_cells {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    HoldsLeaves Γ (N.cells.map toBlock) := by
  have hcov : CellNets.Covers (Γ.zip (CellNets.rootAddrs 0 Γ.length)) N.cells :=
    ⟨N.toCNet.length_eq, N.toCNet.cover⟩
  rintro u ⟨b, hb, e, he, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨⟨C, w⟩, hCw, v, hlit⟩ := placedLiteral_of_covers hcov hc hx
  obtain ⟨π, hπ, hv⟩ := literalAt_route hlit
  have ha := eq_address_of_literalAt hlit
  obtain ⟨j, hj, rfl⟩ := mem_rootPlacement_of_mem hCw
  cases ha
  show LeafOf Γ x.2.toVertex
  rw [hv]
  exact ⟨C, by simpa using hj, by simpa using hπ⟩

end Leaves

/-- Resolve indices into appended lists, the cases decided by `omega`. -/
local macro "idx" : tactic => `(tactic| (simp (disch := omega) only [List.getElem?_append,
  List.length_append, List.length_cons, List.length_nil, List.getElem?_cons, ite_eq_left,
  ite_eq_right] <;> (try (congr 1; omega))))

/-! ## The static composite as a fusion, its interface moved -/

section CutFusion

/-- **The inputs of a static composite hold roots below the cut index, or its interface.** -/
theorem fuseCut_inputs {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    {u : SequentVertex}
    (hu : BlocksHold (F.map (Block.move (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂))) ++
      G.map (Block.move (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length
        (Ψ₁.length + 1 + Ψ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)))) u) :
    u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ ∨
      AtEnd (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])) u := by
  rcases blocksHold_append.1 hu with h | h
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hFl _ hv
    have hj : j < Δ₁.length + 1 + Δ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutLeftAddr_lt h₁]
      exact .inl (by simp only [cutIdx]; omega)
    · subst h₁
      have hA : X = A := by
        have e : (Δ₁ ++ A :: Δ₂)[Δ₁.length]? = some A := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      rw [cutLeftAddr_at rfl]
      exact .inr (StaticFusion.atEnd_cutWires.2 ⟨π, hπ, .inl (by simp)⟩)
    · rw [cutLeftAddr_gt h₁ hj]
      exact .inl (by simp only [cutIdx]; omega)
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hGl _ hv
    have hj : j < Ψ₁.length + 1 + Ψ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutRightAddr_lt h₁]
      exact .inl (by simp only [cutIdx]; omega)
    · subst h₁
      have hA : X = A.dual := by
        have e : (Ψ₁ ++ A.dual :: Ψ₂)[Ψ₁.length]? = some A.dual := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      rw [Formula.leafRoutes_dual] at hπ
      rw [cutRightAddr_at rfl]
      exact .inr (StaticFusion.atEnd_cutWires.2 ⟨π, hπ, .inr (by simp)⟩)
    · rw [cutRightAddr_gt h₁ hj]
      exact .inl (by simp only [cutIdx]; omega)

/-- **The static composite, with its interface sent to the roots `X₀`, `X₁` and its other roots
moved by `ρ`** (F3, through `fresh`): the inputs, moved, fuse into the composite moved by `ρ`. -/
theorem isFusion_fuseCut_fresh {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    {ρ : SequentVertex → SequentVertex} {X₀ X₁ : Nat}
    (hinj : ∀ u v, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → v.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → ρ u = ρ v → u = v)
    (hX : X₀ ≠ X₁) (havoid : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → (ρ u).1 ≠ X₀ ∧ (ρ u).1 ≠ X₁) :
    IsFusion (cutWires A (X₀, []) (X₁, []))
      (F.map (Block.move fun u => fresh ρ (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)) ++
        G.map (Block.move fun u => fresh ρ (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F).map (Block.move ρ)) := by
  have hS := isFusion_fuseBlocks (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
    (F.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
      G.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))
  change IsFusion _ _ (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) at hS
  rw [show permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from funext (permAddr_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂),
    show permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from
      funext (permAddr_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)] at hS
  have hrel : ∀ u, (BlocksHold (F.map (Block.move (cutLeftAddr Δ₁.length
      (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂))) ++
      G.map (Block.move (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length
        (Ψ₁.length + 1 + Ψ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)))) u ∨
      AtEnd (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])) u) →
        u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2 := by
    rintro u (hu | hu)
    · rcases fuseCut_inputs hFl hGl hu with h | h
      · omega
      · rcases atEnd_cutWires_root h with h | h <;> omega
    · rcases atEnd_cutWires_root hu with h | h <;> omega
  have hN := fusionLaws.natural _ _ _ (fresh ρ (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁)
    (fun u v hu hv e => fresh_injBelow hinj hX havoid u v (hrel u hu) (hrel v hv) e) hS
  rw [cutWires_map (w' := (X₀, [])) (v' := (X₁, []))
      (fun π => by simp only [List.nil_append]; exact fresh_at₀ rfl)
      (fun π => by simp only [List.nil_append]; exact fresh_at₁ rfl),
    List.map_append, map_move_map_move, map_move_map_move] at hN
  rwa [map_move_congr (bs := fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) (g := ρ) fun u hu => by
    obtain ⟨hin, hne⟩ := IsFusion.hold hS hu
    obtain ⟨j, π⟩ := u
    exact fresh_lt ((fuseCut_inputs hFl hGl hin).resolve_right hne)] at hN

/-- **The static composite holds leaves of its conclusion**: the interface's leaves are the wire
ends, which a fusion removes. -/
theorem holdsLeaves_fuseCut {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G) :
    HoldsLeaves (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) := by
  intro u hu
  have hS := isFusion_fuseBlocks (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
    (F.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
      G.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))
  change IsFusion _ _ (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) at hS
  rw [show permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from funext (permAddr_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂),
    show permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from
      funext (permAddr_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)] at hS
  obtain ⟨hin, hne⟩ := IsFusion.hold hS hu
  rcases blocksHold_append.1 hin with h | h
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hFl _ hv
    have hj : j < Δ₁.length + 1 + Δ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutLeftAddr_lt h₁]
      exact ⟨X, by rw [← hX]; idx, hπ⟩
    · subst h₁
      have hA : X = A := by
        have e : (Δ₁ ++ A :: Δ₂)[Δ₁.length]? = some A := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      exact absurd (by rw [cutLeftAddr_at rfl]; exact StaticFusion.atEnd_cutWires.2 ⟨π, hπ,
        .inl (by simp)⟩) hne
    · rw [cutLeftAddr_gt h₁ hj]
      exact ⟨X, by rw [← hX]; idx, hπ⟩
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hGl _ hv
    have hj : j < Ψ₁.length + 1 + Ψ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutRightAddr_lt h₁]
      exact ⟨X, by rw [← hX]; idx, hπ⟩
    · subst h₁
      have hA : X = A.dual := by
        have e : (Ψ₁ ++ A.dual :: Ψ₂)[Ψ₁.length]? = some A.dual := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      rw [Formula.leafRoutes_dual] at hπ
      exact absurd (by rw [cutRightAddr_at rfl]; exact StaticFusion.atEnd_cutWires.2 ⟨π, hπ,
        .inr (by simp)⟩) hne
    · rw [cutRightAddr_gt h₁ hj]
      exact ⟨X, by rw [← hX]; idx, hπ⟩

/-- **Fusing in two stages** (F4, F1, F2): an inner fusion whose output enters an outer one, with
the outer's other blocks at no inner wire end, is one fusion along both wires. -/
theorem isFusion_nest {W₁ W₂ : List Wire} {bs₁ Z mid out : List Block}
    (h₁ : IsFusion W₁ bs₁ mid) (hZ : ∀ u, BlocksHold Z u → ¬ AtEnd W₁ u)
    (h₂ : IsFusion W₂ (Z ++ mid) out) (hnd : EndsNodup (W₁ ++ W₂)) :
    IsFusion (W₁ ++ W₂) (bs₁ ++ Z) out :=
  fusionLaws.append W₁ W₂ (bs₁ ++ Z) (mid ++ Z) out hnd
    (fusionLaws.inert W₁ bs₁ mid Z (fun b hb c hc => hZ _ ⟨b, hb, c, hc, rfl⟩) h₁)
    (fusionLaws.perm _ _ _ _ List.perm_append_comm h₂)

/-- **Fusing in two stages**, the inner output first in the outer input. -/
theorem isFusion_nest' {W₁ W₂ : List Wire} {bs₁ Z mid out : List Block}
    (h₁ : IsFusion W₁ bs₁ mid) (hZ : ∀ u, BlocksHold Z u → ¬ AtEnd W₁ u)
    (h₂ : IsFusion W₂ (mid ++ Z) out) (hnd : EndsNodup (W₁ ++ W₂)) :
    IsFusion (W₁ ++ W₂) (bs₁ ++ Z) out :=
  fusionLaws.append W₁ W₂ (bs₁ ++ Z) (mid ++ Z) out hnd
    (fusionLaws.inert W₁ bs₁ mid Z (fun b hb c hc => hZ _ ⟨b, hb, c, hc, rfl⟩) h₁) h₂

end CutFusion

/-! ## Equivariance (2.7), on blocks -/

section Equivariance

variable {A : Formula} {Δ₁ Δ₂ Δ₁' Δ₂' Ψ₁ Ψ₂ Ψ₁' Ψ₂' : List Formula}

theorem listIso_snd? {Γ Γ' : List Formula} (τ : ListIso Γ Γ') {j : Nat} (hj : j < Γ.length) :
    ∃ s, (τ.pos.map Prod.snd)[j]? = some s ∧ s < Γ'.length := by
  have hj' : j < τ.pos.length := by rw [τ.length_pos]; exact hj
  refine ⟨τ.pos[j].2, by simp [List.getElem?_eq_getElem hj'], τ.lt_of_mem (List.getElem_mem hj')⟩

theorem permAddr_of_snd? {Q : List (Formula × Nat)} {j s : Nat} {π : List Branch}
    (h : (Q.map Prod.snd)[j]? = some s) : permAddr Q (j, π) = (s, π) := by
  rw [permAddr_eq, h]
  rfl

/-- **A list isomorphism moves roots injectively, onto roots.** -/
theorem permAddr_listIso_lt {Γ Γ' : List Formula} (τ : ListIso Γ Γ') {u : SequentVertex}
    (hu : u.1 < Γ.length) : (permAddr τ.pos u).1 < Γ'.length := by
  obtain ⟨j, π⟩ := u
  obtain ⟨s, hs, hlt⟩ := listIso_snd? τ hu
  rw [permAddr_of_snd? hs]
  exact hlt

theorem permAddr_listIso_inj {Γ Γ' : List Formula} (τ : ListIso Γ Γ') {u v : SequentVertex}
    (hu : u.1 < Γ.length) (hv : v.1 < Γ.length) (h : permAddr τ.pos u = permAddr τ.pos v) :
    u = v := by
  obtain ⟨j, π⟩ := u
  obtain ⟨j', π'⟩ := v
  obtain ⟨s, hs, -⟩ := listIso_snd? τ hu
  obtain ⟨s', hs', -⟩ := listIso_snd? τ hv
  rw [permAddr_of_snd? hs, permAddr_of_snd? hs', Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : j < (τ.pos.map Prod.snd).length := by
    rw [List.length_map, τ.length_pos]; exact hu
  rw [τ.nodup.eq_of_getElem?_eq hlen (hs.trans hs'.symm)]

theorem eraseIdx_snd? {l : List (Formula × Nat)} {k i : Nat} :
    ((l.eraseIdx k).map Prod.snd)[i]? = (l.map Prod.snd)[if i < k then i else i + 1]? := by
  rw [ListIso.map_eraseIdx Prod.snd l k, List.getElem?_eraseIdx]
  split <;> rfl

theorem permAddr_cutSum_left (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {i s : Nat} {π : List Branch}
    (hi : i < Δ₁.length + Δ₂.length)
    (hs : (σ.pos.map Prod.snd)[if i < Δ₁.length then i else i + 1]? = some s) :
    permAddr (ListIso.cutSum σ ρ hσ hρ).pos (i, π) = (ListIso.skipIdx Δ₁'.length s, π) := by
  have hlen : (σ.pos.eraseIdx Δ₁.length).length = Δ₁.length + Δ₂.length := by
    rw [List.length_eraseIdx, σ.length_pos]
    simp only [List.length_append, List.length_cons]
    split <;> omega
  rw [permAddr_eq]
  simp only [ListIso.cutSum, List.map_append, List.map_map]
  rw [List.getElem?_append_left (by simp only [List.length_map]; rw [hlen]; exact hi),
    List.getElem?_map]
  have e : (σ.pos.eraseIdx Δ₁.length)[i]?.map Prod.snd = some s := by
    rw [← List.getElem?_map, eraseIdx_snd?]
    exact hs
  obtain ⟨c, hc, hcs⟩ := Option.map_eq_some_iff.1 e
  rw [hc]
  simp only [Option.map_some, Option.getD_some, Function.comp_apply, Nat.zero_add, hcs]

theorem permAddr_cutSum_right (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {i s : Nat} {π : List Branch}
    (hs : (ρ.pos.map Prod.snd)[if i < Ψ₁.length then i else i + 1]? = some s) :
    permAddr (ListIso.cutSum σ ρ hσ hρ).pos (Δ₁.length + Δ₂.length + i, π) =
      (Δ₁'.length + Δ₂'.length + ListIso.skipIdx Ψ₁'.length s, π) := by
  have hlen : (σ.pos.eraseIdx Δ₁.length).length = Δ₁.length + Δ₂.length := by
    rw [List.length_eraseIdx, σ.length_pos]
    simp only [List.length_append, List.length_cons]
    split <;> omega
  have hlen' : (ρ.pos.eraseIdx Ψ₁.length).length = Ψ₁.length + Ψ₂.length := by
    rw [List.length_eraseIdx, ρ.length_pos]
    simp only [List.length_append, List.length_cons]
    split <;> omega
  rw [permAddr_eq]
  simp only [ListIso.cutSum, List.map_append, List.map_map]
  rw [List.getElem?_append_right (by simp only [List.length_map]; omega), List.getElem?_map]
  simp only [List.length_map, hlen, Nat.add_sub_cancel_left]
  have e : (ρ.pos.eraseIdx Ψ₁.length)[i]?.map Prod.snd = some s := by
    rw [← List.getElem?_map, eraseIdx_snd?]
    exact hs
  obtain ⟨c, hc, hcs⟩ := Option.map_eq_some_iff.1 e
  rw [hc]
  simp only [Option.map_some, Option.getD_some, Function.comp_apply, hcs]

/-- **The roots of `f`, renamed then named, are its roots named then renamed by equivariance's
permutation.** -/
theorem equivariance_left (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {u : SequentVertex}
    (hu : u.1 < Δ₁.length + 1 + Δ₂.length) :
    cutLeftAddr Δ₁'.length (Δ₁'.length + 1 + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂')
        (permAddr σ.pos u) =
      fresh (permAddr (ListIso.cutSum σ ρ hσ hρ).pos) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1)
        (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u) := by
  have l₁ := σ.length_eq
  have l₂ := ρ.length_eq
  simp only [List.length_append, List.length_cons] at l₁ l₂
  obtain ⟨j, π⟩ := u
  simp only at hu
  obtain ⟨s, hs, hslt⟩ := listIso_snd? σ (j := j)
    (by simp only [List.length_append, List.length_cons]; omega)
  simp only [List.length_append, List.length_cons] at hslt
  rw [permAddr_of_snd? hs]
  have hσ' : (σ.pos.map Prod.snd)[Δ₁.length]? = some Δ₁'.length := by
    rw [List.getElem?_map, hσ]; rfl
  have hlen : j < (σ.pos.map Prod.snd).length := by
    rw [List.length_map, σ.length_pos]; simp only [List.length_append, List.length_cons]; omega
  by_cases hj : j = Δ₁.length
  · subst hj
    rw [hσ', Option.some.injEq] at hs
    subst hs
    rw [cutLeftAddr_at rfl, cutLeftAddr_at rfl, fresh_at₀ rfl]
    simp only [cutIdx, Prod.mk.injEq, and_true]
    omega
  · have hs' : s ≠ Δ₁'.length := by
      rintro rfl
      exact hj (σ.nodup.eq_of_getElem?_eq hlen (hs.trans hσ'.symm))
    rcases (by omega : j < Δ₁.length ∨ Δ₁.length < j) with h₁ | h₁
    · rw [cutLeftAddr_lt h₁, fresh_lt (by simp only [cutIdx]; omega),
        permAddr_cutSum_left σ ρ hσ hρ (by omega) (by rw [ite_eq_left h₁]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutLeftAddr_lt ‹_›]
      · rw [cutLeftAddr_gt (by omega) (by omega)]
    · rw [cutLeftAddr_gt h₁ hu, fresh_lt (by simp only [cutIdx]; omega),
        permAddr_cutSum_left σ ρ hσ hρ (by omega)
          (by rw [ite_eq_right (by omega), show j - 1 + 1 = j by omega]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutLeftAddr_lt ‹_›]
      · rw [cutLeftAddr_gt (by omega) (by omega)]

/-- **The same for the roots of `g`.** -/
theorem equivariance_right (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {u : SequentVertex}
    (hu : u.1 < Ψ₁.length + 1 + Ψ₂.length) :
    cutRightAddr (Δ₁'.length + Δ₂'.length) Ψ₁'.length (Ψ₁'.length + 1 + Ψ₂'.length)
        (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') (permAddr ρ.pos u) =
      fresh (permAddr (ListIso.cutSum σ ρ hσ hρ).pos) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1)
        (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
          (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u) := by
  have l₁ := σ.length_eq
  have l₂ := ρ.length_eq
  simp only [List.length_append, List.length_cons] at l₁ l₂
  obtain ⟨j, π⟩ := u
  simp only at hu
  obtain ⟨s, hs, hslt⟩ := listIso_snd? ρ (j := j)
    (by simp only [List.length_append, List.length_cons]; omega)
  simp only [List.length_append, List.length_cons] at hslt
  rw [permAddr_of_snd? hs]
  have hρ' : (ρ.pos.map Prod.snd)[Ψ₁.length]? = some Ψ₁'.length := by
    rw [List.getElem?_map, hρ]; rfl
  have hlen : j < (ρ.pos.map Prod.snd).length := by
    rw [List.length_map, ρ.length_pos]; simp only [List.length_append, List.length_cons]; omega
  by_cases hj : j = Ψ₁.length
  · subst hj
    rw [hρ', Option.some.injEq] at hs
    subst hs
    rw [cutRightAddr_at rfl, cutRightAddr_at rfl, fresh_at₁ rfl]
    simp only [cutIdx, Prod.mk.injEq, and_true]
    omega
  · have hs' : s ≠ Ψ₁'.length := by
      rintro rfl
      exact hj (ρ.nodup.eq_of_getElem?_eq hlen (hs.trans hρ'.symm))
    rcases (by omega : j < Ψ₁.length ∨ Ψ₁.length < j) with h₁ | h₁
    · rw [cutRightAddr_lt h₁, fresh_lt (by simp only [cutIdx]; omega),
        permAddr_cutSum_right σ ρ hσ hρ (by rw [ite_eq_left h₁]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutRightAddr_lt ‹_›]
      · rw [cutRightAddr_gt (by omega) (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega
    · rw [cutRightAddr_gt h₁ hu, fresh_lt (by simp only [cutIdx]; omega),
        show Δ₁.length + Δ₂.length + j - 1 = Δ₁.length + Δ₂.length + (j - 1) by omega,
        permAddr_cutSum_right σ ρ hσ hρ
          (by rw [ite_eq_right (by omega), show j - 1 + 1 = j by omega]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutRightAddr_lt ‹_›]
      · rw [cutRightAddr_gt (by omega) (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega

/-- **Equivariance (2.7), on blocks**: composing the relocated operands is relocating the
composite by the induced permutation. Both sides fuse the same moved blocks along the same wires:
the right one by F3 with the permutation (`isFusion_fuseCut_fresh`), the left one by the
definition. -/
theorem equivariance_blocks (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G) :
    BlocksPresEquiv
      (fuseCut A Ψ₁' Ψ₂' Δ₁' Δ₂' (G.map (Block.move (permAddr ρ.pos)))
        (F.map (Block.move (permAddr σ.pos))))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F).map (Block.move (permAddr (ListIso.cutSum σ ρ hσ hρ).pos))) := by
  have l₁ := σ.length_eq
  have l₂ := ρ.length_eq
  simp only [List.length_append, List.length_cons] at l₁ l₂
  have hc : cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' = cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by simp only [cutIdx]; omega
  have hR := isFusion_fuseCut_fresh hFl hGl (ρ := permAddr (ListIso.cutSum σ ρ hσ hρ).pos)
    (X₀ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (X₁ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (by omega)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.cutSum σ ρ hσ hρ)
        (u := u) (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append, cutIdx] at this ⊢
      omega)
  have hL := isFusion_fuseBlocks (cutWires A (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂', [])
      (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' + 1, []))
    ((F.map (Block.move (permAddr σ.pos))).map
        (Block.move (permAddr (leftNames A Ψ₁' Ψ₂' Δ₁' Δ₂'))) ++
      (G.map (Block.move (permAddr ρ.pos))).map
        (Block.move (permAddr (rightNames A Ψ₁' Ψ₂' Δ₁' Δ₂'))))
  change IsFusion _ _ (fuseCut A Ψ₁' Ψ₂' Δ₁' Δ₂' _ _) at hL
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by rw [hc]) (List.Perm.of_eq ?_)
  rw [map_move_map_move, map_move_map_move]
  congr 1
  · refine map_move_congr fun u hu => ?_
    rw [permAddr_leftNames]
    exact equivariance_left σ ρ hσ hρ (by
      have := hFl.lt hu; simp only [List.length_append, List.length_cons] at this; omega)
  · refine map_move_congr fun u hu => ?_
    rw [permAddr_rightNames]
    exact equivariance_right σ ρ hσ hρ (by
      have := hGl.lt hu; simp only [List.length_append, List.length_cons] at this; omega)

end Equivariance

/-! ## The clause on composites, on blocks -/

section Composites

theorem permAddr_composites (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) :
    permAddr (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos =
      fun v => (blockRoot 0 (Ψ₁.length + Ψ₂.length) (Δ₁.length + Δ₂.length) v.1, v.2) := by
  funext v
  have := permAddr_swap [] (Ψ₁ ++ Ψ₂) (Δ₁ ++ Δ₂) [] v
  simpa [ListIso.composites, ListIso.cast] using this

/-- **The clause on composites, on blocks**: the composite along `A`, and the composite along
`A^⊥` with the operands exchanged, then the entries of the operands exchanged, fuse the same
moved blocks along the same wires, up to orientation (`isFusion_swap`). -/
theorem composites_blocks {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G) :
    BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F)
      ((fuseCut A.dual Δ₁ Δ₂ Ψ₁ Ψ₂ F G).map
        (Block.move (permAddr (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos))) := by
  have hL := isFusion_fuseCut_fresh hFl hGl (ρ := fun v => v)
    (X₀ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2) (X₁ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 3) (fun _ _ _ _ e => e) (by omega)
    (fun u hu => ⟨by omega, by omega⟩)
  rw [map_move_id] at hL
  have hFl' : HoldsLeaves (Δ₁ ++ A.dual.dual :: Δ₂) F := by rw [Formula.dual_dual]; exact hFl
  have hR := isFusion_fuseCut_fresh (A := A.dual) (Ψ₁ := Δ₁) (Ψ₂ := Δ₂) (Δ₁ := Ψ₁) (Δ₂ := Ψ₂)
    hGl hFl'
    (ρ := permAddr (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos)
    (X₀ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 3) (X₁ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (by omega)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂)
        (u := u) (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append, cutIdx] at this ⊢
      omega)
  rw [cutWires_dual, ← cutWires_swap A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2, []), isFusion_swap] at hR
  refine BlocksPresEquiv.of_isFusion hL hR (fun _ => Iff.rfl)
    ((List.Perm.of_eq ?_).trans List.perm_append_comm)
  rw [permAddr_composites]
  congr 1
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr

end Composites

/-! ## Signs and coverage of the blocks of a G-net, and the identity's blocks -/

section Coverage

/-- **The literal of a formula at a route.** -/
def litAt : Formula → List Branch → Formula
  | .tensor a _, .left :: π => litAt a π
  | .tensor _ b, .right :: π => litAt b π
  | .par a _, .left :: π => litAt a π
  | .par _ b, .right :: π => litAt b π
  | C, _ => C

/-- **The literal at a leaf route is there.** -/
theorem literalAt_litAt : ∀ {C : Formula} {π : List Branch} (w : SequentVertex),
    π ∈ C.leafRoutes → LiteralAt C w (.address (w.1, w.2 ++ π)) (litAt C π) (w.1, w.2 ++ π)
  | .atom _, π, w, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
  | .negAtom _, π, w, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
  | .tensor a b, π, w, h => by
      rcases mem_leafRoutes_tensor.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · have := literalAt_litAt (child w .left) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inl this
      · have := literalAt_litAt (child w .right) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inr this
  | .par a b, π, w, h => by
      rcases mem_leafRoutes_par.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · have := literalAt_litAt (child w .left) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inl this
      · have := literalAt_litAt (child w .right) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inr this

/-- **Duality flips the sign of each literal.** -/
theorem literalSign_litAt_dual : ∀ {C : Formula} {π : List Branch}, π ∈ C.leafRoutes →
    literalSign (litAt C.dual π) = !literalSign (litAt C π)
  | .atom _, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      rfl
  | .negAtom _, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      rfl
  | .tensor a b, π, h => by
      rcases mem_leafRoutes_tensor.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact literalSign_litAt_dual (C := a) hρ
      · exact literalSign_litAt_dual (C := b) hρ
  | .par a b, π, h => by
      rcases mem_leafRoutes_par.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact literalSign_litAt_dual (C := a) hρ
      · exact literalSign_litAt_dual (C := b) hρ

theorem placedLiteral_root {Γ : List Formula} {k : Nat} (hk : k < Γ.length) {π : List Branch}
    (hπ : π ∈ Γ[k].leafRoutes) :
    PlacedLiteral (rootPlacement Γ 0) (.address (k, π)) (litAt Γ[k] π) := by
  have hm := mem_rootPlacement_getElem Γ 0 k hk
  rw [Nat.zero_add] at hm
  have := literalAt_litAt (k, []) hπ
  simp only [List.nil_append] at this
  exact ⟨_, hm, _, this⟩

/-- **The addresses of the blocks of the cells of a G-net**: the addresses of the cells' leaves. -/
theorem cells_addrs {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ((N.cells.map toBlock).flatten.map fun e => e.2.1) =
      (N.cells.flatMap CellNets.PCell.leaves).map fun x => x.2.toVertex := by
  have hlen := N.toCNet.length_eq
  show ((N.cells.map toBlock).flatten.map _) = _
  rw [← List.flatMap_def, List.map_flatMap, List.map_flatMap]
  refine CellNets.flatMap_congr_mem fun c hc => ?_
  have h₁ : c.addrs.length ≤ c.cell.1.length := by
    have := hlen c hc
    simp only [GSig, GAxiom.sequent, List.length_map] at this
    omega
  have h₂ : c.addrs.length ≤ (GSig.concl c.cell).length := by
    have := hlen c hc
    omega
  simp only [toBlock, List.map_map]
  rw [show ((fun e : Bool × SequentVertex × Nat => e.2.1) ∘
      fun x : GEntry × CellNets.Addr => (x.1.1, x.2.toVertex, x.1.2.2)) =
      (CellNets.Addr.toVertex ∘ Prod.snd) from rfl,
    ← List.map_map, List.map_snd_zip h₁, CellNets.PCell.leaves,
    show (fun x : Formula × CellNets.Addr => x.2.toVertex) = (CellNets.Addr.toVertex ∘ Prod.snd)
      from rfl, ← List.map_map, List.map_snd_zip h₂]

theorem cells_addrs_perm {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ((N.cells.map toBlock).flatten.map fun e => e.2.1).Perm
      ((CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs 0 Γ.length))).map
        fun x => x.2.toVertex) := by
  rw [cells_addrs]
  exact N.toCNet.cover.map _

theorem cells_addrs_nodup {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ((N.cells.map toBlock).flatten.map fun e => e.2.1).Nodup := by
  refine (cells_addrs_perm N).nodup_iff.2 ?_
  have h := leaves_nodup Γ 0
  rw [show (fun x : Formula × CellNets.Addr => x.2.toVertex) =
    (CellNets.Addr.toVertex ∘ Prod.snd) from rfl, ← List.map_map]
  exact List.pairwise_map.2 (h.imp fun hne e => hne (by
    have := congrArg vertexToAddr e
    rwa [vertexToAddr_toVertex, vertexToAddr_toVertex] at this))

theorem cells_addrs_mem {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {k : Nat}
    (hk : k < Γ.length) {π : List Branch} (hπ : π ∈ Γ[k].leafRoutes) :
    ((k, π) : SequentVertex) ∈ (N.cells.map toBlock).flatten.map fun e => e.2.1 := by
  refine (cells_addrs_perm N).mem_iff.2 (List.mem_map.2 ⟨(litAt Γ[k] π, vertexToAddr (k, π)), ?_,
    toVertex_vertexToAddr _⟩)
  rw [mem_leaves_iff, toVertex_vertexToAddr]
  exact placedLiteral_root hk hπ

/-- **A G-net holds each leaf of its roots exactly once.** -/
theorem cells_count {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {k : Nat}
    (hk : k < Γ.length) {π : List Branch} (hπ : π ∈ Γ[k].leafRoutes) :
    (N.cells.map toBlock).flatten.countP (fun e => e.2.1 = ((k, π) : SequentVertex)) = 1 := by
  have h := (cells_addrs_nodup N).count_of_mem (cells_addrs_mem N hk hπ)
  rw [List.count_eq_countP, List.countP_map] at h
  rw [← h]
  exact List.countP_congr fun e _ => by simp

/-- **The sign of an entry of a G-net at a leaf is its literal's.** -/
theorem cells_sign {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {k : Nat}
    (hk : k < Γ.length) {π : List Branch} (hπ : π ∈ Γ[k].leafRoutes)
    {e : Bool × SequentVertex × Nat} (he : e ∈ (N.cells.map toBlock).flatten)
    (hea : e.2.1 = (k, π)) : e.1 = literalSign (litAt Γ[k] π) := by
  have hcov : CellNets.Covers (Γ.zip (CellNets.rootAddrs 0 Γ.length)) N.cells :=
    ⟨N.toCNet.length_eq, N.toCNet.cover⟩
  obtain ⟨b, hb, he⟩ := List.mem_flatten.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  have h₁ := placedLiteral_of_covers hcov hc hx
  simp only at hea
  rw [hea] at h₁
  have := placedLiteral_unique (rootPlacement_apart Γ 0) h₁ (placedLiteral_root hk hπ)
  rw [← this, literalSign_lit]

/-- **The sign of the literal of `A` at a route.** -/
def litSign (A : Formula) (π : List Branch) : Bool := literalSign (litAt A π)

theorem etaBlocks_tensor (a b : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) :
    etaBlocks (.tensor a b) u u' σ τ =
      etaBlocks a (child u .left) (child u' .left) (fun π => σ (.left :: π))
          (fun π => τ (.left :: π)) ++
        etaBlocks b (child u .right) (child u' .right) (fun π => σ (.right :: π))
          (fun π => τ (.right :: π)) := by
  simp [etaBlocks, Formula.leafRoutes, List.map_map, Function.comp_def, child]

theorem etaBlocks_par (a b : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) :
    etaBlocks (.par a b) u u' σ τ =
      etaBlocks a (child u .left) (child u' .left) (fun π => σ (.left :: π))
          (fun π => τ (.left :: π)) ++
        etaBlocks b (child u .right) (child u' .right) (fun π => σ (.right :: π))
          (fun π => τ (.right :: π)) := by
  simp [etaBlocks, Formula.leafRoutes, List.map_map, Function.comp_def, child]

/-- **The identity's wires, as blocks, are its η-blocks**: one block per leaf, the leaf of `A` at
`v` with its literal's sign, the leaf of `A^⊥` at `v'` with the other. -/
theorem wires_blocksVariant : ∀ (A : Formula) (v v' : SequentVertex),
    BlocksVariant ((wires A v v').map linkBlock)
      (etaBlocks A v' v (fun π => !litSign A π) (litSign A))
  | .atom _, v, v' => by
      simp only [wires, etaBlocks, Formula.leafRoutes, List.map_cons, List.map_nil,
        linkBlock, List.append_nil, litSign, litAt, literalSign, Bool.not_true]
      refine .cons ⟨VariablePermutation.identity, ?_⟩ .nil
      simp only [List.map_cons, List.map_nil]
      exact List.Perm.swap _ _ _
  | .negAtom _, v, v' => by
      simp only [wires, etaBlocks, Formula.leafRoutes, List.map_cons, List.map_nil,
        linkBlock, List.append_nil, litSign, litAt, literalSign, Bool.not_false]
      exact .cons (StaticFusion.blockVariant_refl _) .nil
  | .tensor a b, v, v' => by
      rw [etaBlocks_tensor]
      simp only [wires, List.map_append]
      exact BlocksVariant.append (wires_blocksVariant a _ _) (wires_blocksVariant b _ _)
  | .par a b, v, v' => by
      rw [etaBlocks_par]
      simp only [wires, List.map_append]
      exact BlocksVariant.append (wires_blocksVariant a _ _) (wires_blocksVariant b _ _)

/-- **The identity derivation's blocks are its η-blocks**, up to presentation. -/
theorem identDeriv_blocks (A : Formula) :
    BlocksPresEquiv (identDeriv A).blocks
      (etaBlocks A (1, []) (0, []) (fun π => !litSign A π) (litSign A)) := by
  rw [identDeriv, GDeriv.blocks_ofDerivation,
    show rootPlacement [A, A.dual] 0 = [(A, (0, [])), (A.dual, (1, []))] from rfl,
    links_etaExpansion]
  exact ⟨_, List.Perm.refl _, wires_blocksVariant A _ _⟩

theorem etaBlocks_swap (A : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) :
    BlocksVariant (etaBlocks A u u' σ τ) (etaBlocks A u' u τ σ) := by
  unfold etaBlocks
  induction A.leafRoutes with
  | nil => exact .nil
  | cons π R ih => exact .cons ⟨VariablePermutation.identity, by
      simp only [List.map_cons, List.map_nil]
      exact List.Perm.swap _ _ _⟩ ih

theorem etaBlocks_move (A : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool)
    {g : SequentVertex → SequentVertex} {w w' : SequentVertex}
    (hu : ∀ π, g (u.1, u.2 ++ π) = (w.1, w.2 ++ π))
    (hu' : ∀ π, g (u'.1, u'.2 ++ π) = (w'.1, w'.2 ++ π)) :
    (etaBlocks A u u' σ τ).map (Block.move g) = etaBlocks A w w' σ τ := by
  simp only [etaBlocks, List.map_map]
  refine List.map_congr_left fun π _ => ?_
  simp only [Function.comp_apply, Block.move, List.map_cons, List.map_nil, hu, hu']

end Coverage

/-! ## The unit laws, on blocks (F6) -/

section Units

theorem flatten_map_move (f : SequentVertex → SequentVertex) (bs : List Block) :
    (bs.map (Block.move f)).flatten = bs.flatten.map fun e => (e.1, f e.2.1, e.2.2) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
      rfl

theorem permAddr_unitLeft (Δ₁ Δ₂ : List Formula) (A : Formula) :
    permAddr (ListIso.unitLeft Δ₁ Δ₂ A).pos =
      fun v => (blockRoot Δ₁.length 1 Δ₂.length v.1, v.2) := by
  funext v
  exact permAddr_swap Δ₁ [A] Δ₂ [] v

theorem permAddr_unitRight (Ψ₁ Ψ₂ : List Formula) (B : Formula) :
    permAddr (ListIso.unitRight Ψ₁ Ψ₂ B).pos = fun v => (blockRoot 0 Ψ₁.length 1 v.1, v.2) := by
  funext v
  exact permAddr_swap [] Ψ₁ [B] Ψ₂ v

/-- **The left unit law, on blocks** (F6): the static composite of the identity's blocks with a
G-net along the identity's `A^⊥` moves the G-net's leaves of `A` to the identity's other root,
which is the permutation of the left unit law. -/
theorem unit_left_blocks {A : Formula} {Δ₁ Δ₂ : List Formula}
    (N : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) {E : List Block}
    (hE : BlocksPresEquiv E (identDeriv A).blocks) :
    BlocksPresEquiv (fuseCut A [A] [] Δ₁ Δ₂ E (N.cells.map toBlock))
      ((N.cells.map toBlock).map (Block.move (permAddr (ListIso.unitLeft Δ₁ Δ₂ A).pos))) := by
  have hFl := holdsLeaves_cells N
  have hk : Δ₁.length < (Δ₁ ++ A :: Δ₂).length := by simp
  have hAk : (Δ₁ ++ A :: Δ₂)[Δ₁.length] = A := by simp
  have hR : ∀ v, permAddr (rightNames A [A] [] Δ₁ Δ₂) v =
      cutRightAddr (Δ₁.length + Δ₂.length) 1 2 (Δ₁.length + Δ₂.length + 1) v := fun v => by
    rw [permAddr_rightNames]
    simp [cutIdx]
  have hL : ∀ v, permAddr (leftNames A [A] [] Δ₁ Δ₂) v =
      cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (Δ₁.length + Δ₂.length + 1) v := fun v => by
    rw [permAddr_leftNames]
    simp [cutIdx]
  -- the identity's blocks, named, are η-blocks
  have hη : BlocksPresEquiv (E.map (Block.move (permAddr (rightNames A [A] [] Δ₁ Δ₂))))
      (etaBlocks A (Δ₁.length + Δ₂.length + 1 + 1, []) (Δ₁.length + Δ₂.length, [])
        (fun π => !litSign A π) (litSign A)) := by
    have h := BlocksPresEquiv.map_move (permAddr (rightNames A [A] [] Δ₁ Δ₂))
      (fusionLaws.presEquiv_trans _ _ _ hE (identDeriv_blocks A))
    rwa [etaBlocks_move A _ _ _ _ (w := (Δ₁.length + Δ₂.length + 1 + 1, []))
      (w' := (Δ₁.length + Δ₂.length, []))
      (fun π => by rw [hR]; simp only [List.nil_append]; exact cutRightAddr_at rfl)
      (fun π => by rw [hR]; simp only [List.nil_append, cutRightAddr_lt (by omega : 0 < 1)]
                   simp)] at h
  have hc : cutIdx Δ₁ Δ₂ [A] [] = Δ₁.length + Δ₂.length + 1 := by simp [cutIdx]
  -- the composite, with the identity replaced by its η-blocks
  have h₁ : BlocksPresEquiv (fuseCut A [A] [] Δ₁ Δ₂ E (N.cells.map toBlock))
      (fuseBlocks (cutWires A (Δ₁.length + Δ₂.length + 1, []) (Δ₁.length + Δ₂.length + 1 + 1, []))
        ((N.cells.map toBlock).map (Block.move (permAddr (leftNames A [A] [] Δ₁ Δ₂))) ++
          etaBlocks A (Δ₁.length + Δ₂.length + 1 + 1, []) (Δ₁.length + Δ₂.length, [])
            (fun π => !litSign A π) (litSign A))) := by
    unfold fuseCut
    rw [hc]
    exact presEquiv_fuseBlocks_congr (BlocksPresEquiv.append (BlocksPresEquiv.of_eq rfl) hη)
  -- the root map that moves the leaves of `A` to the identity's other root
  let g : SequentVertex → SequentVertex := fun u =>
    if u.1 = Δ₁.length + Δ₂.length + 1 then (Δ₁.length + Δ₂.length, u.2) else u
  have hmem : ∀ {e : Bool × SequentVertex × Nat}, e ∈ (N.cells.map toBlock).flatten →
      BlocksHold (N.cells.map toBlock) e.2.1 := fun he =>
    ⟨_, (List.mem_flatten.1 he).choose_spec.1, _, (List.mem_flatten.1 he).choose_spec.2, rfl⟩
  have hcutL : ∀ {j : Nat} {ρ π : List Branch}, j < Δ₁.length + 1 + Δ₂.length →
      (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (Δ₁.length + Δ₂.length + 1) (j, ρ) =
        (Δ₁.length + Δ₂.length + 1, π) ↔ (j, ρ) = ((Δ₁.length, π) : SequentVertex)) := by
    intro j ρ π hj
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h
    · rw [cutLeftAddr_lt h, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
    · subst h
      rw [cutLeftAddr_at rfl]
      simp
    · rw [cutLeftAddr_gt h hj, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
  have h₂ := fusionLaws.units A (Δ₁.length + Δ₂.length + 1, []) (Δ₁.length + Δ₂.length + 1 + 1, [])
    (Δ₁.length + Δ₂.length, []) (fun π => !litSign A π) (litSign A)
    ((N.cells.map toBlock).map (Block.move (permAddr (leftNames A [A] [] Δ₁ Δ₂)))) g _
    (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
    (fun π hπ => by
      rw [flatten_map_move, List.countP_map]
      refine (List.countP_congr fun e he => ?_).trans (cells_count N hk (by rw [hAk]; exact hπ))
      obtain ⟨s, ⟨j, ρ⟩, z⟩ := e
      have hlt := hFl.lt (hmem he)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [Function.comp_apply, decide_eq_true_eq, List.nil_append, hL]
      exact hcutL (by omega))
    (fun π hπ e he hea => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      have hlt := hFl.lt (hmem he₀)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [List.nil_append, hL] at hea
      have h₀ := (hcutL (π := π) (by omega)).1 hea
      have := cells_sign N hk (by rw [hAk]; exact hπ) he₀ h₀
      rw [hAk] at this
      exact this)
    (fun π _ hh => by
      obtain ⟨⟨j, ρ⟩, hu, hve⟩ := blocksHold_map_move.1 hh
      have hlt := hFl.lt hu
      simp only [List.length_append, List.length_cons] at hlt
      simp only [hL, List.nil_append] at hve
      rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h
      · rw [cutLeftAddr_lt h, Prod.mk.injEq] at hve; omega
      · rw [cutLeftAddr_at h, Prod.mk.injEq] at hve; omega
      · rw [cutLeftAddr_gt h (by omega), Prod.mk.injEq] at hve; omega)
    (fun π _ => by simp [g])
    (fun e he hne => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      obtain ⟨X, hX, hρ⟩ := hFl _ (hmem he₀)
      have hlt : j < Δ₁.length + 1 + Δ₂.length := by
        have := (List.getElem?_eq_some_iff.1 hX).1
        simp only [List.length_append, List.length_cons] at this; omega
      simp only at hX hρ hne ⊢
      rw [hL] at hne ⊢
      rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h
      · rw [cutLeftAddr_lt h]; simp only [g]; ite_omega
      · subst h
        have hXA : X = A := by
          rw [List.getElem?_eq_getElem hk, hAk, Option.some.injEq] at hX; exact hX.symm
        subst hXA
        exact absurd (by rw [cutLeftAddr_at rfl]; simp) (hne ρ hρ)
      · rw [cutLeftAddr_gt h hlt]; simp only [g]; ite_omega)
    (isFusion_fuseBlocks _ _)
  refine fusionLaws.presEquiv_trans _ _ _ h₁ (fusionLaws.presEquiv_trans _ _ _ h₂
    (BlocksPresEquiv.of_eq ?_))
  rw [map_move_map_move, permAddr_unitLeft]
  refine map_move_congr fun ⟨j, π⟩ hu => ?_
  have hlt := hFl.lt hu
  simp only [List.length_append, List.length_cons] at hlt
  simp only [hL, g]
  rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **The right unit law, on blocks** (F6): the static composite of a G-net with the identity's
blocks along the identity's `A` moves the G-net's leaves of `A^⊥` to the identity's other root,
which is the permutation of the right unit law. The wires are read the other way round
(`isFusion_swap`). -/
theorem unit_right_blocks {A : Formula} {Ψ₁ Ψ₂ : List Formula}
    (N : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0)) {E : List Block}
    (hE : BlocksPresEquiv E (identDeriv A).blocks) :
    BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ [] [A.dual] (N.cells.map toBlock) E)
      ((N.cells.map toBlock).map (Block.move (permAddr (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos))) := by
  have hGl := holdsLeaves_cells N
  have hk : Ψ₁.length < (Ψ₁ ++ A.dual :: Ψ₂).length := by simp
  have hAk : (Ψ₁ ++ A.dual :: Ψ₂)[Ψ₁.length] = A.dual := by simp
  have hc : cutIdx [] [A.dual] Ψ₁ Ψ₂ = Ψ₁.length + Ψ₂.length + 1 := by simp [cutIdx]; omega
  have hL : ∀ v, permAddr (leftNames A Ψ₁ Ψ₂ [] [A.dual]) v =
      cutLeftAddr 0 2 (Ψ₁.length + Ψ₂.length + 1) v := fun v => by
    rw [permAddr_leftNames, hc]
    simp
  have hR : ∀ v, permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual]) v =
      cutRightAddr 1 Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length) (Ψ₁.length + Ψ₂.length + 1) v
        := fun v => by
    rw [permAddr_rightNames, hc]
    simp
  -- the identity's blocks, named, are η-blocks, the side cut first
  have hη : BlocksPresEquiv (E.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ [] [A.dual]))))
      (etaBlocks A (Ψ₁.length + Ψ₂.length + 1, []) (0, []) (litSign A)
        (fun π => !litSign A π)) := by
    have h := BlocksPresEquiv.map_move (permAddr (leftNames A Ψ₁ Ψ₂ [] [A.dual]))
      (fusionLaws.presEquiv_trans _ _ _ hE (identDeriv_blocks A))
    rw [etaBlocks_move A _ _ _ _ (w := (0, [])) (w' := (Ψ₁.length + Ψ₂.length + 1, []))
      (fun π => by rw [hL]; simp only [List.nil_append]; rw [cutLeftAddr_gt (by omega) (by omega)])
      (fun π => by rw [hL]; simp only [List.nil_append]; exact cutLeftAddr_at rfl)] at h
    exact fusionLaws.presEquiv_trans _ _ _ h ⟨_, List.Perm.refl _, etaBlocks_swap A _ _ _ _⟩
  -- the composite, with the identity replaced by its η-blocks
  have h₁ : BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ [] [A.dual] (N.cells.map toBlock) E)
      (fuseBlocks (cutWires A (Ψ₁.length + Ψ₂.length + 1, []) (Ψ₁.length + Ψ₂.length + 1 + 1, []))
        (etaBlocks A (Ψ₁.length + Ψ₂.length + 1, []) (0, []) (litSign A) (fun π => !litSign A π) ++
          (N.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual]))))) := by
    unfold fuseCut
    rw [hc]
    exact presEquiv_fuseBlocks_congr (BlocksPresEquiv.append hη (BlocksPresEquiv.of_eq rfl))
  have hmem : ∀ {e : Bool × SequentVertex × Nat}, e ∈ (N.cells.map toBlock).flatten →
      BlocksHold (N.cells.map toBlock) e.2.1 := fun he =>
    ⟨_, (List.mem_flatten.1 he).choose_spec.1, _, (List.mem_flatten.1 he).choose_spec.2, rfl⟩
  have hcutR : ∀ {j : Nat} {ρ π : List Branch}, j < Ψ₁.length + 1 + Ψ₂.length →
      (cutRightAddr 1 Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length) (Ψ₁.length + Ψ₂.length + 1) (j, ρ) =
        (Ψ₁.length + Ψ₂.length + 1 + 1, π) ↔ (j, ρ) = ((Ψ₁.length, π) : SequentVertex)) := by
    intro j ρ π hj
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h
    · rw [cutRightAddr_lt h, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
    · subst h
      rw [cutRightAddr_at rfl]
      simp
    · rw [cutRightAddr_gt h hj, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
  let g : SequentVertex → SequentVertex := fun u =>
    if u.1 = Ψ₁.length + Ψ₂.length + 1 + 1 then (0, u.2) else u
  -- the fusion of the η-blocks with the G-net, its wires read the other way round
  have hS := isFusion_fuseBlocks (cutWires A (Ψ₁.length + Ψ₂.length + 1, [])
      (Ψ₁.length + Ψ₂.length + 1 + 1, []))
    (etaBlocks A (Ψ₁.length + Ψ₂.length + 1, []) (0, []) (litSign A) (fun π => !litSign A π) ++
      (N.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual]))))
  have hS' := isFusion_swap.1
    (by rw [cutWires_swap]; exact fusionLaws.perm _ _ _ _ List.perm_append_comm hS)
  have h₂ := fusionLaws.units A (Ψ₁.length + Ψ₂.length + 1 + 1, []) (Ψ₁.length + Ψ₂.length + 1, [])
    (0, []) (litSign A) (fun π => !litSign A π)
    ((N.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual])))) g _
    (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
    (fun π hπ => by
      rw [flatten_map_move, List.countP_map]
      refine (List.countP_congr fun e he => ?_).trans (cells_count N hk
        (by rw [hAk, Formula.leafRoutes_dual]; exact hπ))
      obtain ⟨s, ⟨j, ρ⟩, z⟩ := e
      have hlt := hGl.lt (hmem he)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [Function.comp_apply, decide_eq_true_eq, List.nil_append, hR]
      exact hcutR (by omega))
    (fun π hπ e he hea => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      have hlt := hGl.lt (hmem he₀)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [List.nil_append, hR] at hea
      have h₀ := (hcutR (π := π) (by omega)).1 hea
      have := cells_sign N hk (by rw [hAk, Formula.leafRoutes_dual]; exact hπ) he₀ h₀
      rw [hAk, literalSign_litAt_dual hπ] at this
      exact this)
    (fun π _ hh => by
      obtain ⟨⟨j, ρ⟩, hu, hve⟩ := blocksHold_map_move.1 hh
      have hlt := hGl.lt hu
      simp only [List.length_append, List.length_cons] at hlt
      simp only [hR, List.nil_append] at hve
      rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h
      · rw [cutRightAddr_lt h, Prod.mk.injEq] at hve; omega
      · rw [cutRightAddr_at h, Prod.mk.injEq] at hve; omega
      · rw [cutRightAddr_gt h (by omega), Prod.mk.injEq] at hve; omega)
    (fun π _ => by simp [g])
    (fun e he hne => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      obtain ⟨X, hX, hρ⟩ := hGl _ (hmem he₀)
      have hlt : j < Ψ₁.length + 1 + Ψ₂.length := by
        have := (List.getElem?_eq_some_iff.1 hX).1
        simp only [List.length_append, List.length_cons] at this; omega
      simp only at hX hρ hne ⊢
      rw [hR] at hne ⊢
      rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h
      · rw [cutRightAddr_lt h]; simp only [g]; ite_omega
      · subst h
        have hXA : X = A.dual := by
          rw [List.getElem?_eq_getElem hk, hAk, Option.some.injEq] at hX; exact hX.symm
        subst hXA
        rw [Formula.leafRoutes_dual] at hρ
        exact absurd (by rw [cutRightAddr_at rfl]; simp) (hne ρ hρ)
      · rw [cutRightAddr_gt h hlt]; simp only [g]; ite_omega)
    hS'
  refine fusionLaws.presEquiv_trans _ _ _ h₁ (fusionLaws.presEquiv_trans _ _ _ h₂
    (BlocksPresEquiv.of_eq ?_))
  rw [map_move_map_move, permAddr_unitRight]
  refine map_move_congr fun ⟨j, π⟩ hu => ?_
  have hlt := hGl.lt hu
  simp only [List.length_append, List.length_cons] at hlt
  simp only [hR, g]
  rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr

end Units

/-! ## Two cuts as one fusion -/

section Nest

theorem cutLeftAddr_bound {k n c : Nat} (hk : k ≤ c) (hn : n ≤ c + 1) {u : SequentVertex}
    (hu : u.1 < n) :
    (cutLeftAddr k n c u).1 < c ∨ (cutLeftAddr k n c u).1 = c := by
  obtain ⟨j, π⟩ := u
  simp only at hu
  rcases (by omega : j < k ∨ j = k ∨ k < j) with h | h | h
  · rw [cutLeftAddr_lt h]; left; simp only; omega
  · rw [cutLeftAddr_at h]; right; rfl
  · rw [cutLeftAddr_gt h hu]; left; simp only; omega

theorem cutRightAddr_bound {o l n c : Nat} (hc : o + n = c + 1) (hl : o + l ≤ c) {u : SequentVertex}
    (hu : u.1 < n) : (cutRightAddr o l n c u).1 < c ∨ (cutRightAddr o l n c u).1 = c + 1 := by
  obtain ⟨j, π⟩ := u
  simp only at hu
  rcases (by omega : j < l ∨ j = l ∨ l < j) with h | h | h
  · rw [cutRightAddr_lt h]; left; simp only; omega
  · rw [cutRightAddr_at h]; right; rfl
  · rw [cutRightAddr_gt h hu]; left; simp only; omega

/-- **A composite whose right operand is a composite, as one fusion along both cuts**, the outer
interface sent to `X₀`, `X₁`, the inner one to `Y₀`, `Y₁`, and the rest moved by `T`. The inner
interface is freshened before it is moved under the outer naming, so the two interfaces never meet
-/
theorem isFusion_nestRight {A B : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ Ψ₁' Ψ₂' Δ₁' Δ₂' : List Formula}
    {F J K : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hJl : HoldsLeaves (Δ₁' ++ B :: Δ₂') J) (hKl : HoldsLeaves (Ψ₁' ++ B.dual :: Ψ₂') K)
    (hlist : Δ₁' ++ Δ₂' ++ Ψ₁' ++ Ψ₂' = Ψ₁ ++ A.dual :: Ψ₂)
    {T : SequentVertex → SequentVertex} {X₀ X₁ Y₀ Y₁ : Nat}
    (hT : ∀ u v, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → v.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → T u = T v → u = v)
    (hTX : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ →
      (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ ∧ (T u).1 ≠ Y₀ ∧ (T u).1 ≠ Y₁)
    (hX : X₀ ≠ X₁) (hY : Y₀ ≠ Y₁) (h₀₀ : X₀ ≠ Y₀) (h₀₁ : X₀ ≠ Y₁) (h₁₀ : X₁ ≠ Y₀)
    (h₁₁ : X₁ ≠ Y₁) :
    IsFusion (cutWires B (Y₀, []) (Y₁, []) ++ cutWires A (X₀, []) (X₁, []))
      ((J.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v)) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutLeftAddr Δ₁'.length (Δ₁'.length + 1 + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u)) ++
        K.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v)) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutRightAddr (Δ₁'.length + Δ₂'.length) Ψ₁'.length (Ψ₁'.length + 1 + Ψ₂'.length)
            (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u))) ++
        F.map (Block.move fun u => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (fuseCut B Ψ₁' Ψ₂' Δ₁' Δ₂' K J) F).map (Block.move T)) := by
  have hlen := congrArg List.length hlist
  simp only [List.length_append, List.length_cons] at hlen
  have hIl := (holdsLeaves_fuseCut hJl hKl).congr hlist
  have hTX' : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ :=
    fun u hu => ⟨(hTX u hu).1, (hTX u hu).2.1⟩
  have hOut := isFusion_fuseCut_fresh hFl hIl hT hX hTX'
  have hfr := fresh_injBelow hT hX hTX'
  have hc₁ : Δ₁.length + Δ₂.length + (Ψ₁.length + 1 + Ψ₂.length) = cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1 := by
    simp only [cutIdx]; omega
  have hc₂ : Δ₁.length + Δ₂.length + Ψ₁.length ≤ cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by simp only [cutIdx]; omega
  have hn : ∀ u : SequentVertex, u.1 < cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' → u.1 < Ψ₁.length + 1 + Ψ₂.length :=
    fun u hu => by simp only [cutIdx] at hu; omega
  have hIn := isFusion_fuseCut_fresh hJl hKl
    (ρ := fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
      (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v)) (X₀ := Y₀) (X₁ := Y₁)
    (fun u v hu hv e => cutRightAddr_injBelow hc₁ (hn u hu) (hn v hv) (hfr _ _
      (by rcases cutRightAddr_bound hc₁ hc₂ (hn u hu) with h | h <;> omega)
      (by rcases cutRightAddr_bound hc₁ hc₂ (hn v hv) with h | h <;> omega) e))
    hY
    (fun u hu => by
      have hb := cutRightAddr_bound hc₁ hc₂ (hn u hu)
      generalize cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u = x at hb ⊢
      obtain ⟨r, π⟩ := x
      simp only at hb
      rcases hb with h | h
      · rw [fresh_lt h]
        exact ⟨(hTX _ h).2.2.1, (hTX _ h).2.2.2⟩
      · rw [fresh_at₁ h]
        exact ⟨h₁₀, h₁₁⟩)
  refine isFusion_nest hIn ?_ hOut (endsNodup_cutWires_append B A hY hX
    (Ne.symm h₀₀) (Ne.symm h₁₀) (Ne.symm h₀₁) (Ne.symm h₁₁))
  intro u hu hend
  obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
  have hb := cutLeftAddr_bound (k := Δ₁.length) (n := Δ₁.length + 1 + Δ₂.length)
    (c := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (u := v)
    (by simp only [cutIdx]; omega) (by simp only [cutIdx]; omega)
    (by have := hFl.lt hv; simp only [List.length_append, List.length_cons] at this; omega)
  generalize cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v = x at hb hend
  obtain ⟨r, π⟩ := x
  simp only at hb
  rcases hb with h | h
  · rw [fresh_lt h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact (hTX _ h).2.2.1 e
    · exact (hTX _ h).2.2.2 e
  · rw [fresh_at₀ h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact h₀₀ e
    · exact h₀₁ e

/-- **A composite whose left operand is a composite, as one fusion along both cuts.** -/
theorem isFusion_nestLeft {A B : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ Ψ₁' Ψ₂' Δ₁' Δ₂' : List Formula}
    {G J K : List Block} (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    (hJl : HoldsLeaves (Δ₁' ++ B :: Δ₂') J) (hKl : HoldsLeaves (Ψ₁' ++ B.dual :: Ψ₂') K)
    (hlist : Δ₁' ++ Δ₂' ++ Ψ₁' ++ Ψ₂' = Δ₁ ++ A :: Δ₂)
    {T : SequentVertex → SequentVertex} {X₀ X₁ Y₀ Y₁ : Nat}
    (hT : ∀ u v, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → v.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → T u = T v → u = v)
    (hTX : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ →
      (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ ∧ (T u).1 ≠ Y₀ ∧ (T u).1 ≠ Y₁)
    (hX : X₀ ≠ X₁) (hY : Y₀ ≠ Y₁) (h₀₀ : X₀ ≠ Y₀) (h₀₁ : X₀ ≠ Y₁) (h₁₀ : X₁ ≠ Y₀)
    (h₁₁ : X₁ ≠ Y₁) :
    IsFusion (cutWires B (Y₀, []) (Y₁, []) ++ cutWires A (X₀, []) (X₁, []))
      ((J.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v))
          (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutLeftAddr Δ₁'.length (Δ₁'.length + 1 + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u)) ++
        K.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v))
          (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutRightAddr (Δ₁'.length + Δ₂'.length) Ψ₁'.length (Ψ₁'.length + 1 + Ψ₂'.length)
            (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u))) ++
        G.map (Block.move fun u => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G (fuseCut B Ψ₁' Ψ₂' Δ₁' Δ₂' K J)).map (Block.move T)) := by
  have hlen := congrArg List.length hlist
  simp only [List.length_append, List.length_cons] at hlen
  have hIl := (holdsLeaves_fuseCut hJl hKl).congr hlist
  have hTX' : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ :=
    fun u hu => ⟨(hTX u hu).1, (hTX u hu).2.1⟩
  have hOut := isFusion_fuseCut_fresh hIl hGl hT hX hTX'
  have hfr := fresh_injBelow hT hX hTX'
  have hc₁ : Δ₁.length + 1 + Δ₂.length ≤ cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1 := by simp only [cutIdx]; omega
  have hk₁ : Δ₁.length ≤ cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by simp only [cutIdx]; omega
  have hn : ∀ u : SequentVertex, u.1 < cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' → u.1 < Δ₁.length + 1 + Δ₂.length :=
    fun u hu => by simp only [cutIdx] at hu; omega
  have hIn := isFusion_fuseCut_fresh hJl hKl
    (ρ := fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
      (cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v))
    (X₀ := Y₀) (X₁ := Y₁)
    (fun u v hu hv e => cutLeftAddr_injBelow hc₁ (hn u hu) (hn v hv) (hfr _ _
      (by rcases cutLeftAddr_bound (k := Δ₁.length) hk₁ hc₁ (hn u hu) with h | h <;> omega)
      (by rcases cutLeftAddr_bound (k := Δ₁.length) hk₁ hc₁ (hn v hv) with h | h <;> omega) e))
    hY
    (fun u hu => by
      have hb := cutLeftAddr_bound (k := Δ₁.length) hk₁ hc₁ (hn u hu)
      generalize cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u
        = x at hb ⊢
      obtain ⟨r, π⟩ := x
      simp only at hb
      rcases hb with h | h
      · rw [fresh_lt h]
        exact ⟨(hTX _ h).2.2.1, (hTX _ h).2.2.2⟩
      · rw [fresh_at₀ h]
        exact ⟨h₀₀, h₀₁⟩)
  refine isFusion_nest' hIn ?_ hOut (endsNodup_cutWires_append B A hY hX
    (Ne.symm h₀₀) (Ne.symm h₁₀) (Ne.symm h₀₁) (Ne.symm h₁₁))
  intro u hu hend
  obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
  have hb := cutRightAddr_bound (o := Δ₁.length + Δ₂.length) (l := Ψ₁.length)
    (n := Ψ₁.length + 1 + Ψ₂.length) (c := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (u := v)
    (by simp only [cutIdx]; omega) (by simp only [cutIdx]; omega)
    (by have := hGl.lt hv; simp only [List.length_append, List.length_cons] at this; omega)
  generalize cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
    (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v = x at hb hend
  obtain ⟨r, π⟩ := x
  simp only at hb
  rcases hb with h | h
  · rw [fresh_lt h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact (hTX _ h).2.2.1 e
    · exact (hTX _ h).2.2.2 e
  · rw [fresh_at₁ h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact h₁₀ e
    · exact h₁₁ e

end Nest

/-! ## Sequential associativity (2.4), on blocks -/

section Associativity

/-- **Three lists, rotated**, given equal parts. -/
theorem perm_rot {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((a ++ b) ++ c).Perm ((c' ++ a') ++ b') := by
  subst ha hb hc
  rw [List.append_assoc c a b]
  exact List.perm_append_comm

/-- **Three lists, the last two exchanged**, given equal parts. -/
theorem perm_swap23 {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((a ++ b) ++ c).Perm ((a' ++ c') ++ b') := by
  subst ha hb hc
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left a List.perm_append_comm

/-- **(2.4), `B` after `A•` in `g`, on blocks**: both sides are one fusion of the three operands'
blocks, moved to the same places, along the two cuts' wires at the same fresh roots
(`isFusion_nestRight`, `isFusion_nestLeft`, uniqueness). -/
theorem assoc_after_blocks {A B : Formula} {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: (Ψ₂ ++ B :: Ψ₃)) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut A Ψ₁ (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂) Δ₁ Δ₂ (fuseCut B Ω₁ Ω₂ (Ψ₁ ++ A.dual :: Ψ₂) Ψ₃ H G) F)
      (fuseCut B Ω₁ Ω₂ (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) Ψ₃ H (fuseCut A Ψ₁ (Ψ₂ ++ B :: Ψ₃) Δ₁ Δ₂ G F)) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Ψ₁.length + Ψ₂.length + Ψ₃.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight (A := A) (B := B) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Ψ₁ ++ A.dual :: Ψ₂) (Δ₂' := Ψ₃)
    hFl (hGl.congr (by simp)) hHl (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) (Δ₂ := Ψ₃) (Ψ₁' := Ψ₁) (Ψ₂' := Ψ₂ ++ B :: Ψ₃) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂) hHl hFl hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hR
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_rot ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨
      (Ψ₁.length < j ∧ j < Ψ₁.length + 1 + Ψ₂.length) ∨ j = Ψ₁.length + 1 + Ψ₂.length ∨
      Ψ₁.length + 1 + Ψ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **(2.4), `B` before `A•` in `g`, on blocks.** -/
theorem assoc_before_blocks {A B : Formula} {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves ((Ψ₁ ++ B :: Ψ₂) ++ A.dual :: Ψ₃) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut A (Ψ₁ ++ Ψ₂) (Ψ₃ ++ Ω₁ ++ Ω₂) Δ₁ Δ₂ (fuseCut B Ω₁ Ω₂ Ψ₁ (Ψ₂ ++ A.dual :: Ψ₃) H G) F)
      (fuseCut B Ω₁ Ω₂ (Δ₁ ++ Δ₂ ++ Ψ₁) (Ψ₂ ++ Ψ₃) H
        (fuseCut A (Ψ₁ ++ B :: Ψ₂) Ψ₃ Δ₁ Δ₂ G F)) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Ψ₁.length + Ψ₂.length + Ψ₃.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight (A := A) (B := B) (Ψ₁ := Ψ₁ ++ Ψ₂) (Ψ₂ := Ψ₃ ++ Ω₁ ++ Ω₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Ψ₁) (Δ₂' := Ψ₂ ++ A.dual :: Ψ₃)
    hFl (hGl.congr (by simp)) hHl (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁ ++ Δ₂ ++ Ψ₁) (Δ₂ := Ψ₂ ++ Ψ₃) (Ψ₁' := Ψ₁ ++ B :: Ψ₂) (Ψ₂' := Ψ₃) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂) hHl hFl hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hR
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_rot ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨
      (Ψ₁.length < j ∧ j < Ψ₁.length + 1 + Ψ₂.length) ∨ j = Ψ₁.length + 1 + Ψ₂.length ∨
      Ψ₁.length + 1 + Ψ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **Three lists, the first and the last exchanged**, given equal parts. -/
theorem perm_swap13 {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b')
    (hc : c = c') : ((a ++ b) ++ c).Perm ((c' ++ b') ++ a') := by
  subst ha hb hc
  exact List.perm_append_comm.trans ((List.perm_append_comm.append_left c).trans
    (List.Perm.of_eq (List.append_assoc c b a).symm))

theorem permAddr_parallelOutBA (Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula) :
    permAddr (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      fun v => (blockRoot 0 (Λ₁.length + Λ₂.length) (Δ₁.length + Δ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      (ListIso.swap [] (Λ₁ ++ Λ₂) (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂ ++ Ω₃)).pos from rfl, permAddr_swap]
  simp only [List.length_append, List.length_nil]

theorem permAddr_parallelOutAB (Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula) :
    permAddr (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      fun v => (blockRoot 0 (Λ₁.length + Λ₂.length) (Δ₁.length + Δ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      (ListIso.swap [] (Λ₁ ++ Λ₂) (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂ ++ Ω₃)).pos from rfl, permAddr_swap]
  simp only [List.length_append, List.length_nil]

theorem permAddr_parallelInAB (Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula) :
    permAddr (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      fun v => (blockRoot (Δ₁.length + Δ₂.length + Δ₃.length) (Ω₁.length + Ω₂.length)
        (Ψ₁.length + Ψ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      (ListIso.swap (Δ₁ ++ Δ₂ ++ Δ₃) (Ω₁ ++ Ω₂) (Ψ₁ ++ Ψ₂) []).pos from rfl, permAddr_swap]
  simp only [List.length_append]

theorem permAddr_parallelInBA (Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula) :
    permAddr (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      fun v => (blockRoot (Δ₁.length + Δ₂.length + Δ₃.length) (Ω₁.length + Ω₂.length)
        (Ψ₁.length + Ψ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      (ListIso.swap (Δ₁ ++ Δ₂ ++ Δ₃) (Ω₁ ++ Ω₂) (Ψ₁ ++ Ψ₂) []).pos from rfl, permAddr_swap]
  simp only [List.length_append]

/-- **(2.5), `B•` before `A•` in `h`, on blocks.** -/
theorem parallel_out_ba_blocks {A B : Formula} {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves (Λ₁ ++ B :: Λ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: (Ω₂ ++ A.dual :: Ω₃)) H) :
    BlocksPresEquiv
      (fuseCut A (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) Ω₃ Δ₁ Δ₂ (fuseCut B Ω₁ (Ω₂ ++ A.dual :: Ω₃) Λ₁ Λ₂ H G) F)
      ((fuseCut B (Δ₁ ++ Δ₂ ++ Ω₁) (Ω₂ ++ Ω₃) Λ₁ Λ₂ (fuseCut A (Ω₁ ++ B.dual :: Ω₂) Ω₃ Δ₁ Δ₂ H F)
        G).map (Block.move (permAddr (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Λ₁.length + Λ₂.length + Ω₁.length +
      Ω₂.length + Ω₃.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight (A := A) (B := B) (Ψ₁ := Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) (Ψ₂ := Ω₃)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂ ++ A.dual :: Ω₃) (Δ₁' := Λ₁) (Δ₂' := Λ₂)
    hFl hGl hHl (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestRight (A := B) (B := A) (Ψ₁ := Δ₁ ++ Δ₂ ++ Ω₁) (Ψ₂ := Ω₂ ++ Ω₃)
    (Δ₁ := Λ₁) (Δ₂ := Λ₂) (Ψ₁' := Ω₁ ++ B.dual :: Ω₂) (Ψ₂' := Ω₃) (Δ₁' := Δ₁) (Δ₂' := Δ₂)
    hGl hFl (hHl.congr (by simp)) (by simp)
    (T := permAddr (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelOutBA] at hR ⊢
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap13 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Λ₁.length ∨ j = Λ₁.length ∨ Λ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨
      (Ω₁.length < j ∧ j < Ω₁.length + 1 + Ω₂.length) ∨ j = Ω₁.length + 1 + Ω₂.length ∨
      Ω₁.length + 1 + Ω₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **(2.5), `A•` before `B•` in `h`, on blocks.** -/
theorem parallel_out_ab_blocks {A B : Formula} {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves (Λ₁ ++ B :: Λ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ A.dual :: (Ω₂ ++ B.dual :: Ω₃)) H) :
    BlocksPresEquiv
      (fuseCut A (Λ₁ ++ Λ₂ ++ Ω₁) (Ω₂ ++ Ω₃) Δ₁ Δ₂ (fuseCut B (Ω₁ ++ A.dual :: Ω₂) Ω₃ Λ₁ Λ₂ H G) F)
      ((fuseCut B (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) Ω₃ Λ₁ Λ₂ (fuseCut A Ω₁ (Ω₂ ++ B.dual :: Ω₃) Δ₁ Δ₂ H F)
        G).map (Block.move (permAddr (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Λ₁.length + Λ₂.length + Ω₁.length +
      Ω₂.length + Ω₃.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight (A := A) (B := B) (Ψ₁ := Λ₁ ++ Λ₂ ++ Ω₁) (Ψ₂ := Ω₂ ++ Ω₃)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁ ++ A.dual :: Ω₂) (Ψ₂' := Ω₃) (Δ₁' := Λ₁) (Δ₂' := Λ₂)
    hFl hGl (hHl.congr (by simp)) (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestRight (A := B) (B := A) (Ψ₁ := Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) (Ψ₂ := Ω₃)
    (Δ₁ := Λ₁) (Δ₂ := Λ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂ ++ B.dual :: Ω₃) (Δ₁' := Δ₁) (Δ₂' := Δ₂)
    hGl hFl hHl (by simp)
    (T := permAddr (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelOutAB] at hR ⊢
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap13 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Λ₁.length ∨ j = Λ₁.length ∨ Λ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨
      (Ω₁.length < j ∧ j < Ω₁.length + 1 + Ω₂.length) ∨ j = Ω₁.length + 1 + Ω₂.length ∨
      Ω₁.length + 1 + Ω₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **(2.6), `A` before `B` in `f`, on blocks.** -/
theorem parallel_in_ab_blocks {A B : Formula} {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: (Δ₂ ++ B :: Δ₃)) F)
    (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut B Ω₁ Ω₂ (Δ₁ ++ Δ₂) (Δ₃ ++ Ψ₁ ++ Ψ₂) H (fuseCut A Ψ₁ Ψ₂ Δ₁ (Δ₂ ++ B :: Δ₃) G F))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) G (fuseCut B Ω₁ Ω₂ (Δ₁ ++ A :: Δ₂) Δ₃ H F)).map
        (Block.move (permAddr (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Δ₃.length + Ψ₁.length + Ψ₂.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestLeft (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁ ++ Δ₂) (Δ₂ := Δ₃ ++ Ψ₁ ++ Ψ₂) (Ψ₁' := Ψ₁) (Ψ₂' := Ψ₂) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂ ++ B :: Δ₃) hHl hFl hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft (A := A) (B := B) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Δ₁ ++ A :: Δ₂)
    (Δ₂' := Δ₃) hGl (hFl.congr (by simp)) hHl (by simp)
    (T := permAddr (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelInAB] at hR ⊢
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap23 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨
      (Δ₁.length < j ∧ j < Δ₁.length + 1 + Δ₂.length) ∨ j = Δ₁.length + 1 + Δ₂.length ∨
      Δ₁.length + 1 + Δ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr

/-- **(2.6), `B` before `A` in `f`, on blocks.** -/
theorem parallel_in_ba_blocks {A B : Formula} {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ B :: (Δ₂ ++ A :: Δ₃)) F)
    (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut B Ω₁ Ω₂ Δ₁ (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) H (fuseCut A Ψ₁ Ψ₂ (Δ₁ ++ B :: Δ₂) Δ₃ G F))
      ((fuseCut A Ψ₁ Ψ₂ (Δ₁ ++ Δ₂) (Δ₃ ++ Ω₁ ++ Ω₂) G (fuseCut B Ω₁ Ω₂ Δ₁ (Δ₂ ++ A :: Δ₃) H F)).map
        (Block.move (permAddr (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Δ₃.length + Ψ₁.length + Ψ₂.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestLeft (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) (Ψ₁' := Ψ₁) (Ψ₂' := Ψ₂) (Δ₁' := Δ₁ ++ B :: Δ₂)
    (Δ₂' := Δ₃) hHl (hFl.congr (by simp)) hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft (A := A) (B := B) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (Δ₁ := Δ₁ ++ Δ₂) (Δ₂ := Δ₃ ++ Ω₁ ++ Ω₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂ ++ A :: Δ₃) hGl hFl hHl (by simp)
    (T := permAddr (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelInBA] at hR ⊢
  refine BlocksPresEquiv.of_isFusion hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap23 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨
      (Δ₁.length < j ∧ j < Δ₁.length + 1 + Δ₂.length) ∨ j = Δ₁.length + 1 + Δ₂.length ∨
      Δ₁.length + 1 + Δ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr

end Associativity

end GNetStaticComposition

/-! ## The laws of `NetP`: equivariance, composites, units -/

section NetPLaws

variable (hC : FuseClosed) (hA : ActClosed)

/-- **Equivariance (2.7) in `NetP`.** -/
theorem netCompP_equivariance (A : Formula) {Δ₁ Δ₂ Δ₁' Δ₂' Ψ₁ Ψ₂ Ψ₁' Ψ₂' : List Formula}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length))
    (f : NetP (Δ₁ ++ A :: Δ₂)) (g : NetP (Ψ₁ ++ A.dual :: Ψ₂)) :
    netCompP hC A (netActP hA ρ g) (netActP hA σ f) =
      netActP hA (ListIso.cutSum σ ρ hσ hρ) (netCompP hC A g f) := by
  induction f using NetP.ind with | h f => ?_
  induction g using NetP.ind with | h g => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (GNet.blocks_act hA ρ g)
    (GNet.blocks_act hA σ f)) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (equivariance_blocks σ ρ hσ hρ (holdsLeaves_cells f)
    (holdsLeaves_cells g)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act hA _ _) ?_)
  exact BlocksPresEquiv.map_move _ (GNet.blocks_fuse hC g f)

/-- **The clause on composites in `NetP`.** -/
theorem netCompP_composites (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (g : NetP (Ψ₁ ++ A.dual :: Ψ₂)) (f : NetP (Δ₁ ++ A :: Δ₂)) :
    netCompP hC A g f = netActP hA (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂)
      (netCompP hC A.dual (netActP hA (ListIso.ofEq (Γ' := Δ₁ ++ A.dual.dual :: Δ₂)
        (by rw [Formula.dual_dual A])) f) g) := by
  induction f using NetP.ind with | h f => ?_
  induction g using NetP.ind with | h g => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (composites_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act hA _ _) ?_)
  refine BlocksPresEquiv.map_move _ (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_)
  exact fuseCut_congr (GNet.blocks_act_ofEq hA _ f) (fusionLaws.presEquiv_refl _)

/-- **The left unit law in `NetP`**, at every position of the cut entry. -/
theorem netCompP_unit_left (A : Formula) {Δ₁ Δ₂ : List Formula} (f : NetP (Δ₁ ++ A :: Δ₂)) :
    netCompP hC A (Ψ₁ := [A]) (Ψ₂ := []) (netIdentP A) f =
      netActP hA (ListIso.unitLeft Δ₁ Δ₂ A) f := by
  induction f using NetP.ind with | h f => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (unit_left_blocks f (fusionLaws.presEquiv_symm _ _
    (blocks_cells (presentationEquivalent_refl _)))) ?_
  exact fusionLaws.presEquiv_symm _ _ (GNet.blocks_act hA _ _)

/-- **The right unit law in `NetP`**, at every position of the cut entry. -/
theorem netCompP_unit_right (A : Formula) {Ψ₁ Ψ₂ : List Formula} (f : NetP (Ψ₁ ++ A.dual :: Ψ₂)) :
    netCompP hC A (Δ₁ := []) (Δ₂ := [A.dual]) f (netIdentP A) =
      netActP hA (ListIso.unitRight Ψ₁ Ψ₂ A.dual) f := by
  induction f using NetP.ind with | h f => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (unit_right_blocks f (fusionLaws.presEquiv_symm _ _
    (blocks_cells (presentationEquivalent_refl _)))) ?_
  exact fusionLaws.presEquiv_symm _ _ (GNet.blocks_act hA _ _)

/-- **(2.4) in `NetP`, `B` after `A•` in `g`.** -/
theorem netCompP_assoc_after (A B : Formula) {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP (Ψ₁ ++ A.dual :: (Ψ₂ ++ B :: Ψ₃)))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    netCompP hC A (netActP hA (ListIso.ofEq (Γ' := Ψ₁ ++ A.dual :: (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂))
        (by simp)) (netCompP hC B z (netActP hA (ListIso.ofEq
          (Γ' := (Ψ₁ ++ A.dual :: Ψ₂) ++ B :: Ψ₃) (by simp)) y))) x =
      netActP hA (ListIso.ofEq (by simp))
        (netCompP hC B z (netActP hA (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) ++ B :: Ψ₃)
          (by simp)) (netCompP hC A y x))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _)
      (fuseCut_congr (fusionLaws.presEquiv_refl _) (GNet.blocks_act_ofEq hA _ _))))
    (fusionLaws.presEquiv_refl _)) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (assoc_after_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  exact fuseCut_congr (fusionLaws.presEquiv_refl _) (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (GNet.blocks_fuse hC _ _))

/-- **(2.4) in `NetP`, `B` before `A•` in `g`.** -/
theorem netCompP_assoc_before (A B : Formula) {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP ((Ψ₁ ++ B :: Ψ₂) ++ A.dual :: Ψ₃))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    netCompP hC A (netActP hA (ListIso.ofEq (Γ' := (Ψ₁ ++ Ψ₂) ++ A.dual :: (Ψ₃ ++ Ω₁ ++ Ω₂))
        (by simp)) (netCompP hC B z (netActP hA (ListIso.ofEq
          (Γ' := Ψ₁ ++ B :: (Ψ₂ ++ A.dual :: Ψ₃)) (by simp)) y))) x =
      netActP hA (ListIso.ofEq (by simp))
        (netCompP hC B z (netActP hA (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ψ₁) ++ B :: (Ψ₂ ++ Ψ₃))
          (by simp)) (netCompP hC A y x))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _)
      (fuseCut_congr (fusionLaws.presEquiv_refl _) (GNet.blocks_act_ofEq hA _ _))))
    (fusionLaws.presEquiv_refl _)) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (assoc_before_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  exact fuseCut_congr (fusionLaws.presEquiv_refl _) (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (GNet.blocks_fuse hC _ _))

/-- **(2.5) in `NetP`, `B•` before `A•` in `h`.** -/
theorem netCompP_parallel_out_ba (A B : Formula) {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP (Λ₁ ++ B :: Λ₂))
    (z : NetP (Ω₁ ++ B.dual :: (Ω₂ ++ A.dual :: Ω₃))) :
    netCompP hC A (netActP hA (ListIso.ofEq (Γ' := (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) ++ A.dual :: Ω₃)
        (by simp)) (netCompP hC B z y)) x =
      netActP hA (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃)
        (netCompP hC B (netActP hA (ListIso.ofEq
          (Γ' := (Δ₁ ++ Δ₂ ++ Ω₁) ++ B.dual :: (Ω₂ ++ Ω₃)) (by simp))
          (netCompP hC A (netActP hA (ListIso.ofEq
            (Γ' := (Ω₁ ++ B.dual :: Ω₂) ++ A.dual :: Ω₃) (by simp)) z) x)) y) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (GNet.blocks_fuse hC _ _)) (fusionLaws.presEquiv_refl _)) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (parallel_out_ba_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act hA _ _) ?_)
  refine BlocksPresEquiv.map_move _ (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_)
  refine fuseCut_congr (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_act_ofEq hA _ _)
    (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_)) (fusionLaws.presEquiv_refl _)
  exact fuseCut_congr (GNet.blocks_act_ofEq hA _ _) (fusionLaws.presEquiv_refl _)

/-- **(2.5) in `NetP`, `A•` before `B•` in `h`.** -/
theorem netCompP_parallel_out_ab (A B : Formula) {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP (Λ₁ ++ B :: Λ₂))
    (z : NetP (Ω₁ ++ A.dual :: (Ω₂ ++ B.dual :: Ω₃))) :
    netCompP hC A (netActP hA (ListIso.ofEq (Γ' := (Λ₁ ++ Λ₂ ++ Ω₁) ++ A.dual :: (Ω₂ ++ Ω₃))
        (by simp)) (netCompP hC B (netActP hA (ListIso.ofEq
          (Γ' := (Ω₁ ++ A.dual :: Ω₂) ++ B.dual :: Ω₃) (by simp)) z) y)) x =
      netActP hA (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃)
        (netCompP hC B (netActP hA (ListIso.ofEq
          (Γ' := (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) ++ B.dual :: Ω₃) (by simp))
          (netCompP hC A z x)) y) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _)
      (fuseCut_congr (GNet.blocks_act_ofEq hA _ _) (fusionLaws.presEquiv_refl _))))
    (fusionLaws.presEquiv_refl _)) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (parallel_out_ab_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act hA _ _) ?_)
  refine BlocksPresEquiv.map_move _ (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_)
  exact fuseCut_congr (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_act_ofEq hA _ _)
    (GNet.blocks_fuse hC _ _)) (fusionLaws.presEquiv_refl _)

/-- **(2.6) in `NetP`, `A` before `B` in `f`.** -/
theorem netCompP_parallel_in_ab (A B : Formula) {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ A :: (Δ₂ ++ B :: Δ₃))) (y : NetP (Ψ₁ ++ A.dual :: Ψ₂))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    netCompP hC B z (netActP hA (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ B :: (Δ₃ ++ Ψ₁ ++ Ψ₂))
        (by simp)) (netCompP hC A y x)) =
      netActP hA (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂)
        (netCompP hC A y (netActP hA (ListIso.ofEq (Γ' := Δ₁ ++ A :: (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂))
          (by simp)) (netCompP hC B z (netActP hA (ListIso.ofEq
            (Γ' := (Δ₁ ++ A :: Δ₂) ++ B :: Δ₃) (by simp)) x)))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (fusionLaws.presEquiv_refl _)
    (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_act_ofEq hA _ _) (GNet.blocks_fuse hC _ _))) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (parallel_in_ab_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act hA _ _) ?_)
  refine BlocksPresEquiv.map_move _ (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_)
  refine fuseCut_congr (fusionLaws.presEquiv_refl _) (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_))
  exact fuseCut_congr (fusionLaws.presEquiv_refl _) (GNet.blocks_act_ofEq hA _ _)

/-- **(2.6) in `NetP`, `B` before `A` in `f`.** -/
theorem netCompP_parallel_in_ba (A B : Formula) {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ B :: (Δ₂ ++ A :: Δ₃))) (y : NetP (Ψ₁ ++ A.dual :: Ψ₂))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    netCompP hC B z (netActP hA (ListIso.ofEq (Γ' := Δ₁ ++ B :: (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂))
        (by simp)) (netCompP hC A y (netActP hA (ListIso.ofEq
          (Γ' := (Δ₁ ++ B :: Δ₂) ++ A :: Δ₃) (by simp)) x))) =
      netActP hA (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂)
        (netCompP hC A y (netActP hA (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ A :: (Δ₃ ++ Ω₁ ++ Ω₂))
          (by simp)) (netCompP hC B z x))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (GNet.stars_of_blocks ?_)
  refine fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_
  refine fusionLaws.presEquiv_trans _ _ _ (fuseCut_congr (fusionLaws.presEquiv_refl _)
    (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_act_ofEq hA _ _)
      (fusionLaws.presEquiv_trans _ _ _
      (GNet.blocks_fuse hC _ _) (fuseCut_congr (fusionLaws.presEquiv_refl _)
        (GNet.blocks_act_ofEq hA _ _)))))
    ?_
  refine fusionLaws.presEquiv_trans _ _ _ (parallel_in_ba_blocks (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine fusionLaws.presEquiv_symm _ _ (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act hA _ _) ?_)
  refine BlocksPresEquiv.map_move _ (fusionLaws.presEquiv_trans _ _ _ (GNet.blocks_fuse hC _ _) ?_)
  exact fuseCut_congr (fusionLaws.presEquiv_refl _) (fusionLaws.presEquiv_trans _ _ _
    (GNet.blocks_act_ofEq hA _ _) (GNet.blocks_fuse hC _ _))

end NetPLaws

/-! ## The static `∗`-polycategory with units -/

section Structure

/-- **The G-nets up to presentation, with static composition, relocation and the static
identities, satisfy Shulman's Definition 7.2 for `X = {0} × N` with units**, statically: every law
from the laws of fusion, with closure of fusion and of relocation as hypotheses. -/
theorem netP_rightStarUnits (hC : FuseClosed) (hA : ActClosed) :
    RightStarPolycategoryUnits Formula.dual NetP (netActP hA) (netCompP hC) netIdentP where
  dual_dual := Formula.dual_dual
  act_refl := netActP_refl hA
  act_trans := netActP_trans hA
  composites := fun A _ _ _ _ g f => netCompP_composites hC hA A g f
  assoc_after := fun A B _ _ _ _ _ _ _ f g h => netCompP_assoc_after hC hA A B f g h
  assoc_before := fun A B _ _ _ _ _ _ _ f g h => netCompP_assoc_before hC hA A B f g h
  parallel_out_ba := fun A B _ _ _ _ _ _ _ f g h => netCompP_parallel_out_ba hC hA A B f g h
  parallel_out_ab := fun A B _ _ _ _ _ _ _ f g h => netCompP_parallel_out_ab hC hA A B f g h
  parallel_in_ab := fun A B _ _ _ _ _ _ _ f g h => netCompP_parallel_in_ab hC hA A B f g h
  parallel_in_ba := fun A B _ _ _ _ _ _ _ f g h => netCompP_parallel_in_ba hC hA A B f g h
  equivariance := fun A _ _ _ _ _ _ _ _ σ ρ hσ hρ f g =>
    netCompP_equivariance hC hA A σ ρ hσ hρ f g
  unit_left := fun A _ _ f => netCompP_unit_left hC hA A f
  unit_right := fun A _ _ f => netCompP_unit_right hC hA A f

end Structure

end TranscendentalSyntax.MLL.LocalisedStellar
