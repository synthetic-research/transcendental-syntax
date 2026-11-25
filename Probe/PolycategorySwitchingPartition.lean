import Probe.PolycategorySwitching

/-!
# Probe (research only, #58 C3): the library's switching partitions are `SwitchPart`s (track D)

Track D, WP3 of the Lean design for the generalised sequentialisation (`lit/seq-design.md` §4.4,
open item 1). Every result is [Lean].

**The identification.** The library's switching partition `switchingPartition ϕ C w`
(`Experiments/LocalisedStellar/Completeness.lean`), built from a global switching `ϕ` by
`rootSites` and `restPartition`, one block per component of the switched syntax tree, is a
switching partition in the sense of `SwitchPart` (`Probe/PolycategorySwitching.lean`), with a root
site in its root block (`switchPart_switchingPartition`). By induction on `C`, with extensional
equality of partitions (`funext`, `propext`):
- at a literal, the root block alone is `single`;
- at a tensor, `fuse` of the premises' partitions at their root sites has the blocks of the
  tensor's: a site is in a premise's block of its root site exactly when it is a root site there,
  as the other blocks avoid the root sites (`restPartition_facts`);
- at a par, the union of the premises' partitions is the par's, with the kept premise's root
  (`parLeft` when `ϕ w` is false, `parRight` when it is true).
For a sequent at its roots, the library's `sequentSwitchingPartition ϕ Γ m` is a switching of the
placement (`placedSwitchPart_sequentSwitchingPartition`).

**Not here.** The `_iff` lemma with layer 2's components (§4.4's `sequentSwitchingPartition_iff`)
needs `CellNets` and waits for it. The converse, that every `SwitchPart` is some library partition,
is not needed.

Scope: partitions of `StableSite`; no model, no `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open SitePartition (Part single union fuse)

/-- **The tensor's blocks, as propositions**: the fusion at the root sites lists the same pairs. -/
theorem or_tensor_iff (ax ay bx by' ra rb : Prop) :
    ((ax ∧ ay) ∨ ra) ∨ ((bx ∧ by') ∨ rb) ∨ (ax ∧ by') ∨ (bx ∧ ay) ↔
      ((ax ∨ bx) ∧ (ay ∨ by')) ∨ (ra ∨ rb) := by
  constructor
  · rintro (((⟨h₁, h₂⟩ | h)) | ((⟨h₁, h₂⟩ | h) | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩))
    · exact .inl ⟨.inl h₁, .inl h₂⟩
    · exact .inr (.inl h)
    · exact .inl ⟨.inr h₁, .inr h₂⟩
    · exact .inr (.inr h)
    · exact .inl ⟨.inl h₁, .inr h₂⟩
    · exact .inl ⟨.inr h₁, .inl h₂⟩
  · rintro (⟨h₁ | h₁, h₂ | h₂⟩ | h | h)
    · exact .inl (.inl ⟨h₁, h₂⟩)
    · exact .inr (.inr (.inl ⟨h₁, h₂⟩))
    · exact .inr (.inr (.inr ⟨h₁, h₂⟩))
    · exact .inr (.inl (.inl ⟨h₁, h₂⟩))
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))

/-- **A site is in a premise's block of its root site exactly when it is a root site there.** -/
theorem switchingPartition_root_iff (ϕ : Switching) (C : Formula) (v : SequentVertex)
    {r x : StableSite} (hr : rootSites ϕ C v r) :
    switchingPartition ϕ C v x r ↔ rootSites ϕ C v x :=
  ⟨fun h => h.elim (fun h => h.1) (fun h => absurd hr (restPartition_facts ϕ C v h).2.2.2),
    fun h => .inl ⟨h, hr⟩⟩

/-- **The library's switching partition is a switching partition**, with a root site in its root
block. -/
theorem switchPart_switchingPartition (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex),
      ∃ r, rootSites ϕ C w r ∧ SwitchPart C w (switchingPartition ϕ C w) r
  | .atom i, w => by
      have e : switchingPartition ϕ (.atom i) w = single (.address w) :=
        funext fun x => funext fun y => propext
          ⟨fun h => h.elim id False.elim, fun h => .inl h⟩
      rw [e]
      exact ⟨.address w, rfl, .atom i w⟩
  | .negAtom i, w => by
      have e : switchingPartition ϕ (.negAtom i) w = single (.address w) :=
        funext fun x => funext fun y => propext
          ⟨fun h => h.elim id False.elim, fun h => .inl h⟩
      rw [e]
      exact ⟨.address w, rfl, .negAtom i w⟩
  | .tensor a b, w => by
      obtain ⟨r₁, h₁, s₁⟩ := switchPart_switchingPartition ϕ a (child w .left)
      obtain ⟨r₂, h₂, s₂⟩ := switchPart_switchingPartition ϕ b (child w .right)
      have e : fuse (switchingPartition ϕ a (child w .left))
          (switchingPartition ϕ b (child w .right)) r₁ r₂ = switchingPartition ϕ (.tensor a b) w :=
        funext fun x => funext fun y => propext (by
          show switchingPartition ϕ a _ x y ∨ switchingPartition ϕ b _ x y ∨
              (switchingPartition ϕ a _ x r₁ ∧ switchingPartition ϕ b _ y r₂) ∨
              (switchingPartition ϕ b _ x r₂ ∧ switchingPartition ϕ a _ y r₁) ↔ _
          rw [switchingPartition_root_iff ϕ a _ h₁, switchingPartition_root_iff ϕ b _ h₂,
            switchingPartition_root_iff ϕ b _ h₂, switchingPartition_root_iff ϕ a _ h₁]
          exact or_tensor_iff _ _ _ _ _ _)
      rw [← e]
      exact ⟨r₁, .inl h₁, .tensor s₁ s₂⟩
  | .par a b, w => by
      obtain ⟨r₁, h₁, s₁⟩ := switchPart_switchingPartition ϕ a (child w .left)
      obtain ⟨r₂, h₂, s₂⟩ := switchPart_switchingPartition ϕ b (child w .right)
      cases hϕ : ϕ w
      · have e : union (switchingPartition ϕ a (child w .left))
            (switchingPartition ϕ b (child w .right)) = switchingPartition ϕ (.par a b) w := by
          funext x y
          unfold switchingPartition
          rw [rootSites_par, restPartition_par, hϕ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact propext ⟨fun h => h.elim (fun h => h.elim .inl fun h => .inr (.inl h))
            (fun h => .inr (.inr h)), fun h => h.elim (fun h => .inl (.inl h))
              (fun h => h.elim (fun h => .inl (.inr h)) .inr)⟩
        refine ⟨r₁, ?_, ?_⟩
        · rw [rootSites_par, hϕ]
          exact h₁
        · rw [← e]
          exact .parLeft s₁ s₂
      · have e : union (switchingPartition ϕ a (child w .left))
            (switchingPartition ϕ b (child w .right)) = switchingPartition ϕ (.par a b) w := by
          funext x y
          unfold switchingPartition
          rw [rootSites_par, restPartition_par, hϕ]
          simp only [↓reduceIte]
          exact propext ⟨fun h => h.elim (fun h => .inr (.inl h))
            (fun h => h.elim .inl fun h => .inr (.inr h)), fun h => h.elim (fun h => .inr (.inl h))
              (fun h => h.elim .inl fun h => .inr (.inr h))⟩
        refine ⟨r₂, ?_, ?_⟩
        · rw [rootSites_par, hϕ]
          exact h₂
        · rw [← e]
          exact .parRight s₁ s₂

/-- **The library's switching partition of a sequent is a switching of its root placement.** -/
theorem placedSwitchPart_sequentSwitchingPartition (ϕ : Switching) :
    ∀ (Γ : List Formula) (m : Nat),
      PlacedSwitchPart (rootPlacement Γ m) (sequentSwitchingPartition ϕ Γ m)
  | [], _ => .nil
  | C :: Γ, m =>
      let ⟨_, _, h⟩ := switchPart_switchingPartition ϕ C (m, [])
      .cons h (placedSwitchPart_sequentSwitchingPartition ϕ Γ (m + 1))

end TranscendentalSyntax.MLL.ProbeMultiplicative
