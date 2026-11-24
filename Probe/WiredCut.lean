import Probe.TwoCutsClosure
import Probe.CutWiringMembership
import Probe.FrozenCut

/-!
# Probe (research only, #58 C3): the closure of the wired frozen cut

Stage W of the frozen-cut probes (branch `research/c3-v0-formula-associativity`). **Theorem W**
(`wired_cut_closure`): in the model's own cut configuration (`LocalisedStellar.Cut`,
`naive_cut_fails`), with `n = |Γ| + |Δ|`, for *arbitrary members* `Φ ∈ ⟦cutLeft Γ Δ A⟧` and
`Ψ ∈ ⟦cutRight Γ Δ A⟧` and the polarised cut wiring `K = oneCutWiring A n (n + 1)`, under `hMGU`,
the execution `Ex(Φ ⊎ K ⊎ Ψ)` with every stable site selected, frozen at the leaves
`L = L_A(n) ∪ L_{A^⊥}(n + 1)` of the two cut formulas, lies in `⟦⊢ Γ, Δ⟧ᵒ`:

`sequent (Γ ++ Δ) (freeze L (Ex (compose Φ K Ψ)))`.

There is no hypothesis beyond `hMGU` and the two memberships. `naive_cut_fails` exhibits members
whose executed cut is not in `⟦⊢ Γ, Δ⟧ᵒ`; freezing the rays left at the two cut formulas' leaves
puts it there (`naive_cut_repaired`, in that configuration).

**The proof.** The wiring is a member of `⊢ A^⊥, A` at the two cut addresses (`placed_oneCutWiring`,
track B), so `Φ`, `K`, `Ψ` are T3's three members with the cuts at `A` at `n` and at `A` at `n + 1`,
the middle context empty. `two_cuts_closure` (the closure of two cuts, executed) gives the theorem.

**Coherence.** The staged wired cut (`Φ` cut with `K` at `L_A(n)`, then with `Ψ` at
`L_{A^⊥}(n + 1)`) is equivalent to the executed and frozen one (`wired_cut_staged_equivalent`), and
lies in `⟦⊢ Γ, Δ⟧ᵒ` (`wired_cut_staged`).

**Instances, for the record.**
- `wired_cut_closure_nil`: both contexts empty. The conclusion is `⟦⊢⟧ᵒ`, and the theorem covers it.
- `wired_cut_naive`: the configuration of `naive_cut_fails` (`Φ = ∅`, the axiom's vehicle for `Ψ`),
  where the frozen execution lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`, as `frozen_naive_cut_mem` checked directly: the
  two statements are the same proposition, by definition (an `example` below). `naive_cut_repaired`
  puts it beside `naive_cut_fails`: the execution is not a member, and the frozen execution is.
- **Proof vehicles** (`wired_cut_vehicles`). The vehicles of MIX-free derivations, placed at
  `cutLeft` and `cutRight`, are members of those placements (`placed_links_cutLeft`,
  `placed_links_cutRight`), so W applies; and the freezing changes nothing there
  (`frozen_cut_conservative`, FrozenCut). So W's conclusion for them is that of `cut_mem_sequent`
  (`wired_cut_conservative`), and W does not contradict it. The conservativity, and so this
  relation, uses `cut_mem_sequent` itself (for where the execution is located), so it is not an
  independent proof of that theorem.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` explicit. The address of `A` is `n` and of `A^⊥` is `n + 1`, as in `cut_execution`.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (freeze)
open LocalisedStellar.FrozenCutStages (siteOr)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenCut)
open LocalisedStellar.CutWiring (placed_oneCutWiring image_placed)

/-! ## Theorem W -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Δ : List Formula} {A : Formula}

/-- **The wired configuration is apart**: `A` at `(n, [])`, `A` at `(n + 1, [])`, `Γ` at `0, …` and
`Δ` at `|Γ|, …`, with `n = |Γ| + |Δ|`. -/
theorem wired_apart (Γ Δ : List Formula) (A : Formula) :
    PlacedApart ((A, (Γ.length + Δ.length, [])) :: (A, (Γ.length + Δ.length + 1, [])) ::
      (rootPlacement Γ 0 ++ ([] ++ rootPlacement Δ Γ.length))) := by
  have h := cutAll_apart Γ Δ A
  rw [cutAll_eq] at h
  exact placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append, List.nil_append]
    exact List.Sublist.refl _) h

/-- The leaves of the two cut formulas, `A` at `(n, [])` and `A^⊥` at `(n + 1, [])`: the sites
frozen in the model's cut. -/
abbrev cutSites (Γ Δ : List Formula) (A : Formula) : StableSite → Prop :=
  sitesUnion (formulaSites A (Γ.length + Δ.length, []))
    (formulaSites A.dual (Γ.length + Δ.length + 1, []))

theorem cutSites_eq (Γ Δ : List Formula) (A : Formula) :
    cutSites Γ Δ A = siteOr (formulaSites A (Γ.length + Δ.length, []))
      (formulaSites A (Γ.length + Δ.length + 1, [])) := by
  show sitesUnion _ _ = _
  rw [formulaSites_dual]

/-- **Theorem W, the closure of the wired frozen cut**: for `Φ ∈ ⟦cutLeft Γ Δ A⟧` and
`Ψ ∈ ⟦cutRight Γ Δ A⟧`, the model's execution of `compose Φ K Ψ`, `K = oneCutWiring A n (n + 1)`,
frozen at the sites of the two cut formulas, lies in `⟦⊢ Γ, Δ⟧ᵒ`. -/
theorem wired_cut_closure {Φ Ψ : RawConstellation signature} (hΦ : placed (cutLeft Γ Δ A) Φ)
    (hΨ : placed (cutRight Γ Δ A) Ψ) :
    sequent (Γ ++ Δ) (freeze (sitesUnion (formulaSites A (Γ.length + Δ.length, []))
        (formulaSites A.dual (Γ.length + Δ.length + 1, [])))
      (rayInjectiveExecutionRaw hMGU (compose Φ
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) Ψ) selectStable)) := by
  have hK : placed ((A.dual, (Γ.length + Δ.length, [])) ::
      (A, (Γ.length + Δ.length + 1, [])) :: [])
      (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) :=
    placed_oneCutWiring A (by omega)
  have h := two_cuts_closure hMGU (wired_apart Γ Δ A) (Φ := Φ)
    (Ψ := oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) (Ω := Ψ) hΦ hK hΨ
  rw [List.nil_append] at h
  show placed (rootPlacement (Γ ++ Δ) 0) _
  rw [rootPlacement_append, Nat.zero_add]
  rw [show sitesUnion (formulaSites A (Γ.length + Δ.length, []))
    (formulaSites A.dual (Γ.length + Δ.length + 1, [])) =
      siteOr (formulaSites A (Γ.length + Δ.length, []))
        (formulaSites A (Γ.length + Δ.length + 1, [])) from cutSites_eq Γ Δ A]
  exact h

/-! ### The staged form -/

/-- **The staged wired cut lies in `⟦⊢ Γ, Δ⟧ᵒ`**: `Φ` cut with the wiring at `A` at `(n, [])`,
then with `Ψ` at `A` at `(n + 1, [])`. -/
theorem wired_cut_staged {Φ Ψ : RawConstellation signature} (hΦ : placed (cutLeft Γ Δ A) Φ)
    (hΨ : placed (cutRight Γ Δ A) Ψ) :
    sequent (Γ ++ Δ) (frozenCut hMGU (formulaSites A (Γ.length + Δ.length + 1, []))
      (frozenCut hMGU (formulaSites A (Γ.length + Δ.length, [])) Φ
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))) Ψ) := by
  have hK : placed ((A.dual, (Γ.length + Δ.length, [])) ::
      (A, (Γ.length + Δ.length + 1, [])) :: [])
      (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) :=
    placed_oneCutWiring A (by omega)
  have h := two_cuts_staged hMGU (wired_apart Γ Δ A) (Φ := Φ)
    (Ψ := oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) (Ω := Ψ) hΦ hK hΨ
  rw [List.nil_append] at h
  show placed (rootPlacement (Γ ++ Δ) 0) _
  rw [rootPlacement_append, Nat.zero_add]
  exact h

/-- **The staged wired cut is the executed and frozen one**, up to presentation. -/
theorem wired_cut_staged_equivalent {Φ Ψ : RawConstellation signature}
    (hΦ : placed (cutLeft Γ Δ A) Φ) (hΨ : placed (cutRight Γ Δ A) Ψ) :
    (frozenCut hMGU (formulaSites A (Γ.length + Δ.length + 1, []))
      (frozenCut hMGU (formulaSites A (Γ.length + Δ.length, [])) Φ
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)))
      Ψ).PresentationEquivalent
      (freeze (cutSites Γ Δ A) (rayInjectiveExecutionRaw hMGU (compose Φ
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) Ψ) selectStable)) := by
  have hK : placed ((A.dual, (Γ.length + Δ.length, [])) ::
      (A, (Γ.length + Δ.length + 1, [])) :: [])
      (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) :=
    placed_oneCutWiring A (by omega)
  have h := two_cuts_staged_equivalent hMGU (wired_apart Γ Δ A) (Φ := Φ)
    (Ψ := oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) (Ω := Ψ) hΦ hK hΨ
  rw [cutSites_eq]
  exact h

end Wired

/-! ## Instances -/

section Instances

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **W with both contexts empty**: `A` at `(0, [])` against `A^⊥` at `(1, [])`, in `⟦⊢⟧ᵒ`. -/
theorem wired_cut_closure_nil {A : Formula} {Φ Ψ : RawConstellation signature}
    (hΦ : placed [(A, (0, []))] Φ) (hΨ : placed [(A.dual, (1, []))] Ψ) :
    sequent [] (freeze (sitesUnion (formulaSites A (0, [])) (formulaSites A.dual (1, [])))
      (rayInjectiveExecutionRaw hMGU (compose Φ (oneCutWiring A 0 1) Ψ) selectStable)) :=
  wired_cut_closure hMGU (Γ := []) (Δ := []) hΦ hΨ

/-- **W in the configuration of `naive_cut_fails`**: `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` against the axiom's vehicle on
`A = Xᵢ^⊥`, `Γ` empty, `Δ = Xᵢ^⊥`. The frozen execution lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`; `frozen_naive_cut_mem`
is the direct check of the same membership. -/
theorem wired_cut_naive (i : Nat) :
    sequent [.negAtom i] (freeze (sitesUnion (formulaSites (.negAtom i) (1, []))
        (formulaSites (Formula.negAtom i).dual (2, [])))
      (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
        (oneCutWiring (.negAtom i) 1 2)
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) :=
  wired_cut_closure hMGU (Γ := []) (Δ := [.negAtom i]) (A := .negAtom i)
    (empty_placed_negAtom i _) (wire_placed i (by simp))

/-- The same proposition as `frozen_naive_cut_mem`'s, by definition. -/
example (i : Nat) :
    sequent [.negAtom i] (freeze FrozenCutChecks.consumed
      (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
        (oneCutWiring (.negAtom i) 1 2)
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) := wired_cut_naive hMGU i

/-- **`naive_cut_fails`, repaired by the freezing**: with `Φ = ∅` and the axiom's vehicle on
`A = Xᵢ^⊥`, the execution of the cut is not in `⟦⊢ Xᵢ^⊥⟧ᵒ`, and its freezing at the cut's leaves
is. -/
theorem naive_cut_repaired (i : Nat) :
    ¬ sequent [.negAtom i] (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable) ∧
      sequent [.negAtom i] (freeze (sitesUnion (formulaSites (.negAtom i) (1, []))
          (formulaSites (Formula.negAtom i).dual (2, [])))
        (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
          (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
          selectStable)) :=
  ⟨(naive_cut_fails hMGU i).2.2, wired_cut_naive hMGU i⟩

end Instances

/-! ## Proof vehicles: W's premises, and conservativity -/

section Vehicles

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The vehicle of a derivation, moved by an injective map of indices, is a member of the moved
placement**: the cut-free soundness at the root placement, relocated (track B's `image_placed`). -/
theorem placed_links_reindex {Γ₀ : List Formula} (d : Derivation Γ₀) (hm : d.MixFree)
    {f : Nat → Nat} (hf : ∀ {i j : Nat}, f i = f j → i = j) :
    placed ((rootPlacement Γ₀ 0).map fun c => (c.1, (f c.2.1, c.2.2)))
      (oneLinkingVehicle
        (d.links ((rootPlacement Γ₀ 0).map fun c => (c.1, (f c.2.1, c.2.2))))) := by
  let ρ := SiteRelocation.reindex f hf
  let g : SequentVertex → SequentVertex := fun u => (f u.1, u.2)
  have himg := image_placed (ρ := ρ) g (Θ := rootPlacement Γ₀ 0) fun c _ =>
    SiteRelocation.reindex_movesBelow hf c.2
  have hmem : PreBehaviour.image ρ.relocate (placed (rootPlacement Γ₀ 0))
      (ρ.relocate (oneLinkingVehicle d.linking)) :=
    ⟨_, oneVehicle_mem_sequent d hm, rfl⟩
  rw [himg] at hmem
  have hl : d.links ((rootPlacement Γ₀ 0).map fun c => (c.1, g c.2)) =
      (d.links (rootPlacement Γ₀ 0)).map fun e => (g e.1, g e.2) :=
    Derivation.links_map g (fun _ _ => rfl) d _
  have hv : ρ.relocate (oneLinkingVehicle d.linking) =
      oneLinkingVehicle (d.links ((rootPlacement Γ₀ 0).map fun c => (c.1, g c.2))) := by
    rw [hl, oneLinkingVehicle_eq_ofPairs, oneLinkingVehicle_eq_ofPairs, relocate_ofPairs,
      List.map_map, List.map_map]
    rfl
  rw [hv] at hmem
  exact hmem

/-- **The vehicle of a derivation of `⊢ A, Γ` at `cutLeft` is a member there.** -/
theorem placed_links_cutLeft {Γ Δ : List Formula} {A : Formula} (d : Derivation (A :: Γ))
    (hm : d.MixFree) :
    placed (cutLeft Γ Δ A) (oneLinkingVehicle (d.links (cutLeft Γ Δ A))) := by
  have hΘ : (rootPlacement (A :: Γ) 0).map
      (fun c => (c.1, (cycleIndex (Γ.length + Δ.length) c.2.1, c.2.2))) = cutLeft Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    have := rootPlacement_cycle (Γ.length + Δ.length) Γ 1 (by omega) (by omega)
    simp only [cycleVertex] at this
    rw [this]
    rfl
  have h := placed_links_reindex d hm (f := cycleIndex (Γ.length + Δ.length))
    (cycleIndex_injective _)
  rwa [hΘ] at h

/-- The injective map of indices sending `0` to `n + 1` and `j + 1` to `g + j` for `j < d`, where
`n = g + d`: the placement `cutRight`'s. -/
def rightIndex (g d : Nat) (j : Nat) : Nat :=
  if j = 0 then g + d + 1 else if j ≤ d then g + j - 1 else g + d + 1 + j

theorem rightIndex_injective (g d : Nat) {i j : Nat} (h : rightIndex g d i = rightIndex g d j) :
    i = j := by
  unfold rightIndex at h
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hi' : i ≤ d <;> by_cases hj' : j ≤ d <;>
    simp only [hi, hj, hi', hj', ite_true, ite_false] at h <;> omega

theorem rightIndex_succ {g d j : Nat} (h : j < d) : rightIndex g d (j + 1) = g + j := by
  unfold rightIndex
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem rootPlacement_rightIndex (g d : Nat) : ∀ (Δ : List Formula) (k : Nat),
    k + Δ.length ≤ d →
      (rootPlacement Δ (k + 1)).map (fun c => (c.1, (rightIndex g d c.2.1, c.2.2))) =
        rootPlacement Δ (g + k)
  | [], _, _ => rfl
  | C :: Δ, k, h => by
      simp only [rootPlacement, List.map_cons]
      rw [rootPlacement_rightIndex g d Δ (k + 1) (by simp at h; omega),
        rightIndex_succ (by simp at h; omega), Nat.add_assoc]

/-- **The vehicle of a derivation of `⊢ A^⊥, Δ` at `cutRight` is a member there.** -/
theorem placed_links_cutRight {Γ Δ : List Formula} {A : Formula} (d : Derivation (A.dual :: Δ))
    (hm : d.MixFree) :
    placed (cutRight Γ Δ A) (oneLinkingVehicle (d.links (cutRight Γ Δ A))) := by
  have hΘ : (rootPlacement (A.dual :: Δ) 0).map
      (fun c => (c.1, (rightIndex Γ.length Δ.length c.2.1, c.2.2))) = cutRight Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    have := rootPlacement_rightIndex Γ.length Δ.length Δ 0 (by omega)
    rw [Nat.zero_add] at this
    rw [this]
    rfl
  have h := placed_links_reindex d hm (f := rightIndex Γ.length Δ.length)
    (rightIndex_injective _ _)
  rwa [hΘ] at h

variable {Γ Δ : List Formula} {A : Formula}

theorem cutSites_apart (Γ Δ : List Formula) (A : Formula) :
    Apart (cutSites Γ Δ A) (placedSites (rootPlacement (Γ ++ Δ) 0)) := by
  have I := cutInterface (wired_apart Γ Δ A)
  rw [rootPlacement_append, Nat.zero_add, cutSites_eq]
  exact fun ℓ h h' => by
    rw [placedSites_append] at h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact I.aΓ ℓ h h'
    · exact I.aΔ ℓ h h'
    · exact I.bΓ ℓ h h'
    · exact I.bΔ ℓ h h'

/-- **Conservativity on proof vehicles, in W's configuration**: the freezing at the cut's sites
changes nothing in the executed cut of two MIX-free derivations (`frozen_cut_conservative`, which
goes through `cut_mem_sequent`). -/
theorem wired_cut_conservative (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    freeze (sitesUnion (formulaSites A (Γ.length + Δ.length, []))
        (formulaSites A.dual (Γ.length + Δ.length + 1, [])))
      (rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) =
      rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable :=
  FrozenCutChecks.frozen_cut_conservative hMGU (cutSites_apart Γ Δ A) d' hm' d hm

/-- **W on proof vehicles**: the vehicles of two MIX-free derivations, at the cut placements, are
members there (W's premises), and W's conclusion for them is the membership of the unfrozen
execution, `cut_mem_sequent`'s. -/
theorem wired_cut_vehicles (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    placed (cutLeft Γ Δ A) (oneLinkingVehicle (d'.links (cutLeft Γ Δ A))) ∧
      placed (cutRight Γ Δ A) (oneLinkingVehicle (d.links (cutRight Γ Δ A))) ∧
        sequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
          (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
            (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
            (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) := by
  have hP := placed_links_cutLeft (Δ := Δ) d' hm'
  have hQ := placed_links_cutRight (Γ := Γ) d hm
  have h := wired_cut_closure hMGU hP hQ
  rw [wired_cut_conservative hMGU d' hm' d hm] at h
  exact ⟨hP, hQ, h⟩

end Vehicles

end TranscendentalSyntax.MLL.ProbeFrozenCut
