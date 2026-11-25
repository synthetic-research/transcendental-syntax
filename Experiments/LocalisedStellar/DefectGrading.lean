import Experiments.LocalisedStellar.SignTestedCut

/-!
# The localised stellar model: the defect of a sequent, and the sign-tested members by degree

**The defect** of a placement, `δ(Θ) = n − 2(k⊗ + 1)` (`defect`; `n` its leaves, `k⊗` its
tensors), depends only on its formulas (`defect_eq_listDefect`, `listDefect`): it is a number
attached to the sequent, not to its members. `δ = 0` is the zero-defect condition
(`defect_eq_zero_iff`). In the localised stellar model ((V0) in #58, C3). Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.
- **What it counts.** `δ` is `0` for an axiom (`listDefect_ax`), is kept by par and exchange
  (`listDefect_par`, `listDefect_exch`), adds for the tensor and the cut (`listDefect_tensor`, and
  `defect_cut` for all placements, with no hypothesis), and gains `2` under MIX (`listDefect_mix`).
  So a sequent with a MIX-free derivation (the library's, which have no cut) has `δ = 0`
  (`listDefect_of_derivation`), and one with `δ ≠ 0` has none (`not_mixFree_of_listDefect`). A
  formula and its dual have defects summing to `−2` (`defect_single_dual`).
- **Star by star** (`defect_eq_starSum`). For a member of a nonempty apart placement that passes a
  colour test, `δ(Θ)` is the sum over its stars of the leaves held less `2` (`starSum`,
  `heldCount`): each leaf is held once (coverage), and there are `k⊗ + 1` stars (`member_count`).
  Each star holds at least two leaves, as it is in conflict (`two_le_heldCount`), so `0 ≤ δ(Θ)`
  (`starSum_nonneg`, `defect_nonneg`). It is the sequent's number, read on any of its members that
  pass a colour test; it is not a grading of the inhabitants of one sequent.

**The graded structure** (`SignTested`, the members that pass the sign test, and
`SignTestedAt d Θ`, `P_d(Θ)`: the sign-tested members of `Θ` when `δ(Θ) = d`, and none otherwise).
The degree is the sequent's.
- `signTestedAt_cut`: the cut maps `P_i × P_j` into `P_{i+j}` (`signTested_wiredCut` and
  `defect_cut`).
- `signTestedAt_zero_iff`: over a nonempty apart placement, `P_0(Θ)` is the definable arrows up to
  erasing the plain rays (`DefinableUpToErased`), with `δ(Θ) = 0`. This is definability up to
  erasure (`~E`), member by member; strict definability (`IsDefinableArrow`, up to `~ps`) stays the
  model's reference notion.
- `signTestedAt_nonneg` (`d ≥ 0`), and `signTestedAt_definable` (a sign-tested member definable up
  to erasure is of degree `0`).
- **Negative** (`not_signTested_both`): for a formula `A`, not both `⊢ A` and `⊢ A^⊥` have
  sign-tested members.

**Witnesses** (`fusedStar_cut_wire`, `fusedStar_cut_fusedStar`). The fused star (`δ = 2`,
`fusedStar_signTestedAt`) cut with the identity wire, and with a fused star relocated, with its
first two formulas exchanged (`fusedMoved`, `exists_fusedMoved`), over sequents of defect `2` and
`4`, which have no MIX-free derivation (`fusedStar_cut_wire_no_derivation`,
`fusedStar_cut_fusedStar_no_derivation`). The first is not definable up to erasure
(`fusedStar_cut_wire_not_definable`). So the sign test only asks one pair of leaves of each star to
be in conflict: it does not pair all the leaves.

`hMGU` only where the cut executes: `signTestedAt_cut`, `fusedStar_cut_wire`,
`fusedStar_cut_fusedStar` and `fusedStar_cut_wire_not_definable`.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.SignTestedCut`, `LocalisedStellar.MemberCount`, `LocalisedStellar.VariablePairing`
and `LocalisedStellar.DefinabilityBehaviour`, through their theorems, and the library's MIX-free
derivations.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGraded.lean` (its sections on the defect, the graded structure and the
witnesses), of branch `research/c3-v0-profiles` at 2a1c06f (the same file at
`research/c3-v0-multiplicative` 97f7640), unchanged but for the names (`placedLeaves` is
`placedLeafCount`, `SameErased` is `ErasedEquivalent`, and the sequent `fusedTail` is
`fusedSequentTail`) and, in the proof of `exists_fusedMoved`, `main`'s `exists_movesPlacement`, with
no further entry, for the probe's `exists_moves`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (ite_one_pos ite_one_neg keyCount_succ siteCount siteCount_congr siteCount_or
  siteCount_eq_zero siteCount_erase without)

open Classical

/-! ## The defect -/

section Defect

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}

/-- **The defect of a placement**, `δ(Θ) = n − 2(k⊗ + 1)`: `0` is the zero-defect condition. -/
def defect (Θ : Placement) : Int := (placedLeafCount Θ : Int) - 2 * ((placedTensors Θ : Int) + 1)

theorem defect_eq_zero_iff (Θ : Placement) :
    defect Θ = 0 ↔ 2 * (placedTensors Θ + 1) = placedLeafCount Θ := by
  unfold defect
  omega

/-- **The additive defect law**: `δ(Γ, Δ) = δ(A, Γ) + δ(A^⊥, Δ)`, for all placements. -/
theorem defect_cut : defect (Γ ++ Δ) = defect ((A, w) :: Γ) + defect ((A.dual, v) :: Δ) := by
  unfold defect
  rw [placedLeafCount_append, placedTensors_append, placedLeafCount_cons, placedTensors_cons,
    placedLeafCount_cons, placedTensors_cons]
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_dual A
  have e₃ := leafCount_dual A
  omega

/-- **A formula and its dual have defects summing to `−2`.** -/
theorem defect_single_dual (A : Formula) (w v : SequentVertex) :
    defect [(A, w)] + defect [(A.dual, v)] = -2 := by
  have h := defect_cut (A := A) (w := w) (v := v) (Γ := []) (Δ := [])
  rw [List.nil_append] at h
  have h₀ : defect ([] : Placement) = -2 := rfl
  omega

end Defect

/-! ## The defect of a list of formulas, and the rules -/

section Lists

/-- **The defect of a list of formulas**, `n − 2(k⊗ + 1)`. -/
def listDefect (Γ : List Formula) : Int :=
  ((Γ.map leafCount).sum : Int) - 2 * (((Γ.map tensorCount).sum : Int) + 1)

/-- **The defect of a placement is that of its formulas**: the addresses do not matter. -/
theorem defect_eq_listDefect (Θ : Placement) : defect Θ = listDefect (Θ.map Prod.fst) := by
  simp [defect, listDefect, placedLeafCount, placedTensors, List.map_map, Function.comp_def]

theorem listDefect_ax (i : Nat) : listDefect [.atom i, .negAtom i] = 0 := by
  simp [listDefect, leafCount, tensorCount]

theorem listDefect_par (A B : Formula) (Γ : List Formula) :
    listDefect (.par A B :: Γ) = listDefect (A :: B :: Γ) := by
  simp [listDefect, leafCount, tensorCount]
  omega

theorem listDefect_exch (Γ Δ : List Formula) (A B : Formula) :
    listDefect (Γ ++ B :: A :: Δ) = listDefect (Γ ++ A :: B :: Δ) := by
  simp [listDefect]
  omega

/-- **The tensor adds the defects.** -/
theorem listDefect_tensor (A B : Formula) (Γ Δ : List Formula) :
    listDefect (.tensor A B :: (Γ ++ Δ)) = listDefect (A :: Γ) + listDefect (B :: Δ) := by
  simp [listDefect, leafCount, tensorCount]
  omega

/-- **MIX adds `2`.** -/
theorem listDefect_mix (Γ Δ : List Formula) :
    listDefect (Γ ++ Δ) = listDefect Γ + listDefect Δ + 2 := by
  simp [listDefect]
  omega

/-- **A MIX-free derivation has no defect.** The library's derivations, which have no cut. -/
theorem listDefect_of_derivation : ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree →
    listDefect Γ = 0
  | _, .ax i, _ => listDefect_ax i
  | _, .par d, h => by rw [listDefect_par]; exact listDefect_of_derivation d h
  | _, .tensor d e, h => by
      rw [listDefect_tensor, listDefect_of_derivation d h.1, listDefect_of_derivation e h.2]
      rfl
  | _, .mix _ _, h => h.elim
  | _, .exch _ d, h => by rw [listDefect_exch]; exact listDefect_of_derivation d h

/-- **A list of formulas with a defect that is not `0` has no MIX-free derivation.** -/
theorem not_mixFree_of_listDefect {Γ : List Formula} (h : listDefect Γ ≠ 0) :
    ¬ ∃ d : Derivation Γ, d.MixFree := fun ⟨d, hd⟩ => h (listDefect_of_derivation d hd)

end Lists

/-! ## The defect, star by star -/

section Stars

variable {Θ : Placement} {Φ : RawConstellation signature} {c : StableSite → Branch}

/-- **The leaves held by the star `k`**, counted below `N`. -/
noncomputable def heldCount (N : Nat) (Φ : RawConstellation signature) (s : StableSite → Bool)
    (k : Nat) : Nat :=
  siteCount N fun ℓ => HoldsSite Φ s k ℓ

/-- **The sum of `f` over the stars of `Φ` below `M`.** -/
def starSum (Φ : RawConstellation signature) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | M + 1 => starSum Φ f M + if (Φ M).isSome then f M else 0

theorem starSum_held {N : Nat} {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s) :
    ∀ M, starSum Φ (fun k => (heldCount N Φ s k : Int) - 2) M =
      (siteCount N (fun ℓ => ∃ k, k < M ∧ HoldsSite Φ s k ℓ) : Int) - 2 * (starCount M Φ : Int)
  | 0 => by
      rw [siteCount_eq_zero fun _ _ ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)]
      rfl
  | M + 1 => by
      have ih := starSum_held (N := N) hu M
      have hsplit : siteCount N (fun ℓ => ∃ k, k < M + 1 ∧ HoldsSite Φ s k ℓ) =
          siteCount N (fun ℓ => ∃ k, k < M ∧ HoldsSite Φ s k ℓ) + heldCount N Φ s M := by
        rw [heldCount, ← siteCount_or fun ℓ ⟨k, hk, ⟨p, t, h⟩⟩ ⟨p', t', h'⟩ => by
          have := congrArg Prod.fst (hu.eq h h')
          simp only at this
          omega]
        refine siteCount_congr fun ℓ _ => ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ?_⟩
        · by_cases e : k = M
          · exact .inr (e ▸ h)
          · exact .inl ⟨k, by omega, h⟩
        · rcases h with ⟨k, hk, h⟩ | h
          · exact ⟨k, by omega, h⟩
          · exact ⟨M, by omega, h⟩
      show starSum Φ _ M + _ = _
      rw [ih, hsplit, starCount, starCount, keyCount_succ]
      by_cases hM : (Φ M).isSome = true
      · rw [ite_eq_left hM, ite_one_pos hM]
        push_cast
        omega
      · rw [ite_eq_right hM, ite_one_neg hM]
        have : heldCount N Φ s M = 0 := siteCount_eq_zero fun ℓ _ ⟨p, t, h⟩ =>
          hM (RawConstellation.isSome_of_rayRef h)
        rw [this]
        push_cast
        omega

theorem two_le_heldCount {N : Nat} {s : StableSite → Bool} {k : Nat} {ℓ ℓ' : StableSite}
    (hne : ℓ ≠ ℓ') (h₁ : HoldsSite Φ s k ℓ) (h₂ : HoldsSite Φ s k ℓ') (hN : ℓ.key < N)
    (hN' : ℓ'.key < N) : 2 ≤ heldCount N Φ s k := by
  unfold heldCount
  rw [siteCount_erase h₁ hN,
    siteCount_erase (A := fun x => HoldsSite Φ s k x ∧ x ≠ ℓ) ⟨h₂, fun e => hne e.symm⟩ hN']
  omega

theorem starSum_nonneg {f : Nat → Int} (h : ∀ k, (Φ k).isSome → 0 ≤ f k) :
    ∀ M, 0 ≤ starSum Φ f M
  | 0 => Int.le_refl 0
  | M + 1 => by
      have ih := starSum_nonneg h M
      show 0 ≤ starSum Φ f M + _
      by_cases hM : (Φ M).isSome = true
      · rw [ite_eq_left hM]
        have := h M hM
        omega
      · rw [ite_eq_right hM]
        omega

/-- **The defect, star by star.** For a member `Φ` of a nonempty apart placement `Θ` that passes a
colour test, `δ(Θ) = Σ (held leaves − 2)` over the stars of `Φ`: each leaf is held once
(coverage), and there are `k⊗ + 1` stars (`member_count`). -/
theorem defect_eq_starSum (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (placedTest Θ c) Φ) {M N : Nat} (hM : Φ.SupportBelow M)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    defect Θ = starSum Φ (fun k => (heldCount N Φ (placedSign Θ) k : Int) - 2) M := by
  rw [starSum_held (placed_atMostOneRayPerSite hΘ h) M]
  obtain ⟨hcov, -⟩ := colourNoClass_of_placedTest hΘ h hT
  have hl : Located (placedSites Θ) Φ := h.1.2
  have e₁ : siteCount N (fun ℓ => ∃ k, k < M ∧ HoldsSite Φ (placedSign Θ) k ℓ) =
      placedLeafCount Θ := by
    rw [← siteCount_placedSites Θ hΘ hN]
    refine siteCount_congr fun ℓ _ => ⟨fun ⟨_, _, _, _, hk⟩ => (hl.rayRef_siteRay hk).2,
      fun hℓ => ?_⟩
    obtain ⟨k, p, t, hk, -⟩ := hcov ℓ hℓ
    exact ⟨k, hM k (RawConstellation.isSome_of_rayRef hk), p, t, hk⟩
  have e₂ : starCount M Φ = placedTensors Θ + 1 := by
    have hd : missingCount N Θ Φ = 0 := siteCount_eq_zero fun ℓ _ hℓ => hℓ.2 (by
      obtain ⟨k, p, t, hk, -⟩ := hcov ℓ hℓ.1
      exact ⟨k, p, t, hk⟩)
    have := member_count hΘ hne h hM hN
    omega
  rw [e₁, e₂]
  unfold defect
  push_cast
  omega

/-- **The defect is not negative**, for a member of a nonempty apart placement that passes a colour
test: each star holds two leaves in conflict. -/
theorem defect_nonneg (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (placedTest Θ c) Φ) : 0 ≤ defect Θ := by
  obtain ⟨M, hM⟩ := h.1.1.1
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  rw [defect_eq_starSum hΘ hne h hT hM hN]
  obtain ⟨-, hconf⟩ := colourNoClass_of_placedTest hΘ h hT
  have hl : Located (placedSites Θ) Φ := h.1.2
  refine starSum_nonneg (fun k hk => ?_) M
  obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hc⟩ := hconf k hk
  have := two_le_heldCount (N := N) (fun e => hc (congrArg c e)) ⟨p, _, hr⟩ ⟨p', _, hr'⟩
    (hN ℓ (hl.rayRef_siteRay hr).2) (hN ℓ' (hl.rayRef_siteRay hr').2)
  omega

end Stars

/-! ## The graded structure -/

section Graded

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Θ : Placement} {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
  {Φ f g : RawConstellation signature} {d i j : Int}

/-- **The sign-tested members** of a placement: its members that pass its sign test. -/
def SignTested (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  placed Θ Φ ∧ Orthogonal (placedSites Θ) (signTest Θ) Φ

/-- **The sign-tested members of degree `d`**, `P_d(Θ)`: those of a placement of defect `d`. -/
def SignTestedAt (d : Int) (Θ : Placement) (Φ : RawConstellation signature) : Prop :=
  defect Θ = d ∧ SignTested Θ Φ

/-- **Degrees are not negative.** -/
theorem signTestedAt_nonneg (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTestedAt d Θ Φ) :
    0 ≤ d := by
  rw [← h.1]
  exact defect_nonneg hΘ hne (c := signColour Θ) h.2.1 h.2.2

/-- **The cut maps `P_i × P_j` into `P_{i+j}`.** -/
theorem signTestedAt_cut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : SignTestedAt i ((A, w) :: Γ) f) (hg : SignTestedAt j ((A.dual, v) :: Δ) g) :
    SignTestedAt (i + j) (Γ ++ Δ) (wiredCut hMGU A w v f g) :=
  ⟨by rw [defect_cut (A := A) (w := w) (v := v), hf.1, hg.1],
    signTested_wiredCut hMGU hap hf.2.1 hg.2.1 hf.2.2 hg.2.2⟩

/-- **`P_0` is the definable arrows up to erasing plain rays**, over a nonempty apart placement. -/
theorem signTestedAt_zero_iff (hΘ : PlacedApart Θ) (hne : Θ ≠ []) :
    SignTestedAt 0 Θ Φ ↔ defect Θ = 0 ∧ DefinableUpToErased Θ Φ := by
  constructor
  · rintro ⟨hd, hΦ, hT⟩
    exact ⟨hd, (definableUpToErased_iff hΘ hne ((defect_eq_zero_iff Θ).mp hd)).mpr ⟨hΦ, hT⟩⟩
  · rintro ⟨hd, hΦ⟩
    obtain ⟨h₁, h₂⟩ := (definableUpToErased_iff hΘ hne ((defect_eq_zero_iff Θ).mp hd)).mp hΦ
    exact ⟨hd, h₁, h₂⟩

/-- **A sign-tested member that is definable up to erasing plain rays has degree `0`**: a definable
arrow has the count, so its placement has no defect. -/
theorem signTestedAt_definable (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTestedAt d Θ Φ)
    (hd : DefinableUpToErased Θ Φ) : d = 0 := by
  obtain ⟨Φ', hΦ', -⟩ := hd
  rw [← h.1, (defect_eq_zero_iff Θ).mpr
    (pairing_count_of_wireShaped hΘ hne hΦ'.admissible hΦ'.wires)]

/-- **A formula and its dual do not both have sign-tested members**: the defects of `⊢ A` and of
`⊢ A^⊥` sum to `−2`, and a sign-tested member makes its defect at least `0`. -/
theorem not_signTested_both (hf : PlacedApart [(A, w)]) (hg : PlacedApart [(A.dual, v)])
    {f' g' : RawConstellation signature} (h₁ : SignTested [(A, w)] f')
    (h₂ : SignTested [(A.dual, v)] g') : False := by
  have k₁ := signTestedAt_nonneg hf (List.cons_ne_nil _ _) ⟨rfl, h₁⟩
  have k₂ := signTestedAt_nonneg hg (List.cons_ne_nil _ _) ⟨rfl, h₂⟩
  have := defect_single_dual A w v
  omega

end Graded

/-! ## Witnesses: the fused star composed -/

section Witnesses


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

theorem placedApart_of_indices {Θ : Placement} (h : (Θ.map fun c => c.2.1).Pairwise (· ≠ ·)) :
    PlacedApart Θ :=
  (List.pairwise_map.mp h).imp fun hne => apart_of_index hne

/-- The fused sequent without its first formula, at the roots `1`, `2` and `3`. -/
abbrev fusedSequentTail (i j : Nat) : Placement :=
  [(.negAtom i, (1, [])), (.atom j, (2, [])), (.negAtom j, (3, []))]

theorem fusedStar_signTestedAt (i j : Nat) :
    SignTestedAt 2 ((.atom i, (0, [])) :: fusedSequentTail i j) fusedStar :=
  ⟨rfl, (fusedStar_isAdmissibleArrow i j).arrow.mem, fusedStar_signTest i j⟩

/-- **Witness: the fused star cut with the identity wire** (`etaWires`, a definable arrow). Over
`⊢ Xᵢ^⊥, Xⱼ, Xⱼ^⊥, Xᵢ`, the cut is a sign-tested member of degree `2`. -/
theorem fusedStar_cut_wire (i j : Nat) :
    SignTestedAt 2 (fusedSequentTail i j ++ [(.atom i, (5, []))])
      (wiredCut hMGU (.atom i) (0, []) (4, []) fusedStar
        (etaWires (.negAtom i) (4, []) (5, []))) := by
  have hd := etaWires_isDefinableArrow (.atom i) (x := (4, [])) (y := (5, []))
    (apart_of_index (by decide))
  exact signTestedAt_cut hMGU (i := 2) (j := 0) (placedApart_of_indices (by simp))
    (fusedStar_signTestedAt i j)
    ⟨rfl, hd.admissible.arrow.mem, orthogonal_signTest_of_definable hd.admissible.arrow.apart hd⟩

/-- The fused sequent, relocated and its first two formulas exchanged, at the roots `4`–`7`. -/
abbrev fusedMoved (i j : Nat) : Placement :=
  [(.negAtom i, (4, [])), (.atom i, (5, [])), (.atom j, (6, [])), (.negAtom j, (7, []))]

/-- **A fused star over `⊢ Xᵢ^⊥, Xᵢ, Xⱼ, Xⱼ^⊥`**, at the roots `4`–`7`, sign-tested, of degree
`2`. -/
theorem exists_fusedMoved (i j : Nat) : ∃ g, SignTestedAt 2 (fusedMoved i j) g := by
  have hΘ : PlacedApart (Θf i j) := rootPlacement_apart _ 0
  let Θ' : Placement :=
    [(.atom i, (5, [])), (.negAtom i, (4, [])), (.atom j, (6, [])), (.negAtom j, (7, []))]
  have hΘ' : PlacedApart Θ' := placedApart_of_indices (by simp [Θ'])
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := Θf i j) (Θ' := Θ') rfl hΘ hΘ'
    [] fun _ _ _ hc => absurd hc List.not_mem_nil
  have adm := ((fusedStar_isAdmissibleArrow i j).relocate hρ).perm
    (List.Perm.swap (.negAtom i, (4, [])) (.atom i, (5, []))
      [(.atom j, (6, [])), (.negAtom j, (7, []))])
  have hΘ'' : PlacedApart (fusedMoved i j) := placedApart_of_indices (by simp)
  have hl : Located (placedSites (Θf i j)) fusedStar :=
    (fusedStar_isAdmissibleArrow i j).arrow.mem.1.2
  have hT := fusedStar_signTest i j
  have hm := (fusedStar_isAdmissibleArrow i j).arrow.mem
  refine ⟨ρ.relocate fusedStar, rfl, adm.arrow.mem, signTest_of_polar hΘ'' adm ?_ ?_⟩
  · exact variablePayloads_relocate ρ hl (variablePayloads_of_signTest hΘ hm hT)
  · exact polarConflict_relocate ρ (polarConflict_of_signTest hΘ hm hT)

/-- **Witness: the fused star cut with a fused star.** Over `⊢ Xᵢ^⊥, Xⱼ, Xⱼ^⊥, Xᵢ, Xₖ, Xₖ^⊥`, the
cut is a sign-tested member of degree `4`. -/
theorem fusedStar_cut_fusedStar (i j k : Nat) :
    ∃ g, SignTestedAt 2 (fusedMoved i k) g ∧
      SignTestedAt 4 (fusedSequentTail i j ++ [(.atom i, (5, [])), (.atom k, (6, [])),
        (.negAtom k, (7, []))]) (wiredCut hMGU (.atom i) (0, []) (4, []) fusedStar g) := by
  obtain ⟨g, hg⟩ := exists_fusedMoved i k
  exact ⟨g, hg, signTestedAt_cut hMGU (i := 2) (j := 2) (placedApart_of_indices (by simp))
    (fusedStar_signTestedAt i j) hg⟩

/-- **Their sequents have no MIX-free derivation**: their defects are `2` and `4`. -/
theorem fusedStar_cut_wire_no_derivation (i j : Nat) :
    ¬ ∃ d : Derivation [.negAtom i, .atom j, .negAtom j, .atom i], d.MixFree :=
  not_mixFree_of_listDefect (by simp [listDefect, leafCount, tensorCount])

theorem fusedStar_cut_fusedStar_no_derivation (i j k : Nat) :
    ¬ ∃ d : Derivation [.negAtom i, .atom j, .negAtom j, .atom i, .atom k, .negAtom k],
      d.MixFree :=
  not_mixFree_of_listDefect (by simp [listDefect, leafCount, tensorCount])

/-- **The first composite is not definable up to erasing plain rays.** -/
theorem fusedStar_cut_wire_not_definable (i j : Nat) : ¬ DefinableUpToErased
    (fusedSequentTail i j ++ [(.atom i, (5, []))])
    (wiredCut hMGU (.atom i) (0, []) (4, []) fusedStar (etaWires (.negAtom i) (4, []) (5, []))) :=
  fun hd => absurd (signTestedAt_definable (placedApart_of_indices (by simp)) (by simp)
    (fusedStar_cut_wire hMGU i j) hd) (by decide)

end Witnesses

end TranscendentalSyntax.MLL.LocalisedStellar
