import Probe.PolycategoryCutClosure

/-!
# Probe (research only, #58 C3): the defect, and the sign-tested members (P9 d′, step 5)

Track P. Every result is [Lean].

**The defect** of a placement, `δ(Θ) = n − 2(k⊗ + 1)` (`defect`), depends only on its formulas
(`defect_eq_listDefect`): it is a number attached to the sequent, not to its members. `δ = 0` is the
zero-defect condition (`defect_eq_zero_iff`).
- **What it counts.** `δ` is `0` for an axiom (`listDefect_ax`), is kept by par and exchange
  (`listDefect_par`, `listDefect_exch`), adds for the tensor and the cut (`listDefect_tensor`,
  `defect_cut`, for all placements and with no hypothesis), and gains `2` under MIX
  (`listDefect_mix`). So a sequent with a MIX-free derivation (the library's, without cut) has
  `δ = 0` (`listDefect_of_derivation`), and one with `δ ≠ 0` has none
  (`not_mixFree_of_listDefect`). A formula and its dual have defects summing to `−2`
  (`defect_single_dual`).
- **Star by star** (`defect_eq_starSum`): for a member of a nonempty apart placement that passes a
  colour test, `δ(Θ)` is the sum over its stars of the held leaves less `2`. Each leaf is held once
  (coverage), there are `k⊗ + 1` stars (`member_count`), and each star holds at least two leaves (it
  is in conflict), so `0 ≤ δ(Θ)` (`defect_nonneg`). It is the sequent's number, read on any of its
  members that pass a colour test; it is not a grading of the inhabitants of one sequent.

**Closure under cut, with no count** (`wiredCut_signTest_general`). For members `f` of `⊢ A, Γ` and
`g` of `⊢ A^⊥, Δ`, all addresses apart, that pass their sign tests, the wired cut is a member of
`⊢ Γ, Δ` that passes its sign test. No count, no wire shape, and no derivation of `f`, `g` or the
cut; the membership of the cut's own wiring comes from one (`placed_etaWires_root`).
- **The payloads are variables** (`varPayloads_of_signTest`): the sign test makes each payload a
  variable or the constant of its colour, and a constant is ruled out, as a positive leaf's payload
  unifies with `i·Y`, which the tests of `Xᵢ` put there, and a negative leaf's with `i·Y` too
  (`placed_unifiable_of_literalAt`, `placed_unifiable_index_negAtom`). For members that do not pass
  the sign test this fails (`closedTwoRay`).
- **A forest of polar conflicts** (`polar_frozenContraction`). Let each star have two site rays of
  opposite signs with one variable (`PolarConflict`), all payloads be variables, and every ray at
  the cut be linked. Then the frozen contraction is such too. The principal substitutions only
  rename variables. If a star of the contraction were not in conflict, colour each of its variables
  by the sign of its rays, and each variable of the component by the colour of its principal
  instance; each link joins rays of opposite signs with one colour, so it has a wrong end, and free
  rays are right. A forest has a star whose rays are all right (`exists_good_star`: a
  non-backtracking walk from wrong ray to right ray and on cannot go on), and it is not in conflict.
- The cut is the frozen cut at the address of `g` of `f` relocated there
  (`wiredCut_of_admissible_left`), a contraction of a forest (`cut_solvableForest`), with every ray
  at the cut linked (coverage of both sides); the converse is `signTest_of_polar`.

**The graded structure** (`SignTested`, `SignTestedAt d Θ`, `P_d(Θ)`): the sign-tested members of
`Θ` when `δ(Θ) = d`, and none otherwise. The degree is the sequent's.
- `signTestedAt_cut`: the cut maps `P_i × P_j` into `P_{i+j}`.
- `signTestedAt_zero_iff`: `P_0(Θ)` is the definable arrows up to erasing plain rays, for a nonempty
  apart placement with `δ(Θ) = 0`.
- `signTestedAt_nonneg` (`d ≥ 0`), `signTestedAt_definable` (a definable up to erasing is of degree
  `0`), `not_signTested_both` (for a formula `A`, not both `⊢ A` and `⊢ A^⊥` have sign-tested
  members).

**Witnesses** (`fusedStar_cut_wire`, `fusedStar_cut_fusedStar`): the fused star (`δ = 2`) cut with
the identity wire and with a fused star (relocated, with its first two formulas exchanged), over
sequents of defect `2` and `4`, which have no MIX-free derivation
(`fusedStar_cut_wire_no_derivation`). The first is not definable up to erasing
(`fusedStar_cut_wire_not_definable`). So a sign test only says that one pair of each star conflicts:
it does not pair all the leaves.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` only where the cut executes.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFrozenCut (wiredCut wiredCut_mem placedApart_of_snd_sublist)

/-! ## The defect -/

section Defect

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}

/-- **The defect of a placement**, `δ(Θ) = n − 2(k⊗ + 1)`: `0` is the zero-defect condition. -/
def defect (Θ : Placement) : Int := (placedLeaves Θ : Int) - 2 * ((placedTensors Θ : Int) + 1)

theorem defect_eq_zero_iff (Θ : Placement) :
    defect Θ = 0 ↔ 2 * (placedTensors Θ + 1) = placedLeaves Θ := by
  unfold defect
  omega

/-- **The additive defect law**: `δ(Γ, Δ) = δ(A, Γ) + δ(A^⊥, Δ)`, for all placements. -/
theorem defect_cut : defect (Γ ++ Δ) = defect ((A, w) :: Γ) + defect ((A.dual, v) :: Δ) := by
  unfold defect
  rw [placedLeaves_append, placedTensors_append, placedLeaves_cons, placedTensors_cons,
    placedLeaves_cons, placedTensors_cons]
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
  simp [defect, listDefect, placedLeaves, placedTensors, List.map_map, Function.comp_def]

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
      placedLeaves Θ := by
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

/-! ## A star with no bad ray, in a forest -/

section GoodStar

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **Pigeonhole**: a sequence of naturals with no repetition is not bounded. -/
theorem not_bounded_of_injective {N : Nat} (t : Nat → Nat) (hinj : ∀ i j, i < j → t i ≠ t j)
    (hb : ∀ i, t i < N) : False := by
  have hnd : ((List.range (N + 1)).map t).Nodup :=
    List.Pairwise.map t (fun a b (hab : a ≠ b) e => by
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact hinj a b h e
      · exact hinj b a h e.symm) List.nodup_range
  have := hnd.length_le_of_subset (l₂ := List.range N) fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hb i)
  simp at this
  omega

/-- **In a forest, some star reachable from `o` has no bad ray**, when a bad ray of a star reachable
from `o` is linked to a ray that is not bad. Otherwise, from a bad ray to a good one and on by
another bad ray, there would be a walk that never goes back, and a forest has none that long. -/
theorem exists_good_star {N : Nat} (hN : R.SupportBelow N) (hac : DependencyAcyclic R B)
    {o : Nat} (ho : (R o).isSome) (Bad : Nat × Nat → Prop)
    (hbad : ∀ a : Nat × Nat, R.LinkReach B o a.1 → Bad a → ∃ (x : Term σ) (c : Nat × Nat)
      (y : Term σ), R.rayRef a.1 a.2 = some x ∧ R.rayRef c.1 c.2 = some y ∧ Dual B x y ∧
        ¬ Bad c) :
    ∃ s, R.LinkReach B o s ∧ (R s).isSome ∧ ∀ p, ¬ Bad (s, p) := by
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ s, R.LinkReach B o s → (R s).isSome → ∃ p, Bad (s, p) := fun s hs hs' =>
    Classical.byContradiction fun h => hno ⟨s, hs, hs', fun p hp => h ⟨p, hp⟩⟩
  -- a traversal that arrives by a good ray at a star reachable from `o`
  let Good : DependencyDart R B → Prop := fun d => R.LinkReach B o d.head ∧ ¬ Bad d.headRef
  have out : ∀ a : Nat × Nat, R.LinkReach B o a.1 → Bad a →
      ∃ d : DependencyDart R B, d.tailRef = a ∧ Good d := fun a ha hb => by
    obtain ⟨x, c, y, hx, hy, hd, hc⟩ := hbad a ha hb
    obtain ⟨d, e₁, e₂⟩ := DependencyDart.exists_of_linked hx hy hd
    refine ⟨d, e₁, ?_, by rw [e₂]; exact hc⟩
    show R.LinkReach B o d.headRef.1
    rw [e₂]
    exact ha.tail (RawConstellation.linked_of_rayRef hx hy hd)
  have isSome_head : ∀ d : DependencyDart R B, (R d.head).isSome := fun d => by
    obtain ⟨v, w', hv, hw, -⟩ := d.linkedRefs
    exact RawConstellation.isSome_of_rayRef hw
  have isSome_tail : ∀ d : DependencyDart R B, (R d.tail).isSome := fun d => by
    obtain ⟨v, w', hv, hw, -⟩ := d.linkedRefs
    exact RawConstellation.isSome_of_rayRef hv
  have step : ∀ d : DependencyDart R B, Good d →
      ∃ d', Good d' ∧ d'.tail = d.head ∧ ¬ d.Reverses d' := fun d hd => by
    obtain ⟨p, hp⟩ := hno' d.head hd.1 (isSome_head d)
    obtain ⟨d', e, hd'⟩ := out (d.head, p) hd.1 hp
    refine ⟨d', hd', congrArg Prod.fst e, fun hr => hd.2 ?_⟩
    have h₁ := (DependencyDart.reverses_iff.mp hr).1
    rw [e] at h₁
    rw [← h₁]
    exact hp
  obtain ⟨p₀, hp₀⟩ := hno' o .refl ho
  obtain ⟨d₀, -, hd₀⟩ := out (o, p₀) .refl hp₀
  -- the walk
  let seq : Nat → {d : DependencyDart R B // Good d} := fun n => Nat.rec ⟨d₀, hd₀⟩
    (fun _ e => ⟨Classical.choose (step e.1 e.2), (Classical.choose_spec (step e.1 e.2)).1⟩) n
  have hseq : ∀ n, (seq (n + 1)).1.tail = (seq n).1.head ∧
      ¬ (seq n).1.Reverses (seq (n + 1)).1 := fun n =>
    (Classical.choose_spec (step (seq n).1 (seq n).2)).2
  have walk : ∀ k i, DependencyWalk (seq i).1 (seq (i + k)).1 := by
    intro k
    induction k with
    | zero => exact fun i => .single _
    | succ k ih =>
        intro i
        rw [show i + (k + 1) = (i + 1) + k by omega]
        exact .cons (hseq i).1 (hseq i).2 (ih (i + 1))
  -- the stars it leaves are all different
  refine not_bounded_of_injective (N := N) (fun n => (seq n).1.tail) (fun i j hij e => ?_)
    fun n => hN _ (isSome_tail _)
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  have h₁ := hac _ _ (walk k i)
  have h₂ : (seq (i + k + 1)).1.tail = (seq (i + k)).1.head := (hseq (i + k)).1
  exact h₁ (h₂ ▸ e).symm

end GoodStar

/-! ## Variable payloads and polar conflicts -/

section Polar

open ProbeFormulaAssociativity (placed_unifiable_of_literalAt placed_unifiable_index_negAtom
  eq_address_of_literalAt)

variable {Θ : Placement} {Φ Ψ : RawConstellation signature}

/-- **Every site ray has a variable for payload.** -/
def VarPayloads (Φ : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
    Φ.rayRef k p = some (siteRay b ℓ t) → ∃ z, t = .var z

/-- **Every star has two site rays of opposite signs with one variable for payload.** -/
def PolarConflict (Φ : RawConstellation signature) : Prop :=
  ∀ k, (Φ k).isSome → ∃ (p p' : Nat) (b : Bool) (ℓ ℓ' : StableSite) (z : Nat),
    Φ.rayRef k p = some (siteRay b ℓ (.var z)) ∧ Φ.rayRef k p' = some (siteRay (!b) ℓ' (.var z))

/-- **The payloads of a member that passes the sign test are variables.** The test makes each a
variable or the constant of its colour; the constant unifies neither with `i·Y`, which the tests
of `Xᵢ` put at a positive leaf (`placed_unifiable_of_literalAt`), nor with what a negative leaf of
`Xᵢ^⊥` admits (`placed_unifiable_index_negAtom`). -/
theorem varPayloads_of_signTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) : VarPayloads Φ := by
  intro k p b ℓ t hr
  have ha := isAdmissibleArrow_of_signTest hΘ h hT
  obtain ⟨rfl, C, hC, hℓ⟩ := sign_of_admissible hΘ ha hr
  rcases var_or_eq_of_unifiable (((orthogonal_placedTest_iff hΘ ha).mp hT).1 k p ℓ t hr) with
    hz | rfl
  · exact hz
  · exfalso
    obtain ⟨L, v, hl⟩ := exists_literalAt C.1 C.2 ℓ hℓ
    have hs := placedSign_eq_literalSign hΘ ⟨C, hC, _, hl⟩
    rcases atom_or_negAtom_of_literalAt hl with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hℓv := eq_address_of_literalAt hl
      exact not_unifiable_index_branchTerm i _ (placed_unifiable_of_literalAt hΘ h hC hl
        (plainTerm_indexX i) (show tests (.atom i) v (oneRay false ℓ (dot (indexTerm i) X)) by
          rw [hℓv]; exact oneRay_test (plainTerm_indexX i) ⟨Term.var, Term.var, rfl⟩) hr)
    · exact not_unifiable_index_branchTerm i _
        (placed_unifiable_index_negAtom hΘ h hC hl (by rw [hs] at hr; exact hr))

/-- **Each star of a member that passes the sign test is a polar conflict.** -/
theorem polarConflict_of_signTest (hΘ : PlacedApart Θ) (h : placed Θ Φ)
    (hT : Orthogonal (placedSites Θ) (signTest Θ) Φ) : PolarConflict Φ := fun k hk => by
  have ha := isAdmissibleArrow_of_signTest hΘ h hT
  obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hc⟩ := ((orthogonal_placedTest_iff hΘ ha).mp hT).2 k hk
  exact ⟨p, p', _, ℓ, ℓ', x, hr, by rw [← signColour_ne hc]; exact hr'⟩

/-- **And conversely**: an admissible arrow with variable payloads, each of whose stars is a polar
conflict, passes the sign test. -/
theorem signTest_of_polar (hΘ : PlacedApart Θ) (h : IsAdmissibleArrow Θ Φ) (hv : VarPayloads Φ)
    (hp : PolarConflict Φ) : Orthogonal (placedSites Θ) (signTest Θ) Φ := by
  refine (orthogonal_placedTest_iff hΘ h).mpr ⟨fun k p ℓ t hr => ?_, fun k hk => ?_⟩
  · obtain ⟨z, rfl⟩ := hv hr
    exact (unifiable_var z _).symm
  · obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := hp k hk
    obtain ⟨e₀, -⟩ := sign_of_admissible hΘ h hr
    obtain ⟨e₁, -⟩ := sign_of_admissible hΘ h hr'
    refine ⟨p, p', ℓ, ℓ', z, by rw [← e₀]; exact hr, by rw [← e₁]; exact hr', fun e => ?_⟩
    unfold signColour at e
    rw [← e₀, ← e₁] at e
    cases b <;> simp at e

theorem varPayloads_relocate (ρ : SiteRelocation) {L : StableSite → Prop} (hl : Located L Φ)
    (hv : VarPayloads Φ) : VarPayloads (ρ.relocate Φ) := by
  intro k p b ℓ t hr
  rw [show (ρ.relocate Φ).rayRef k p = (Φ.rayRef k p).map ρ.ray from
    TreeExecution.rayRef_mapRays _ _ _ _] at hr
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hr
  rcases hl k p x hx with ⟨b₀, ℓ₀, t₀, -, -, rfl⟩ | hpl
  · rw [relocate_siteRay] at e
    obtain ⟨-, -, rfl⟩ := siteRay_inj e
    exact hv hx
  · exact absurd (e ▸ (plainTerm_ray_iff ρ x).mpr hpl) siteRay_not_plain

theorem polarConflict_relocate (ρ : SiteRelocation) (hp : PolarConflict Φ) :
    PolarConflict (ρ.relocate Φ) := fun k hk => by
  have hk' : (Φ k).isSome := (TreeExecution.isSome_mapRays _ _ k).symm.trans hk
  obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := hp k hk'
  have ray : ∀ q x, Φ.rayRef k q = some x → (ρ.relocate Φ).rayRef k q = some (ρ.ray x) :=
    fun q x hx => by rw [TreeExecution.rayRef_mapRays, hx]; rfl
  exact ⟨p, p', b, ρ.map ℓ, ρ.map ℓ', z, (ray _ _ hr).trans (by rw [relocate_siteRay]),
    (ray _ _ hr').trans (by rw [relocate_siteRay])⟩

theorem varPayloads_disjointUnion (h₁ : VarPayloads Φ) (h₂ : VarPayloads Ψ) :
    VarPayloads (Φ.disjointUnion Ψ) := by
  intro k p b ℓ t hr
  rw [RawConstellation.rayRef_disjointUnion] at hr
  split at hr
  · exact h₁ hr
  · exact h₂ hr

theorem polarConflict_disjointUnion (h₁ : PolarConflict Φ) (h₂ : PolarConflict Ψ) :
    PolarConflict (Φ.disjointUnion Ψ) := fun k hk => by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [RawConstellation.disjointUnion_even] at hk
    obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := h₁ m hk
    exact ⟨p, p', b, ℓ, ℓ', z, ProofStructure.rayRef_even hr, ProofStructure.rayRef_even hr'⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [RawConstellation.disjointUnion_odd] at hk
    obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := h₂ m hk
    exact ⟨p, p', b, ℓ, ℓ', z, rayRef_odd hr, rayRef_odd hr'⟩

end Polar

/-! ## The frozen contraction of polar conflicts -/

section Core

open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freezeRay
  freezeRay_of_not hasSelectedColour_siteRay classOf classOf_eq_iff
  contracted_one_star_per_component)
open LocalisedStellar.FrozenCutStages (theta theta_solves theta_factor theta_plain
  contracted_ray_origin contracted_ray_of_free)
open LocalisedStellar.FrozenCutCoherence (frozenContraction)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L S : StableSite → Prop} {N : Nat}

/-- **The colour of a sign**: `l` for `+`, `r` for `−`. -/
def signTerm (b : Bool) : Term signature := if b then branchTerm .left else branchTerm .right

theorem signTerm_ne (b : Bool) : signTerm b ≠ signTerm (!b) := fun e => by
  cases b
  · exact absurd (branchTerm_injective (show branchTerm .right = branchTerm .left from e))
      (by decide)
  · exact absurd (branchTerm_injective (show branchTerm .left = branchTerm .right from e))
      (by decide)

theorem frozenContraction_rayRef (k p : Nat) :
    (frozenContraction hMGU L R).rayRef k p =
      ((contracted hMGU R (siteColours L)).rayRef k p).map (freezeRay L) :=
  TreeExecution.rayRef_mapRays _ _ _ _

/-- **The frozen contraction of a forest of polar conflicts is one**, with variable payloads, when
every ray at `L` is linked. Suppose a star of the contraction, the contraction of the component of
`o`, were not in conflict: colour each of its variables by the sign of its rays, and each variable
of the component by the colour of its principal instance. Each link joins two rays of opposite
signs with one colour, so at most one end has the colour of its sign; the free rays have it. A
forest has a star whose rays all have it (`exists_good_star`), and that star is not in conflict. -/
theorem polar_frozenContraction (H : SolvableForest R (siteColours L) N) (hloc : Located S R)
    (hv : VarPayloads R) (hp : PolarConflict R)
    (hlink : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      R.rayRef k p = some (siteRay b ℓ t) → L ℓ →
        ∃ (c : Nat × Nat) (y : Term signature), R.rayRef c.1 c.2 = some y ∧
          Dual (siteColours L) (siteRay b ℓ t) y) :
    VarPayloads (frozenContraction hMGU L R) ∧ PolarConflict (frozenContraction hMGU L R) := by
  -- two linked rays: one site, opposite signs, variables
  have pair : ∀ {k p k' p' : Nat} {x y : Term signature}, R.rayRef k p = some x →
      R.rayRef k' p' = some y → Dual (siteColours L) x y →
        ∃ b ℓ z z', x = siteRay b ℓ (.var z) ∧ y = siteRay (!b) ℓ (.var z') := by
    intro k p k' p' x y hx hy hd
    obtain ⟨b, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_located (hloc _ _ _ hx) (hloc _ _ _ hy)
      (Dual.mono (TreeExecution.siteColours_le _) hd)
    obtain ⟨z, rfl⟩ := hv hx
    obtain ⟨z', rfl⟩ := hv hy
    exact ⟨b, ℓ, z, z', rfl, rfl⟩
  -- the principal substitutions only rename variables
  have tvar : ∀ i z, ∃ y, theta hMGU H i z = .var y := by
    intro i z
    by_cases hi : (R i).isSome
    · have hκ : R.LinksSolvedBySubstitutions (siteColours L) fun _ _ => Term.var 0 := by
        intro i j s s' hd
        obtain ⟨b, ℓ, z, z', hx, hy⟩ := pair s.rayRef_eq s'.rayRef_eq hd
        rw [hx, hy, subst_underlying_siteRay _ _ _ (.var z),
          subst_underlying_siteRay _ _ _ (.var z')]
        rfl
      obtain ⟨τ, hτ⟩ := theta_factor hMGU H hκ ⟨i, hi⟩
      have e := hτ ⟨i, hi⟩ rfl z
      generalize theta hMGU H i z = u at e ⊢
      cases u with
      | var y => exact ⟨y, rfl⟩
      | app f args => exact absurd e (by simp [Term.subst])
    · exact ⟨z, by simp [theta, hi]⟩
  constructor
  · -- variable payloads
    intro k p b ℓ t hr
    rw [frozenContraction_rayRef] at hr
    obtain ⟨y₀, hy₀, e⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨d, q, x, -, -, hx, rfl, hfree⟩ := contracted_ray_origin hMGU H hy₀
    rcases hloc _ _ _ hx with ⟨b₀, ℓ₀, t₀, -, -, rfl⟩ | hpl
    · obtain ⟨z, rfl⟩ := hv hx
      obtain ⟨y, hy⟩ := tvar (TreeExecution.portRef d q).1 z
      have hL : ¬ L ℓ₀ := fun hL => by
        obtain ⟨c, y', hc, hd⟩ := hlink hx hL
        exact hfree c y' hc hd
      have e₁ : freezeRay L (Term.subst (theta hMGU H (TreeExecution.portRef d q).1)
          (siteRay b₀ ℓ₀ (.var z))) = siteRay b₀ ℓ₀ (.var y) := by
        show freezeRay L (siteRay b₀ ℓ₀ (theta hMGU H _ z)) = _
        rw [hy, freezeRay_of_not fun h => hL ((hasSelectedColour_siteRay (.var y)).mp h)]
      rw [e₁] at e
      obtain ⟨-, -, rfl⟩ := siteRay_inj e
      exact ⟨y, rfl⟩
    · have hpl' : PlainTerm (Term.subst (theta hMGU H (TreeExecution.portRef d q).1) x) :=
        PlainTerm.subst_closed hpl _ (theta_plain hMGU H _)
      rw [freezeRay_of_not hpl'.not_hasSelectedColour] at e
      exact absurd (e ▸ hpl') siteRay_not_plain
  · -- polar conflicts
    classical
    intro k hk
    have hk' : (contracted hMGU R (siteColours L) k).isSome :=
      (TreeExecution.isSome_mapRays _ _ k).symm.trans hk
    obtain ⟨o, ho⟩ := (contracted_one_star_per_component hMGU H).1 ⟨k, hk'⟩
    have hko : (classOf H o).val.val.natCode = k := congrArg Subtype.val ho
    refine Classical.byContradiction fun hno => ?_
    have hno' : ∀ {p p' : Nat} {b : Bool} {ℓ ℓ' : StableSite} {z : Nat},
        (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ (.var z)) →
          (frozenContraction hMGU L R).rayRef k p' = some (siteRay (!b) ℓ' (.var z)) → False :=
      fun hr hr' => hno ⟨_, _, _, _, _, _, hr, hr'⟩
    -- the colour of each variable of the star, by the sign of its rays
    obtain ⟨μ, hμdef⟩ : ∃ μ : Nat → Term signature, ∀ y, μ y =
        if h : ∃ p b ℓ, (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ (.var y))
        then signTerm (Classical.choose (Classical.choose_spec h)) else signTerm true :=
      ⟨_, fun _ => rfl⟩
    have hμ : ∀ {p : Nat} {b : Bool} {ℓ : StableSite} {y : Nat},
        (frozenContraction hMGU L R).rayRef k p = some (siteRay b ℓ (.var y)) →
          μ y = signTerm b := by
      intro p b ℓ y hr
      have h : ∃ p b ℓ, (frozenContraction hMGU L R).rayRef k p =
          some (siteRay b ℓ (.var y)) := ⟨p, b, ℓ, hr⟩
      rw [hμdef, dite_eq_left h]
      obtain ⟨ℓ₀, hr₀⟩ := Classical.choose_spec (Classical.choose_spec h)
      by_cases e : Classical.choose (Classical.choose_spec h) = b
      · rw [e]
      · refine (hno' hr₀ (p' := p) (ℓ' := ℓ) ?_).elim
        rw [← Bool.eq_not.mpr (Ne.symm e)]
        exact hr
    have hμval : ∀ y, μ y = signTerm true ∨ μ y = signTerm false := fun y => by
      rw [hμdef]
      by_cases h : ∃ p b ℓ, (frozenContraction hMGU L R).rayRef k p =
          some (siteRay b ℓ (.var y))
      · rw [dite_eq_left h]
        generalize Classical.choose (Classical.choose_spec h) = b
        cases b
        · exact .inr rfl
        · exact .inl rfl
      · rw [dite_eq_right h]
        exact .inl rfl
    -- the colour of each variable of the component, by its principal instance
    let κ : Nat → Nat → Term signature := fun i z => Term.subst μ (theta hMGU H i z)
    have hval : ∀ i z, κ i z = signTerm true ∨ κ i z = signTerm false := fun i z => by
      obtain ⟨y, hy⟩ := tvar i z
      show Term.subst μ (theta hMGU H i z) = _ ∨ Term.subst μ (theta hMGU H i z) = _
      rw [hy]
      exact hμval y
    have hlinkeq : ∀ {k₁ p₁ k₂ p₂ : Nat} {b : Bool} {ℓ : StableSite} {z z' : Nat},
        R.rayRef k₁ p₁ = some (siteRay b ℓ (.var z)) →
          R.rayRef k₂ p₂ = some (siteRay (!b) ℓ (.var z')) →
            Dual (siteColours L) (siteRay b ℓ (.var z)) (siteRay (!b) ℓ (.var z')) →
              κ k₁ z = κ k₂ z' := by
      intro k₁ p₁ k₂ p₂ b ℓ z z' h₁ h₂ hd
      have e := theta_solves hMGU H (a := (k₁, p₁)) (b := (k₂, p₂)) h₁ h₂ hd
      exact congrArg (Term.subst μ)
        (subst_underlying_siteRay_inj (PlainTerm.var z) (PlainTerm.var z') e)
    -- a ray is bad when its variable does not have the colour of its sign
    let Bad : Nat × Nat → Prop := fun a => ∃ (b : Bool) (ℓ : StableSite) (z : Nat),
      R.rayRef a.1 a.2 = some (siteRay b ℓ (.var z)) ∧ κ a.1 z ≠ signTerm b
    have hbad : ∀ a : Nat × Nat, R.LinkReach (siteColours L) o.val a.1 → Bad a →
        ∃ (x : Term signature) (c : Nat × Nat) (y : Term signature), R.rayRef a.1 a.2 = some x ∧
          R.rayRef c.1 c.2 = some y ∧ Dual (siteColours L) x y ∧ ¬ Bad c := by
      rintro a ha ⟨b, ℓ, z, hx, hκ⟩
      by_cases hpart : ∃ (c : Nat × Nat) (y : Term signature), R.rayRef c.1 c.2 = some y ∧
          Dual (siteColours L) (siteRay b ℓ (.var z)) y
      · obtain ⟨c, y, hy, hd⟩ := hpart
        obtain ⟨b₁, ℓ₁, z₁, z', e₁, rfl⟩ := pair hx hy hd
        obtain ⟨rfl, rfl, e₃⟩ := siteRay_inj e₁
        cases e₃
        refine ⟨_, c, _, hx, hy, hd, ?_⟩
        rintro ⟨b₂, ℓ₂, z₂, hy₂, hκ₂⟩
        rw [hy] at hy₂
        obtain ⟨rfl, rfl, e₂⟩ := siteRay_inj (Option.some.inj hy₂)
        cases e₂
        have heq := hlinkeq hx hy hd
        rcases hval a.1 z with h | h
        · cases b
          · exact hκ₂ (heq.symm.trans h)
          · exact hκ h
        · cases b
          · exact hκ h
          · exact hκ₂ (heq.symm.trans h)
      · exfalso
        have hfree : ∀ (c : Nat × Nat) (y : Term signature), R.rayRef c.1 c.2 = some y →
            ¬ Dual (siteColours L) (siteRay b ℓ (.var z)) y := fun c y hy hd => hpart ⟨c, y, hy, hd⟩
        obtain ⟨d, q, -, hd, hray⟩ := contracted_ray_of_free hMGU H hx hfree
        have hcl : d = classOf H o := hd.trans ((classOf_eq_iff H o ⟨a.1, _⟩).mpr ha).symm
        have hL : ¬ L ℓ := fun hL => by
          obtain ⟨c, y, hy, hd⟩ := hlink hx hL
          exact hpart ⟨c, y, hy, hd⟩
        obtain ⟨y, hy⟩ := tvar a.1 z
        have h₁ : (contracted hMGU R (siteColours L)).rayRef k q.val =
            some (Term.subst (theta hMGU H a.1) (siteRay b ℓ (.var z))) := by
          rw [← hko, ← hcl]
          exact hray
        have hΨ : (frozenContraction hMGU L R).rayRef k q.val = some (siteRay b ℓ (.var y)) := by
          rw [frozenContraction_rayRef, h₁]
          show some (freezeRay L (siteRay b ℓ (theta hMGU H a.1 z))) = _
          rw [hy, freezeRay_of_not fun h => hL ((hasSelectedColour_siteRay (.var y)).mp h)]
        apply hκ
        show Term.subst μ (theta hMGU H a.1 z) = _
        rw [hy]
        exact hμ hΨ
    obtain ⟨s, -, hsome, hgood⟩ := exists_good_star H.support H.acyclic o.property Bad hbad
    obtain ⟨p, p', b, ℓ, ℓ', z, hr, hr'⟩ := hp s hsome
    have g₁ : κ s z = signTerm b :=
      Classical.byContradiction fun h => hgood p ⟨b, ℓ, z, hr, h⟩
    have g₂ : κ s z = signTerm (!b) :=
      Classical.byContradiction fun h => hgood p' ⟨!b, ℓ', z, hr', h⟩
    exact signTerm_ne b (g₁.symm.trans g₂)

end Core

/-! ## Closure under cut, with no count -/

section Closure

open LocalisedStellar.TreeExecution (siteColours hasSelectedColour_siteRay)
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.FrozenCutRelocation (Moves PlainSiteEquivalent)
open ProbeFrozenCut (exists_moves wiredCut_of_admissible_left cut_solvableForest
  admissibleAt_iff_leafSign)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **Closure under cut, with no count.** For members `f` of `⊢ A, Γ` and `g` of `⊢ A^⊥, Δ` that
pass their sign tests, the wired cut is a member of `⊢ Γ, Δ` that passes its sign test. The wired
cut is the frozen cut at the address of `g` of `f` relocated there (`wiredCut_of_admissible_left`),
a contraction of a forest (`cut_solvableForest`). Both have variable payloads
(`varPayloads_of_signTest`) and polar conflicts (`polarConflict_of_signTest`), and every ray at the
cut is linked (coverage); so the contraction has variable payloads and polar conflicts
(`polar_frozenContraction`), which is the sign test of an admissible arrow (`signTest_of_polar`). -/
theorem wiredCut_signTest_general (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    (hTf : Orthogonal (placedSites ((A, w) :: Γ)) (signTest ((A, w) :: Γ)) f)
    (hTg : Orthogonal (placedSites ((A.dual, v) :: Δ)) (signTest ((A.dual, v) :: Δ)) g) :
    placed (Γ ++ Δ) (wiredCut hMGU A w v f g) ∧
      Orthogonal (placedSites (Γ ++ Δ)) (signTest (Γ ++ Δ)) (wiredCut hMGU A w v f g) := by
  refine ⟨wiredCut_mem hMGU hap hf hg, ?_⟩
  have hΘf := placedApart_cutLeft hap
  have hΘg := placedApart_cutRight hap
  have af := isAdmissibleArrow_of_signTest hΘf hf hTf
  have ag := isAdmissibleArrow_of_signTest hΘg hg hTg
  -- `f` relocated to the address `v`
  have hap₁ : PlacedApart ((A, w) :: (A, v) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (List.sublist_append_left Γ Δ)))
  have hΘv : PlacedApart ((A, v) :: Γ) := hap₁.tail
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := (A, w) :: Γ) (Θ' := (A, v) :: Γ) rfl hΘf hΘv
  obtain ⟨e⟩ := wiredCut_of_admissible_left hMGU hap₁ hf
    (af.admissible (A, w) List.mem_cons_self) hρ g
  have af' : IsAdmissibleArrow ((A, v) :: Γ) (ρ.relocate f) := af.relocate hρ
  have vf : VarPayloads (ρ.relocate f) :=
    varPayloads_relocate ρ hf.1.2 (varPayloads_of_signTest hΘf hf hTf)
  have vg : VarPayloads g := varPayloads_of_signTest hΘg hg hTg
  -- the two, beside each other: a forest for the colours of the cut
  have hapΓΔ : PlacedApart (Γ ++ Δ) := hap.tail.tail
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hΘv hΘg hapΓΔ af'.arrow.mem hg
  have hloc := TreeExecution.Located.disjointUnion af'.arrow.mem.1.2 hg.1.2
  have hv : VarPayloads ((ρ.relocate f).disjointUnion g) := varPayloads_disjointUnion vf vg
  have hp : PolarConflict ((ρ.relocate f).disjointUnion g) := polarConflict_disjointUnion
    (polarConflict_relocate ρ (polarConflict_of_signTest hΘf hf hTf))
    (polarConflict_of_signTest hΘg hg hTg)
  -- every ray at the cut is linked
  have mkDual : ∀ {b : Bool} {ℓ : StableSite} {z z' : Nat}, formulaSites A v ℓ →
      Dual (siteColours (formulaSites A v)) (siteRay b ℓ (.var z)) (siteRay (!b) ℓ (.var z')) :=
    fun {b ℓ z z'} hℓ => by
      have hd : Dual selectStable (siteRay b ℓ (.var z)) (siteRay (!b) ℓ (.var z')) :=
        (dual_siteRay_iff (.var z) (.var z')).mpr
          ⟨(Bool.not_not b).symm, rfl, unifiable_var z _⟩
      exact ⟨(hasSelectedColour_siteRay (.var z)).mpr hℓ,
        (hasSelectedColour_siteRay (.var z')).mpr hℓ, hd.2.2⟩
  have hlink : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      ((ρ.relocate f).disjointUnion g).rayRef k p = some (siteRay b ℓ t) →
        formulaSites A v ℓ → ∃ (c : Nat × Nat) (y : Term signature),
          ((ρ.relocate f).disjointUnion g).rayRef c.1 c.2 = some y ∧
            Dual (siteColours (formulaSites A v)) (siteRay b ℓ t) y := by
    intro k p b ℓ t hx hℓ
    obtain ⟨z, rfl⟩ := hv hx
    have hℓ' : formulaSites A.dual v ℓ := by rw [formulaSites_dual]; exact hℓ
    have hsf : placedSign ((A, v) :: Γ) ℓ = leafSign A v ℓ :=
      placedSign_eq_leafSign hΘv (c := (A, v)) List.mem_cons_self hℓ
    have hsg : placedSign ((A.dual, v) :: Δ) ℓ = !leafSign A v ℓ :=
      (placedSign_eq_leafSign hΘg (c := (A.dual, v)) List.mem_cons_self hℓ').trans
        (leafSign_dual A v hℓ)
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · obtain ⟨rfl, -⟩ := sign_of_admissible hΘv af' hx
      obtain ⟨k', p', t', hy⟩ := ((admissibleAt_iff_leafSign.mp
        (ag.admissible (A.dual, v) List.mem_cons_self)) ℓ hℓ' _).mpr rfl
      obtain ⟨z', rfl⟩ := vg hy
      rw [show leafSign A.dual v ℓ = !placedSign ((A, v) :: Γ) ℓ by
        rw [leafSign_dual A v hℓ, hsf]] at hy
      exact ⟨(2 * k' + 1, p'), _, rayRef_odd hy, mkDual hℓ⟩
    · obtain ⟨rfl, -⟩ := sign_of_admissible hΘg ag hx
      obtain ⟨k', p', t', hy⟩ := ((admissibleAt_iff_leafSign.mp
        (af'.admissible (A, v) List.mem_cons_self)) ℓ hℓ _).mpr rfl
      obtain ⟨z', rfl⟩ := vf hy
      rw [show leafSign A v ℓ = !placedSign ((A.dual, v) :: Δ) ℓ by
        rw [hsg, Bool.not_not]] at hy
      exact ⟨(2 * k', p'), _, ProofStructure.rayRef_even hy, mkDual hℓ⟩
  obtain ⟨hv', hp'⟩ := polar_frozenContraction hMGU H hloc hv hp hlink
  -- the sign test of the frozen cut
  have e' : PlainSiteEquivalent (wiredCut hMGU A w v f g)
      (frozenCut hMGU (formulaSites A v) (ρ.relocate f) g) :=
    PlainSiteEquivalent.of_equivalent ⟨e⟩
  rw [orthogonal_sameErased_iff (SameErased.of_equivalent ⟨e⟩)]
  exact signTest_of_polar hapΓΔ ((IsAdmissibleArrow.congr e').mp (af.comp hMGU hap ag)) hv' hp'

end Closure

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
    wiredCut_signTest_general hMGU hap hf.2.1 hg.2.1 hf.2.2 hg.2.2⟩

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

open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (Moves apart_of_index)
open ProbeFrozenCut (exists_moves)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

theorem placedApart_of_indices {Θ : Placement} (h : (Θ.map fun c => c.2.1).Pairwise (· ≠ ·)) :
    PlacedApart Θ :=
  (List.pairwise_map.mp h).imp fun hne => apart_of_index hne

/-- The fused sequent without its first formula, at the roots `1`, `2` and `3`. -/
abbrev fusedTail (i j : Nat) : Placement :=
  [(.negAtom i, (1, [])), (.atom j, (2, [])), (.negAtom j, (3, []))]

theorem fusedStar_signTestedAt (i j : Nat) :
    SignTestedAt 2 ((.atom i, (0, [])) :: fusedTail i j) fusedStar :=
  ⟨rfl, (fusedStar_isAdmissibleArrow i j).arrow.mem, fusedStar_signTest i j⟩

/-- **Witness: the fused star cut with the identity wire** (`etaWires`, a definable arrow). Over
`⊢ Xᵢ^⊥, Xⱼ, Xⱼ^⊥, Xᵢ`, the cut is a sign-tested member of degree `2`. -/
theorem fusedStar_cut_wire (i j : Nat) :
    SignTestedAt 2 (fusedTail i j ++ [(.atom i, (5, []))])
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
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := Θf i j) (Θ' := Θ') rfl hΘ hΘ'
  have adm := ((fusedStar_isAdmissibleArrow i j).relocate hρ).perm
    (List.Perm.swap (.negAtom i, (4, [])) (.atom i, (5, []))
      [(.atom j, (6, [])), (.negAtom j, (7, []))])
  have hΘ'' : PlacedApart (fusedMoved i j) := placedApart_of_indices (by simp)
  have hl : Located (placedSites (Θf i j)) fusedStar :=
    (fusedStar_isAdmissibleArrow i j).arrow.mem.1.2
  have hT := fusedStar_signTest i j
  have hm := (fusedStar_isAdmissibleArrow i j).arrow.mem
  refine ⟨ρ.relocate fusedStar, rfl, adm.arrow.mem, signTest_of_polar hΘ'' adm ?_ ?_⟩
  · exact varPayloads_relocate ρ hl (varPayloads_of_signTest hΘ hm hT)
  · exact polarConflict_relocate ρ (polarConflict_of_signTest hΘ hm hT)

/-- **Witness: the fused star cut with a fused star.** Over `⊢ Xᵢ^⊥, Xⱼ, Xⱼ^⊥, Xᵢ, Xₖ, Xₖ^⊥`, the
cut is a sign-tested member of degree `4`. -/
theorem fusedStar_cut_fusedStar (i j k : Nat) :
    ∃ g, SignTestedAt 2 (fusedMoved i k) g ∧
      SignTestedAt 4 (fusedTail i j ++ [(.atom i, (5, [])), (.atom k, (6, [])),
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
    (fusedTail i j ++ [(.atom i, (5, []))])
    (wiredCut hMGU (.atom i) (0, []) (4, []) fusedStar (etaWires (.negAtom i) (4, []) (5, []))) :=
  fun hd => absurd (signTestedAt_definable (placedApart_of_indices (by simp)) (by simp)
    (fusedStar_cut_wire hMGU i j) hd) (by decide)

end Witnesses

end TranscendentalSyntax.MLL.ProbeMultiplicative
