import Experiments.CaseTyped.ChainExecutions
import Experiments.CaseTyped.Targets

/-!
# R_c⁺: the copy law's cuts execute into the members' universe

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `copyLawExecutions`
(`copyLawExecutions_holds`), which the plan puts before `copyLaw` and D4 (issuecomment-7284732686,
§3), so that the copy law cannot hold by vacuity (the review of #474, issuecomment-7288615250).

**What it proves.**
- `copyLawExecutions_holds` (G1.D4): with principal unifiers (`HMGU`), for an R_c-shaped `f` at
  `arrowPlacement a b` between generated types `A = κ a` and `B = κ b`, with a star, and the copy
  law's relocations `ρ₀` and `ρ₁`, each of the cuts `δ_B ∘ f`, `(f ⅋ f) ∘ δ_A` and `ε_B ∘ f` has an
  execution (`WiredCutExecution`, `IsExecution` under `D`), and every execution of each is in
  `MemberUniverse` at the location where `copyLaw` compares it: typed, with finite support. Every
  execution: for every choice of representatives and of principal solutions that `IsExecution`
  admits, not one chosen unifier (the review of #477, issuecomment-7290506708).
- *The stars of an R_c-shaped arrow* (`arrow_rays`, `arrow_input_exists`, `arrow_output_exists`,
  `arrow_ray_unique`, `arrow_guards_apart`, `arrow_typed`): each star of `f` is a branch of it
  (`isBranch_soloBranch`), so admissible-shaped: one `+` ray at the input, one `−` ray at the
  output, pads; and two stars are alternatives of the input's split, so their guards do not unify.
- *The cut unions, star by star* (`cutUnion_apply`, `cutUnion_rayRef`, `oneCut_rayRef_cases`,
  `copyCut_rayRef_cases`), *as site chains* (`oneCutChain` for `δ_B ∘ f` and `ε_B ∘ f`, with the
  hub `δ_B` or `ε_B`; `copyCutChain` for `(f ⅋ f) ∘ δ_A`), *sorted* (`oneCutSorted`,
  `copyCutSorted`), with classes *keyed by `f`'s stars* (`oneCut_keyedBy`, `copyCut_keyedBy`) and
  every star keying a solvable path (`oneCut_choice`, `copyCut_choice`); hence
  `oneCut_executions` and `copyCut_executions`.

**What the definitions give, checked against the target's docstring.**
- *Executions use `D`, not `D_c`*: the cut unions' correct saturated `D`-diagrams are enumerated
  directly; `dEqualsDc` is not used.
- *The classes.* `δ_B ∘ f` and `ε_B ∘ f`: one class per star of `f`, the path `f_k — K — hub`.
  `(f ⅋ f) ∘ δ_A`: a saturated diagram is a path `f⁰_k — K — δ_A — K — f¹_k'` through one star of
  each copy, and a correct one unifies the two copies' input guards, renamed apart
  (`copyCut_guards_unify`). `RcShaped` does not include `Determinate`, but it includes the split
  shape: two stars of `f` both hold a `+` ray at the case-typed input, so they are alternatives of
  one split, whose guards are pairwise non-unifiable (B10; `arrow_guards_apart`, which names the
  clauses it uses). So `k = k'` (`copyCut_same_star`): one class per star of `f`, the same star in
  both copies, as the target's docstring says, and as VH computed for `(pred ⅋ pred) ∘ δ`
  ("4 saturated diagrams, 2 of them correct", VH report §1.2). Classes are by `IsoRel`
  (`SiteChain.isoRel_of_sameSlots`), not by trace shadows.
- *Nothing is frozen*: the free rays are `f`'s inputs and pads and the hub's outputs, at `i`,
  `(3, [l])` and `(3, [r])`, none a cut site. *The actualised payloads keep their sorts*: under
  every principal solution, by `SortOracle.principal_typing`; for `(f ⅋ f) ∘ δ_A` this is the real
  case, where two sorted guards of `A` are unified.

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence` at
934b2761, cited by the plan's labels (§0), and the #58 records by comment id: the composites
`δ_B∘f`, `(f⅋f)∘δ_A` and `ε_B∘f` (DT report ll. 55–58, and l. 273: "every saturated diagram is a
chain `f_k–K–δ`"; VDT record 7238091634); B21 (H report ll. 187–196, T3 ll. 257–289; VH report §1.2;
vh `wired_cut`, ll. 474–520; rc `wcut`, ll. 496–515); B22, the supplied `δ`, `ε` and `f ⅋ f`
(synthesis 7240184179 §4).

**What is not claimed.** `copyLaw`, D4 and `dEqualsDc`; nothing about the sequent interpretation
(`interpDualC`, `memberIffExhaustive`) is stated or used. That the executions are unique up to
presentation, or what their stars are beyond being typed: `copyLaw` compares them.

**Choices made here.**
- *The hubs as one list* (`hubStar`): `δ_B` and `ε_B` are `[+(2)(x), −ℓ(x), …]` with the outputs
  `[(3, [l]), (3, [r])]` and `[]` (`copyStar_eq_hub`, `discardStar_eq_hub`), so one proof covers
  both.
- *`(f ⅋ f) ∘ δ_A` by a profile*: its site rays by slot, site and sign (`copyCutProfile`), checked
  by `decide`, give the site chain's boundary conditions.

**Choice.** `Classical.choice` is used by `copyCutUnion` and what is stated about it (every
`copyCut_*` lemma, `copyCutChain` with its port lemmas, `copyCutSorted`) and by the `relocate_*`
lemmas, through the relocations' renaming of colours (`SiteRelocation.colourMap`, by
`Exists.choose`) in `parTwice`; and by `oneCut_executions`, `copyCut_executions` and
`copyLawExecutions_holds`, also through `freezeRay` in the output stars and through
`supportBelow_of_keys`. The arrows' lemmas (`arrow_*`, `isBranch_soloBranch`), the cut unions'
decompositions off `parTwice` (`cutUnion_*`, `oneCut_rayRef_cases`, `wire_par_*`), the one-cut
site chain with its conditions (`oneCutChain`, `oneCutSorted`, `oneCut_keyedBy`, `oneCut_choice`)
and the copy cut's index functions with their `decide` lemmas (`copyCutSlot`, `copyCutSite*`,
`copyCutSgn`, `copyCutProfile*`, `copyCutPositions*`, `copyCutKey`) use none.

**Ledger** (plan §4). Scope: base. Generated here: G1.D4's `copyLawExecutions_holds`, given S0.*,
S1.syntax, S1.wire and L.hMGU. Support, proved: every other declaration here. Supplied here:
nothing.

**Imports.** `CaseTyped.ChainExecutions`, for the site chains, their executions and the typing
lemma, with `CaseTyped.Execution` and `CaseTyped.RelationalInvariance` in its closure;
`CaseTyped.Targets`, for the target `copyLawExecutions` and the sites `rootSite` and `leafSite`. No
foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The arrows' placement -/

section Placement

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}

theorem placedSites_arrow {ℓ : StableSite} :
    placedSites (arrowPlacement a b) ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  simp [placedSites, arrowPlacement, rootPlacement, formulaSites, addressSite, rootSite]

theorem placedSign_arrow_input : placedSign (arrowPlacement a b) (rootSite 0) = true := by
  simp [placedSign, arrowPlacement, rootPlacement, leafSign, isNegativeLeaf, rootSite]

theorem placedSign_arrow_output : placedSign (arrowPlacement a b) (rootSite 1) = false := by
  simp [placedSign, arrowPlacement, rootPlacement, leafSign, isNegativeLeaf, rootSite]

theorem inputSite_arrow_iff {ℓ : StableSite} :
    InputSite (arrowPlacement a b) ℓ ↔ ℓ = rootSite 0 := by
  constructor
  · rintro ⟨hs, hb⟩
    rcases placedSites_arrow.mp hs with rfl | rfl
    · rfl
    · rw [placedSign_arrow_output] at hb
      cases hb
  · rintro rfl
    exact ⟨placedSites_arrow.mpr (.inl rfl), placedSign_arrow_input⟩

theorem arrowLocation_sites {ℓ : StableSite} :
    (arrowLocation (S := S) κ a b).sites ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, addressSite, rootSite]

theorem arrowLocation_sortAt_input :
    (arrowLocation (S := S) κ a b).sortAt (rootSite 0) = κ a := by
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, rootSite]

theorem arrowLocation_sortAt_output :
    (arrowLocation (S := S) κ a b).sortAt (rootSite 1) = κ b := by
  simp [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation,
    Location.union, Location.empty, rootSite]

end Placement

/-! ## The stars of an R_c-shaped arrow -/

section ArrowStars

/-- **The branch of one star** (support; ledger S0.sequent): the star `k` of `Φ` alone. -/
def soloBranch (Φ : RawConstellation signature) (k : Nat) : RawConstellation signature :=
  fun j => if j = k then Φ j else none

theorem soloBranch_rayRef (Φ : RawConstellation signature) (k p : Nat) :
    (soloBranch Φ k).rayRef k p = Φ.rayRef k p := by
  unfold RawConstellation.rayRef soloBranch
  simp

theorem soloBranch_rayRef_ne (Φ : RawConstellation signature) {j k : Nat} (h : j ≠ k) (p : Nat) :
    (soloBranch Φ k).rayRef j p = none := by
  unfold RawConstellation.rayRef soloBranch
  simp [h]

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **Every star of an arrow holds a `+` ray at the input** (support; ledger S0.sequent), from one
input leaf per star. -/
theorem holdsPlusAt_input (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat}
    (hk : (f k).isSome = true) : HoldsPlusAt f k (rootSite 0) := by
  obtain ⟨p, ⟨ℓ, t, hℓ, ht⟩, -⟩ := hf.oneInput k _ (Option.some_get hk).symm
  obtain rfl := inputSite_arrow_iff.mp hℓ
  refine ⟨p.val, t, ?_⟩
  rw [rayRef_eq_rayAt (Option.some_get hk).symm, starRayAt_val, ht]

/-- **Two stars of an arrow are alternatives of its split at the input** (support; ledger S0.H3c):
the input is case-typed. -/
theorem isAlternative_input (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} (hk : (f k).isSome = true) (hk' : (f k').isSome = true) (hne : k' ≠ k) :
    IsAlternative (placedLocation κ (arrowPlacement a b)) f k (rootSite 0) :=
  ⟨⟨A, arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans hA⟩,
    holdsPlusAt_input hf hk, k', hne, holdsPlusAt_input hf hk'⟩

theorem isSome_of_holdsPlusAt {Φ : RawConstellation signature} {k : Nat} {d : StableSite}
    (h : HoldsPlusAt Φ k d) : (Φ k).isSome = true :=
  let ⟨_, _, hp⟩ := h
  RawConstellation.isSome_of_rayRef hp

/-- **One star of an arrow is a branch of it** (support; ledger S0.sequent): every other star is an
alternative of the split at the input, the only split. -/
theorem isBranch_soloBranch (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    IsBranch (placedLocation κ (arrowPlacement a b)) f (soloBranch f k) := by
  refine ⟨fun j => ?_, fun j hj => ?_, fun j d hj => ?_, fun j j' d hj hj' hb hb' => ?_⟩
  · by_cases h : j = k
    · exact .inl (by simp [soloBranch, h])
    · exact .inr (by simp [soloBranch, h])
  · by_cases h : j = k
    · simp [soloBranch, h]
    · cases hfj : f j with
      | none => simp [soloBranch, h]
      | some s =>
          exact absurd ⟨rootSite 0, isAlternative_input hA hf (by rw [hfj]; rfl) hk (Ne.symm h)⟩ hj
  · obtain ⟨-, hplus, j'', hne, hplus''⟩ := id hj
    have hfj := isSome_of_holdsPlusAt hplus
    have hfj'' := isSome_of_holdsPlusAt hplus''
    have hdi : d = rootSite 0 :=
      hf.splits.oneSplit j d (rootSite 0) hj (isAlternative_input hA hf hfj hfj'' hne)
    subst hdi
    have hkalt : IsAlternative (placedLocation κ (arrowPlacement a b)) f k (rootSite 0) := by
      by_cases hjk : j = k
      · subst hjk
        exact isAlternative_input hA hf hfj hfj'' hne
      · exact isAlternative_input hA hf hk hfj hjk
    exact ⟨k, hkalt, by simp [soloBranch]⟩
  · have key : ∀ m, IsAlternative (placedLocation κ (arrowPlacement a b)) f m d →
        soloBranch f k m = f m → m = k := fun m hm hbm => by
      refine Decidable.byContradiction fun hmk => ?_
      have hs := isSome_of_holdsPlusAt hm.2.1
      simp only [soloBranch, hmk, ite_false] at hbm
      rw [← hbm] at hs
      cases hs
    rw [key j hj hb, key j' hj' hb']

/-- **One star of an arrow is admissible-shaped** (support; ledger S0.sequent). -/
theorem admissibleShaped_soloBranch (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    LocalisedStellar.AdmissibleShaped (arrowPlacement a b) (soloBranch f k) :=
  hf.branches _ (isBranch_soloBranch hA hf hk)

/-- **The rays of an arrow** (support; ledger S0.sequent): a `+` ray at the input, a `−` ray at the
output, or a plain ray (a pad). -/
theorem arrow_rays (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) {k p : Nat}
    {x : Term signature} (h : f.rayRef k p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hadm := admissibleShaped_soloBranch hA hf hk
  have h' : (soloBranch f k).rayRef k p = some x := by rw [soloBranch_rayRef]; exact h
  rcases hadm.located k p x h' with ⟨b', ℓ, t, hℓ, ht, rfl⟩ | hp
  · have hsign := hadm.sign h'
    rcases placedSites_arrow.mp hℓ with rfl | rfl
    · rw [placedSign_arrow_input] at hsign
      subst hsign
      exact .inl ⟨t, rfl, ht⟩
    · rw [placedSign_arrow_output] at hsign
      subst hsign
      exact .inr (.inl ⟨t, rfl, ht⟩)
  · exact .inr (.inr hp)

/-- **An arrow's star has a `+` ray at the input** (support; ledger S0.sequent). -/
theorem arrow_input_exists (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
  obtain ⟨k', p, t, h⟩ := (admissibleShaped_soloBranch hA hf hk).cover (rootSite 0)
    (placedSites_arrow.mpr (.inl rfl))
  rw [placedSign_arrow_input] at h
  by_cases hkk : k' = k
  · subst hkk
    rw [soloBranch_rayRef] at h
    exact ⟨p, t, h⟩
  · rw [soloBranch_rayRef_ne f hkk] at h
    cases h

/-- **An arrow's star has a `−` ray at the output** (support; ledger S0.sequent). -/
theorem arrow_output_exists (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} (hk : (f k).isSome = true) :
    ∃ p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
  obtain ⟨k', p, t, h⟩ := (admissibleShaped_soloBranch hA hf hk).cover (rootSite 1)
    (placedSites_arrow.mpr (.inr rfl))
  rw [placedSign_arrow_output] at h
  by_cases hkk : k' = k
  · subst hkk
    rw [soloBranch_rayRef] at h
    exact ⟨p, t, h⟩
  · rw [soloBranch_rayRef_ne f hkk] at h
    cases h

/-- **An arrow's star has one ray of each sign at each of its sites** (support; ledger
S0.sequent). -/
theorem arrow_ray_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p p' : Nat} {bb : Bool} {ℓ : StableSite} {t t' : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (h' : f.rayRef k p' = some (LocalisedStellar.siteRay bb ℓ t')) : p = p' := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hadm := admissibleShaped_soloBranch hA hf hk
  rw [← soloBranch_rayRef f k p] at h
  rw [← soloBranch_rayRef f k p'] at h'
  have hs := hadm.sign h
  subst hs
  exact (Prod.mk.inj (hadm.uniq.eq h h')).2

/-- **Two stars of an arrow have non-unifiable input guards** (support; ledger S0.H3c): they are
alternatives of the input's split, which is well-shaped. Exactly these clauses are used:
`RcShaped.oneInput` (`OneInputPerStar`: each star holds a `+` ray at an input site, and `(0, [])`
is the arrows' only input site, `inputSite_arrow_iff`, since `placedSign` is `−` at `B`'s leaf);
`κ a = some A` (the input site is case-typed, `Location.IsCaseTyped`), so both stars are
alternatives of its split (`IsAlternative`: case-typed, a `+` ray there, another holder); and
`RcShaped.splits`'s field `SplitsWellShaped.disjoint` (B10: the guards of two alternatives of one
split do not unify, renamed apart, `LocalisedStellar.Unifiable`). `Determinate` is not used, and
is not part of `RcShaped`. -/
theorem arrow_guards_apart (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' p p' : Nat} {π π' : Term signature} (hne : k ≠ k')
    (h : f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : f.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) :
    ¬ LocalisedStellar.Unifiable π π' := by
  have hk := RawConstellation.isSome_of_rayRef h
  have hk' := RawConstellation.isSome_of_rayRef h'
  exact hf.splits.disjoint k k' (rootSite 0) (isAlternative_input hA hf hk hk' (Ne.symm hne))
    (isAlternative_input hA hf hk' hk hne) hne p p' π π' h h'

/-- **The rays of an arrow's star are typed under one context** (support; ledger S0.universe). -/
theorem arrow_typed (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat}
    (hk : (f k).isSome = true) : ∃ Γ : SortCtx S, ∀ p x, f.rayRef k p = some x →
      RayTyped S (arrowLocation κ a b) Γ x := by
  obtain ⟨Γ, hΓ⟩ := hf.typed k _ (Option.some_get hk).symm
  refine ⟨Γ, fun p x hx => ?_⟩
  rw [rayRef_eq_rayAt (Option.some_get hk).symm] at hx
  unfold starRayAt at hx
  split at hx
  · cases hx
    exact hΓ _
  · cases hx

/-- **The payload of a site ray of an arrow, at its site's sort** (support; ledger S0.universe). -/
theorem arrow_payload_inT {Γ : SortCtx S} {bb : Bool} {ℓ : StableSite} {τ : CaseSort S.Base}
    {t : Term signature} (h : RayTyped S (arrowLocation κ a b) Γ (LocalisedStellar.siteRay bb ℓ t))
    (hτ : (arrowLocation κ a b).sortAt ℓ = some τ) : InT S Γ τ t := by
  rcases payload_of_rayTyped h with ⟨τ', hτ', ht⟩ | ⟨hn, -⟩
  · rw [hτ] at hτ'
    cases hτ'
    exact ht
  · rw [hτ] at hn
    cases hn

end ArrowStars

/-! ## Cut unions, star by star -/

section CutUnions

/-- **The stars of a cut union** (support; ledger S0.exec): `g`'s at the odd indices, `f`'s at the
multiples of four, the wires between. -/
theorem cutUnion_apply (A : Formula) (w w' : SequentVertex) (f g : RawConstellation signature)
    (k : Nat) : cutUnion A w w' f g k =
      if k % 2 = 1 then g (k / 2) else if k % 4 = 0 then f (k / 4)
        else ofPairs (LocalisedStellar.cutWirePairs A w w') (k / 4) := by
  unfold cutUnion RawConstellation.disjointUnion
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_right (show ¬ k % 2 = 0 by omega), ite_eq_left h₁]
  · rw [ite_eq_left (show k % 2 = 0 by omega), ite_eq_right h₁]
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left (show k / 2 % 2 = 0 by omega), ite_eq_left h₂,
        show k / 2 / 2 = k / 4 by omega]
    · rw [ite_eq_right (show ¬ k / 2 % 2 = 0 by omega), ite_eq_right h₂,
        show k / 2 / 2 = k / 4 by omega]

/-- **The rays of a cut union** (support; ledger S0.exec). -/
theorem cutUnion_rayRef (A : Formula) (w w' : SequentVertex) (f g : RawConstellation signature)
    (k p : Nat) : (cutUnion A w w' f g).rayRef k p =
      if k % 2 = 1 then g.rayRef (k / 2) p else if k % 4 = 0 then f.rayRef (k / 4) p
        else (ofPairs (LocalisedStellar.cutWirePairs A w w')).rayRef (k / 4) p := by
  unfold cutUnion
  rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_right (show ¬ k % 2 = 0 by omega), ite_eq_left h₁]
  · rw [ite_eq_left (show k % 2 = 0 by omega), ite_eq_right h₁]
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left (show k / 2 % 2 = 0 by omega), ite_eq_left h₂,
        show k / 2 / 2 = k / 4 by omega]
    · rw [ite_eq_right (show ¬ k / 2 % 2 = 0 by omega), ite_eq_right h₂,
        show k / 2 / 2 = k / 4 by omega]

/-- **The support of a cut union** (support; ledger S0.exec). -/
theorem cutUnion_supportBelow {A : Formula} {w w' : SequentVertex}
    {f g : RawConstellation signature} {N M K : Nat} (hf : f.SupportBelow N)
    (hg : g.SupportBelow M) (hK : (ofPairs (LocalisedStellar.cutWirePairs A w w')).SupportBelow K) :
    (cutUnion A w w' f g).SupportBelow (4 * N + 2 * M + 4 * K + 4) := by
  intro k hk
  rw [cutUnion_apply] at hk
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at hk
    have := hg _ hk
    omega
  · rw [ite_eq_right h₁] at hk
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at hk
      have := hf _ hk
      omega
    · rw [ite_eq_right h₂] at hk
      have := hK _ hk
      omega

/-- **The rays of one atom's wire** (support; ledger S1.wire): `[+w(X), −w'(X)]`. -/
theorem wire_negAtom_rayRef (b : Nat) (w w' : SequentVertex) {j p : Nat} {x : Term signature}
    (h : (ofPairs (LocalisedStellar.cutWirePairs (.negAtom b) w w')).rayRef j p = some x) :
    j = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (.address w) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (.address w') X)) := by
  have hl : pairEnds (LocalisedStellar.cutWirePairs (.negAtom b) w w') =
      [(true, .address w), (false, .address w')] := rfl
  rw [rayRef_ofPairs, hl] at h
  by_cases hp : p < 2
  · rw [ite_eq_left hp] at h
    have hj : j = 0 := by
      refine Decidable.byContradiction fun hj => ?_
      rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h
    subst hj
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, (Option.some.inj h).symm⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, (Option.some.inj h).symm⟩⟩
  · rw [ite_eq_right hp] at h
    cases h

theorem wire_negAtom_rayRef_zero (b : Nat) (w w' : SequentVertex) :
    (ofPairs (LocalisedStellar.cutWirePairs (.negAtom b) w w')).rayRef 0 0 =
      some (LocalisedStellar.siteRay true (.address w) X) := by
  rw [rayRef_ofPairs]
  rfl

theorem wire_negAtom_rayRef_one (b : Nat) (w w' : SequentVertex) :
    (ofPairs (LocalisedStellar.cutWirePairs (.negAtom b) w w')).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (.address w') X) := by
  rw [rayRef_ofPairs]
  rfl

theorem wire_negAtom_isSome (b : Nat) (w w' : SequentVertex) {j : Nat}
    (h : ((ofPairs (LocalisedStellar.cutWirePairs (.negAtom b) w w')) j).isSome = true) :
    j = 0 := by
  cases j with
  | zero => rfl
  | succ j => simp [ofPairs, RawConstellation.ofList, LocalisedStellar.cutWirePairs] at h

end CutUnions

/-! ## The one-cut composites `δ_B ∘ f` and `ε_B ∘ f` -/

section OneCut

/-- **The hub of a one-cut composite** (support; ledger S1.syntax): `[+(2)(x), −ℓ₁(x), …]`, the
copy `δ_B` for two output sites and the discard `ε_B` for none. -/
def hubStar (outs : List StableSite) : RawStar signature :=
  listStar (LocalisedStellar.siteRay true (rootSite 2) X ::
    outs.map fun ℓ => LocalisedStellar.siteRay false ℓ X)

theorem copyStar_eq_hub (o₀ o₁ : StableSite) :
    copyStar (rootSite 2) o₀ o₁ = RawConstellation.ofList [hubStar [o₀, o₁]] := rfl

theorem discardStar_eq_hub : discardStar (rootSite 2) = RawConstellation.ofList [hubStar []] := by
  show RawConstellation.ofList [unaryStar (LocalisedStellar.siteRay true (rootSite 2) X)] = _
  congr 2
  show (⟨1, fun _ => LocalisedStellar.siteRay true (rootSite 2) X⟩ : RawStar signature) =
    ⟨1, fun i => [LocalisedStellar.siteRay true (rootSite 2) X][i]⟩
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl

/-- **The cut union of a one-cut composite** (support; ledger S0.exec): `f ⊎ K ⊎ hub`, cut at `B`,
`(1, [])` against `(2, [])`. -/
def oneCutUnion (b : Nat) (f : RawConstellation signature) (outs : List StableSite) :
    RawConstellation signature :=
  cutUnion (.negAtom b) (1, []) (2, []) f (RawConstellation.ofList [hubStar outs])

variable {b : Nat} {f : RawConstellation signature} {outs : List StableSite}

theorem oneCut_rayRef_cases {k p : Nat} {x : Term signature}
    (h : (oneCutUnion b f outs).rayRef k p = some x) :
    (k % 4 = 0 ∧ f.rayRef (k / 4) p = some x) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 2) X))) ∨
      (k = 1 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        ∃ ℓ ∈ outs, x = LocalisedStellar.siteRay false ℓ X)) := by
  unfold oneCutUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁, hubStar, rayRef_ofList_listStar] at h
    by_cases hk : k / 2 = 0
    · rw [ite_eq_left hk] at h
      refine .inr (.inr ⟨by omega, ?_⟩)
      cases p with
      | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
      | succ q =>
          rw [List.getElem?_cons_succ, List.getElem?_map] at h
          obtain ⟨ℓ, hℓ, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .inr ⟨ℓ, List.mem_of_getElem? hℓ, rfl⟩
    · rw [ite_eq_right hk] at h
      cases h
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      exact .inl ⟨h₂, h⟩
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (1, []) (2, []) h
      exact .inr (.inl ⟨by omega, hp⟩)

theorem oneCut_rayRef_arrow (j p : Nat) :
    (oneCutUnion b f outs).rayRef (4 * j) p = f.rayRef j p := by
  unfold oneCutUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega]

theorem oneCut_rayRef_wire_zero :
    (oneCutUnion b f outs).rayRef 2 0 = some (LocalisedStellar.siteRay true (rootSite 1) X) := by
  unfold oneCutUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_zero b (1, []) (2, [])

theorem oneCut_rayRef_wire_one :
    (oneCutUnion b f outs).rayRef 2 1 = some (LocalisedStellar.siteRay false (rootSite 2) X) := by
  unfold oneCutUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_one b (1, []) (2, [])

theorem oneCut_rayRef_hub_zero :
    (oneCutUnion b f outs).rayRef 1 0 = some (LocalisedStellar.siteRay true (rootSite 2) X) := by
  unfold oneCutUnion
  rw [cutUnion_rayRef, ite_eq_left (show 1 % 2 = 1 by decide), hubStar, rayRef_ofList_listStar]
  rfl

theorem oneCut_isSome {k : Nat} (h : (oneCutUnion b f outs k).isSome = true) :
    (k % 4 = 0 ∧ (f (k / 4)).isSome = true) ∨ k = 2 ∨ k = 1 := by
  unfold oneCutUnion at h
  rw [cutUnion_apply] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    have : k / 2 = 0 := by
      cases hk : k / 2 with
      | zero => rfl
      | succ m => rw [hk] at h; simp [RawConstellation.ofList] at h
    exact .inr (.inr (by omega))
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      exact .inl ⟨h₂, h⟩
    · rw [ite_eq_right h₂] at h
      have := wire_negAtom_isSome b (1, []) (2, []) h
      exact .inr (.inl (by omega))

theorem oneCut_isSome_arrow {j : Nat} (h : (f j).isSome = true) :
    (oneCutUnion b f outs (4 * j)).isSome = true := by
  unfold oneCutUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega]
  exact h

theorem oneCut_isSome_wire : (oneCutUnion b f outs 2).isSome = true := by
  unfold oneCutUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  rfl

theorem oneCut_isSome_hub : (oneCutUnion b f outs 1).isSome = true := by
  unfold oneCutUnion
  rw [cutUnion_apply, ite_eq_left (show 1 % 2 = 1 by decide)]
  rfl

theorem oneCut_supportBelow {N : Nat} (hN : f.SupportBelow N) :
    (oneCutUnion b f outs).SupportBelow (4 * N + 2 * 1 + 4 * 1 + 4) := by
  unfold oneCutUnion
  refine cutUnion_supportBelow (M := 1) (K := 1) hN (fun j hj => ?_) (fun j hj => ?_)
  · have : j = 0 := by
      cases j with
      | zero => rfl
      | succ m => simp [RawConstellation.ofList] at hj
    omega
  · have := wire_negAtom_isSome b (1, []) (2, []) hj
    omega

/-- **The slots of a one-cut composite** (support; ledger S0.exec): `f`'s stars, the wire, the hub.
-/
def oneCutSlot (k : Nat) : Nat := if k % 4 = 0 then 0 else if k % 2 = 0 then 1 else 2

/-- **The boundary sites of a one-cut composite** (support; ledger S0.exec): `B`'s output site, the
hub's input. -/
def oneCutSite (j : Nat) : StableSite := if j = 0 then rootSite 1 else rootSite 2

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a : Nat}
  {A B : CaseSort S.Base}

theorem oneCut_slot_of_isSome {k : Nat} (h : (oneCutUnion b f outs k).isSome = true) :
    (oneCutSlot k = 0 ∧ k % 4 = 0 ∧ (f (k / 4)).isSome = true) ∨ (oneCutSlot k = 1 ∧ k = 2) ∨
      (oneCutSlot k = 2 ∧ k = 1) := by
  rcases oneCut_isSome h with ⟨h₁, h₂⟩ | rfl | rfl
  · exact .inl ⟨by simp [oneCutSlot, h₁], h₁, h₂⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-- **The one-cut composite is a site chain** (support; ledger S0.exec): `f — K — hub`, linked at
`B`'s output site and at the hub's input, for an R_c-shaped `f` with a star and output sites apart
from the arrow's and the hub's. -/
def oneCutChain (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) :
    SiteChain (oneCutUnion b f outs) where
  n := 3
  slot := oneCutSlot
  site := oneCutSite
  sgn _ := false
  slot_lt k _ := by
    unfold oneCutSlot
    split
    · omega
    · split <;> omega
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := hne
      exact ⟨4 * k, oneCut_isSome_arrow hk, by simp [oneCutSlot]⟩
    · exact ⟨2, oneCut_isSome_wire, rfl⟩
    · exact ⟨1, oneCut_isSome_hub, rfl⟩
  site_inj i j hi hj h := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  shape k p x h := by
    rcases oneCut_rayRef_cases h with ⟨-, hf'⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
        ⟨-, ⟨-, rfl⟩ | ⟨ℓ, -, rfl⟩⟩
    · rcases arrow_rays hA hf hf' with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
      · exact .inr ⟨_, _, _, rfl, hπ⟩
      · exact .inr ⟨_, _, _, rfl, ht⟩
      · exact .inl hp
    all_goals exact .inr ⟨_, _, _, rfl, .var 0⟩
  boundary k p bb j t hj h := by
    have hsite : oneCutSite j = rootSite 1 ∨ oneCutSite j = rootSite 2 := by
      unfold oneCutSite
      split
      · exact .inl rfl
      · exact .inr rfl
    rcases oneCut_rayRef_cases h with ⟨h₄, hf'⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨rfl, ⟨-, he⟩ | ⟨ℓ, hℓ, he⟩⟩
    · rcases arrow_rays hA hf hf' with ⟨π, he, -⟩ | ⟨t', he, -⟩ | hp
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
      · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
        have hj0 : j = 0 := by
          refine Decidable.byContradiction fun hj0 => ?_
          have : oneCutSite j = rootSite 2 := by simp [oneCutSite, hj0]
          rw [this] at hs
          exact absurd hs (by decide)
        exact .inl ⟨by simp [oneCutSlot, h₄, hj0], rfl⟩
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      have hj0 : j = 0 := by
        refine Decidable.byContradiction fun hj0 => ?_
        have : oneCutSite j = rootSite 2 := by simp [oneCutSite, hj0]
        rw [this] at hs
        exact absurd hs (by decide)
      subst hj0
      exact .inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      have hj1 : j = 1 := by
        refine Decidable.byContradiction fun hj1 => ?_
        have : oneCutSite j = rootSite 1 := by simp [oneCutSite, show j = 0 by omega]
        rw [this] at hs
        exact absurd hs (by decide)
      subst hj1
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      have hj1 : j = 1 := by
        refine Decidable.byContradiction fun hj1 => ?_
        have : oneCutSite j = rootSite 1 := by simp [oneCutSite, show j = 0 by omega]
        rw [this] at hs
        exact absurd hs (by decide)
      subst hj1
      exact .inr ⟨rfl, rfl⟩
    · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨-, h₁, h₂⟩ := houts ℓ hℓ
      rcases hsite with hs' | hs' <;> rw [hs'] at hs
      · exact absurd hs.symm h₁
      · exact absurd hs.symm h₂
  opposite k p bb ℓ t k' p' t' h h' := by
    by_cases h₁ : ℓ = rootSite 1
    · exact ⟨0, by decide, h₁⟩
    by_cases h₂ : ℓ = rootSite 2
    · exact ⟨1, by decide, h₂⟩
    -- at any other site every ray has the sign `decide (ℓ = rootSite 0)`
    have quiet : ∀ {k p : Nat} {bb : Bool} {t : Term signature},
        (oneCutUnion b f outs).rayRef k p = some (LocalisedStellar.siteRay bb ℓ t) →
          bb = decide (ℓ = rootSite 0) := by
      intro k p bb t h
      rcases oneCut_rayRef_cases h with ⟨-, hf'⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨-, he⟩ | ⟨ℓ', hℓ', he⟩⟩
      · rcases arrow_rays hA hf hf' with ⟨π, he, -⟩ | ⟨t', he, -⟩ | hp
        · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          simp
        · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact absurd rfl h₁
        · exact absurd hp LocalisedStellar.siteRay_not_plain
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₁
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₂
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₂
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp [(houts _ hℓ').1]
    have e₁ := quiet h
    have e₂ := quiet h'
    rw [← e₁] at e₂
    cases bb <;> simp at e₂
  unique k p p' bb j t t' hj h h' := by
    by_cases h₄ : k % 4 = 0
    · rw [← show 4 * (k / 4) = k by omega, oneCut_rayRef_arrow] at h h'
      exact arrow_ray_unique hA hf h h'
    have hsite : oneCutSite j = rootSite 1 ∨ oneCutSite j = rootSite 2 := by
      unfold oneCutSite
      split
      · exact .inl rfl
      · exact .inr rfl
    -- off `f`, the position of a ray at a boundary site is fixed by its star and sign
    have pos : ∀ {q : Nat} {t₀ : Term signature},
        (oneCutUnion b f outs).rayRef k q = some (LocalisedStellar.siteRay bb (oneCutSite j) t₀) →
          q = if k = 2 then (if bb then 0 else 1) else 0 := by
      intro q t₀ hq
      rcases oneCut_rayRef_cases hq with ⟨h₄', -⟩ | ⟨rfl, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
          ⟨rfl, ⟨rfl, he⟩ | ⟨ℓ, hℓ, he⟩⟩
      · exact absurd h₄' h₄
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        rfl
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        rfl
      · rfl
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        obtain ⟨-, h₁, h₂⟩ := houts ℓ hℓ
        rcases hsite with hs' | hs' <;> rw [hs'] at hs
        · exact absurd hs.symm h₁
        · exact absurd hs.symm h₂
    rw [pos h, pos h']
  right k hk hs := by
    rcases oneCut_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · obtain ⟨p, t, hp⟩ := arrow_output_exists hA hf hfk
      refine ⟨p, t, ?_⟩
      rw [h0, ← show 4 * (k / 4) = k by omega, oneCut_rayRef_arrow]
      exact hp
    · exact ⟨1, X, oneCut_rayRef_wire_one⟩
    · simp [h2] at hs
  left k hk hs := by
    rcases oneCut_slot_of_isSome hk with ⟨h0, -, -⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · simp [h0] at hs
    · exact ⟨0, X, oneCut_rayRef_wire_zero⟩
    · exact ⟨0, X, oneCut_rayRef_hub_zero⟩
  unify k j p q t u hjk hj hp hq := by
    have hu : u = X := by
      rcases oneCut_rayRef_cases hq with ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨-, he⟩ | ⟨ℓ, -, he⟩⟩
      · have hj0 : oneCutSlot j = 0 := by
          unfold oneCutSlot
          rw [ite_eq_left h₄]
        exact absurd (hjk.symm.trans hj0) (Nat.succ_ne_zero _)
      all_goals exact (LocalisedStellar.siteRay_inj he).2.2
    rw [hu]
    exact (LocalisedStellar.unifiable_X t).symm

variable {hA : κ a = some A} {hf : RcShaped κ (arrowPlacement a b) f}
  {hne : ∃ k, (f k).isSome = true}
  {houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2}

theorem oneCutChain_rPort {k p : Nat} {t : Term signature} :
    (oneCutChain hA hf hne houts).RPort k p t ↔ oneCutSlot k + 1 < 3 ∧
      (oneCutUnion b f outs).rayRef k p =
        some (LocalisedStellar.siteRay false (oneCutSite (oneCutSlot k)) t) := Iff.rfl

theorem oneCutChain_lPort {k p : Nat} {t : Term signature} :
    (oneCutChain hA hf hne houts).LPort k p t ↔ 0 < oneCutSlot k ∧
      (oneCutUnion b f outs).rayRef k p =
        some (LocalisedStellar.siteRay true (oneCutSite (oneCutSlot k - 1)) t) := Iff.rfl

/-- **The variable `X` of a wire or a hub, at the sort `τ`** (support; ledger S0.universe). -/
theorem inT_X {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    InT S (fun y => if y = 0 then some τ else none) τ X :=
  .var ⟨rfl, hτ⟩

/-- **The one-cut chain is sorted** (support; ledger S0.universe): both boundaries carry `B`; `f`'s
stars keep their context, the wire and the hub sort their variable by `B`; the free rays are `f`'s
inputs and pads and the hub's outputs, typed at `L` and off the cut sites. -/
def oneCutSorted (hB : κ b = some B) {L : Location S} (hLi : L.sites (rootSite 0))
    (hLA : L.sortAt (rootSite 0) = some A) (hLo : ∀ ℓ ∈ outs, L.sites ℓ ∧ L.sortAt ℓ = some B)
    (hinhB : SortInhabited S B) :
    (oneCutChain hA hf hne houts).Sorted L (cutSites (.negAtom b) (1, []) (2, [])) where
  sort _ := B
  ctx k hk := by
    have hcut : ∀ ℓ, ℓ ≠ rootSite 1 → ℓ ≠ rootSite 2 → ¬ cutSites (.negAtom b) (1, []) (2, []) ℓ :=
      fun ℓ h₁ h₂ hc => hc.elim h₁ h₂
    rcases oneCut_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · obtain ⟨Γ, hΓ⟩ := arrow_typed hf hfk
      have hray : ∀ p, (oneCutUnion b f outs).rayRef k p = f.rayRef (k / 4) p := fun p => by
        have h := oneCut_rayRef_arrow (b := b) (f := f) (outs := outs) (k / 4) p
        rwa [show 4 * (k / 4) = k by omega] at h
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR hnL => ?_⟩
      · have h' := (oneCutChain_rPort.mp hR).2
        rw [hray, h0] at h'
        exact arrow_payload_inT (hΓ _ _ h') (arrowLocation_sortAt_output.trans hB)
      · have := (oneCutChain_lPort.mp hL).1
        rw [h0] at this
        cases this
      · rw [hray] at hx
        rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
        · refine ⟨.inl ⟨true, rootSite 0, π, rfl, hLi, .inl ⟨A, hLA, ?_⟩⟩, ?_⟩
          · exact arrow_payload_inT (hΓ _ _ hx) (arrowLocation_sortAt_input.trans hA)
          · intro bb ℓ t he
            obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
            exact hcut _ (by decide) (by decide)
        · exact absurd (oneCutChain_rPort.mpr ⟨by rw [h0]; decide, by rw [hray, h0]; exact hx⟩)
            (hnR t)
        · refine ⟨.inr ?_, fun bb ℓ t he => absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain⟩
          rcases hΓ _ _ hx with ⟨bb, ℓ, t, he, -⟩ | hpad
          · exact absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain
          · exact hpad
    · refine ⟨fun y => if y = 0 then some B else none, fun p t hR => ?_, fun p t hL => ?_,
        fun p x hx hnR hnL => ?_⟩
      · have h' := (oneCutChain_rPort.mp hR).2
        rcases oneCut_rayRef_cases h' with ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h, -⟩
        · cases h₄
        all_goals first
          | (rw [(LocalisedStellar.siteRay_inj he).2.2]; exact inT_X hinhB)
          | cases h
      · have h' := (oneCutChain_lPort.mp hL).2
        rcases oneCut_rayRef_cases h' with ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h, -⟩
        · cases h₄
        all_goals first
          | (rw [(LocalisedStellar.siteRay_inj he).2.2]; exact inT_X hinhB)
          | cases h
      · rcases oneCut_rayRef_cases hx with ⟨h₄, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, -⟩
        · cases h₄
        · exact absurd (oneCutChain_lPort.mpr ⟨by decide, oneCut_rayRef_wire_zero⟩) (hnL X)
        · exact absurd (oneCutChain_rPort.mpr ⟨by decide, oneCut_rayRef_wire_one⟩) (hnR X)
        · cases h
    · refine ⟨fun y => if y = 0 then some B else none, fun p t hR => ?_, fun p t hL => ?_,
        fun p x hx hnR hnL => ?_⟩
      · exact absurd (oneCutChain_rPort.mp hR).1 (by decide)
      · have h' := (oneCutChain_lPort.mp hL).2
        rcases oneCut_rayRef_cases h' with ⟨h₄, -⟩ | ⟨h, -⟩ | ⟨-, ⟨-, he⟩ | ⟨ℓ, -, he⟩⟩
        · cases h₄
        · cases h
        all_goals exact (LocalisedStellar.siteRay_inj he).2.2 ▸ inT_X hinhB
      · rcases oneCut_rayRef_cases hx with ⟨h₄, -⟩ | ⟨h, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨ℓ, hℓ, rfl⟩⟩
        · cases h₄
        · cases h
        · exact absurd (oneCutChain_lPort.mpr ⟨by decide, oneCut_rayRef_hub_zero⟩) (hnL X)
        · refine ⟨.inl ⟨false, ℓ, X, rfl, (hLo ℓ hℓ).1, .inl ⟨B, (hLo ℓ hℓ).2, inT_X hinhB⟩⟩, ?_⟩
          intro bb ℓ' t he
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact hcut _ (houts ℓ hℓ).2.1 (houts ℓ hℓ).2.2

/-- **The key of a one-cut class** (support; ledger S0.exec): `f`'s star, the wire, the hub. -/
def oneCutKey (k j : Nat) : Nat := if j = 0 then k else if j = 1 then 2 else 1

/-- **A one-cut class is its star of `f`** (support; ledger S0.exec): the wire and the hub are
single stars. -/
theorem oneCut_keyedBy : (oneCutChain hA hf hne houts).KeyedBy oneCutKey := by
  intro δ hδ v w hv
  rcases oneCut_slot_of_isSome (δ.map.vertexDefined w) with ⟨h0, -, -⟩ | ⟨h1, he⟩ | ⟨h2, he⟩
  · have hvw : w = v := (oneCutChain hA hf hne houts).vertex_eq_of_slot hδ.2 (h0.trans hv.symm)
    subst hvw
    show δ.map.vertex w = oneCutKey (δ.map.vertex w) (oneCutSlot (δ.map.vertex w))
    rw [h0]
    rfl
  · show δ.map.vertex w = oneCutKey (δ.map.vertex v) (oneCutSlot (δ.map.vertex w))
    rw [h1, he]
    rfl
  · show δ.map.vertex w = oneCutKey (δ.map.vertex v) (oneCutSlot (δ.map.vertex w))
    rw [h2, he]
    rfl

/-- **Every star of `f` keys a solvable choice** (support; ledger S0.exec): the wire and the hub
take `f`'s output payload. -/
theorem oneCut_choice {k : Nat} (hk : (oneCutUnion b f outs k).isSome = true)
    (h0 : oneCutSlot k = 0) :
    (oneCutChain hA hf hne houts).Choice (oneCutKey k) ∧ oneCutKey k 0 = k ∧
      ∃ θ, (oneCutChain hA hf hne houts).ChainSolves θ (oneCutKey k) := by
  have h₄ : k % 4 = 0 := by
    unfold oneCutSlot at h0
    split at h0
    · assumption
    · split at h0 <;> cases h0
  have hfk : (f (k / 4)).isSome = true := by
    rcases oneCut_isSome hk with ⟨-, h⟩ | rfl | rfl
    · exact h
    · cases h₄
    · cases h₄
  have hray : ∀ p, (oneCutUnion b f outs).rayRef k p = f.rayRef (k / 4) p := fun p => by
    have h := oneCut_rayRef_arrow (b := b) (f := f) (outs := outs) (k / 4) p
    rwa [show 4 * (k / 4) = k by omega] at h
  obtain ⟨p₀, t₀, hp₀⟩ := arrow_output_exists hA hf hfk
  refine ⟨fun i hi => ?_, rfl, fun i => if i = 0 then Term.var else fun _ => t₀,
    fun i hi p t q u hR hL => ?_⟩
  · have hi' : i < 3 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact ⟨hk, h0⟩
    · exact ⟨oneCut_isSome_wire, by show oneCutSlot (oneCutKey k 1) = 1; simp [oneCutKey]; rfl⟩
    · exact ⟨oneCut_isSome_hub, by show oneCutSlot (oneCutKey k 2) = 2; simp [oneCutKey]; rfl⟩
  · have hi' : i + 1 < 3 := hi
    have hu : u = X := by
      have h' := (oneCutChain_lPort.mp hL).2
      rcases oneCut_rayRef_cases h' with ⟨h₄', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨-, he⟩ | ⟨ℓ, -, he⟩⟩
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [oneCutKey] at h₄'
      all_goals exact (LocalisedStellar.siteRay_inj he).2.2
    subst hu
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h' := (oneCutChain_rPort.mp hR).2
      change (oneCutUnion b f outs).rayRef k p = some (LocalisedStellar.siteRay false
        (oneCutSite (oneCutSlot k)) t) at h'
      rw [hray, h0] at h'
      have hpp := arrow_ray_unique hA hf h' hp₀
      subst hpp
      have ht : t = t₀ := (LocalisedStellar.siteRay_inj (Option.some.inj (h'.symm.trans hp₀))).2.2
      subst ht
      show Term.subst Term.var t = t
      exact Term.subst_var t
    · have h' := (oneCutChain_rPort.mp hR).2
      change (oneCutUnion b f outs).rayRef 2 p = some (LocalisedStellar.siteRay false
        (oneCutSite (oneCutSlot 2)) t) at h'
      have ht : t = X := by
        rcases oneCut_rayRef_cases h' with ⟨h₄', -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h, -⟩
        · cases h₄'
        all_goals first
          | exact (LocalisedStellar.siteRay_inj he).2.2
          | cases h
      subst ht
      rfl

/-- **The one-cut composites execute into the members' universe** (support; ledger S0.exec):
under `HMGU`, the cut `f ⊎ K ⊎ hub` has an execution, and every execution of it is typed at `L`
with finite support. -/
theorem oneCut_executions (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLo : ∀ ℓ ∈ outs, L.sites ℓ ∧ L.sortAt ℓ = some B) :
    (∃ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f
        (RawConstellation.ofList [hubStar outs]) E) ∧
      ∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f
        (RawConstellation.ofList [hubStar outs]) E → MemberUniverse L E := by
  obtain ⟨N, hN⟩ := hf.support
  let C := oneCutChain (b := b) hA hf hne houts
  refine ⟨C.exists_execution hMGU _ (oneCut_supportBelow hN) (show 0 < 3 by decide)
    (fun k hk h0 => oneCut_choice hk h0) oneCut_keyedBy, fun E hE => ?_⟩
  exact C.memberUniverse_of_execution (oneCutSorted hB hLi hLA hLo (hinh B)) O K hinh
    (oneCut_supportBelow hN) oneCut_keyedBy hE

end OneCut

/-! ## The composite `(f ⅋ f) ∘ δ_A` -/

section CopyCut

/-- **The cut union of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): `δ_A ⊎ K ⊎ (f ⅋ f)`, cut at
`A ⅋ A`, `(4, [])` against `(5, [])`. -/
noncomputable def copyCutUnion (a : Nat) (ρ₀ ρ₁ : SiteRelocation) (f : RawConstellation signature) :
    RawConstellation signature :=
  cutUnion (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
    (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f)

/-- **The two wires of `A ⅋ A`** (support; ledger S1.wire): `[+(4,l)(X), −(5,l)(X)]` and
`[+(4,r)(X), −(5,r)(X)]`. -/
theorem wire_par_rayRef (a : Nat) {j p : Nat} {x : Term signature}
    (h : (ofPairs (LocalisedStellar.cutWirePairs (.par (.negAtom a) (.negAtom a)) (4, [])
      (5, []))).rayRef j p = some x) :
    (j = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 4 .left) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 5 .left) X))) ∨
      (j = 1 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 4 .right) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 5 .right) X))) := by
  have hl : pairEnds
      (LocalisedStellar.cutWirePairs (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) =
      [(true, leafSite 4 .left), (false, leafSite 5 .left), (true, leafSite 4 .right),
        (false, leafSite 5 .right)] := rfl
  rw [rayRef_ofPairs, hl] at h
  by_cases hp : p < 2
  · rw [ite_eq_left hp] at h
    have hlt : 2 * j + p < 4 := by
      refine Decidable.byContradiction fun hj => ?_
      rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h
    match j, p, hlt, h with
    | 0, 0, _, h => exact .inl ⟨rfl, .inl ⟨rfl, (Option.some.inj h).symm⟩⟩
    | 0, 1, _, h => exact .inl ⟨rfl, .inr ⟨rfl, (Option.some.inj h).symm⟩⟩
    | 1, 0, _, h => exact .inr ⟨rfl, .inl ⟨rfl, (Option.some.inj h).symm⟩⟩
    | 1, 1, _, h => exact .inr ⟨rfl, .inr ⟨rfl, (Option.some.inj h).symm⟩⟩
    | 0, _ + 2, _, _ => exact absurd hp (by omega)
    | 1, _ + 2, _, _ => exact absurd hp (by omega)
    | _ + 2, _, hlt, _ => exact absurd hlt (by omega)
  · rw [ite_eq_right hp] at h
    cases h

theorem wire_par_isSome (a : Nat) {j : Nat}
    (h : ((ofPairs (LocalisedStellar.cutWirePairs (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])))
      j).isSome = true) : j = 0 ∨ j = 1 := by
  match j, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | n + 2, h => simp [ofPairs, RawConstellation.ofList, LocalisedStellar.cutWirePairs] at h

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **The rays of a relocated arrow** (support; ledger S1.syntax): its input and output, moved to
the relocated sites, and its pads. -/
theorem relocate_arrow_rays (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (ρ : SiteRelocation) {j p : Nat} {x : Term signature}
    (h : (ρ.relocate f).rayRef j p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (ρ.map (rootSite 0)) π ∧
        f.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (ρ.map (rootSite 1)) t ∧
        f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧ PlainTerm t) ∨
      (PlainTerm x ∧ f.rayRef j p = some x) := by
  change (f.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases arrow_rays hA hf hy with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
  · exact .inl ⟨π, LocalisedStellar.relocate_siteRay ρ true _ π, hy, hπ⟩
  · exact .inr (.inl ⟨t, LocalisedStellar.relocate_siteRay ρ false _ t, hy, ht⟩)
  · exact .inr (.inr ⟨by rw [ρ.ray_plain hp]; exact hp, by rw [ρ.ray_plain hp]; exact hy⟩)

theorem relocate_rayRef_siteRay (ρ : SiteRelocation) {j p : Nat} {bb : Bool} {ℓ : StableSite}
    {t : Term signature} (h : f.rayRef j p = some (LocalisedStellar.siteRay bb ℓ t)) :
    (ρ.relocate f).rayRef j p = some (LocalisedStellar.siteRay bb (ρ.map ℓ) t) :=
  LocalisedStellar.rayRef_relocate_of_rayRef h

theorem relocate_isSome (ρ : SiteRelocation) (j : Nat) :
    ((ρ.relocate f) j).isSome = (f j).isSome := by
  change ((f j).map (RawStar.mapRays ρ.ray)).isSome = (f j).isSome
  rw [Option.isSome_map]

variable {ρ₀ ρ₁ : SiteRelocation}

theorem copyCut_rayRef_cases {k p : Nat} {x : Term signature}
    (h : (copyCutUnion a ρ₀ ρ₁ f).rayRef k p = some x) :
    (k % 4 = 1 ∧ (ρ₀.relocate f).rayRef (k / 4) p = some x) ∨
      (k % 4 = 3 ∧ (ρ₁.relocate f).rayRef (k / 4) p = some x) ∨
      (k = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 4 .left) X) ∨
        (p = 2 ∧ x = LocalisedStellar.siteRay false (leafSite 4 .right) X))) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 4 .left) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 5 .left) X))) ∨
      (k = 6 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 4 .right) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 5 .right) X))) := by
  unfold copyCutUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    unfold parTwice at h
    rw [RawConstellation.rayRef_disjointUnion, show k / 2 / 2 = k / 4 by omega] at h
    by_cases h₂ : k / 2 % 2 = 0
    · rw [ite_eq_left h₂] at h
      exact .inl ⟨by omega, h⟩
    · rw [ite_eq_right h₂] at h
      exact .inr (.inl ⟨by omega, h⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      unfold copyStar at h
      rw [rayRef_ofList_listStar] at h
      by_cases hk : k / 4 = 0
      · rw [ite_eq_left hk] at h
        refine .inr (.inr (.inl ⟨by omega, ?_⟩))
        match p, h with
        | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
        | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
        | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
        | _ + 3, h => cases h
      · rw [ite_eq_right hk] at h
        cases h
    · rw [ite_eq_right h₂] at h
      rcases wire_par_rayRef a h with ⟨hj, hp⟩ | ⟨hj, hp⟩
      · exact .inr (.inr (.inr (.inl ⟨by omega, hp⟩)))
      · exact .inr (.inr (.inr (.inr ⟨by omega, hp⟩)))

theorem copyCut_rayRef_first (j p : Nat) :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef (4 * j + 1) p = (ρ₀.relocate f).rayRef j p := by
  unfold copyCutUnion parTwice
  rw [cutUnion_rayRef, ite_eq_left (show (4 * j + 1) % 2 = 1 by omega),
    RawConstellation.rayRef_disjointUnion, ite_eq_left (show (4 * j + 1) / 2 % 2 = 0 by omega),
    show (4 * j + 1) / 2 / 2 = j by omega]

theorem copyCut_rayRef_second (j p : Nat) :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef (4 * j + 3) p = (ρ₁.relocate f).rayRef j p := by
  unfold copyCutUnion parTwice
  rw [cutUnion_rayRef, ite_eq_left (show (4 * j + 3) % 2 = 1 by omega),
    RawConstellation.rayRef_disjointUnion, ite_eq_right (show ¬ (4 * j + 3) / 2 % 2 = 0 by omega),
    show (4 * j + 3) / 2 / 2 = j by omega]

theorem copyCut_rayRef_hub (p : Nat) :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef 0 p =
      [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (leafSite 4 .left) X,
        LocalisedStellar.siteRay false (leafSite 4 .right) X][p]? := by
  unfold copyCutUnion copyStar
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 0 % 2 = 1 by decide),
    ite_eq_left (show 0 % 4 = 0 by decide), rayRef_ofList_listStar]
  rfl

theorem copyCut_rayRef_wire (j p : Nat) :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef (4 * j + 2) p =
      (ofPairs (LocalisedStellar.cutWirePairs (.par (.negAtom a) (.negAtom a)) (4, [])
        (5, []))).rayRef j p := by
  unfold copyCutUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ (4 * j + 2) % 2 = 1 by omega),
    ite_eq_right (show ¬ (4 * j + 2) % 4 = 0 by omega), show (4 * j + 2) / 4 = j by omega]

theorem copyCut_isSome {k : Nat} (h : (copyCutUnion a ρ₀ ρ₁ f k).isSome = true) :
    (k % 4 = 1 ∧ (f (k / 4)).isSome = true) ∨ (k % 4 = 3 ∧ (f (k / 4)).isSome = true) ∨ k = 0 ∨
      k = 2 ∨ k = 6 := by
  unfold copyCutUnion at h
  rw [cutUnion_apply] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    change ((ρ₀.relocate f).disjointUnion (ρ₁.relocate f) (k / 2)).isSome = true at h
    unfold RawConstellation.disjointUnion at h
    rw [show k / 2 / 2 = k / 4 by omega] at h
    by_cases h₂ : k / 2 % 2 = 0
    · rw [ite_eq_left h₂, relocate_isSome] at h
      exact .inl ⟨by omega, h⟩
    · rw [ite_eq_right h₂, relocate_isSome] at h
      exact .inr (.inl ⟨by omega, h⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      have : k / 4 = 0 := by
        cases hk : k / 4 with
        | zero => rfl
        | succ m => rw [hk] at h; simp [copyStar, RawConstellation.ofList] at h
      exact .inr (.inr (.inl (by omega)))
    · rw [ite_eq_right h₂] at h
      rcases wire_par_isSome a h with hj | hj
      · exact .inr (.inr (.inr (.inl (by omega))))
      · exact .inr (.inr (.inr (.inr (by omega))))

theorem copyCut_isSome_first {j : Nat} (h : (f j).isSome = true) :
    (copyCutUnion a ρ₀ ρ₁ f (4 * j + 1)).isSome = true := by
  unfold copyCutUnion
  rw [cutUnion_apply, ite_eq_left (show (4 * j + 1) % 2 = 1 by omega)]
  change ((ρ₀.relocate f).disjointUnion (ρ₁.relocate f) ((4 * j + 1) / 2)).isSome = true
  unfold RawConstellation.disjointUnion
  rw [ite_eq_left (show (4 * j + 1) / 2 % 2 = 0 by omega), show (4 * j + 1) / 2 / 2 = j by omega,
    relocate_isSome]
  exact h

theorem copyCut_isSome_second {j : Nat} (h : (f j).isSome = true) :
    (copyCutUnion a ρ₀ ρ₁ f (4 * j + 3)).isSome = true := by
  unfold copyCutUnion
  rw [cutUnion_apply, ite_eq_left (show (4 * j + 3) % 2 = 1 by omega)]
  change ((ρ₀.relocate f).disjointUnion (ρ₁.relocate f) ((4 * j + 3) / 2)).isSome = true
  unfold RawConstellation.disjointUnion
  rw [ite_eq_right (show ¬ (4 * j + 3) / 2 % 2 = 0 by omega),
    show (4 * j + 3) / 2 / 2 = j by omega, relocate_isSome]
  exact h

theorem copyCut_isSome_hub : (copyCutUnion a ρ₀ ρ₁ f 0).isSome = true := by
  unfold copyCutUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 0 % 2 = 1 by decide),
    ite_eq_left (show 0 % 4 = 0 by decide)]
  rfl

theorem copyCut_isSome_wire (j : Nat) (hj : j < 2) :
    (copyCutUnion a ρ₀ ρ₁ f (4 * j + 2)).isSome = true := by
  unfold copyCutUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ (4 * j + 2) % 2 = 1 by omega),
    ite_eq_right (show ¬ (4 * j + 2) % 4 = 0 by omega), show (4 * j + 2) / 4 = j by omega]
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl

theorem copyCut_supportBelow {N : Nat} (hN : f.SupportBelow N) :
    (copyCutUnion a ρ₀ ρ₁ f).SupportBelow (4 * 1 + 2 * (2 * N) + 4 * 2 + 4) := by
  unfold copyCutUnion
  refine cutUnion_supportBelow (N := 1) (M := 2 * N) (K := 2) (fun j hj => ?_) (fun j hj => ?_)
    (fun j hj => ?_)
  · have : j = 0 := by
      cases j with
      | zero => rfl
      | succ m => simp [copyStar, RawConstellation.ofList] at hj
    omega
  · change ((ρ₀.relocate f).disjointUnion (ρ₁.relocate f) j).isSome = true at hj
    unfold RawConstellation.disjointUnion at hj
    split at hj
    · rw [relocate_isSome] at hj
      have := hN _ hj
      omega
    · rw [relocate_isSome] at hj
      have := hN _ hj
      omega
  · rcases wire_par_isSome a hj with rfl | rfl <;> omega

/-- **The slots of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): the first copy of `f`, the left
wire, `δ_A`, the right wire, the second copy. -/
def copyCutSlot (k : Nat) : Nat :=
  if k % 4 = 1 then 0 else if k % 4 = 3 then 4 else if k = 2 then 1 else if k = 0 then 2 else 3

/-- **The boundary sites of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): the two copies' inputs and
`δ_A`'s two outputs. -/
def copyCutSite (j : Nat) : StableSite :=
  if j = 0 then leafSite 5 .left else if j = 1 then leafSite 4 .left
  else if j = 2 then leafSite 4 .right else leafSite 5 .right

/-- **The signs of the slots' sides at the boundaries** (support; ledger S0.exec). -/
def copyCutSgn (j : Nat) : Bool := decide (j ≤ 1)

/-- **The site rays of `(f ⅋ f) ∘ δ_A`, by slot, site and sign** (support; ledger S0.exec). -/
def copyCutProfile : List (Nat × StableSite × Bool) :=
  [(0, leafSite 5 .left, true), (0, leafSite 3 .left, false),
    (4, leafSite 5 .right, true), (4, leafSite 3 .right, false),
    (2, rootSite 0, true), (2, leafSite 4 .left, false), (2, leafSite 4 .right, false),
    (1, leafSite 4 .left, true), (1, leafSite 5 .left, false),
    (3, leafSite 4 .right, true), (3, leafSite 5 .right, false)]

/-- **The positions of the site rays of `δ_A` and the wires** (support; ledger S0.exec). -/
def copyCutPositions : List (Nat × Nat × StableSite × Bool) :=
  [(0, 0, rootSite 0, true), (0, 1, leafSite 4 .left, false), (0, 2, leafSite 4 .right, false),
    (2, 0, leafSite 4 .left, true), (2, 1, leafSite 5 .left, false),
    (6, 0, leafSite 4 .right, true), (6, 1, leafSite 5 .right, false)]

theorem copyCutProfile_boundary : ∀ e ∈ copyCutProfile, ∀ j, j < 4 → e.2.1 = copyCutSite j →
    (e.1 = j ∧ e.2.2 = copyCutSgn j) ∨ (e.1 = j + 1 ∧ e.2.2 = !copyCutSgn j) := by
  decide

theorem copyCutProfile_opposite : ∀ e ∈ copyCutProfile, ∀ e' ∈ copyCutProfile,
    e.2.1 = e'.2.1 → e.2.2 = !e'.2.2 →
      e.2.1 = copyCutSite 0 ∨ e.2.1 = copyCutSite 1 ∨ e.2.1 = copyCutSite 2 ∨
        e.2.1 = copyCutSite 3 := by
  decide

theorem copyCutPositions_unique : ∀ e ∈ copyCutPositions, ∀ e' ∈ copyCutPositions,
    e.1 = e'.1 → e.2.2.1 = e'.2.2.1 → e.2.2.2 = e'.2.2.2 → e.2.1 = e'.2.1 := by
  decide

theorem copyCutSite_inj : ∀ i, i < 4 → ∀ j, j < 4 → copyCutSite i = copyCutSite j → i = j := by
  decide

theorem copyCutSite_ne_three (j : Nat) (hj : j < 4) (ℓ : StableSite)
    (hℓ : ℓ = leafSite 3 .left ∨ ℓ = leafSite 3 .right ∨ ℓ = rootSite 0) : copyCutSite j ≠ ℓ := by
  have key : ∀ j, j < 4 → ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right, rootSite 0],
      copyCutSite j ≠ ℓ := by decide
  exact key j hj ℓ (by rcases hℓ with rfl | rfl | rfl <;> simp)

theorem copyCut_slot_of_isSome {k : Nat} (h : (copyCutUnion a ρ₀ ρ₁ f k).isSome = true) :
    (copyCutSlot k = 0 ∧ k % 4 = 1 ∧ (f (k / 4)).isSome = true) ∨
      (copyCutSlot k = 4 ∧ k % 4 = 3 ∧ (f (k / 4)).isSome = true) ∨
      (copyCutSlot k = 2 ∧ k = 0) ∨ (copyCutSlot k = 1 ∧ k = 2) ∨ (copyCutSlot k = 3 ∧ k = 6) := by
  rcases copyCut_isSome h with ⟨h₄, hf'⟩ | ⟨h₄, hf'⟩ | rfl | rfl | rfl
  · exact .inl ⟨by simp [copyCutSlot, h₄], h₄, hf'⟩
  · exact .inr (.inl ⟨by simp [copyCutSlot, h₄], h₄, hf'⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))

variable (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
  (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
  (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
  (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right)

include hρ₀i hρ₀o hρ₁i hρ₁o in
/-- **Every site ray of `(f ⅋ f) ∘ δ_A` is in the profile** (support; ledger S0.exec). -/
theorem copyCut_profile (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p : Nat} {bb : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (copyCutUnion a ρ₀ ρ₁ f).rayRef k p = some (LocalisedStellar.siteRay bb ℓ t)) :
    (copyCutSlot k, ℓ, bb) ∈ copyCutProfile := by
  rcases copyCut_rayRef_cases h with ⟨h₄, h'⟩ | ⟨h₄, h'⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · rw [show copyCutSlot k = 0 by simp [copyCutSlot, h₄]]
    rcases relocate_arrow_rays hA hf ρ₀ h' with ⟨π, he, -, -⟩ | ⟨t', he, -, -⟩ | ⟨hp, -⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hρ₀i]
      decide
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hρ₀o]
      decide
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · rw [show copyCutSlot k = 4 by simp [copyCutSlot, h₄]]
    rcases relocate_arrow_rays hA hf ρ₁ h' with ⟨π, he, -, -⟩ | ⟨t', he, -, -⟩ | ⟨hp, -⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hρ₁i]
      decide
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hρ₁o]
      decide
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · rcases hx with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ <;>
      (obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he; decide)
  all_goals rcases hx with ⟨-, he⟩ | ⟨-, he⟩ <;>
    (obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he; decide)

/-- **The positions of `δ_A`'s and the wires' site rays** (support; ledger S0.exec). -/
theorem copyCut_positions {k p : Nat} {bb : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (copyCutUnion a ρ₀ ρ₁ f).rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (hk : k = 0 ∨ k = 2 ∨ k = 6) : (k, p, ℓ, bb) ∈ copyCutPositions := by
  rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · exfalso
    rcases hk with rfl | rfl | rfl <;> simp at h₄
  · exfalso
    rcases hk with rfl | rfl | rfl <;> simp at h₄
  · rcases hx with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
      (obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he; decide)
  all_goals rcases hx with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
    (obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he; decide)

theorem copyCut_rayRef_hub_one :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (leafSite 4 .left) X) :=
  copyCut_rayRef_hub 1

theorem copyCut_rayRef_hub_two :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef 0 2 =
      some (LocalisedStellar.siteRay false (leafSite 4 .right) X) :=
  copyCut_rayRef_hub 2

theorem copyCut_rayRef_wire_l (p : Nat) :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef 2 p =
      [LocalisedStellar.siteRay true (leafSite 4 .left) X,
        LocalisedStellar.siteRay false (leafSite 5 .left) X][p]? := by
  rw [show (2 : Nat) = 4 * 0 + 2 from rfl, copyCut_rayRef_wire, rayRef_ofPairs]
  rcases Nat.lt_or_ge p 2 with hp | hp
  · rw [ite_eq_left hp]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]

theorem copyCut_rayRef_wire_r (p : Nat) :
    (copyCutUnion a ρ₀ ρ₁ f).rayRef 6 p =
      [LocalisedStellar.siteRay true (leafSite 4 .right) X,
        LocalisedStellar.siteRay false (leafSite 5 .right) X][p]? := by
  rw [show (6 : Nat) = 4 * 1 + 2 from rfl, copyCut_rayRef_wire, rayRef_ofPairs]
  rcases Nat.lt_or_ge p 2 with hp | hp
  · rw [ite_eq_left hp]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]

/-- **The payloads of `δ_A`'s and the wires' rays are `X`** (support; ledger S0.exec). -/
theorem copyCut_payload_X {k p : Nat} {bb : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (copyCutUnion a ρ₀ ρ₁ f).rayRef k p = some (LocalisedStellar.siteRay bb ℓ t))
    (hk : k = 0 ∨ k = 2 ∨ k = 6) : t = X := by
  rcases copyCut_rayRef_cases h with ⟨h₄, -⟩ | ⟨h₄, -⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · exfalso
    rcases hk with rfl | rfl | rfl <;> simp at h₄
  · exfalso
    rcases hk with rfl | rfl | rfl <;> simp at h₄
  · rcases hx with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ <;>
      exact (LocalisedStellar.siteRay_inj he).2.2
  all_goals rcases hx with ⟨-, he⟩ | ⟨-, he⟩ <;>
    exact (LocalisedStellar.siteRay_inj he).2.2

include hρ₀i hρ₀o hρ₁i hρ₁o in
/-- **`(f ⅋ f) ∘ δ_A` is a site chain** (support; ledger S0.exec): `f — K — δ_A — K — f`, linked
at the two copies' inputs and at `δ_A`'s outputs, for an R_c-shaped `f` with a star and the two
relocations of the copy law. -/
noncomputable def copyCutChain (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true) : SiteChain (copyCutUnion a ρ₀ ρ₁ f) where
  n := 5
  slot := copyCutSlot
  site := copyCutSite
  sgn := copyCutSgn
  slot_lt k _ := by
    unfold copyCutSlot
    repeat' split
    all_goals omega
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := hne
      exact ⟨4 * k + 1, copyCut_isSome_first hk, by simp [copyCutSlot]⟩
    · exact ⟨2, copyCut_isSome_wire 0 (by decide), rfl⟩
    · exact ⟨0, copyCut_isSome_hub, rfl⟩
    · exact ⟨6, copyCut_isSome_wire 1 (by decide), rfl⟩
    · obtain ⟨k, hk⟩ := hne
      exact ⟨4 * k + 3, copyCut_isSome_second hk, by simp [copyCutSlot]⟩
  site_inj i j hi hj h := copyCutSite_inj i (by omega) j (by omega) h
  shape k p x h := by
    rcases copyCut_rayRef_cases h with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
    · rcases relocate_arrow_rays hA hf ρ₀ h' with ⟨π, rfl, -, hπ⟩ | ⟨t, rfl, -, ht⟩ | ⟨hp, -⟩
      · exact .inr ⟨_, _, _, rfl, hπ⟩
      · exact .inr ⟨_, _, _, rfl, ht⟩
      · exact .inl hp
    · rcases relocate_arrow_rays hA hf ρ₁ h' with ⟨π, rfl, -, hπ⟩ | ⟨t, rfl, -, ht⟩ | ⟨hp, -⟩
      · exact .inr ⟨_, _, _, rfl, hπ⟩
      · exact .inr ⟨_, _, _, rfl, ht⟩
      · exact .inl hp
    · rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact .inr ⟨_, _, _, rfl, .var 0⟩
    all_goals rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact .inr ⟨_, _, _, rfl, .var 0⟩
  boundary k p bb j t hj h := by
    have hm := copyCut_profile hρ₀i hρ₀o hρ₁i hρ₁o hA hf h
    exact copyCutProfile_boundary _ hm j (by omega) rfl
  opposite k p bb ℓ t k' p' t' h h' := by
    have hm := copyCut_profile hρ₀i hρ₀o hρ₁i hρ₁o hA hf h
    have hm' := copyCut_profile hρ₀i hρ₀o hρ₁i hρ₁o hA hf h'
    rcases copyCutProfile_opposite _ hm _ hm' rfl (by simp) with h₀ | h₀ | h₀ | h₀
    · exact ⟨0, by decide, h₀⟩
    · exact ⟨1, by decide, h₀⟩
    · exact ⟨2, by decide, h₀⟩
    · exact ⟨3, by decide, h₀⟩
  unique k p p' bb j t t' hj h h' := by
    have hj4 : j < 4 := by omega
    rcases copyCut_rayRef_cases h with ⟨h₄, h₁⟩ | ⟨h₄, h₁⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [← show 4 * (k / 4) + 1 = k by omega, copyCut_rayRef_first] at h h'
      rcases relocate_arrow_rays hA hf ρ₀ h with ⟨π, he, hfp, -⟩ | ⟨t₁, he, -, -⟩ | ⟨hp, -⟩
      · rcases relocate_arrow_rays hA hf ρ₀ h' with ⟨π', he', hfp', -⟩ | ⟨t₂, he', -, -⟩ | ⟨hp', -⟩
        · exact arrow_ray_unique hA hf hfp hfp'
        · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he'
          rw [hρ₀o] at hs
          exact absurd hs (copyCutSite_ne_three j hj4 _ (.inl rfl))
        · exact absurd hp' LocalisedStellar.siteRay_not_plain
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rw [hρ₀o] at hs
        exact absurd hs (copyCutSite_ne_three j hj4 _ (.inl rfl))
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · rw [← show 4 * (k / 4) + 3 = k by omega, copyCut_rayRef_second] at h h'
      rcases relocate_arrow_rays hA hf ρ₁ h with ⟨π, he, hfp, -⟩ | ⟨t₁, he, -, -⟩ | ⟨hp, -⟩
      · rcases relocate_arrow_rays hA hf ρ₁ h' with ⟨π', he', hfp', -⟩ | ⟨t₂, he', -, -⟩ | ⟨hp', -⟩
        · exact arrow_ray_unique hA hf hfp hfp'
        · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he'
          rw [hρ₁o] at hs
          exact absurd hs (copyCutSite_ne_three j hj4 _ (.inr (.inl rfl)))
        · exact absurd hp' LocalisedStellar.siteRay_not_plain
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rw [hρ₁o] at hs
        exact absurd hs (copyCutSite_ne_three j hj4 _ (.inr (.inl rfl)))
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    all_goals
      have m₁ := copyCut_positions h (by decide)
      have m₂ := copyCut_positions h' (by decide)
      exact copyCutPositions_unique _ m₁ _ m₂ rfl rfl rfl
  right k hk hs := by
    have hs' : copyCutSlot k + 1 < 5 := hs
    rcases copyCut_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h4, -, -⟩ | ⟨h2, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h3, rfl⟩
    · obtain ⟨p, π, hp⟩ := arrow_input_exists hA hf hfk
      refine ⟨p, π, ?_⟩
      show (copyCutUnion a ρ₀ ρ₁ f).rayRef k p =
        some (LocalisedStellar.siteRay (copyCutSgn (copyCutSlot k)) (copyCutSite (copyCutSlot k)) π)
      rw [h0, ← show 4 * (k / 4) + 1 = k by omega, copyCut_rayRef_first,
        relocate_rayRef_siteRay ρ₀ hp, hρ₀i]
      rfl
    · rw [h4] at hs'
      omega
    · exact ⟨2, X, copyCut_rayRef_hub_two⟩
    · exact ⟨0, X, copyCut_rayRef_wire_l 0⟩
    · exact ⟨1, X, copyCut_rayRef_wire_r 1⟩
  left k hk hs := by
    rcases copyCut_slot_of_isSome hk with ⟨h0, -, -⟩ | ⟨h4, h₄, hfk⟩ | ⟨h2, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h3, rfl⟩
    · have : copyCutSlot k = 0 := h0
      rw [this] at hs
      exact absurd hs (by decide)
    · obtain ⟨p, π, hp⟩ := arrow_input_exists hA hf hfk
      refine ⟨p, π, ?_⟩
      show (copyCutUnion a ρ₀ ρ₁ f).rayRef k p =
        some (LocalisedStellar.siteRay (!copyCutSgn (copyCutSlot k - 1))
          (copyCutSite (copyCutSlot k - 1)) π)
      rw [h4, ← show 4 * (k / 4) + 3 = k by omega, copyCut_rayRef_second,
        relocate_rayRef_siteRay ρ₁ hp, hρ₁i]
      rfl
    · exact ⟨1, X, copyCut_rayRef_hub_one⟩
    · exact ⟨1, X, copyCut_rayRef_wire_l 1⟩
    · exact ⟨0, X, copyCut_rayRef_wire_r 0⟩
  unify k j p q t u hjk hj hp hq := by
    have hj' : copyCutSlot j = copyCutSlot k + 1 := hjk
    rcases copyCut_slot_of_isSome (RawConstellation.isSome_of_rayRef hq) with
      ⟨h0, -, -⟩ | ⟨h4, -, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · omega
    · -- `j` is the second copy, so `k` is the right wire, with payload `X`
      rcases copyCut_slot_of_isSome (RawConstellation.isSome_of_rayRef hp) with
        ⟨h0', -, -⟩ | ⟨h4', -, -⟩ | ⟨h2', -⟩ | ⟨h1', -⟩ | ⟨h3', rfl⟩
      all_goals first
        | omega
        | (rw [copyCut_payload_X hp (by decide)]
           exact LocalisedStellar.unifiable_X u)
    all_goals
      rw [copyCut_payload_X hq (by decide)]
      exact (LocalisedStellar.unifiable_X t).symm

/-- **A site ray of the first copy is its star's ray, relocated** (support; ledger S0.exec): at the
copy's input, `f`'s input. -/
theorem copyCut_first_input (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p : Nat} {t : Term signature} (hk : k % 4 = 1)
    (h : (copyCutUnion a ρ₀ ρ₁ f).rayRef k p =
      some (LocalisedStellar.siteRay true (ρ₀.map (rootSite 0)) t)) :
    f.rayRef (k / 4) p = some (LocalisedStellar.siteRay true (rootSite 0) t) := by
  rw [← show 4 * (k / 4) + 1 = k by omega, copyCut_rayRef_first] at h
  rcases relocate_arrow_rays hA hf ρ₀ h with ⟨π, he, hfp, -⟩ | ⟨t', he, -, -⟩ | ⟨hp, -⟩
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hfp
  · obtain ⟨hb, -, -⟩ := LocalisedStellar.siteRay_inj he
    cases hb
  · exact absurd hp LocalisedStellar.siteRay_not_plain

theorem copyCut_second_input (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k p : Nat} {t : Term signature} (hk : k % 4 = 3)
    (h : (copyCutUnion a ρ₀ ρ₁ f).rayRef k p =
      some (LocalisedStellar.siteRay true (ρ₁.map (rootSite 0)) t)) :
    f.rayRef (k / 4) p = some (LocalisedStellar.siteRay true (rootSite 0) t) := by
  rw [← show 4 * (k / 4) + 3 = k by omega, copyCut_rayRef_second] at h
  rcases relocate_arrow_rays hA hf ρ₁ h with ⟨π, he, hfp, -⟩ | ⟨t', he, -, -⟩ | ⟨hp, -⟩
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hfp
  · obtain ⟨hb, -, -⟩ := LocalisedStellar.siteRay_inj he
    cases hb
  · exact absurd hp LocalisedStellar.siteRay_not_plain

variable {hρ₀i hρ₀o hρ₁i hρ₁o} {hA : κ a = some A} {hf : RcShaped κ (arrowPlacement a b) f}
  {hne : ∃ k, (f k).isSome = true}

theorem copyCutChain_rPort {k p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).RPort k p t ↔ copyCutSlot k + 1 < 5 ∧
      (copyCutUnion a ρ₀ ρ₁ f).rayRef k p = some (LocalisedStellar.siteRay
        (copyCutSgn (copyCutSlot k)) (copyCutSite (copyCutSlot k)) t) := Iff.rfl

theorem copyCutChain_lPort {k p : Nat} {t : Term signature} :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).LPort k p t ↔ 0 < copyCutSlot k ∧
      (copyCutUnion a ρ₀ ρ₁ f).rayRef k p = some (LocalisedStellar.siteRay
        (!copyCutSgn (copyCutSlot k - 1)) (copyCutSite (copyCutSlot k - 1)) t) := Iff.rfl

theorem not_cutSites_par {ℓ : StableSite}
    (h : ℓ = leafSite 3 .left ∨ ℓ = leafSite 3 .right ∨ ℓ = rootSite 0) :
    ¬ cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []) ℓ := by
  rcases h with rfl | rfl | rfl <;>
    simp [cutSites, formulaSites, addressSite, child, leafSite, rootSite]

/-- **`(f ⅋ f) ∘ δ_A` is sorted** (support; ledger S0.universe): every boundary carries `A`; the
copies keep `f`'s contexts, `δ_A` and the wires sort their variable by `A`; the free rays are the
copies' outputs and pads and `δ_A`'s input, typed at `L` and off the cut sites. -/
noncomputable def copyCutSorted (hB : κ b = some B) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLl : L.sites (leafSite 3 .left)) (hLlB : L.sortAt (leafSite 3 .left) = some B)
    (hLr : L.sites (leafSite 3 .right)) (hLrB : L.sortAt (leafSite 3 .right) = some B)
    (hinhA : SortInhabited S A) :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).Sorted L
      (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])) where
  sort _ := A
  ctx k hk := by
    rcases copyCut_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h4, h₄, hfk⟩ | ⟨h2, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h3, rfl⟩
    · obtain ⟨Γ, hΓ⟩ := arrow_typed hf hfk
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR hnL => ?_⟩
      · have h' := (copyCutChain_rPort.mp hR).2
        rw [h0, show copyCutSgn 0 = true from rfl, show copyCutSite 0 = leafSite 5 .left from rfl,
          ← hρ₀i] at h'
        exact arrow_payload_inT (hΓ _ _ (copyCut_first_input hA hf h₄ h'))
          (arrowLocation_sortAt_input.trans hA)
      · have := (copyCutChain_lPort.mp hL).1
        rw [h0] at this
        cases this
      · have hx' := hx
        rw [← show 4 * (k / 4) + 1 = k by omega, copyCut_rayRef_first] at hx'
        rcases relocate_arrow_rays hA hf ρ₀ hx' with ⟨π, rfl, hfp, -⟩ | ⟨t, rfl, hfp, -⟩ |
            ⟨hp, hfp⟩
        · refine absurd (copyCutChain_rPort.mpr ⟨by rw [h0]; decide, ?_⟩) (hnR π)
          rw [hx, h0, hρ₀i]
          rfl
        · rw [hρ₀o]
          refine ⟨.inl ⟨false, _, t, rfl, hLl, .inl ⟨B, hLlB, ?_⟩⟩, ?_⟩
          · exact arrow_payload_inT (hΓ _ _ hfp) (arrowLocation_sortAt_output.trans hB)
          · intro bb ℓ t' he
            obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
            exact not_cutSites_par (.inl rfl)
        · refine ⟨.inr ?_, fun bb ℓ t he => absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain⟩
          rcases hΓ _ _ hfp with ⟨bb, ℓ, t, he, -⟩ | hpad
          · exact absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain
          · exact hpad
    · obtain ⟨Γ, hΓ⟩ := arrow_typed hf hfk
      refine ⟨Γ, fun p t hR => ?_, fun p t hL => ?_, fun p x hx hnR hnL => ?_⟩
      · have := (copyCutChain_rPort.mp hR).1
        rw [h4] at this
        omega
      · have h' := (copyCutChain_lPort.mp hL).2
        rw [h4, show (!copyCutSgn (4 - 1)) = true from rfl,
          show copyCutSite (4 - 1) = leafSite 5 .right from rfl, ← hρ₁i] at h'
        show InT S Γ A t
        exact arrow_payload_inT (hΓ _ _ (copyCut_second_input hA hf h₄ h'))
          (arrowLocation_sortAt_input.trans hA)
      · have hx' := hx
        rw [← show 4 * (k / 4) + 3 = k by omega, copyCut_rayRef_second] at hx'
        rcases relocate_arrow_rays hA hf ρ₁ hx' with ⟨π, rfl, hfp, -⟩ | ⟨t, rfl, hfp, -⟩ |
            ⟨hp, hfp⟩
        · refine absurd (copyCutChain_lPort.mpr ⟨by rw [h4]; decide, ?_⟩) (hnL π)
          rw [hx, h4, hρ₁i]
          rfl
        · rw [hρ₁o]
          refine ⟨.inl ⟨false, _, t, rfl, hLr, .inl ⟨B, hLrB, ?_⟩⟩, ?_⟩
          · exact arrow_payload_inT (hΓ _ _ hfp) (arrowLocation_sortAt_output.trans hB)
          · intro bb ℓ t' he
            obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
            exact not_cutSites_par (.inr (.inl rfl))
        · refine ⟨.inr ?_, fun bb ℓ t he => absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain⟩
          rcases hΓ _ _ hfp with ⟨bb, ℓ, t, he, -⟩ | hpad
          · exact absurd (he ▸ hp) LocalisedStellar.siteRay_not_plain
          · exact hpad
    all_goals
      refine ⟨fun y => if y = 0 then some A else none, fun p t hR => ?_, fun p t hL => ?_,
        fun p x hx hnR hnL => ?_⟩
    · rw [copyCut_payload_X (copyCutChain_rPort.mp hR).2 (by decide)]
      exact inT_X hinhA
    · rw [copyCut_payload_X (copyCutChain_lPort.mp hL).2 (by decide)]
      exact inT_X hinhA
    · rw [copyCut_rayRef_hub] at hx
      match p, hx with
      | 0, hx =>
          cases hx
          refine ⟨.inl ⟨true, rootSite 0, X, rfl, hLi, .inl ⟨A, hLA, inT_X hinhA⟩⟩, ?_⟩
          intro bb ℓ t he
          obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
          exact not_cutSites_par (.inr (.inr rfl))
      | 1, _ => exact absurd (copyCutChain_lPort.mpr ⟨by decide, copyCut_rayRef_hub_one⟩) (hnL X)
      | 2, _ => exact absurd (copyCutChain_rPort.mpr ⟨by decide, copyCut_rayRef_hub_two⟩) (hnR X)
      | _ + 3, hx => cases hx
    · rw [copyCut_payload_X (copyCutChain_rPort.mp hR).2 (by decide)]
      exact inT_X hinhA
    · rw [copyCut_payload_X (copyCutChain_lPort.mp hL).2 (by decide)]
      exact inT_X hinhA
    · rw [copyCut_rayRef_wire_l] at hx
      match p, hx with
      | 0, _ => exact absurd (copyCutChain_rPort.mpr ⟨by decide, copyCut_rayRef_wire_l 0⟩) (hnR X)
      | 1, _ => exact absurd (copyCutChain_lPort.mpr ⟨by decide, copyCut_rayRef_wire_l 1⟩) (hnL X)
      | _ + 2, hx => cases hx
    · rw [copyCut_payload_X (copyCutChain_rPort.mp hR).2 (by decide)]
      exact inT_X hinhA
    · rw [copyCut_payload_X (copyCutChain_lPort.mp hL).2 (by decide)]
      exact inT_X hinhA
    · rw [copyCut_rayRef_wire_r] at hx
      match p, hx with
      | 0, _ => exact absurd (copyCutChain_lPort.mpr ⟨by decide, copyCut_rayRef_wire_r 0⟩) (hnL X)
      | 1, _ => exact absurd (copyCutChain_rPort.mpr ⟨by decide, copyCut_rayRef_wire_r 1⟩) (hnR X)
      | _ + 2, hx => cases hx

/-- **The key of a class of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): one star of `f` in both
copies, the wires, `δ_A`. -/
def copyCutKey (k j : Nat) : Nat :=
  if j = 0 then k else if j = 1 then 2 else if j = 2 then 0 else if j = 3 then 6 else k + 2

/-- **A correct diagram of `(f ⅋ f) ∘ δ_A` unifies the two copies' input guards** (support; ledger
S0.exec): read slot by slot (`SiteChain.exists_chainSolves`), its equations put the first copy's
guard, the left wire, `δ_A`, the right wire and the second copy's guard in one chain of equalities,
so the two guards, renamed apart, have a common instance. No clause of `RcShaped` beyond those that
make the cut union a site chain (`copyCutChain`) is used; in particular not `splits.disjoint`. -/
theorem copyCut_guards_unify (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ : δ.CorrectSaturated)
    {v w : Fin δ.graph.vertexCount} (hv : copyCutSlot (δ.map.vertex v) = 0)
    (h4 : copyCutSlot (δ.map.vertex w) = 4) {p₀ p₁ : Nat} {π₀ π₁ : Term signature}
    (hp₀ : f.rayRef (δ.map.vertex v / 4) p₀ =
      some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hp₁ : f.rayRef (δ.map.vertex w / 4) p₁ =
      some (LocalisedStellar.siteRay true (rootSite 0) π₁)) :
    LocalisedStellar.Unifiable π₀ π₁ := by
  let C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne
  have hvC : C.slot (δ.map.vertex v) = 0 := hv
  have hv0 : copyCutSlot (δ.map.vertex v) = 0 := hv
  have h₄v : δ.map.vertex v % 4 = 1 := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined v) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
  have h₄w : δ.map.vertex w % 4 = 3 := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined w) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
  -- the chain's solution links the two copies' guards
  obtain ⟨θ, hθ⟩ := C.exists_chainSolves hδ.2 hδ.1
  obtain ⟨line, hl₁, hl₂⟩ := C.exists_line hδ.2
  have hs : ∀ i, i < 5 → copyCutSlot (δ.map.vertex (line i)) = i := hl₁
  have hv1 : δ.map.vertex (line 1) = 2 := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 1)) with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ <;> first | exact h | (have := hs 1 (by decide); omega)
  have hv2 : δ.map.vertex (line 2) = 0 := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 2)) with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | (have := hs 2 (by decide); omega)
  have hv3 : δ.map.vertex (line 3) = 6 := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined (line 3)) with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> first | exact h | (have := hs 3 (by decide); omega)
  have hR₀ : C.RPort (δ.map.vertex v) p₀ π₀ := by
    refine copyCutChain_rPort.mpr ⟨by rw [hv0]; decide, ?_⟩
    rw [hv0, ← show 4 * (δ.map.vertex v / 4) + 1 = δ.map.vertex v by omega,
      copyCut_rayRef_first, relocate_rayRef_siteRay ρ₀ hp₀, hρ₀i]
    rfl
  have hL₁ : C.LPort (δ.map.vertex w) p₁ π₁ := by
    refine copyCutChain_lPort.mpr ⟨by rw [h4]; decide, ?_⟩
    rw [h4, ← show 4 * (δ.map.vertex w / 4) + 3 = δ.map.vertex w by omega,
      copyCut_rayRef_second, relocate_rayRef_siteRay ρ₁ hp₁, hρ₁i]
    rfl
  have e₀ := hθ v (line 1) (by rw [hl₁ 1 (show 1 < 5 by decide), hvC]) p₀ π₀ 1 X hR₀
    (copyCutChain_lPort.mpr ⟨by rw [hv1]; decide, by rw [hv1]; rfl⟩)
  have e₁ := hθ (line 1) (line 2)
    (by rw [hl₁ 1 (show 1 < 5 by decide), hl₁ 2 (show 2 < 5 by decide)]) 0 X 1 X
    (copyCutChain_rPort.mpr ⟨by rw [hv1]; decide, by rw [hv1]; rfl⟩)
    (copyCutChain_lPort.mpr ⟨by rw [hv2]; decide, by rw [hv2]; rfl⟩)
  have e₂ := hθ (line 2) (line 3)
    (by rw [hl₁ 2 (show 2 < 5 by decide), hl₁ 3 (show 3 < 5 by decide)]) 2 X 0 X
    (copyCutChain_rPort.mpr ⟨by rw [hv2]; decide, by rw [hv2]; rfl⟩)
    (copyCutChain_lPort.mpr ⟨by rw [hv3]; decide, by rw [hv3]; rfl⟩)
  have e₃ := hθ (line 3) w (by rw [hl₁ 3 (show 3 < 5 by decide)]; exact h4) 1 X p₁ π₁
    (copyCutChain_rPort.mpr ⟨by rw [hv3]; decide, by rw [hv3]; rfl⟩) hL₁
  rw [hvC, hl₁ 1 (show 1 < 5 by decide)] at e₀
  rw [hl₁ 1 (show 1 < 5 by decide), hl₁ 2 (show 2 < 5 by decide)] at e₁
  rw [hl₁ 2 (show 2 < 5 by decide), hl₁ 3 (show 3 < 5 by decide)] at e₂
  rw [hl₁ 3 (show 3 < 5 by decide)] at e₃
  change Term.subst (θ 3) X = Term.subst (θ (copyCutSlot (δ.map.vertex w))) π₁ at e₃
  rw [h4] at e₃
  exact ⟨θ 0, θ 4, e₀.trans (e₁.trans (e₂.trans e₃))⟩

/-- **The two copies of a class of `(f ⅋ f) ∘ δ_A` carry one star of `f`** (support; ledger
S0.exec): in a correct saturated diagram of the cut union, the second copy's star `4j' + 3` is the
first copy's `4j + 1` plus two, so `j' = j`. The two guards unify (`copyCut_guards_unify`), and two
distinct stars of `f` have non-unifiable guards (`arrow_guards_apart`), by these clauses only:
`RcShaped.oneInput` (every star holds a `+` ray at an input site, and `(0, [])` is the arrows' only
input site, `inputSite_arrow_iff`), `κ a = some A` (so `(0, [])` is case-typed, and two stars
holding a `+` ray there are alternatives of its split, `IsAlternative`), and `RcShaped.splits`'s
field `SplitsWellShaped.disjoint` (the guards of two alternatives of one split do not unify, B10).
This is why `(f ⅋ f) ∘ δ_A` has one class per star of `f` although `RcShaped` asks no determinacy.
-/
theorem copyCut_same_star (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ : δ.CorrectSaturated)
    {v w : Fin δ.graph.vertexCount} (hv : copyCutSlot (δ.map.vertex v) = 0)
    (hw : copyCutSlot (δ.map.vertex w) = 4) : δ.map.vertex w = δ.map.vertex v + 2 := by
  obtain ⟨h₄v, hfv⟩ : δ.map.vertex v % 4 = 1 ∧ (f (δ.map.vertex v / 4)).isSome = true := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined v) with ⟨-, h₄, hf'⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h₄, hf'⟩
    all_goals omega
  obtain ⟨h₄w, hfw⟩ : δ.map.vertex w % 4 = 3 ∧ (f (δ.map.vertex w / 4)).isSome = true := by
    rcases copyCut_slot_of_isSome (δ.map.vertexDefined w) with ⟨h, -⟩ | ⟨-, h₄, hf'⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · exact ⟨h₄, hf'⟩
    all_goals omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfv
  obtain ⟨p₁, π₁, hp₁⟩ := arrow_input_exists hA hf hfw
  have hunif := copyCut_guards_unify hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ hv hw hp₀ hp₁
  have hj : δ.map.vertex v / 4 = δ.map.vertex w / 4 :=
    Decidable.byContradiction fun hne' => arrow_guards_apart hA hf hne' hp₀ hp₁ hunif
  omega

/-- **A class of `(f ⅋ f) ∘ δ_A` is one star of `f`, in both copies** (support; ledger S0.exec): the
wires and `δ_A` are single stars, and the two copies carry one star (`copyCut_same_star`). -/
theorem copyCut_keyedBy : (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).KeyedBy copyCutKey := by
  intro δ hδ v w hv
  let C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne
  show δ.map.vertex w = copyCutKey (δ.map.vertex v) (copyCutSlot (δ.map.vertex w))
  rcases copyCut_slot_of_isSome (δ.map.vertexDefined w) with ⟨h0, -, -⟩ | ⟨h4, -, -⟩ |
      ⟨h2, he⟩ | ⟨h1, he⟩ | ⟨h3, he⟩
  · have hvw : w = v := C.vertex_eq_of_slot hδ.2 (h0.trans hv.symm)
    subst hvw
    rw [h0]
    rfl
  · rw [h4]
    exact copyCut_same_star hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ hv h4
  · rw [h2, he]
    rfl
  · rw [h1, he]
    rfl
  · rw [h3, he]
    rfl

/-- **Every star of `f` keys a solvable choice of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec):
the wires and `δ_A` take the star's input guard, which both copies share. -/
theorem copyCut_choice {k : Nat} (hk : (copyCutUnion a ρ₀ ρ₁ f k).isSome = true)
    (h0 : copyCutSlot k = 0) :
    (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).Choice (copyCutKey k) ∧ copyCutKey k 0 = k ∧
      ∃ θ, (copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).ChainSolves θ (copyCutKey k) := by
  rcases copyCut_slot_of_isSome hk with ⟨-, h₄, hfk⟩ | ⟨h4, -, -⟩ | ⟨h2, -⟩ | ⟨h1, -⟩ | ⟨h3, -⟩
  rotate_left
  · omega
  · omega
  · omega
  · omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  refine ⟨fun i hi => ?_, rfl, fun i => if i = 0 ∨ i = 4 then Term.var else fun _ => π₀,
    fun i hi p t q u hR hL => ?_⟩
  · have hi' : i < 5 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hk, h0⟩
    · exact ⟨copyCut_isSome_wire 0 (by decide),
        by show copyCutSlot (copyCutKey k 1) = 1; simp [copyCutKey]; rfl⟩
    · exact ⟨copyCut_isSome_hub, by show copyCutSlot (copyCutKey k 2) = 2; simp [copyCutKey]; rfl⟩
    · exact ⟨copyCut_isSome_wire 1 (by decide),
        by show copyCutSlot (copyCutKey k 3) = 3; simp [copyCutKey]; rfl⟩
    · refine ⟨?_, ?_⟩
      · show (copyCutUnion a ρ₀ ρ₁ f (k + 2)).isSome = true
        rw [show k + 2 = 4 * (k / 4) + 3 by omega]
        exact copyCut_isSome_second hfk
      · show copyCutSlot (k + 2) = 4
        have h3 : (k + 2) % 4 = 3 := by omega
        simp [copyCutSlot, h3]
  · have hi' : i + 1 < 5 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · -- the first copy's guard against the left wire
      have hR' := (copyCutChain_rPort.mp hR).2
      change (copyCutUnion a ρ₀ ρ₁ f).rayRef k p =
        some (LocalisedStellar.siteRay (copyCutSgn (copyCutSlot k)) (copyCutSite (copyCutSlot k)) t)
        at hR'
      rw [h0, show copyCutSgn 0 = true from rfl, show copyCutSite 0 = leafSite 5 .left from rfl,
        ← hρ₀i] at hR'
      have hfp := copyCut_first_input hA hf h₄ hR'
      obtain rfl := arrow_ray_unique hA hf hfp hp₀
      obtain rfl : t = π₀ :=
        (LocalisedStellar.siteRay_inj (Option.some.inj (hfp.symm.trans hp₀))).2.2
      have hu := copyCut_payload_X (copyCutChain_lPort.mp hL).2 (by simp [copyCutKey])
      subst hu
      show Term.subst Term.var t = t
      exact Term.subst_var t
    · have ht := copyCut_payload_X (copyCutChain_rPort.mp hR).2 (by simp [copyCutKey])
      have hu := copyCut_payload_X (copyCutChain_lPort.mp hL).2 (by simp [copyCutKey])
      subst ht hu
      rfl
    · have ht := copyCut_payload_X (copyCutChain_rPort.mp hR).2 (by simp [copyCutKey])
      have hu := copyCut_payload_X (copyCutChain_lPort.mp hL).2 (by simp [copyCutKey])
      subst ht hu
      rfl
    · -- the right wire against the second copy's guard
      have ht := copyCut_payload_X (copyCutChain_rPort.mp hR).2 (by simp [copyCutKey])
      subst ht
      have hL' := (copyCutChain_lPort.mp hL).2
      change (copyCutUnion a ρ₀ ρ₁ f).rayRef (k + 2) q = some (LocalisedStellar.siteRay
        (!copyCutSgn (copyCutSlot (k + 2) - 1)) (copyCutSite (copyCutSlot (k + 2) - 1)) u) at hL'
      have hs4 : copyCutSlot (k + 2) = 4 := by
        have h3 : (k + 2) % 4 = 3 := by omega
        simp [copyCutSlot, h3]
      rw [hs4, show (!copyCutSgn (4 - 1)) = true from rfl,
        show copyCutSite (4 - 1) = leafSite 5 .right from rfl, ← hρ₁i] at hL'
      have hfq := copyCut_second_input hA hf (by omega) hL'
      rw [show (k + 2) / 4 = k / 4 by omega] at hfq
      obtain rfl := arrow_ray_unique hA hf hfq hp₀
      obtain rfl : u = π₀ :=
        (LocalisedStellar.siteRay_inj (Option.some.inj (hfq.symm.trans hp₀))).2.2
      show (fun _ => u : Nat → Term signature) 0 = Term.subst Term.var u
      exact (Term.subst_var u).symm

/-- **`(f ⅋ f) ∘ δ_A` executes into the members' universe** (support; ledger S0.exec): under
`HMGU`, its cut has an execution, and every execution of it is typed at `L` with finite support.
-/
theorem copyCut_executions (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true) {L : Location S}
    (hLi : L.sites (rootSite 0)) (hLA : L.sortAt (rootSite 0) = some A)
    (hLl : L.sites (leafSite 3 .left)) (hLlB : L.sortAt (leafSite 3 .left) = some B)
    (hLr : L.sites (leafSite 3 .right)) (hLrB : L.sortAt (leafSite 3 .right) = some B) :
    (∃ E, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E) ∧
      ∀ E, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E →
          MemberUniverse L E := by
  obtain ⟨N, hN⟩ := hf.support
  let C := copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne
  refine ⟨C.exists_execution hMGU _ (copyCut_supportBelow hN) (show 0 < 5 by decide)
    (fun k hk h0 => copyCut_choice hk h0) copyCut_keyedBy, fun E hE => ?_⟩
  exact C.memberUniverse_of_execution
    (copyCutSorted hB hLi hLA hLl hLlB hLr hLrB (hinh A)) O K hinh
    (copyCut_supportBelow hN) copyCut_keyedBy hE

end CopyCut

/-! ## The target -/

/-- **`copyLawExecutions` holds** (generated; ledger G1.D4; the review of #474,
issuecomment-7288615250): with principal unifiers, for a non-empty R_c-shaped candidate `f : A → B`
between generated types and the copy law's two relocations, each of the three cuts `δ_B ∘ f`,
`(f ⅋ f) ∘ δ_A` and `ε_B ∘ f` has an execution, and every execution of each, for every choice of
representatives and of principal solutions that `IsExecution` admits, is in the members' universe
where `copyLaw` compares it: typed, with finite support. So `copyLaw` cannot hold by vacuity.

The proof: each cut union is a site chain (`oneCutChain`, `copyCutChain`), whose correct saturated
`D`-diagrams are, up to isomorphism, one path per star of `f` (`SiteChain.isoRel_of_sameSlots`,
`oneCut_keyedBy`, `copyCut_keyedBy`; for `(f ⅋ f) ∘ δ_A`, the two copies carry one star, since
distinct stars' input guards do not unify); an execution exists under `HMGU`
(`SiteChain.exists_execution`); and every output star is typed under every principal solution
(`SiteChain.outputStar_starTyped`, through `SortOracle.principal_typing`). -/
theorem copyLawExecutions_holds : copyLawExecutions := by
  intro hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  have houts₀ : ∀ ℓ ∈ ([] : List StableSite), ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 :=
    fun _ h => nomatch h
  have hLi : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (rootSite 0) := .inl rfl
  have hLA : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (rootSite 0) = some A := by
    simp [Location.union, Location.single]
  have hLl : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (leafSite 3 .left) := .inr (.inl rfl)
  have hLlB : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (leafSite 3 .left) = some B := by
    simp [Location.union, Location.single, leafSite, rootSite]
  have hLr : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (leafSite 3 .right) := .inr (.inr rfl)
  have hLrB : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (leafSite 3 .right) = some B := by
    simp [Location.union, Location.single, leafSite, rootSite]
  refine ⟨?_, ?_, ?_⟩
  · exact oneCut_executions hMGU SortOracle.gen SortCode.gen genSortInhabited hA hB hf hne houts
      hLi hLA fun ℓ hℓ => by
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · exact ⟨hLl, hLlB⟩
        · rcases List.mem_singleton.mp hℓ with rfl
          exact ⟨hLr, hLrB⟩
  · exact copyCut_executions hMGU SortOracle.gen SortCode.gen genSortInhabited hρ₀i hρ₀o hρ₁i hρ₁o
      hA hB hf hne hLi hLA hLl hLlB hLr hLrB
  · rw [discardStar_eq_hub]
    exact oneCut_executions hMGU SortOracle.gen SortCode.gen genSortInhabited hA hB hf hne houts₀
      (L := Location.single (rootSite 0) A) rfl (by simp [Location.single]) fun _ h => nomatch h

end TranscendentalSyntax.MLL.CaseTyped
