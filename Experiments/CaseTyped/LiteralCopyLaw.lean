import Experiments.CaseTyped.CopyLaw

/-!
# R_c⁺: the copy law on the nose and up to erasure (VDT's R1 and R2)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves VDT's R1 in `⅋` form, per pair of
executions, on the nose and up to erasure, and R2, the target `copyLawLiteral`.

**What it proves.** For a non-empty R_c-shaped `f : A → B`, pads allowed, at `copyLaw`'s cuts,
sites and relocations:
- *Each pair of executions* of `δ_B ∘ f` and `(f ⅋ f) ∘ δ_A` is `~ps` iff `f` is pad-free and
  literally determinate (`parPair_plainSiteEquivalent_iff`), and `~E` iff `f` is literally
  determinate (`parPair_erasedEquivalent_iff`); no `HMGU` is needed, the executions being given.
  With `HMGU`, the quantified forms of R1's `⅋` pair (`copy_law_par_literal`,
  `copy_law_par_erased`), at executions that exist (`parPair_executions`); over the generated
  sorts, `copyLawLiteralErased`'s first conjunct, word for word (`copyLawLiteralErased_par`).
- *R2*: with `HMGU`, for pad-free `f`, R_c-admissible and exhaustive iff the `⅋` copy pair is
  `~ps` and the discard pair `≃_c` (`copy_law_literal`, `copyLawLiteral_holds`); the discard
  clause is observational, `copyLaw`'s (`discard_law`).
- *Per class*, under every admitted principal solution: a class of `δ_B ∘ f` through the star `s`
  has `|s| − 1 + 2` rays, its input and pads renamed and the hub's outputs carrying the output
  payload (`oneCut_outputStar_size`, `oneCut_siteRay_cases`, `oneCut_ray_cases`); a class of
  `(f ⅋ f) ∘ δ_A` has `2|s| − 1`, each copy's output and pads renamed by its copy and `δ_A`'s input
  (`copyCut_outputStar_size`, `copyCut_siteRay_cases`, `copyCut_ray_cases`). No boundary ray is
  frozen. After the copy the two outputs share all their variables; before it, the two copies
  share only the input guard's variables' images (`copyCut_fresh_apart`).
- *Necessity*: a relation of two classes once transformed (`~ps` itself, or after erasure) matches
  their keys, the input ray going to the input ray renamed and the guards of distinct stars not
  unifying (`key_eq_of_starRel`); `~ps` counts the rays, so the star has two
  (`parClasses_padFree_of_starRel`); and a fresh output variable would be identified across the
  copies (`parClasses_of_starRel`), at every sort, a singleton one included.
- *Sufficiency*: through one determinate star, the classes are variants, on the nose without pads
  (`parClasses_variant`) and once erased with them (`parClasses_variant_erased`): one permutation
  matches the payloads (`parClasses_payloads`); the stars of `f` key both executions one-to-one
  (`parExecutions_related`).
- *Literal determinacy*, on R_c-shaped arrows, is that each star's output payload has its
  variables in its input payload (`determinate_iff_outputs`).

**Source contract.** VDT's final report §2, l. 291 ("R1, D2(e). For f ≠ ∅, each pair is ~ps iff f
is pad-free and no output has a fresh variable. Each pair is ~E iff no output has a fresh
variable.") and l. 292 (R2), with ll. 198–205 (the pads counted once and twice); DT's final report
§1.8 (e), ll. 292–294. The review of #493, §3: "Recommend proving the stronger per-key syntactic
normal forms under arbitrary admitted principal solutions (up to variant), including exactly the
surviving pad positions and no frozen boundary rays"; "a star bijection must match the source key
to itself"; "A variable permutation cannot identify the two fresh images that the pre-copy side
separates. This applies equally at a singleton sort"; "For pad obstruction in par form, the counts
are p versus 2p"; "For erasure, use the exact signed-ray presentation with shared variables";
"#492's f° ... must not be substituted for f in a literal-law argument"; "R2's discard clause
remains observational".

**What is not claimed.** R1's `×` pair (`copyLawLiteralErased`'s second half) here: it needs the
hub chains of `CaseTyped.ProductExecutions`, which this module does not import, and
`CaseTyped.ProductLiteralCopyLaw` proves it, with the target (`copyLawLiteralErased_holds`); the
copy laws beyond R_c shape (DT's `P`, calibrated in `CaseTyped.LiteralCalibration`). `f°`
(`CaseTyped.FreshNormalisation`) enters no argument here.

**Choices made here.**
- *The stronger, per-pair form is the primary statement*, the review of #493's "Keep the
  distinction when recording results": the iff for every pair of executions, from which the
  quantified iff follows at executions that exist.
- *A transformation `T` of the stars*, the identity or the erasure of plain rays, carries the
  necessity argument once for both relations (`parClasses_of_starRel`, `parExecutions_matched`).
- *The correspondence of two executions* is taken by `Classical.choose`, one occurrence at a time
  (`exists_bijection_of_keys`).

**Choice.** The classes' sizes, rays and variants (through Gate 0's `outputStar` and the
`⅋` pair's relocations), the counting helpers, R00's equivalences on stars (`forgetSite`,
`starKeep`), the correspondence (`Classical.choose`) and the laws use `Classical.choice`. The
others use none: `eq_of_sameRayUpToSite_siteRay`, `payload_of_sameRayUpToSite`,
`starRel_siteRays`, `starRel_size`, `starRel_of_variant`, `key_eq_of_starRel`,
`payload_eq_of_starRel`, `exists_perm_of_renamings`, `rayRef_of_lt`, `lt_of_rayRef`,
`LinkDiagram.exists_port_of_rayRef`, `oneCut_line_at`, `not_plain_of_sorted_hasVar`,
`sorted_of_output_hasVar` and `determinate_iff_outputs`.

**Ledger** (plan §4). Scope: base. Generated here: `parPair_plainSiteEquivalent_iff` and
`parPair_erasedEquivalent_iff` (G1.D4, given S0.*, S1.syntax and S1.wire), `copy_law_par_literal`,
`copy_law_par_erased`, `copy_law_literal`, `copyLawLiteral_holds` and `copyLawLiteralErased_par`
(G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU). Support rows (S0.exec, S0.interface,
S0.sequent, S0.universe, S0.H3c), proved, and helpers. Supplied here: nothing.

**Imports.** `CaseTyped.CopyLaw`, for the `⅋` pair's classes (`oneCut_*`, `copyCut_*`,
`discard_law`), and through it `CaseTyped.CopyLawExecutions` (`oneCut_executions`,
`copyCut_executions`, `arrow_guards_apart`), R00's erasure of `LocalisedStellar.ErasedMatching`
(`LocalisedStellar.StarRel`, `eraseStar`, `erasedEquivalent_iff_stars`) and
`CaseTyped.RelationalInvariance` (`eq_of_subst_eq_of_hasVar`). `PadFree` stays in
`CaseTyped.Targets`, which this module reaches through `CaseTyped.CopyLawExecutions`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Terms, rays and stars -/

/-- **A coloured site ray is one ray up to site only with itself** (support; ledger S0.interface):
`~ps` forgets the sites of plain rays only. -/
theorem eq_of_sameRayUpToSite_siteRay {c : Bool} {ℓ : StableSite} {w x : Term signature}
    (h : LocalisedStellar.SameRayUpToSite (LocalisedStellar.siteRay c ℓ w) x) :
    x = LocalisedStellar.siteRay c ℓ w := by
  rcases h with h | ⟨ℓ₁, ℓ₂, u, hu, h₁, -⟩
  · exact h.symm
  · exact absurd (h₁ ▸ LocalisedStellar.plainTerm_unaryApp hu) LocalisedStellar.siteRay_not_plain

/-- **Two stars of one shape whose rays are all site rays, with payloads matched by a permutation of
the variables, are variants** (support; ledger S0.pres): the rays matched by their signed site. -/
theorem variant_of_starShape_sites {i : StableSite} {os : List StableSite}
    {s s' : RawStar signature} (h : StarShape i os s) (h' : StarShape i os s')
    (hsite : ∀ j, IsSiteRayPos s j) (hsite' : ∀ j, IsSiteRayPos s' j) (ν : VariablePermutation)
    (hpay : ∀ j j' c ℓ w w', s.2 j = LocalisedStellar.siteRay c ℓ w →
      s'.2 j' = LocalisedStellar.siteRay c ℓ w' → Term.rename ν.forward w = w') :
    s.Variant s' := by
  obtain ⟨e, he⟩ := h.evenProfiles h'
  refine ⟨⟨fun j => (e.forward ⟨j, hsite j⟩).1, fun j' => (e.backward ⟨j', hsite' j'⟩).1,
    fun j => ?_, fun j' => ?_⟩, ν, fun j => ?_⟩
  · show (e.backward ⟨(e.forward ⟨j, hsite j⟩).1, hsite' _⟩).1 = j
    rw [show (⟨(e.forward ⟨j, hsite j⟩).1, hsite' _⟩ : {p // IsSiteRayPos s' p}) =
      e.forward ⟨j, hsite j⟩ from rfl, e.leftInv]
  · show (e.forward ⟨(e.backward ⟨j', hsite' j'⟩).1, hsite _⟩).1 = j'
    rw [show (⟨(e.backward ⟨j', hsite' j'⟩).1, hsite _⟩ : {p // IsSiteRayPos s p}) =
      e.backward ⟨j', hsite' j'⟩ from rfl, e.rightInv]
  · obtain ⟨c, ℓ, w, hw⟩ := hsite j
    obtain ⟨w', hw'⟩ := (he ⟨j, hsite j⟩ c ℓ).mp ⟨w, hw⟩
    show Term.rename ν.forward (s.2 j) = s'.2 (e.forward ⟨j, hsite j⟩).1
    rw [hw, hw', LocalisedStellar.rename_siteRay, hpay _ _ c ℓ w w' hw hw']

/-- **Matched rays of `~ps` carry renamed payloads at each signed site** (support; ledger
S0.interface): a ray `±ℓ(w)` of the first star is matched to the second star's ray at `(±, ℓ)`,
whose payload is `w` renamed. -/
theorem payload_of_sameRayUpToSite {i : StableSite} {os : List StableSite}
    {s s' : RawStar signature} (h' : StarShape i os s') {π : Fin s.1 → Fin s'.1} {ν : Nat → Nat}
    (hπ : ∀ j, LocalisedStellar.SameRayUpToSite (Term.rename ν (s.2 j)) (s'.2 (π j)))
    {j : Fin s.1} {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hj : s.2 j = LocalisedStellar.siteRay c ℓ w) {j' : Fin s'.1} {w' : Term signature}
    (hj' : s'.2 j' = LocalisedStellar.siteRay c ℓ w') : w' = Term.rename ν w := by
  have h1 := hπ j
  rw [hj, LocalisedStellar.rename_siteRay] at h1
  have h2 := eq_of_sameRayUpToSite_siteRay h1
  rw [h'.uniq h2 hj'] at h2
  exact (LocalisedStellar.siteRay_inj (hj'.symm.trans h2)).2.2

/-! ## Stars up to the sites of their plain rays -/

/-- **Variants stay variants with the sites of plain rays forgotten** (support; ledger
S0.interface). -/
theorem variant_mapRays_forgetSite {e e' : RawStar signature} (h : e.Variant e') :
    (e.mapRays LocalisedStellar.forgetSite).Variant (e'.mapRays LocalisedStellar.forgetSite) := by
  obtain ⟨π, ν, hν⟩ := h
  refine ⟨π, ν, fun i => ?_⟩
  exact (LocalisedStellar.rename_forgetSite ν.forward (e.2 i)).trans
    (congrArg LocalisedStellar.forgetSite (hν i))

/-- **A ray whose site, if plain, is forgotten is a coloured site ray only if it was one** (support;
ledger S0.interface). -/
theorem eq_siteRay_of_forgetSite {y w : Term signature} {c : Bool} {ℓ : StableSite}
    (h : LocalisedStellar.forgetSite y = LocalisedStellar.siteRay c ℓ w) :
    y = LocalisedStellar.siteRay c ℓ w := by
  by_cases hp : PlainTerm y
  · have := LocalisedStellar.plainTerm_forgetSite_iff.mpr hp
    rw [h] at this
    exact absurd this LocalisedStellar.siteRay_not_plain
  · rwa [LocalisedStellar.forgetSite_of_not_plain hp] at h

/-- **Under a variant of the forgotten stars, a site ray goes to a site ray of its signed site, its
payload renamed** (support; ledger S0.interface). -/
theorem siteRay_of_forgotten_variant {e e' : RawStar signature}
    {π : IndexBijection (Fin e.1) (Fin e'.1)} {ν : VariablePermutation}
    (hν : ∀ i, Term.rename ν.forward (LocalisedStellar.forgetSite (e.2 i)) =
      LocalisedStellar.forgetSite (e'.2 (π.forward i)))
    {i : Fin e.1} {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hi : e.2 i = LocalisedStellar.siteRay c ℓ w) :
    e'.2 (π.forward i) = LocalisedStellar.siteRay c ℓ (Term.rename ν.forward w) := by
  have h := hν i
  rw [hi, LocalisedStellar.forgetSite_of_not_plain LocalisedStellar.siteRay_not_plain,
    LocalisedStellar.rename_siteRay] at h
  exact eq_siteRay_of_forgetSite h.symm

/-- **A ray of a star with some rays kept is a ray of the star that is kept** (support; ledger
S0.interface). -/
theorem starKeep_ray {P : Term signature → Prop} {s : RawStar signature}
    (j : Fin (LocalisedStellar.starKeep P s).1) :
    ∃ i, (LocalisedStellar.starKeep P s).2 j = s.2 i ∧ P (s.2 i) := by
  classical
  have h : (LocalisedStellar.starKeep P s).2 j ∈
      (List.ofFn s.2).filter fun t => decide (P t) := List.getElem_mem _
  obtain ⟨hmem, hP⟩ := List.mem_filter.mp h
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
  exact ⟨i, hi.symm, by rw [hi]; exact of_decide_eq_true hP⟩

/-- **A kept ray of a star is a ray of the star with some rays kept** (support; ledger
S0.interface). -/
theorem exists_starKeep_ray {P : Term signature → Prop} {s : RawStar signature} {i : Fin s.1}
    (hi : P (s.2 i)) : ∃ j, (LocalisedStellar.starKeep P s).2 j = s.2 i := by
  classical
  have h : s.2 i ∈ (List.ofFn s.2).filter fun t => decide (P t) :=
    List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true hi⟩
  obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j, hj⟩, hji⟩

/-! ## Stars related up to the sites of plain rays -/

/-- **A star related to another up to the sites of plain rays carries each of its site rays,
renamed by one permutation** (support; ledger S0.interface): `~ps` keeps every site ray. -/
theorem starRel_siteRays {e e' : RawStar signature} (h : LocalisedStellar.StarRel e e') :
    ∃ ν : VariablePermutation, ∀ (j : Fin e.1) c ℓ w,
      e.2 j = LocalisedStellar.siteRay c ℓ w →
        ∃ j', e'.2 j' = LocalisedStellar.siteRay c ℓ (Term.rename ν.forward w) := by
  obtain ⟨π, ν, hπ⟩ := h
  refine ⟨ν, fun j c ℓ w hj => ⟨π.forward j, ?_⟩⟩
  have h1 := hπ j
  rw [hj, LocalisedStellar.rename_siteRay] at h1
  exact eq_of_sameRayUpToSite_siteRay h1

/-- **Related stars have one size** (support; ledger S0.interface): `~ps` counts the rays, pads
included. -/
theorem starRel_size {e e' : RawStar signature} (h : LocalisedStellar.StarRel e e') :
    e.1 = e'.1 :=
  let ⟨π, _, _⟩ := h
  π.eq_of_fin

/-- **Variants are related** (support; ledger S0.interface). -/
theorem starRel_of_variant {e e' : RawStar signature} (h : e.Variant e') :
    LocalisedStellar.StarRel e e' :=
  let ⟨π, ν, hν⟩ := h
  ⟨π, ν, fun i => .inl (hν i)⟩

/-- **The relation passes to variants on both sides** (support; ledger S0.interface): it is
`~ps` of the one-star constellations, an equivalence, which equivalent presentations give. -/
theorem starRel_of_variants {e₁ e₂ s₁ s₂ : RawStar signature}
    (h : LocalisedStellar.StarRel e₁ e₂) (h₁ : e₁.Variant s₁) (h₂ : e₂.Variant s₂) :
    LocalisedStellar.StarRel s₁ s₂ := by
  obtain ⟨π₁, ν₁, hν₁⟩ := h₁
  obtain ⟨π₂, ν₂, hν₂⟩ := h₂
  rw [← LocalisedStellar.plainSiteEquivalent_single_iff] at h ⊢
  exact ((LocalisedStellar.PlainSiteEquivalent.of_equivalent
      ⟨LocalisedStellar.singleEquiv ⟨π₁, ν₁, hν₁⟩⟩).symm.trans h).trans
    (LocalisedStellar.PlainSiteEquivalent.of_equivalent
      ⟨LocalisedStellar.singleEquiv ⟨π₂, ν₂, hν₂⟩⟩)

/-- **Erasing the plain rays of variants gives variants** (support; ledger S0.interface). -/
theorem eraseStar_variant {e e' : RawStar signature} (h : e.Variant e') :
    (LocalisedStellar.eraseStar e).Variant (LocalisedStellar.eraseStar e') := by
  obtain ⟨π, ν, hν⟩ := h
  obtain ⟨g⟩ := LocalisedStellar.starKeep_variantMap (P := fun t => ¬ PlainTerm t)
    (fun ρ t => not_congr (LocalisedStellar.plainTerm_rename_iff ρ t)) ⟨π, ν, hν⟩
  exact g.variant

/-- **A site ray of a star is a ray of the star with its plain rays erased, and back** (support;
ledger S0.interface). -/
theorem eraseStar_siteRay_iff {s : RawStar signature} {c : Bool} {ℓ : StableSite}
    {w : Term signature} :
    (∃ j, (LocalisedStellar.eraseStar s).2 j = LocalisedStellar.siteRay c ℓ w) ↔
      ∃ j, s.2 j = LocalisedStellar.siteRay c ℓ w := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi, -⟩ := starKeep_ray j
    exact ⟨i, hi.symm.trans hj⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_starKeep_ray (P := fun t => ¬ PlainTerm t) (s := s) (i := i)
      (by rw [hi]; exact LocalisedStellar.siteRay_not_plain)
    exact ⟨j, hj.trans hi⟩

/-- **Keeping the site rays keeps the shape** (support; ledger S0.sequent): the kept rays are rays
of the star, every site ray is kept, and two kept rays of one signed site come from two rays of
the star in the same order. -/
theorem StarShape.starKeep {P : Term signature → Prop} {i : StableSite} {os : List StableSite}
    {s : RawStar signature} (h : StarShape i os s)
    (hP : ∀ c ℓ w, P (LocalisedStellar.siteRay c ℓ w)) :
    StarShape i os (LocalisedStellar.starKeep P s) := by
  classical
  refine ⟨fun {j c ℓ u} hj => ?_, ?_, fun o ho => ?_, fun {j j' c ℓ u u'} hj hj' => ?_⟩
  · obtain ⟨i', hi', -⟩ := starKeep_ray j
    exact h.sign (hi'.symm.trans hj)
  · obtain ⟨j, π, hj⟩ := h.input
    obtain ⟨j', hj'⟩ := exists_starKeep_ray (P := P) (i := j) (by rw [hj]; exact hP _ _ _)
    exact ⟨j', π, hj'.trans hj⟩
  · obtain ⟨j, t, hj⟩ := h.output o ho
    obtain ⟨j', hj'⟩ := exists_starKeep_ray (P := P) (i := j) (by rw [hj]; exact hP _ _ _)
    exact ⟨j', t, hj'.trans hj⟩
  · let R : Term signature → Term signature → Prop := fun x y =>
      ∀ c ℓ u u', x = LocalisedStellar.siteRay c ℓ u → y = LocalisedStellar.siteRay c ℓ u' → False
    have hl : (List.ofFn s.2).Pairwise R := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab c ℓ u u' hx hy
      rw [List.getElem_ofFn] at hx hy
      exact absurd (congrArg Fin.val (h.uniq hx hy)) (Nat.ne_of_lt hab)
    have hl' := (hl.filter fun t => decide (P t)).sublist (List.Sublist.refl _)
    rw [List.pairwise_iff_getElem] at hl'
    refine Fin.ext (Nat.lt_or_ge j.val j'.val |>.elim (fun hlt => ?_) fun hge =>
      (Nat.eq_or_lt_of_le hge).elim (fun e => e.symm) fun hlt => ?_)
    · exact (hl' j.val j'.val j.isLt j'.isLt hlt c ℓ u u' hj hj').elim
    · exact (hl' j'.val j.val j'.isLt j.isLt hlt c ℓ u' u hj' hj).elim

/-- **Two renamings of the variables of one term are matched by a permutation** (support; no
ledger item): each sends every variable to a variable, injectively, since a substitution sends it
back; the finite partial bijection between the images extends to a permutation
(`VariablePermutation.exists_extending`). -/
theorem exists_perm_of_renamings {θ θ' μ μ' : Nat → Term signature} (t : Term signature)
    (hμ : ∀ y, Term.subst μ (θ y) = .var y) (hμ' : ∀ y, Term.subst μ' (θ' y) = .var y) :
    ∃ ν : VariablePermutation, ∀ y, t.HasVar y → Term.rename ν.forward (θ y) = θ' y := by
  have hvar : ∀ {θ μ : Nat → Term signature}, (∀ y, Term.subst μ (θ y) = .var y) →
      ∀ y, ∃ z, θ y = .var z := fun {θ μ} hμ y => by
    have h := hμ y
    cases e : θ y with
    | var z => exact ⟨z, rfl⟩
    | app head args =>
        rw [e] at h
        cases h
  let g : (Nat → Term signature) → Nat → Nat := fun θ y => match θ y with
    | .var z => z
    | .app _ _ => 0
  have hg : ∀ {θ μ : Nat → Term signature}, (∀ y, Term.subst μ (θ y) = .var y) →
      ∀ y, θ y = .var (g θ y) := fun {θ μ} hμ y => by
    obtain ⟨z, hz⟩ := hvar hμ y
    show θ y = .var (match θ y with | .var z => z | .app _ _ => 0)
    rw [hz]
  have hinj : ∀ {θ μ : Nat → Term signature}, (∀ y, Term.subst μ (θ y) = .var y) →
      ∀ y z, g θ y = g θ z → y = z := fun {θ μ} hμ y z h => by
    have hy := hμ y
    have hz := hμ z
    rw [hg hμ y, h, ← hg hμ z, hz] at hy
    exact (Term.var.inj hy).symm
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending
    (t.varList.map fun y => (g θ y, g θ' y)) fun p hp q hq => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hq
      exact ⟨fun h => congrArg (g θ') (hinj hμ y z h),
        fun h => congrArg (g θ) (hinj hμ' y z h)⟩
  refine ⟨ν, fun y hy => ?_⟩
  rw [hg hμ y, hg hμ' y]
  exact congrArg Term.var (hν _ (List.mem_map.mpr ⟨y, Term.mem_varList hy, rfl⟩))

/-! ## Counting free ports -/

/-- **The number of free ports, from their vertices and positions listed once each** (support;
ledger S0.exec). -/
theorem LinkDiagram.length_freePorts_eq {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (L : List (Fin δ.graph.vertexCount × Nat)) (hL : L.Nodup)
    (hmem : ∀ v p, (∃ q ∈ δ.freePorts, q.1 = v ∧ q.2.val = p) ↔ (v, p) ∈ L) :
    δ.freePorts.length = L.length := by
  have hnd : (δ.freePorts.map fun q => (q.1, q.2.val)).Nodup :=
    List.Pairwise.map _ (fun q q' hne h => hne (δ.port_ext (congrArg Prod.fst h)
      (congrArg Prod.snd h))) δ.nodup_freePorts
  have hperm : (δ.freePorts.map fun q => (q.1, q.2.val)).Perm L :=
    (List.perm_ext_iff_of_nodup hnd hL).mpr fun x => by
      rw [List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (hmem q.1 q.2.val).mp ⟨q, hq, rfl, rfl⟩
      · intro hx
        obtain ⟨q, hq, h1, h2⟩ := (hmem x.1 x.2).mpr hx
        exact ⟨q, hq, Prod.ext h1 h2⟩
  rw [← hperm.length_eq, List.length_map]

/-- **The size of an output star is its number of free ports** (support; ledger S0.exec). -/
theorem LinkDiagram.outputStar_size {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) : (δ.outputStar u Lcut).1 = δ.freePorts.length :=
  List.length_map _

/-- **Positions but one, at one vertex, listed once each** (support; no ledger item). -/
theorem nodup_pairsBut {α : Type} (v : α) (n q : Nat) :
    (((List.range n).erase q).map fun p => (v, p)).Nodup :=
  List.Pairwise.map _ (fun _ _ hab h => hab (Prod.mk.inj h).2) (List.nodup_range.erase q)

theorem mem_pairsBut {α : Type} {v w : α} {n q p : Nat} :
    (w, p) ∈ ((List.range n).erase q).map (fun p => (v, p)) ↔ w = v ∧ p ≠ q ∧ p < n := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p', hp', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [List.nodup_range.mem_erase_iff, List.mem_range] at hp'
    exact ⟨rfl, hp'⟩
  · rintro ⟨rfl, hpq, hpn⟩
    exact ⟨p, List.nodup_range.mem_erase_iff.mpr ⟨hpq, List.mem_range.mpr hpn⟩, rfl⟩

theorem length_pairsBut {α : Type} (v : α) {n q : Nat} (hq : q < n) :
    (((List.range n).erase q).map fun p => (v, p)).length = n - 1 := by
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hq), List.length_range]

/-- **A position below a star's size has a ray** (support; no ledger item). -/
theorem rayRef_of_lt {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) {p : Nat} (hp : p < s.1) : Φ.rayRef k p = some (s.2 ⟨p, hp⟩) := by
  rw [rayRef_eq_rayAt hs]
  exact starRayAt_val s ⟨p, hp⟩

theorem lt_of_rayRef {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) {p : Nat} {x : Term signature} (h : Φ.rayRef k p = some x) : p < s.1 := by
  rw [rayRef_eq_rayAt hs] at h
  obtain ⟨i, -, rfl⟩ := exists_of_starRayAt h
  exact i.isLt

/-- **A ray at a vertex's star gives a port** (support; ledger S0.exec). -/
theorem LinkDiagram.exists_port_of_rayRef {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (v : Fin δ.graph.vertexCount) {p : Nat} {x : Term signature}
    (h : X.rayRef (δ.map.vertex v) p = some x) :
    ∃ i : Fin (δ.starAt v).1, i.val = p ∧ (δ.starAt v).2 i = x := by
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v)).symm] at h
  obtain ⟨i, hi, hip⟩ := exists_of_starRayAt h
  exact ⟨i, hip, hi⟩

/-! ## Literal determinacy of an arrow, by its stars -/

section Determinacy

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **A typed ray carries a sorted variable only at a site** (support; ledger S0.universe): a pad
is an R00 payload, whose variables have no sort. -/
theorem not_plain_of_sorted_hasVar {L : Location S} {Γ : SortCtx S} {r : Term signature}
    (hr : RayTyped S L Γ r) {x : Nat} {τ : CaseSort S.Base} (hxτ : Γ x = some τ)
    (hx : r.HasVar x) : ¬ PlainTerm r := by
  rcases hr with ⟨c, ℓ, t, rfl, -⟩ | ⟨-, hnone, -⟩
  · exact LocalisedStellar.siteRay_not_plain
  · rw [hnone x hx] at hxτ
    cases hxτ

/-- **The variables of an arrow's output payload are sorted** (support; ledger S0.universe): the
output site has the sort `B`, so the payload is in `T_B`, whose variables Z2 sorts. -/
theorem sorted_of_output_hasVar (hB : κ b = some B) {Γ : SortCtx S} {s : RawStar signature}
    (hΓ : ∀ i, RayTyped S (arrowLocation κ a b) Γ (s.2 i)) {q : Fin s.1} {t : Term signature}
    (hq : s.2 q = LocalisedStellar.siteRay false (rootSite 1) t) {x : Nat} (hx : t.HasVar x) :
    ∃ τ, Γ x = some τ := by
  rcases hΓ q with ⟨c, ℓ, t', he, -, ⟨τ, hτ, hin⟩ | ⟨hnone, -⟩⟩ | ⟨hpl, -⟩
  · obtain ⟨-, rfl, rfl⟩ := LocalisedStellar.siteRay_inj (hq.symm.trans he)
    obtain ⟨σ, hσ, -⟩ := InTWith.exists_of_hasVar hin hx
    exact ⟨σ, hσ⟩
  · obtain ⟨-, rfl, rfl⟩ := LocalisedStellar.siteRay_inj (hq.symm.trans he)
    rw [arrowLocation_sortAt_output, hB] at hnone
    cases hnone
  · rw [hq] at hpl
    exact absurd hpl LocalisedStellar.siteRay_not_plain

/-- **An R_c-shaped arrow is literally determinate exactly when the variables of each star's
output payload occur in its input payload** (support; ledger S0.sequent; B19): pads carry no
sorted variable, the input payload holds its own, and the output payload's variables are sorted.
-/
theorem determinate_iff_outputs (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      ∀ k p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
        f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        ∀ x, t.HasVar x → π.HasVar x := by
  constructor
  · intro hd k p q π t hp hq x hx
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
    obtain ⟨Γ, hΓ⟩ := hf.typed k s hs
    have hqs : s.2 ⟨q, lt_of_rayRef hs hq⟩ = LocalisedStellar.siteRay false (rootSite 1) t :=
      Option.some.inj ((rayRef_of_lt hs (lt_of_rayRef hs hq)).symm.trans hq)
    obtain ⟨τ, hτ⟩ := sorted_of_output_hasVar hB hΓ hqs hx
    obtain ⟨p', ℓ, t', hℓ, hp', hx'⟩ := hd k s hs Γ hΓ x τ ⟨q, lt_of_rayRef hs hq⟩ hτ
      (by rw [hqs]; exact ⟨⟨0, by decide⟩, hx⟩)
    obtain rfl := inputSite_arrow_iff.mp hℓ
    have hr : f.rayRef k p'.val = some (LocalisedStellar.siteRay true (rootSite 0) t') := by
      rw [rayRef_of_lt hs p'.isLt, ← hp']
    obtain rfl := arrow_ray_unique hA hf hr hp
    rw [hp] at hr
    rwa [← (LocalisedStellar.siteRay_inj (Option.some.inj hr)).2.2] at hx'
  · intro hout k s hs Γ hΓ x τ i hxτ hx
    have hk : (f k).isSome = true := by rw [hs]; rfl
    obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
    have hlt := lt_of_rayRef hs hp₀
    refine ⟨⟨p₀, hlt⟩, rootSite 0, π₀, inputSite_arrow_iff.mpr rfl,
      Option.some.inj ((rayRef_of_lt hs hlt).symm.trans hp₀), ?_⟩
    have hi : f.rayRef k i.val = some (s.2 i) := rayRef_of_lt hs i.isLt
    rcases arrow_rays hA hf hi with ⟨π, he, -⟩ | ⟨t, he, -⟩ | hpl
    · rw [he] at hi hx
      obtain rfl := arrow_ray_unique hA hf hi hp₀
      rw [hp₀] at hi
      rw [(LocalisedStellar.siteRay_inj (Option.some.inj hi)).2.2]
      obtain ⟨_, hx⟩ := hx
      exact hx
    · rw [he] at hi hx
      obtain ⟨_, hx⟩ := hx
      exact hout k p₀ i.val π₀ t hp₀ hi x hx
    · exact absurd hpl (not_plain_of_sorted_hasVar (hΓ i) hxτ hx)

end Determinacy

/-! ## The `⅋` pair's classes: sizes and the fresh variables -/

section ParClasses

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The size of a class of a one-cut composite** (support; ledger S0.exec): the star of `f` but
its output, and the hub's outputs, so `|s| − 1 + |outs|` rays (VDT report l. 200, "δ∘f once"). -/
theorem oneCut_outputStar_size (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true) {outs : List StableSite}
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {s : RawStar signature}
    (hs : f k = some s) (Lcut : StableSite → Prop) :
    (δ.outputStar u Lcut).1 = (s.1 - 1) + outs.length := by
  rw [δ.outputStar_size]
  have hfk : (f k).isSome = true := by rw [hs]; rfl
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hq₀lt := lt_of_rayRef hs hq₀
  have h02 : v₀ ≠ v₂ := fun h => by
    have := congrArg δ.map.vertex h
    rw [hv₀, hv₂] at this
    omega
  rw [δ.length_freePorts_eq ((((List.range s.1).erase q₀).map fun p => (v₀, p)) ++
    (((List.range (outs.length + 1)).erase 0).map fun p => (v₂, p))) ?_ ?_]
  · rw [List.length_append, length_pairsBut v₀ hq₀lt, length_pairsBut v₂ (Nat.succ_pos _)]
    omega
  · rw [List.nodup_append]
    refine ⟨nodup_pairsBut _ _ _, nodup_pairsBut _ _ _, fun x hx y hy hxy => ?_⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p', -, rfl⟩ := List.mem_map.mp hy
    exact h02 (Prod.mk.inj hxy).1
  · intro v p
    rw [List.mem_append, mem_pairsBut, mem_pairsBut]
    constructor
    · rintro ⟨q, hq, rfl, rfl⟩
      have hr := δ.rayRef_starAt q.1 q.2
      rcases (oneCut_mem_freePorts hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mp hq with
        ⟨h0, hnot⟩ | ⟨h2, hp0⟩
      · rw [show δ.map.vertex q.1 = 4 * k by rw [h0, hv₀], oneCut_rayRef_arrow] at hr
        exact .inl ⟨h0, fun h => hnot t₀ (by rw [h]; exact hq₀), lt_of_rayRef hs hr⟩
      · rw [show δ.map.vertex q.1 = 1 by rw [h2, hv₂]] at hr
        refine .inr ⟨h2, hp0, ?_⟩
        obtain ⟨n, hn⟩ : ∃ n, q.2.val = n + 1 := ⟨q.2.val - 1, by omega⟩
        rw [hn] at hr ⊢
        obtain ⟨hn', -⟩ := oneCut_rayRef_hub_succ_cases hr
        omega
    · rintro (⟨hv, hpq, hp⟩ | ⟨hv, hp0, hp⟩) <;> subst v
      · obtain ⟨i, hi, -⟩ := δ.exists_port_of_rayRef v₀ (x := s.2 ⟨p, hp⟩)
          (by rw [hv₀, oneCut_rayRef_arrow]; exact rayRef_of_lt hs hp)
        refine ⟨⟨v₀, i⟩, (oneCut_mem_freePorts hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mpr
          (.inl ⟨rfl, fun t ht => hpq ?_⟩), rfl, hi⟩
        rw [← hi]
        exact arrow_ray_unique hA hf ht hq₀
      · obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
        obtain ⟨i, hi, -⟩ := δ.exists_port_of_rayRef v₂
          (by rw [hv₂]; exact oneCut_rayRef_hub_succ (b := b) (f := f)
                (show n < outs.length by omega))
        exact ⟨⟨v₂, i⟩, (oneCut_mem_freePorts hA hf hne houts hsat hv₀ hv₁ hv₂ hcases).mpr
          (.inr ⟨rfl, by show i.val ≠ 0; omega⟩), rfl, hi⟩

/-- **The size of a class of `(f ⅋ f) ∘ δ_A`** (support; ledger S0.exec): both copies of the star of
`f` but their inputs, and `δ_A`'s input, so `2|s| − 1` rays (VDT report l. 200, "(f⅋f)∘δ carries
pad(l) twice"). -/
theorem copyCut_outputStar_size (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0) (hv₃ : δ.map.vertex v₃ = 6)
    (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {s : RawStar signature}
    (hs : f k = some s) (Lcut : StableSite → Prop) :
    (δ.outputStar u Lcut).1 = (s.1 - 1) + 1 + (s.1 - 1) := by
  rw [δ.outputStar_size]
  have hfk : (f k).isSome = true := by rw [hs]; rfl
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  have hp₀lt := lt_of_rayRef hs hp₀
  have hne' : ∀ {x y : Fin δ.graph.vertexCount}, δ.map.vertex x ≠ δ.map.vertex y → x ≠ y :=
    fun h e => h (congrArg δ.map.vertex e)
  have h02 : v₀ ≠ v₂ := hne' (by rw [hv₀, hv₂]; omega)
  have h04 : v₀ ≠ v₄ := hne' (by rw [hv₀, hv₄]; omega)
  have h24 : v₂ ≠ v₄ := hne' (by rw [hv₂, hv₄]; omega)
  have hray : ∀ {ρ : SiteRelocation} {p : Nat} {x : Term signature},
      (ρ.relocate f).rayRef k p = some x → p < s.1 := fun {ρ p x} h => by
    change (f.mapRays ρ.ray).rayRef k p = some x at h
    rw [RawConstellation.rayRef_mapRays] at h
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
    exact lt_of_rayRef hs hy
  have hrel : ∀ (ρ : SiteRelocation) {p : Nat} (hp : p < s.1),
      (ρ.relocate f).rayRef k p = some (ρ.ray (s.2 ⟨p, hp⟩)) := fun ρ p hp => by
    change (f.mapRays ρ.ray).rayRef k p = _
    rw [RawConstellation.rayRef_mapRays, rayRef_of_lt hs hp]
    rfl
  have hinp : ∀ {p : Nat} {π : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → p = p₀ :=
    fun h => arrow_ray_unique hA hf h hp₀
  rw [δ.length_freePorts_eq ((((List.range s.1).erase p₀).map fun p => (v₀, p)) ++ [(v₂, 0)] ++
    (((List.range s.1).erase p₀).map fun p => (v₄, p))) ?_ ?_]
  · rw [List.length_append, List.length_append, length_pairsBut v₀ hp₀lt,
      length_pairsBut v₄ hp₀lt]
    rfl
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_pairsBut _ _ _, List.pairwise_singleton _ _, fun x hx y hy hxy => ?_⟩,
      nodup_pairsBut _ _ _, fun x hx y hy hxy => ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_singleton] at hy
      subst hy
      exact h02 (Prod.mk.inj hxy).1
    · obtain ⟨p', -, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
        exact h04 (Prod.mk.inj hxy).1
      · rw [List.mem_singleton] at hx
        subst hx
        exact h24 (Prod.mk.inj hxy).1
  · intro v p
    rw [List.mem_append, List.mem_append, mem_pairsBut, mem_pairsBut, List.mem_singleton]
    constructor
    · rintro ⟨q, hq, rfl, rfl⟩
      have hr := δ.rayRef_starAt q.1 q.2
      rcases (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄
          hcases).mp hq with ⟨h0, hnot⟩ | ⟨h2, hp0⟩ | ⟨h4, hnot⟩
      · rw [show δ.map.vertex q.1 = 4 * k + 1 by rw [h0, hv₀], copyCut_rayRef_first] at hr
        exact .inl (.inl ⟨h0, fun h => hnot π₀ (by rw [h]; exact hp₀), hray hr⟩)
      · exact .inl (.inr (Prod.ext h2 hp0))
      · rw [show δ.map.vertex q.1 = 4 * k + 3 by rw [h4, hv₄], copyCut_rayRef_second] at hr
        exact .inr ⟨h4, fun h => hnot π₀ (by rw [h]; exact hp₀), hray hr⟩
    · rintro ((⟨hv, hpq, hp⟩ | he) | ⟨hv, hpq, hp⟩)
      · subst v
        obtain ⟨i, hi, -⟩ := δ.exists_port_of_rayRef v₀
          (by rw [hv₀, copyCut_rayRef_first]; exact hrel ρ₀ hp)
        refine ⟨⟨v₀, i⟩, (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃
          hv₄ hcases).mpr (.inl ⟨rfl, fun π hπ => hpq ?_⟩), rfl, hi⟩
        rw [← hi]
        exact hinp hπ
      · obtain ⟨hv, hp⟩ := Prod.mk.inj he
        subst v p
        obtain ⟨i, hi, -⟩ := δ.exists_port_of_rayRef v₂ (by rw [hv₂]; exact copyCut_rayRef_hub 0)
        exact ⟨⟨v₂, i⟩, (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃
          hv₄ hcases).mpr (.inr (.inl ⟨rfl, hi⟩)), rfl, hi⟩
      · subst v
        obtain ⟨i, hi, -⟩ := δ.exists_port_of_rayRef v₄
          (by rw [hv₄, copyCut_rayRef_second]; exact hrel ρ₁ hp)
        refine ⟨⟨v₄, i⟩, (copyCut_mem_freePorts hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃
          hv₄ hcases).mpr (.inr (.inr ⟨rfl, fun π hπ => hpq ?_⟩)), rfl, hi⟩
        rw [← hi]
        exact hinp hπ

/-- **In a class of `(f ⅋ f) ∘ δ_A`, the two copies keep each fresh variable apart** (support;
ledger S0.exec; the review of #493, §3: "A variable permutation cannot identify the two fresh
images that the pre-copy side separates"): under every principal solution, a variable of the star
of `f` outside its input guard has distinct images in the two copies. By principality: the
identity on the first copy, and on the second the identity on the guard's variables and a shift
elsewhere, with `δ_A` and the wires taking the guard, solve the diagram. -/
theorem copyCut_fresh_apart (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0) (hv₃ : δ.map.vertex v₃ = 6)
    (hv₄ : δ.map.vertex v₄ = 4 * k + 3) {p₀ : Nat} {π₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀)) {x : Nat}
    (hx : ¬ π₀.HasVar x) : δ.solutionAt u v₀ x ≠ δ.solutionAt u v₄ x := by
  have hπ : ∀ {p : Nat} {π : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  have hne' : ∀ {y z : Fin δ.graph.vertexCount}, δ.map.vertex y ≠ δ.map.vertex z → y ≠ z :=
    fun h e => h (congrArg δ.map.vertex e)
  let shift : Nat → Term signature := fun y => if y ∈ π₀.varList then .var y else .var (y + 1)
  have hshift : Term.subst shift π₀ = π₀ := by
    refine (Term.subst_congr_hasVar _ Term.var fun y hy => ?_).trans (Term.subst_var π₀)
    show (if y ∈ π₀.varList then Term.var y else Term.var (y + 1)) = Term.var y
    rw [ite_eq_left (Term.mem_varList hy)]
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = v₀ then Term.var else if w = v₄ then shift else fun _ => π₀
  have hξ₀ : ξ v₀ = Term.var := ite_eq_left rfl
  have hξ₄ : ξ v₄ = shift := by
    show (if v₄ = v₀ then _ else if v₄ = v₄ then shift else _) = _
    rw [ite_eq_right (hne' (by rw [hv₀, hv₄]; omega)).symm, ite_eq_left rfl]
  have hξo : ∀ w, w ≠ v₀ → w ≠ v₄ → ξ w = fun _ => π₀ := fun w h0 h4 => by
    show (if w = v₀ then _ else if w = v₄ then shift else _) = _
    rw [ite_eq_right h0, ite_eq_right h4]
  have hξ₁ := hξo v₁ (hne' (by rw [hv₁, hv₀]; omega)) (hne' (by rw [hv₁, hv₄]; omega))
  have hξ₂ := hξo v₂ (hne' (by rw [hv₂, hv₀]; omega)) (hne' (by rw [hv₂, hv₄]; omega))
  have hξ₃ := hξo v₃ (hne' (by rw [hv₃, hv₀]; omega)) (hne' (by rw [hv₃, hv₄]; omega))
  have hsol : δ.Solves ξ := by
    refine (copyCut_solves_iff hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat hv₀ hv₁ hv₂ hv₃ hv₄).mpr
      ⟨fun p π hp => ?_, ?_, ?_, fun p π hp => ?_⟩
    · rw [hξ₀, hξ₁, hπ hp, Term.subst_var]
      rfl
    · rw [hξ₁, hξ₂]
    · rw [hξ₂, hξ₃]
    · rw [hξ₃, hξ₄, hπ hp, hshift]
      rfl
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsol
  intro he
  have h0 := hμ v₀ x
  have h4 := hμ v₄ x
  rw [hξ₀] at h0
  rw [hξ₄, ← he, ← h0] at h4
  have hsx : shift x = .var (x + 1) := ite_eq_right fun h => hx (Term.hasVar_of_mem_varList h)
  rw [hsx] at h4
  have := Term.var.inj h4
  omega

/-- **The site rays of a class of a one-cut composite, by payload** (support; ledger S0.exec):
the input ray of the star of `f`, renamed, and an output of the hub, carrying the output payload
of the star of `f`, renamed by the same solution. -/
theorem oneCut_siteRay_cases (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true) {outs : List StableSite}
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hk : (f k).isSome = true)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) {p₀ q₀ : Nat} {π₀ t₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hq₀ : f.rayRef k q₀ = some (LocalisedStellar.siteRay false (rootSite 1) t₀))
    {j : Fin (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).1} {c : Bool}
    {ℓ : StableSite} {w : Term signature}
    (hj : (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j =
      LocalisedStellar.siteRay c ℓ w) :
    (c = true ∧ ℓ = rootSite 0 ∧ w = Term.subst (δ.solutionAt u v₀) π₀) ∨
      (c = false ∧ ℓ ∈ outs ∧ w = Term.subst (δ.solutionAt u v₀) t₀) := by
  rcases oneCut_outputStar_siteRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases hj with
    ⟨hc, hℓ, p, π, hp, hw⟩ | ⟨hc, hℓ, hw⟩
  · obtain rfl := arrow_ray_unique hA hf hp hp₀
    have e := (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
    exact .inl ⟨hc, hℓ, by rw [hw, e]⟩
  · exact .inr ⟨hc, hℓ, hw.trans (oneCut_hub_eq hA hf hne houts hsat u hv₀ hv₁ hv₂ hcases hq₀)⟩

/-- **The site rays of a class of `(f ⅋ f) ∘ δ_A`, by payload** (support; ledger S0.exec): `δ_A`'s
input, carrying the input payload of the star of `f` renamed as in the first copy, and each copy's
output payload, renamed by its copy. -/
theorem copyCut_siteRay_cases (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) {p₀ q₀ : Nat}
    {π₀ t₀ : Term signature}
    (hp₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true (rootSite 0) π₀))
    (hq₀ : f.rayRef k q₀ = some (LocalisedStellar.siteRay false (rootSite 1) t₀))
    {j : Fin (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).1}
    {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hj : (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
      LocalisedStellar.siteRay c ℓ w) :
    (c = true ∧ ℓ = rootSite 0 ∧ w = Term.subst (δ.solutionAt u v₀) π₀) ∨
      (c = false ∧ ℓ = leafSite 3 .left ∧ w = Term.subst (δ.solutionAt u v₀) t₀) ∨
      (c = false ∧ ℓ = leafSite 3 .right ∧ w = Term.subst (δ.solutionAt u v₄) t₀) := by
  have hout : ∀ {p : Nat} {t : Term signature},
      f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) → t = t₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hq₀))).2.2
  rcases copyCut_outputStar_siteRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄
      hcases hj with ⟨hc, hℓ, hw, -⟩ | ⟨hc, hℓ, -, t, ht, hw⟩ | ⟨hc, hℓ, -, t, ht, hw⟩
  · exact .inl ⟨hc, hℓ, hw.trans
      (copyCut_hub_eq hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hv₁ hv₂ hv₃ hv₄ hp₀).1⟩
  · exact .inr (.inl ⟨hc, hℓ, by rw [hw, hout ht]⟩)
  · exact .inr (.inr ⟨hc, hℓ, by rw [hw, hout ht]⟩)

/-- **Every ray of a class of a one-cut composite is a site ray or a renamed pad of `f`** (support;
ledger S0.exec). -/
theorem oneCut_ray_cases (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true) {outs : List StableSite}
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {v₀ v₁ v₂ : Fin δ.graph.vertexCount}
    {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k) (hk : (f k).isSome = true)
    (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 1)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    (j : Fin (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).1) :
    IsSiteRayPos (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) j ∨
      (PlainTerm ((δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))).2 j) ∧
        ∃ p r, f.rayRef k p = some r ∧ PlainTerm r) := by
  have hj := LinkDiagram.outputStar_apply δ u (cutSites (.negAtom b) (1, []) (2, [])) j
  rcases oneCut_outputRay hA hf hne houts hsat u hv₀ hk hv₁ hv₂ hcases (δ.freePortAt_mem u _ j) with
    ⟨-, r, hr, ⟨π, -, he⟩ | ⟨hpl, hpl', he⟩⟩ | ⟨-, n, hn, -, he⟩
  · exact .inl ⟨true, rootSite 0, _, hj.trans he⟩
  · exact .inr ⟨by rw [hj, he]; exact hpl', _, r, hr, hpl⟩
  · exact .inl ⟨false, _, _, hj.trans he⟩

/-- **Every ray of a class of `(f ⅋ f) ∘ δ_A` is a site ray or a renamed pad of `f`** (support;
ledger S0.exec). -/
theorem copyCut_ray_cases (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount} {k : Nat} (hv₀ : δ.map.vertex v₀ = 4 * k + 1)
    (hk : (f k).isSome = true) (hv₁ : δ.map.vertex v₁ = 2) (hv₂ : δ.map.vertex v₂ = 0)
    (hv₃ : δ.map.vertex v₃ = 6) (hv₄ : δ.map.vertex v₄ = 4 * k + 3)
    (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (j : Fin (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).1) :
    IsSiteRayPos (δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))) j ∨
      (PlainTerm ((δ.outputStar u (cutSites (.par (.negAtom a) (.negAtom a)) (4, [])
          (5, []))).2 j) ∧ ∃ p r, f.rayRef k p = some r ∧ PlainTerm r) := by
  have hj := LinkDiagram.outputStar_apply δ u (cutSites (.par (.negAtom a) (.negAtom a)) (4, [])
    (5, [])) j
  rcases copyCut_outputRay hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat u hv₀ hk hv₁ hv₂ hv₃ hv₄ hcases
      (δ.freePortAt_mem u _ j) with
    ⟨-, r, hr, ⟨t, -, he⟩ | ⟨hpl, hpl', he⟩⟩ | ⟨-, -, he⟩ | ⟨-, r, hr, ⟨t, -, he⟩ | ⟨hpl, hpl', he⟩⟩
  · exact .inl ⟨false, _, _, hj.trans he⟩
  · exact .inr ⟨by rw [hj, he]; exact hpl', _, r, hr, hpl⟩
  · exact .inl ⟨true, _, _, hj.trans he⟩
  · exact .inl ⟨false, _, _, hj.trans he⟩
  · exact .inr ⟨by rw [hj, he]; exact hpl', _, r, hr, hpl⟩

/-- **Related stars whose input payloads instantiate two guards of `f` come from one star of
`f`** (support; ledger S0.H3c): the input ray goes to an input ray, renamed, so the two guards have
a common instance, and the guards of distinct stars do not unify (`arrow_guards_apart`). -/
theorem key_eq_of_starRel (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {e₁ e₂ : RawStar signature} (h : LocalisedStellar.StarRel e₁ e₂) {k₁ k₂ p₁ p₂ : Nat}
    {π₁ π₂ : Term signature} {θ₁ θ₂ : Nat → Term signature}
    (hp₁ : f.rayRef k₁ p₁ = some (LocalisedStellar.siteRay true (rootSite 0) π₁))
    (hp₂ : f.rayRef k₂ p₂ = some (LocalisedStellar.siteRay true (rootSite 0) π₂))
    (he₁ : ∃ j, e₁.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst θ₁ π₁))
    (he₂ : ∀ j w, e₂.2 j = LocalisedStellar.siteRay true (rootSite 0) w →
      w = Term.subst θ₂ π₂) : k₁ = k₂ := by
  obtain ⟨ν, hν⟩ := starRel_siteRays h
  obtain ⟨j, hj⟩ := he₁
  obtain ⟨j', hj'⟩ := hν j _ _ _ hj
  have e := he₂ j' _ hj'
  rw [SourceDualDescent.rename_subst] at e
  exact Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp₁ hp₂ ⟨_, _, e⟩

/-- **Related stars match their outputs' payloads** (support; ledger S0.interface): two output rays
of the first star with one payload go to the second star's rays at their sites, renamed by one
permutation, so these carry one payload. -/
theorem payload_eq_of_starRel {e₁ e₂ : RawStar signature} (h : LocalisedStellar.StarRel e₁ e₂)
    {ℓ₁ ℓ₂ : StableSite} {w w₁ w₂ : Term signature}
    (h₁ : ∃ j, e₁.2 j = LocalisedStellar.siteRay false ℓ₁ w)
    (h₂ : ∃ j, e₁.2 j = LocalisedStellar.siteRay false ℓ₂ w)
    (h₁' : ∀ j w', e₂.2 j = LocalisedStellar.siteRay false ℓ₁ w' → w' = w₁)
    (h₂' : ∀ j w', e₂.2 j = LocalisedStellar.siteRay false ℓ₂ w' → w' = w₂) : w₁ = w₂ := by
  obtain ⟨ν, hν⟩ := starRel_siteRays h
  obtain ⟨j₁, hj₁⟩ := h₁
  obtain ⟨j₂, hj₂⟩ := h₂
  obtain ⟨j₁', hj₁'⟩ := hν j₁ _ _ _ hj₁
  obtain ⟨j₂', hj₂'⟩ := hν j₂ _ _ _ hj₂
  exact (h₁' j₁' _ hj₁').symm.trans (h₂' j₂' _ hj₂')

/-- **Related classes of the `⅋` pair come from one star of `f`, and it has no fresh output
variable** (support; ledger S0.exec; the review of #493, §3: "A variable permutation cannot
identify the two fresh images that the pre-copy side separates"): for any transformation `T` of
the stars that keeps their site rays (the identity, for `~ps`, or the erasure of the plain rays,
for `~E`), if a class of `δ_B ∘ f` and a class of `(f ⅋ f) ∘ δ_A` are related once transformed,
then the input ray matches the two keys (`key_eq_of_starRel`), and the output rays of the first,
which share their payload, go to the two copies' output rays, so these carry one payload: a
variable of the output payload outside the input payload would have one image in both copies,
which the principal solution keeps apart (`copyCut_fresh_apart`). -/
theorem parClasses_of_starRel (T : RawStar signature → RawStar signature)
    (hT : ∀ (s : RawStar signature) c ℓ w,
      (∃ j, (T s).2 j = LocalisedStellar.siteRay c ℓ w) ↔
        ∃ j, s.2 j = LocalisedStellar.siteRay c ℓ w)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD}
    (hsat₁ : δ₁.Saturated) (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
    {w₀ w₁ w₂ : Fin δ₁.graph.vertexCount} {k : Nat} (hw₀ : δ₁.map.vertex w₀ = 4 * k)
    (hk : (f k).isSome = true) (hw₁ : δ₁.map.vertex w₁ = 2) (hw₂ : δ₁.map.vertex w₂ = 1)
    (hwc : ∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂)
    {δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat₂ : δ₂.Saturated)
    (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount} {k₂ : Nat} (hv₀ : δ₂.map.vertex v₀ = 4 * k₂ + 1)
    (hk₂ : (f k₂).isSome = true) (hv₁ : δ₂.map.vertex v₁ = 2) (hv₂ : δ₂.map.vertex v₂ = 0)
    (hv₃ : δ₂.map.vertex v₃ = 6) (hv₄ : δ₂.map.vertex v₄ = 4 * k₂ + 3)
    (hvc : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (h : LocalisedStellar.StarRel (T (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, []))))
      (T (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))))) :
    k₂ = k ∧ ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  obtain ⟨p₂, π₂, hp₂⟩ := arrow_input_exists hA hf hk₂
  obtain ⟨q₂, t₂, hq₂⟩ := arrow_output_exists hA hf hk₂
  have hkey : k = k₂ := key_eq_of_starRel hA hf h hp₀ hp₂
    ((hT _ _ _ _).mpr (oneCut_outputStar_input hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc hp₀))
    fun j w hj => by
      obtain ⟨j', hj'⟩ := (hT _ _ _ _).mp ⟨j, hj⟩
      rcases copyCut_siteRay_cases hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hk₂ hv₁ hv₂ hv₃ hv₄
          hvc hp₂ hq₂ hj' with ⟨-, -, hw⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
      · exact hw
      · cases hc
      · cases hc
  subst hkey
  refine ⟨rfl, fun p q π t hp hq x hx => ?_⟩
  by_cases hm : x ∈ π.varList
  · exact Term.hasVar_of_mem_varList hm
  exfalso
  have hxπ : ¬ π.HasVar x := fun h => hm (Term.mem_varList h)
  have hhub := oneCut_hub_eq hA hf hne houts hsat₁ u₁ hw₀ hw₁ hw₂ hwc hq
  have hl : ∃ j, (T (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, [])))).2 j =
      LocalisedStellar.siteRay false (leafSite 3 .left) (Term.subst (δ₁.solutionAt u₁ w₀) t) := by
    rw [hT, ← hhub]
    exact oneCut_outputStar_output hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc
      (n := 0) (by decide)
  have hr : ∃ j, (T (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, [])))).2 j =
      LocalisedStellar.siteRay false (leafSite 3 .right) (Term.subst (δ₁.solutionAt u₁ w₀) t) := by
    rw [hT, ← hhub]
    exact oneCut_outputStar_output hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc
      (n := 1) (by decide)
  have hcases2 := fun {j} {c} {ℓ} {w} (hj :
      (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j =
        LocalisedStellar.siteRay c ℓ w) =>
    copyCut_siteRay_cases hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hk₂ hv₁ hv₂ hv₃ hv₄ hvc hp hq
      hj
  have he := payload_eq_of_starRel h hl hr
    (w₁ := Term.subst (δ₂.solutionAt u₂ v₀) t) (w₂ := Term.subst (δ₂.solutionAt u₂ v₄) t)
    (fun j w' hj => by
      obtain ⟨j', hj'⟩ := (hT _ _ _ _).mp ⟨j, hj⟩
      rcases hcases2 hj' with ⟨hc, -⟩ | ⟨-, -, hw⟩ | ⟨-, hℓ, -⟩
      · cases hc
      · exact hw
      · exact absurd hℓ (by decide))
    (fun j w' hj => by
      obtain ⟨j', hj'⟩ := (hT _ _ _ _).mp ⟨j, hj⟩
      rcases hcases2 hj' with ⟨hc, -⟩ | ⟨-, hℓ, -⟩ | ⟨-, -, hw⟩
      · cases hc
      · exact absurd hℓ (by decide)
      · exact hw)
  exact copyCut_fresh_apart hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hp hxπ
    (eq_of_subst_eq_of_hasVar he hx)

/-- **Classes of the `⅋` pair related on the nose come from a star of `f` with no pad** (support;
ledger S0.exec; VDT report l. 200, "δ∘f once, (f⅋f)∘δ twice"): `~ps` counts the rays, and the
classes have `|s| + 1` and `2|s| − 1` rays (`oneCut_outputStar_size`, `copyCut_outputStar_size`),
so the star of `f` has two rays, its input and its output. -/
theorem parClasses_padFree_of_starRel (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD}
    (hsat₁ : δ₁.Saturated) (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
    {w₀ w₁ w₂ : Fin δ₁.graph.vertexCount} {k : Nat} (hw₀ : δ₁.map.vertex w₀ = 4 * k)
    (hw₁ : δ₁.map.vertex w₁ = 2) (hw₂ : δ₁.map.vertex w₂ = 1)
    (hwc : ∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂)
    {δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat₂ : δ₂.Saturated)
    (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount} (hv₀ : δ₂.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ₂.map.vertex v₁ = 2) (hv₂ : δ₂.map.vertex v₂ = 0) (hv₃ : δ₂.map.vertex v₃ = 6)
    (hv₄ : δ₂.map.vertex v₄ = 4 * k + 3) (hvc : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (h : LocalisedStellar.StarRel (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, [])))
      (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])))) :
    ∀ p r, f.rayRef k p = some r → ¬ PlainTerm r := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  intro p r hp hpl
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
  have hk : (f k).isSome = true := by rw [hs]; rfl
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  have hsz := starRel_size h
  rw [oneCut_outputStar_size hA hf hne houts hsat₁ u₁ hw₀ hw₁ hw₂ hwc hs,
    copyCut_outputStar_size hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hvc hs]
    at hsz
  have h1 := lt_of_rayRef hs hp
  have h2 := lt_of_rayRef hs hp₀
  have h3 := lt_of_rayRef hs hq₀
  have hpp₀ : p ≠ p₀ := fun e => by
    rw [e, hp₀] at hp
    rw [← Option.some.inj hp] at hpl
    exact LocalisedStellar.siteRay_not_plain hpl
  have hpq₀ : p ≠ q₀ := fun e => by
    rw [e, hq₀] at hp
    rw [← Option.some.inj hp] at hpl
    exact LocalisedStellar.siteRay_not_plain hpl
  have hp₀q₀ : p₀ ≠ q₀ := fun e => by
    rw [e, hq₀] at hp₀
    cases (LocalisedStellar.siteRay_inj (Option.some.inj hp₀)).1
  simp only [List.length_cons, List.length_nil] at hsz
  omega

/-- **The payloads of the `⅋` pair's classes through one determinate star, matched by one
permutation** (support; ledger S0.exec; DT report l. 294): each solution renames the star's
variables (`oneCut_renaming`, `copyCut_renaming`), so a permutation takes the first class's
renaming of the input payload's variables to the second's; the output payload's variables are
among them, and the two copies agree on them, since `δ_A` gives them one input payload. -/
theorem parClasses_payloads (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD}
    (hsat₁ : δ₁.Saturated) (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
    {w₀ w₁ w₂ : Fin δ₁.graph.vertexCount} {k : Nat} (hw₀ : δ₁.map.vertex w₀ = 4 * k)
    (hk : (f k).isSome = true) (hw₁ : δ₁.map.vertex w₁ = 2) (hw₂ : δ₁.map.vertex w₂ = 1)
    (hwc : ∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂)
    {δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hsat₂ : δ₂.Saturated)
    (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount} (hv₀ : δ₂.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ₂.map.vertex v₁ = 2) (hv₂ : δ₂.map.vertex v₂ = 0) (hv₃ : δ₂.map.vertex v₃ = 6)
    (hv₄ : δ₂.map.vertex v₄ = 4 * k + 3) (hvc : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (hdet : ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x) :
    ∃ ν : VariablePermutation, ∀ j j' c ℓ w w',
      (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, []))).2 j =
          LocalisedStellar.siteRay c ℓ w →
        (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))).2 j' =
          LocalisedStellar.siteRay c ℓ w' → Term.rename ν.forward w = w' := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  have hsub := hdet p₀ q₀ π₀ t₀ hp₀ hq₀
  obtain ⟨μ₁, hμ₁⟩ := oneCut_renaming hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc
  obtain ⟨μ₂, hμ₂, -⟩ := copyCut_renaming hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hk hv₁ hv₂
    hv₃ hv₄
  obtain ⟨ν, hν⟩ := exists_perm_of_renamings π₀ hμ₁ hμ₂
  have hπ : Term.rename ν.forward (Term.subst (δ₁.solutionAt u₁ w₀) π₀) =
      Term.subst (δ₂.solutionAt u₂ v₀) π₀ := by
    rw [SourceDualDescent.rename_subst]
    exact Term.subst_congr_hasVar _ _ hν
  have ht : Term.rename ν.forward (Term.subst (δ₁.solutionAt u₁ w₀) t₀) =
      Term.subst (δ₂.solutionAt u₂ v₀) t₀ := by
    rw [SourceDualDescent.rename_subst]
    exact Term.subst_congr_hasVar _ _ fun y hy => hν y (hsub y hy)
  have hhub := copyCut_hub_eq hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hp₀
  have h04 : Term.subst (δ₂.solutionAt u₂ v₀) t₀ = Term.subst (δ₂.solutionAt u₂ v₄) t₀ :=
    Term.subst_congr_hasVar _ _ fun y hy =>
      eq_of_subst_eq_of_hasVar (hhub.1.symm.trans hhub.2) (hsub y hy)
  refine ⟨ν, fun j j' c ℓ w w' hj hj' => ?_⟩
  rcases oneCut_siteRay_cases hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc hp₀ hq₀ hj with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, rfl⟩ <;>
  rcases copyCut_siteRay_cases hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₂ u₂ hv₀ hk hv₁ hv₂ hv₃ hv₄ hvc
      hp₀ hq₀ hj' with ⟨hc, -, rfl⟩ | ⟨hc, -, rfl⟩ | ⟨hc, -, rfl⟩
  · exact hπ
  · cases hc
  · cases hc
  · cases hc
  · exact ht
  · exact ht.trans h04

/-- **Classes of the `⅋` pair through one determinate star with no pad are variants** (support;
ledger S0.exec; DT report l. 294): both have the shape with the outputs `(3, [l])`, `(3, [r])`,
their rays are all site rays, and one permutation matches their payloads (`parClasses_payloads`).
-/
theorem parClasses_variant (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD}
    (hsat₁ : δ₁.Saturated) (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
    {w₀ w₁ w₂ : Fin δ₁.graph.vertexCount} {k : Nat} (hw₀ : δ₁.map.vertex w₀ = 4 * k)
    (hk : (f k).isSome = true) (hw₁ : δ₁.map.vertex w₁ = 2) (hw₂ : δ₁.map.vertex w₂ = 1)
    (hwc : ∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂)
    {δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ₂ : δ₂.CorrectSaturated)
    (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount} (hv₀ : δ₂.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ₂.map.vertex v₁ = 2) (hv₂ : δ₂.map.vertex v₂ = 0) (hv₃ : δ₂.map.vertex v₃ = 6)
    (hv₄ : δ₂.map.vertex v₄ = 4 * k + 3) (hvc : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (hdet : ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    (hpad : ∀ p r, f.rayRef k p = some r → ¬ PlainTerm r) :
    (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, []))).Variant
      (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))) := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  obtain ⟨ν, hν⟩ := parClasses_payloads hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc
    hδ₂.2 u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hvc hdet
  refine variant_of_starShape_sites (oneCut_starShape hA hf hne houts (by decide) hsat₁ u₁)
    (copyCut_starShape hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ₂ u₂) (fun j => ?_) (fun j => ?_) ν hν
  · rcases oneCut_ray_cases hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc j with
      h | ⟨-, p, r, hr, hpl⟩
    · exact h
    · exact absurd hpl (hpad p r hr)
  · rcases copyCut_ray_cases hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ₂.2 u₂ hv₀ hk hv₁ hv₂ hv₃ hv₄ hvc
      j with
      h | ⟨-, p, r, hr, hpl⟩
    · exact h
    · exact absurd hpl (hpad p r hr)

/-- **The positions of a star with its plain rays erased are site rays, when its other rays are**
(support; ledger S0.interface). -/
theorem isSiteRayPos_eraseStar {s : RawStar signature}
    (h : ∀ i, IsSiteRayPos s i ∨ PlainTerm (s.2 i)) (j : Fin (LocalisedStellar.eraseStar s).1) :
    IsSiteRayPos (LocalisedStellar.eraseStar s) j := by
  obtain ⟨i, hi, hP⟩ := starKeep_ray j
  rcases h i with ⟨c, ℓ, t, ht⟩ | hpl
  · exact ⟨c, ℓ, t, hi.trans ht⟩
  · exact absurd hpl hP

/-- **Classes of the `⅋` pair through one determinate star are variants once their plain rays
are erased** (support; ledger S0.exec; VDT report l. 291, "Each pair is ~E iff no output has a
fresh variable"): pads allowed, the erased classes have the shape, only site rays, and the same
permutation matches their payloads. -/
theorem parClasses_variant_erased (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD}
    (hsat₁ : δ₁.Saturated) (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
    {w₀ w₁ w₂ : Fin δ₁.graph.vertexCount} {k : Nat} (hw₀ : δ₁.map.vertex w₀ = 4 * k)
    (hk : (f k).isSome = true) (hw₁ : δ₁.map.vertex w₁ = 2) (hw₂ : δ₁.map.vertex w₂ = 1)
    (hwc : ∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂)
    {δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ₂ : δ₂.CorrectSaturated)
    (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
    {v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount} (hv₀ : δ₂.map.vertex v₀ = 4 * k + 1)
    (hv₁ : δ₂.map.vertex v₁ = 2) (hv₂ : δ₂.map.vertex v₂ = 0) (hv₃ : δ₂.map.vertex v₃ = 6)
    (hv₄ : δ₂.map.vertex v₄ = 4 * k + 3) (hvc : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄)
    (hdet : ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x) :
    (LocalisedStellar.eraseStar (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, [])))).Variant
      (LocalisedStellar.eraseStar
        (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])))) := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  obtain ⟨ν, hν⟩ := parClasses_payloads hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc
    hδ₂.2 u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hvc hdet
  have hkeep : ∀ c ℓ w, (fun t => ¬ PlainTerm t) (LocalisedStellar.siteRay c ℓ w) :=
    fun _ _ _ => LocalisedStellar.siteRay_not_plain
  refine variant_of_starShape_sites
    ((oneCut_starShape hA hf hne houts (by decide) hsat₁ u₁).starKeep hkeep)
    ((copyCut_starShape hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ₂ u₂).starKeep hkeep)
    (isSiteRayPos_eraseStar fun i => ?_) (isSiteRayPos_eraseStar fun i => ?_) ν
    fun j j' c ℓ w w' hj hj' => ?_
  · rcases oneCut_ray_cases hA hf hne houts hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc i with h | ⟨hpl, -⟩
    · exact .inl h
    · exact .inr hpl
  · rcases copyCut_ray_cases hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ₂.2 u₂ hv₀ hk hv₁ hv₂ hv₃ hv₄ hvc
      i with
      h | ⟨hpl, -⟩
    · exact .inl h
    · exact .inr hpl
  · obtain ⟨i, hi, -⟩ := starKeep_ray j
    obtain ⟨i', hi', -⟩ := starKeep_ray j'
    exact hν i i' c ℓ w w' (hi.symm.trans hj) (hi'.symm.trans hj')

end ParClasses

/-! ## The `⅋` pair's executions, class by class -/

/-- **Two constellations whose occurrences are keyed one-to-one by the same keys correspond**
(support; no ledger item): the keys are functions of the occurrences, injective, with the same
images; the correspondence is taken by `Classical.choose`, one occurrence at a time. -/
theorem exists_bijection_of_keys {X Y : RawConstellation signature}
    {K₁ : X.Occurrence → Nat → Prop} {K₂ : Y.Occurrence → Nat → Prop}
    (h₁ : ∀ o, ∃ k, K₁ o k) (h₂ : ∀ o, ∃ k, K₂ o k)
    (f₁ : ∀ o k k', K₁ o k → K₁ o k' → k = k') (f₂ : ∀ o k k', K₂ o k → K₂ o k' → k = k')
    (i₁ : ∀ o o' k, K₁ o k → K₁ o' k → o = o') (i₂ : ∀ o o' k, K₂ o k → K₂ o' k → o = o')
    (s₁ : ∀ o k, K₁ o k → ∃ o', K₂ o' k) (s₂ : ∀ o k, K₂ o k → ∃ o', K₁ o' k) :
    ∃ e : IndexBijection X.Occurrence Y.Occurrence, ∀ o k, K₁ o k → K₂ (e.forward o) k := by
  let fw : X.Occurrence → Y.Occurrence := fun o =>
    Classical.choose (s₁ o _ (Classical.choose_spec (h₁ o)))
  let bw : Y.Occurrence → X.Occurrence := fun o =>
    Classical.choose (s₂ o _ (Classical.choose_spec (h₂ o)))
  have hfw : ∀ o, K₂ (fw o) (Classical.choose (h₁ o)) := fun o =>
    Classical.choose_spec (s₁ o _ (Classical.choose_spec (h₁ o)))
  have hbw : ∀ o, K₁ (bw o) (Classical.choose (h₂ o)) := fun o =>
    Classical.choose_spec (s₂ o _ (Classical.choose_spec (h₂ o)))
  refine ⟨⟨fw, bw, fun o => ?_, fun o => ?_⟩, fun o k hk => ?_⟩
  · have e := f₂ _ _ _ (Classical.choose_spec (h₂ (fw o))) (hfw o)
    have h := hbw (fw o)
    rw [e] at h
    exact i₁ _ _ _ h (Classical.choose_spec (h₁ o))
  · have e := f₁ _ _ _ (Classical.choose_spec (h₁ (bw o))) (hbw o)
    have h := hfw (bw o)
    rw [e] at h
    exact i₂ _ _ _ h (Classical.choose_spec (h₂ o))
  · have e := f₁ o _ _ (Classical.choose_spec (h₁ o)) hk
    have h := hfw o
    rwa [e] at h

section ParExecutions

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation} {E₁ E₂ : RawConstellation signature}

/-- **A class of `δ_B ∘ f` keyed by a star of `f` has that star in its first slot** (support;
ledger S0.exec): its line's first vertex is the only one at a multiple of four. -/
theorem oneCut_line_at (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome = true) {outs : List StableSite}
    (houts : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion b f outs) DualD} (hsat : δ.Saturated)
    {w : Fin δ.graph.vertexCount} {k : Nat} (hw : δ.map.vertex w = 4 * k) :
    (f k).isSome = true ∧ ∃ w₁ w₂ : Fin δ.graph.vertexCount, δ.map.vertex w₁ = 2 ∧
      δ.map.vertex w₂ = 1 ∧ ∀ v, v = w ∨ v = w₁ ∨ v = w₂ := by
  obtain ⟨w₀, w₁, w₂, k', hw₀, hk', hw₁, hw₂, hwc⟩ := oneCut_line hA hf hne houts hsat
  rcases hwc w with rfl | rfl | rfl
  · obtain rfl : k = k' := by omega
    exact ⟨hk', w₁, w₂, hw₁, hw₂, hwc⟩
  · omega
  · omega

/-- **A class of `(f ⅋ f) ∘ δ_A` keyed by a star of `f` has it in its first slot** (support;
ledger S0.exec): its line's first vertex is the only one at one more than a multiple of four. -/
theorem copyCut_line_at (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    {δ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD} (hδ : δ.CorrectSaturated)
    {w : Fin δ.graph.vertexCount} {k : Nat} (hw : δ.map.vertex w = 4 * k + 1) :
    (f k).isSome = true ∧ ∃ v₁ v₂ v₃ v₄ : Fin δ.graph.vertexCount, δ.map.vertex v₁ = 2 ∧
      δ.map.vertex v₂ = 0 ∧ δ.map.vertex v₃ = 6 ∧ δ.map.vertex v₄ = 4 * k + 3 ∧
      ∀ v, v = w ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄ := by
  obtain ⟨v₀, v₁, v₂, v₃, v₄, k', hv₀, hk', hv₁, hv₂, hv₃, hv₄, hvc⟩ :=
    copyCut_line hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hδ
  rcases hvc w with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : k = k' := by omega
    exact ⟨hk', v₁, v₂, v₃, v₄, hv₁, hv₂, hv₃, hv₄, hvc⟩
  all_goals omega

/-- **Executions of the `⅋` pair related star by star, class by class** (support; ledger S0.exec):
if a correspondence of their occurrences relates the stars once transformed by `T`, which variants
respect, then for every star `k` of `f`, the class of the first through it and the class of the
second that corresponds to it are related once transformed: a property `P k` that every such pair
of classes has holds. -/
theorem parExecutions_matched (T : RawStar signature → RawStar signature)
    (hTv : ∀ {s s' : RawStar signature}, s.Variant s' → (T s).Variant (T s'))
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f
      (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁)
    (hE₂ : WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
      (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂)
    (e : IndexBijection E₁.Occurrence E₂.Occurrence)
    (he : ∀ o, LocalisedStellar.StarRel (T (E₁.starAt o)) (T (E₂.starAt (e.forward o))))
    {P : Nat → Prop}
    (hP : ∀ (δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD),
      δ₁.Saturated → ∀ (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
      (w₀ w₁ w₂ : Fin δ₁.graph.vertexCount) (k : Nat), δ₁.map.vertex w₀ = 4 * k →
      (f k).isSome = true → δ₁.map.vertex w₁ = 2 → δ₁.map.vertex w₂ = 1 →
      (∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂) →
      ∀ (δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD), δ₂.Saturated →
      ∀ (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
      (v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount) (k₂ : Nat), δ₂.map.vertex v₀ = 4 * k₂ + 1 →
      (f k₂).isSome = true → δ₂.map.vertex v₁ = 2 → δ₂.map.vertex v₂ = 0 →
      δ₂.map.vertex v₃ = 6 → δ₂.map.vertex v₄ = 4 * k₂ + 3 →
      (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) →
      LocalisedStellar.StarRel (T (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, []))))
        (T (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])))) →
      P k) :
    ∀ k, (f k).isSome = true → P k := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  intro k hk
  obtain ⟨rep₁, hcs₁, -, hcov₁, hvar₁⟩ := hE₁
  obtain ⟨rep₂, hcs₂, -, -, hvar₂⟩ := hE₂
  obtain ⟨o, w₀, hw₀⟩ := oneCut_exists_occurrence hA hf hne houts hcs₁ hcov₁ hk
  obtain ⟨-, w₁, w₂, hw₁, hw₂, hwc⟩ := oneCut_line_at hA hf hne houts (hcs₁ o).2 hw₀
  obtain ⟨v₀, v₁, v₂, v₃, v₄, k₂, hv₀, hk₂, hv₁, hv₂, hv₃, hv₄, hvc⟩ :=
    copyCut_line hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs₂ (e.forward o))
  obtain ⟨u₁, hu₁⟩ := hvar₁ o
  obtain ⟨u₂, hu₂⟩ := hvar₂ (e.forward o)
  exact hP (rep₁ o) (hcs₁ o).2 u₁ w₀ w₁ w₂ k hw₀ hk hw₁ hw₂ hwc (rep₂ (e.forward o))
    (hcs₂ (e.forward o)).2 u₂ v₀ v₁ v₂ v₃ v₄ k₂ hv₀ hk₂ hv₁ hv₂ hv₃ hv₄ hvc
    (starRel_of_variants (he o) (hTv hu₁) (hTv hu₂))

/-- **Executions of the `⅋` pair correspond, star by star, when their classes through each star
of `f` are related** (support; ledger S0.exec): the occurrences of both are keyed one-to-one by the
stars of `f` (`oneCut_exists_occurrence`, `copyCut_exists_occurrence` and the first slots'
isomorphisms), so they correspond (`exists_bijection_of_keys`), and corresponding stars are
variants of related classes through one star. -/
theorem parExecutions_related (T : RawStar signature → RawStar signature)
    (hTv : ∀ {s s' : RawStar signature}, s.Variant s' → (T s).Variant (T s'))
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f
      (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁)
    (hE₂ : WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
      (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂)
    (hP : ∀ (δ₁ : LinkDiagram (oneCutUnion b f [leafSite 3 .left, leafSite 3 .right]) DualD),
      δ₁.Saturated → ∀ (u₁ : ScopedEquation.PrincipalFamilySolution δ₁.equation)
      (w₀ w₁ w₂ : Fin δ₁.graph.vertexCount) (k : Nat), δ₁.map.vertex w₀ = 4 * k →
      (f k).isSome = true → δ₁.map.vertex w₁ = 2 → δ₁.map.vertex w₂ = 1 →
      (∀ v, v = w₀ ∨ v = w₁ ∨ v = w₂) →
      ∀ (δ₂ : LinkDiagram (copyCutUnion a ρ₀ ρ₁ f) DualD), δ₂.CorrectSaturated →
      ∀ (u₂ : ScopedEquation.PrincipalFamilySolution δ₂.equation)
      (v₀ v₁ v₂ v₃ v₄ : Fin δ₂.graph.vertexCount), δ₂.map.vertex v₀ = 4 * k + 1 →
      δ₂.map.vertex v₁ = 2 → δ₂.map.vertex v₂ = 0 → δ₂.map.vertex v₃ = 6 →
      δ₂.map.vertex v₄ = 4 * k + 3 → (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄) →
      LocalisedStellar.StarRel (T (δ₁.outputStar u₁ (cutSites (.negAtom b) (1, []) (2, []))))
        (T (δ₂.outputStar u₂ (cutSites (.par (.negAtom a) (.negAtom a)) (4, []) (5, []))))) :
    ∃ e : IndexBijection E₁.Occurrence E₂.Occurrence,
      ∀ o, LocalisedStellar.StarRel (T (E₁.starAt o)) (T (E₂.starAt (e.forward o))) := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  obtain ⟨rep₁, hcs₁, hiso₁, hcov₁, hvar₁⟩ := hE₁
  obtain ⟨rep₂, hcs₂, hiso₂, hcov₂, hvar₂⟩ := hE₂
  obtain ⟨e, he⟩ := exists_bijection_of_keys
    (K₁ := fun o k => ∃ w : Fin (rep₁ o).graph.vertexCount, (rep₁ o).map.vertex w = 4 * k)
    (K₂ := fun o k => ∃ w : Fin (rep₂ o).graph.vertexCount, (rep₂ o).map.vertex w = 4 * k + 1)
    (fun o => by
      obtain ⟨w₀, -, -, k, hw₀, -⟩ := oneCut_line hA hf hne houts (hcs₁ o).2
      exact ⟨k, w₀, hw₀⟩)
    (fun o => by
      obtain ⟨v₀, -, -, -, -, k, hv₀, -⟩ := copyCut_line hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs₂ o)
      exact ⟨k, v₀, hv₀⟩)
    (fun o k k' ⟨w, hw⟩ ⟨w', hw'⟩ => by
      obtain ⟨-, w₁, w₂, hw₁, hw₂, hwc⟩ := oneCut_line_at hA hf hne houts (hcs₁ o).2 hw
      rcases hwc w' with rfl | rfl | rfl <;> omega)
    (fun o k k' ⟨w, hw⟩ ⟨w', hw'⟩ => by
      obtain ⟨-, v₁, v₂, v₃, v₄, hv₁, hv₂, hv₃, hv₄, hvc⟩ :=
        copyCut_line_at hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs₂ o) hw
      rcases hvc w' with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun o o' k ⟨w, hw⟩ ⟨w', hw'⟩ => hiso₁ o o'
      ((oneCutChain hA hf hne houts).isoRel_of_slot_zero oneCut_keyedBy (hcs₁ o) (hcs₁ o')
        (show oneCutSlot _ = 0 by rw [hw, oneCutSlot_arrow])
        (show oneCutSlot _ = 0 by rw [hw', oneCutSlot_arrow]) (hw.trans hw'.symm)))
    (fun o o' k ⟨w, hw⟩ ⟨w', hw'⟩ => hiso₂ o o'
      ((copyCutChain hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne).isoRel_of_slot_zero copyCut_keyedBy
        (hcs₂ o) (hcs₂ o') (show copyCutSlot _ = 0 by rw [hw, copyCutSlot_first])
        (show copyCutSlot _ = 0 by rw [hw', copyCutSlot_first]) (hw.trans hw'.symm)))
    (fun o k ⟨w, hw⟩ => copyCut_exists_occurrence hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hcs₂ hcov₂
      (oneCut_line_at hA hf hne houts (hcs₁ o).2 hw).1)
    (fun o k ⟨w, hw⟩ => oneCut_exists_occurrence hA hf hne houts hcs₁ hcov₁
      (copyCut_line_at hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs₂ o) hw).1)
  refine ⟨e, fun o => ?_⟩
  obtain ⟨w₀, -, -, k, hw₀, -⟩ := oneCut_line hA hf hne houts (hcs₁ o).2
  obtain ⟨hk, w₁, w₂, hw₁, hw₂, hwc⟩ := oneCut_line_at hA hf hne houts (hcs₁ o).2 hw₀
  obtain ⟨v₀, hv₀⟩ := he o k ⟨w₀, hw₀⟩
  obtain ⟨-, v₁, v₂, v₃, v₄, hv₁, hv₂, hv₃, hv₄, hvc⟩ :=
    copyCut_line_at hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne (hcs₂ (e.forward o)) hv₀
  obtain ⟨u₁, hu₁⟩ := hvar₁ o
  obtain ⟨u₂, hu₂⟩ := hvar₂ (e.forward o)
  exact starRel_of_variants (hP (rep₁ o) (hcs₁ o).2 u₁ w₀ w₁ w₂ k hw₀ hk hw₁ hw₂ hwc
    (rep₂ (e.forward o)) (hcs₂ (e.forward o)) u₂ v₀ v₁ v₂ v₃ v₄ hv₀ hv₁ hv₂ hv₃ hv₄ hvc)
    (hTv hu₁.symm) (hTv hu₂.symm)

end ParExecutions

/-! ## VDT's R1 in `⅋` form, and R2 -/

section ParLaws

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The `⅋` pair's executions exist** (support; ledger S0.exec): `copyLawExecutions`'s, at the
location of the copy law. -/
theorem parPair_executions (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
        (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      ∃ E₂, WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ := by
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  let L : Location S := (Location.single (rootSite 0) A).union
    ((Location.single (leafSite 3 .left) B).union (Location.single (leafSite 3 .right) B))
  have hLi : L.sites (rootSite 0) := .inl rfl
  have hLA : L.sortAt (rootSite 0) = some A := by simp [L, Location.union, Location.single]
  have hLl : L.sites (leafSite 3 .left) := .inr (.inl rfl)
  have hLlB : L.sortAt (leafSite 3 .left) = some B := by
    simp [L, Location.union, Location.single, leafSite, rootSite]
  have hLr : L.sites (leafSite 3 .right) := .inr (.inr rfl)
  have hLrB : L.sortAt (leafSite 3 .right) = some B := by
    simp [L, Location.union, Location.single, leafSite, rootSite]
  have hLo : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right], L.sites ℓ ∧ L.sortAt ℓ = some B := by
    intro ℓ hℓ
    rcases List.mem_cons.mp hℓ with rfl | hℓ
    · exact ⟨hLl, hLlB⟩
    · rcases List.mem_singleton.mp hℓ with rfl
      exact ⟨hLr, hLrB⟩
  exact ⟨(oneCut_executions hMGU O K hinh hA hB hf hne houts hLi hLA hLo).1,
    (copyCut_executions hMGU O K hinh hρ₀i hρ₀o hρ₁i hρ₁o hA hB hf hne hLi hLA hLl hLlB hLr
      hLrB).1⟩

/-- **Each pair of executions of the `⅋` pair is `~ps` exactly when `f` is pad-free and literally
determinate** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire; VDT report §2, l. 291;
DT report §1.8 (e), ll. 292–294; the review of #493, §3), pads allowed, for non-empty R_c-shaped
`f : A → B`: the stronger, per-pair form of R1 on the nose. (⇒) the correspondence of a `~ps` pair
matches each class of the first with the class of the second through the same star of `f`
(`key_eq_of_starRel`); `~ps` counts the rays, so that star has two
(`parClasses_padFree_of_starRel`), and a fresh output variable would be shared before the copy and
separated after it (`parClasses_of_starRel`). (⇐) the classes through one star are variants
(`parClasses_variant`), and the stars of `f` key both executions one-to-one
(`parExecutions_related`). -/
theorem parPair_plainSiteEquivalent_iff (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) {E₁ E₂ : RawConstellation signature}
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f
      (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁)
    (hE₂ : WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
      (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂) :
    LocalisedStellar.PlainSiteEquivalent E₁ E₂ ↔
      PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  rw [determinate_iff_outputs hA hB hf]
  constructor
  · intro h
    obtain ⟨e, he⟩ := LocalisedStellar.plainSiteEquivalent_iff.mp h
    have key := parExecutions_matched id (fun h => h) hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hE₁ hE₂ e he
      (P := fun k => (∀ p r, f.rayRef k p = some r → ¬ PlainTerm r) ∧
        ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
          f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
          ∀ x, t.HasVar x → π.HasVar x)
      fun δ₁ hsat₁ u₁ w₀ w₁ w₂ k hw₀ hk hw₁ hw₂ hwc δ₂ hsat₂ u₂ v₀ v₁ v₂ v₃ v₄ k₂ hv₀ hk₂ hv₁
        hv₂ hv₃ hv₄ hvc hrel => by
        obtain ⟨rfl, hdet⟩ := parClasses_of_starRel id (fun _ _ _ _ => Iff.rfl) hρ₀i hρ₀o hρ₁i
          hρ₁o hA hf hne hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc hsat₂ u₂ hv₀ hk₂ hv₁ hv₂ hv₃ hv₄ hvc hrel
        exact ⟨parClasses_padFree_of_starRel hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₁ u₁ hw₀ hw₁ hw₂
          hwc hsat₂ u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hvc hrel, hdet⟩
    exact ⟨fun k p r hr => (key k (RawConstellation.isSome_of_rayRef hr)).1 p r hr,
      fun k p q π t hp hq => (key k (RawConstellation.isSome_of_rayRef hp)).2 p q π t hp hq⟩
  · rintro ⟨hpad, hdet⟩
    obtain ⟨e, he⟩ := parExecutions_related id (fun h => h) hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hE₁ hE₂
      fun δ₁ hsat₁ u₁ w₀ w₁ w₂ k hw₀ hk hw₁ hw₂ hwc δ₂ hδ₂ u₂ v₀ v₁ v₂ v₃ v₄ hv₀ hv₁ hv₂ hv₃ hv₄
        hvc => starRel_of_variant (parClasses_variant hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₁ u₁ hw₀
          hk hw₁ hw₂ hwc hδ₂ u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hvc (hdet k) (hpad k))
    exact LocalisedStellar.plainSiteEquivalent_iff.mpr ⟨e, he⟩

/-- **VDT's R1 in `⅋` form, on the nose** (generated; ledger G1.D4, given S0.*, S1.syntax,
S1.wire, L.hMGU; VDT report §2, l. 291: "For f ≠ ∅, each pair is ~ps iff f is pad-free and no
output has a fresh variable"; DT report §1.8 (e), ll. 292–294; the review of #493, §3): with
principal unifiers, for a non-empty R_c-shaped `f : A → B`, pads allowed, every execution of
`δ_B ∘ f` is `~ps` to every execution of `(f ⅋ f) ∘ δ_A` iff `f` is pad-free and literally
determinate: the per-pair form (`parPair_plainSiteEquivalent_iff`), at the executions that exist
(`parPair_executions`). -/
theorem copy_law_par_literal (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        LocalisedStellar.PlainSiteEquivalent E₁ E₂) ↔
      PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  obtain ⟨⟨E₁, hE₁⟩, E₂, hE₂⟩ := parPair_executions hMGU O K hinh hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨fun h => (parPair_plainSiteEquivalent_iff hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o hE₁ hE₂).mp
      (h E₁ E₂ hE₁ hE₂),
    fun h E₁ E₂ hE₁ hE₂ =>
      (parPair_plainSiteEquivalent_iff hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o hE₁ hE₂).mpr h⟩

/-- **Each pair of executions of the `⅋` pair is `~E` exactly when `f` is literally determinate**
(generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire; VDT report §2, l. 291: "Each pair is ~E
iff no output has a fresh variable"; the review of #493, §3), pads allowed, for non-empty
R_c-shaped `f : A → B`: the per-pair form of R1 up to erasure. Erasure drops the pads, once in the
first class and twice in the second, so only the fresh output variables count
(`parClasses_of_starRel` with the erasure, and `parClasses_variant_erased`). -/
theorem parPair_erasedEquivalent_iff (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) {E₁ E₂ : RawConstellation signature}
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f
      (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁)
    (hE₂ : WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
      (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂) :
    LocalisedStellar.ErasedEquivalent E₁ E₂ ↔
      Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  rw [determinate_iff_outputs hA hB hf]
  constructor
  · intro h
    obtain ⟨e, he⟩ := LocalisedStellar.erasedEquivalent_iff_stars.mp h
    have key := parExecutions_matched LocalisedStellar.eraseStar eraseStar_variant hρ₀i hρ₀o hρ₁i
      hρ₁o hA hf hne hE₁ hE₂ e (fun o => LocalisedStellar.eStar_iff.mp (he o))
      (P := fun k => ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
          f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
          ∀ x, t.HasVar x → π.HasVar x)
      fun δ₁ hsat₁ u₁ w₀ w₁ w₂ k hw₀ hk hw₁ hw₂ hwc δ₂ hsat₂ u₂ v₀ v₁ v₂ v₃ v₄ k₂ hv₀ hk₂ hv₁
        hv₂ hv₃ hv₄ hvc hrel =>
        (parClasses_of_starRel LocalisedStellar.eraseStar (fun _ _ _ _ => eraseStar_siteRay_iff)
          hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₁ u₁ hw₀ hk hw₁ hw₂ hwc hsat₂ u₂ hv₀ hk₂ hv₁ hv₂ hv₃
          hv₄ hvc hrel).2
    exact fun k p q π t hp hq => key k (RawConstellation.isSome_of_rayRef hp) p q π t hp hq
  · intro hdet
    obtain ⟨e, he⟩ := parExecutions_related LocalisedStellar.eraseStar eraseStar_variant hρ₀i
      hρ₀o hρ₁i hρ₁o hA hf hne hE₁ hE₂
      fun δ₁ hsat₁ u₁ w₀ w₁ w₂ k hw₀ hk hw₁ hw₂ hwc δ₂ hδ₂ u₂ v₀ v₁ v₂ v₃ v₄ hv₀ hv₁ hv₂ hv₃ hv₄
        hvc => starRel_of_variant (parClasses_variant_erased hρ₀i hρ₀o hρ₁i hρ₁o hA hf hne hsat₁
          u₁ hw₀ hk hw₁ hw₂ hwc hδ₂ u₂ hv₀ hv₁ hv₂ hv₃ hv₄ hvc (hdet k))
    exact LocalisedStellar.erasedEquivalent_iff_stars.mpr
      ⟨e, fun o => LocalisedStellar.eStar_iff.mpr (he o)⟩

/-- **VDT's R1 in `⅋` form, up to erasure** (generated; ledger G1.D4, given S0.*, S1.syntax,
S1.wire, L.hMGU; VDT report §2, l. 291; the review of #493, §3): with principal unifiers, for a
non-empty R_c-shaped `f : A → B`, pads allowed, every execution of `δ_B ∘ f` is `~E` to every
execution of `(f ⅋ f) ∘ δ_A` iff `f` is literally determinate: the per-pair form
(`parPair_erasedEquivalent_iff`), at the executions that exist (`parPair_executions`). -/
theorem copy_law_par_erased (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        LocalisedStellar.ErasedEquivalent E₁ E₂) ↔
      Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  obtain ⟨⟨E₁, hE₁⟩, E₂, hE₂⟩ := parPair_executions hMGU O K hinh hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨fun h => (parPair_erasedEquivalent_iff hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o hE₁ hE₂).mp
      (h E₁ E₂ hE₁ hE₂),
    fun h E₁ E₂ hE₁ hE₂ =>
      (parPair_erasedEquivalent_iff hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o hE₁ hE₂).mpr h⟩

/-- **VDT's R2, D4 on the nose** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire,
L.hMGU; VDT report §2, l. 292; the review of #493, §3): with principal unifiers, for a non-empty,
pad-free R_c-shaped `f : A → B`, `f` is R_c-admissible and exhaustive iff the `⅋` copy pair is
`~ps` and the discard pair `≃_c`. R_c-admissible is R_c-shaped and determinate, the copy half is
R1 on the nose (`copy_law_par_literal`), whose pad-freeness the hypothesis gives, and the discard
half is observational, `copyLaw`'s (`discard_law`). -/
theorem copy_law_literal (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome = true)
    (hpad : PadFree f) (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (RcAdmissible κ (arrowPlacement a b) f ∧
        ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A f) ↔
      ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
            (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
          WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
          LocalisedStellar.PlainSiteEquivalent E₁ E₂) ∧
        ∀ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f (discardStar (rootSite 2)) E →
          EquivC (Location.single (rootSite 0) A) E (discardStar (rootSite 0))) := by
  rw [copy_law_par_literal hMGU O K hinh hA hB hf hne hρ₀i hρ₀o hρ₁i hρ₁o,
    discard_law hMGU O K hinh hA hB hf hne]
  constructor
  · rintro ⟨hadm, hex⟩
    exact ⟨⟨hpad, hadm.determinate⟩, hex⟩
  · rintro ⟨⟨-, hdet⟩, hex⟩
    exact ⟨⟨hf, hdet⟩, hex⟩

end ParLaws

/-- **`copyLawLiteral` holds** (generated; ledger G1.D4; VDT report §2, l. 292): over the generated
sorts (`SortOracle.gen`, `SortCode.gen`, `sortInhabited_gen`). -/
theorem copyLawLiteral_holds : copyLawLiteral := by
  intro hMGU κ a b A B hA hB f hf hne hpad ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  exact copy_law_literal hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne hpad hρ₀i
    hρ₀o hρ₁i hρ₁o

/-- **`copyLawLiteralErased`'s `⅋` pair holds** (generated; ledger G1.D4; VDT report §2, l. 291):
the target's first conjunct, word for word, over the generated sorts (`copy_law_par_literal`,
`copy_law_par_erased`). Its `×` pair, the other two conjuncts, is proved in
`CaseTyped.ProductLiteralCopyLaw`, which closes the target (`copyLawLiteralErased_holds`). -/
theorem copyLawLiteralErased_par :
    HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
      (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
      ∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
      ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
        ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
        ρ₁.map (rootSite 1) = leafSite 3 .right →
        ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
              (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
            WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
              (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
              (parTwice ρ₀ ρ₁ f) E₂ →
            LocalisedStellar.PlainSiteEquivalent E₁ E₂) ↔
          PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f) ∧
        ((∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
              (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
            WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
              (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
              (parTwice ρ₀ ρ₁ f) E₂ →
            LocalisedStellar.ErasedEquivalent E₁ E₂) ↔
          Determinate (arrowLocation κ a b) (arrowPlacement a b) f) := by
  intro hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨copy_law_par_literal hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne hρ₀i
      hρ₀o hρ₁i hρ₁o,
    copy_law_par_erased hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne hρ₀i hρ₀o
      hρ₁i hρ₁o⟩

end TranscendentalSyntax.MLL.CaseTyped
