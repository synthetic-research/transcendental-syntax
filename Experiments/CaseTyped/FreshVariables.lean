import Experiments.CaseTyped.CopyLaw

/-!
# R_c⁺: the fresh-variable criterion of the copy law (D-4, DT's D2 (c))

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the next milestone of D-4 in the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "D4: DT, with VDT"), as the review of #490 sets it: "add the
counting/fresh-variable criterion on this candidate domain: each occurring output variable absent
from the input guard must have at most one closed value at its assigned sort".

**What it proves.**
- *The joint relation reads a tuple on its prefix* (`starJointRel_congr_on_prefix`,
  `jointRel_congr_on_prefix`; the review of #490, P2 API scope): two tuples that agree at `0` and at
  `1, …, os.length` are in a joint relation together, the entries beyond `os.length` being ignored.
- *The fresh-variable criterion* (`arrowRel_functional_iff`; DT report §0, ll. 59–61, and §1.8 (c),
  ll. 284–287): for a constellation of the single-leaf arrow shape with well-shaped splits, at a
  location where its input and its output are case-typed, every fibre of `R_f` has at most one
  element iff, in every star, every variable of the output payload that does not occur in the input
  payload has a sort with at most one closed value (`FreshOutputsOneValue`, `OneValueSort`).
  - *Necessity* (`freshOutputsOneValue_of_functional`), by the review's plan: an actual closed
    sorted assignment of the star (F1's sorted grounding, the star's sorts being inhabited by Z2),
    varied at the fresh variable only between two values, gives two outputs with the same input,
    and the variable's occurrence in the output separates them unless the two values are equal.
  - *Sufficiency* (`functional_of_freshOutputsOneValue`): the unique covering star (the split
    shape), the equality of the guard's images at its variables, and the uniqueness of the fresh
    variables' values.
- *The copy law iff the criterion* (`copyLaw_iff_freshOutputsOneValue`): with `copyLaw_holds`, at
  the generated types, every execution of `δ_B ∘ f` is `≃_c` to every execution of `(f ⅋ f) ∘ δ_A`
  iff every fresh output variable of `f` has a one-value sort.

**Source contract.**
- DT's final report: §0, ll. 54–61 (D2: "each pair is ≃_c iff every fibre has *at most one*
  element, iff every fresh output variable has a one-value sort"); §1.8 (c), ll. 284–287 ("each pair
  is ≃_c iff every fibre has at most one element (D1-d, D1-b), iff every fresh variable has a
  one-value sort"; "Counting: |⟦t⟧| = ∏ over the distinct variables v of |V_{s(v)}|").
- VDT's final report, claim 4 (b), ll. 192–197: "δ∘f ≃_c (f⅋f)∘δ iff Δ(R_f(c)) = R_f(c)² for every
  c, iff |R_f(c)| ≤ 1", "|⟦t⟧| = ∏ of |V_s(v)| over the distinct variables of t, since every
  variable occurs in t".
- The DT/GC record 7236434619 §1 ("The copy law holds up to ≃_c iff every fibre of R_f has at most
  one element, that is, iff every fresh output variable has a one-value sort"), and the VDT record
  7238091634.
- The review of #490: the criterion, its proof plan, and `jointRel_congr_on_prefix`.

**What is not claimed.**
- DT's counting formula `|⟦t⟧| = ∏ |V_{s(v)}|` as a statement about cardinalities: the criterion is
  proved directly, by two assignments that differ at one variable, with no counting.
- The observational normalisation `f ↦ f°`, the four-way equivalence and the K3 analogue (DT report
  §1.10): `CaseTyped.FreshNormalisation` and `CaseTyped.DeterminacyCriterion`. D-5 (the `×` form,
  VDT's literal form, DT's P) and the literal and erasure laws: later.
- Anything for the empty candidate, or for constellations not of the arrow shape.

**Choices made here.**
- *Fresh* means: in the output payload and not in the input payload of the same star, as the review
  words it ("each occurring output variable absent from the input guard"). Pads carry no sorted
  variable, so at a location where the input and the output are case-typed, the star's sorted
  variables are its input's and its output's.
- *One-value* means at most one closed value (`OneValueSort`), the review's "at most one closed
  value at its assigned sort". With Z2 a variable's sort is inhabited, so this is DT's "one-value
  sort" at every variable that occurs.
- *The criterion quantifies over every sort context typing the star*: two contexts typing a star
  agree at its variables (`RayTyped.ctx_eq`), so this is the same as asking it for one.

**Choice.** `starJointRel_congr_on_prefix`, `jointRel_congr_on_prefix`, the necessity
`freshOutputsOneValue_of_functional` (through a sort oracle) and the sufficiency
`functional_of_freshOutputsOneValue` use no choice, and so neither does `arrowRel_functional_iff`.
`copyLaw_iff_freshOutputsOneValue` goes through `copyLaw_holds`, which uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Generated here: `arrowRel_functional_iff`,
`freshOutputsOneValue_of_functional`, `functional_of_freshOutputsOneValue` and
`copyLaw_iff_freshOutputsOneValue` (G1.D4, given S0.*; the last also given S1.syntax, S1.wire and
L.hMGU). Support: `OneValueSort` and `FreshOutputsOneValue` (S0.pres, S0.sequent), and
`starJointRel_congr_on_prefix` and `jointRel_congr_on_prefix` (S0.sequent). Supplied here: nothing.

**Imports.** `CaseTyped.CopyLaw`, for `copyLaw_holds`; through it `CaseTyped.JointRelations`
(`StarJointRel`, `JointRel`), `CaseTyped.ArrowRelations` (`ArrowRel`'s lemmas) and
`CaseTyped.InternalCompleteness` (`ArrowShape`, `inT_of_rayTyped`), `CaseTyped.RelationalInvariance`
(`RayTyped.ctx_eq`, `eq_of_subst_eq_of_hasVar`) and F1's `CaseTyped.Grounding` (the sorted
grounding, `restrictCtx`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The joint relation reads a tuple on its prefix -/

section Prefix

variable {L : Location S} {i : StableSite} {os : List StableSite}

/-- **A star's joint relation reads a tuple at `0, …, os.length` only** (support; ledger
S0.sequent; the review of #490, P2: "Entries beyond os.length are ignored. State this
extensionality explicitly"). -/
theorem starJointRel_congr_on_prefix {s : RawStar signature} {v w : Nat → Term signature}
    (h : ∀ n, n < os.length + 1 → v n = w n) :
    StarJointRel S L i os s v ↔ StarJointRel S L i os s w := by
  have key : ∀ {v w : Nat → Term signature}, (∀ n, n < os.length + 1 → v n = w n) →
      StarJointRel S L i os s v → StarJointRel S L i os s w := by
    rintro v w h ⟨Γ, hΓ, σ, hσ, hin, hout⟩
    exact ⟨Γ, hΓ, σ, hσ, fun j π hj => (hin j π hj).trans (h 0 (Nat.succ_pos _)),
      fun n hn j t hj => (hout n hn j t hj).trans (h (n + 1) (Nat.succ_lt_succ hn))⟩
  exact ⟨key h, key fun n hn => (h n hn).symm⟩

/-- **The joint relation reads a tuple at `0, …, os.length` only** (support; ledger S0.sequent;
the review of #490, P2): two tuples that agree on their first `os.length + 1` entries are in the
joint relation together. -/
theorem jointRel_congr_on_prefix {Φ : RawConstellation signature} {v w : Nat → Term signature}
    (h : ∀ n, n < os.length + 1 → v n = w n) :
    JointRel S L i os Φ v ↔ JointRel S L i os Φ w :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    starJointRel_congr_on_prefix h

end Prefix

/-! ## One-value sorts and fresh output variables -/

section Criterion

variable (S) in
/-- **A sort with at most one closed value** (support; ledger S0.pres; DT report l. 286, "every
fresh variable has a one-value sort"; the review of #490: "at most one closed value at its assigned
sort"). With Z2 the sort of a variable that occurs is inhabited, so there it has exactly one value.
-/
def OneValueSort (τ : CaseSort S.Base) : Prop :=
  ∀ v w, IsValue S τ v → IsValue S τ w → v = w

variable (S) in
/-- **Every fresh output variable has a one-value sort** (support; ledger S0.sequent; DT report
ll. 59–61 and l. 286; the review of #490: "each occurring output variable absent from the input
guard must have at most one closed value at its assigned sort"): in every star of `f`, under every
sort context typing it, every variable of a payload at the output `o` that does not occur in a
payload at the input `i` has a one-value sort. -/
def FreshOutputsOneValue (L : Location S) (i o : StableSite) (f : RawConstellation signature) :
    Prop :=
  ∀ k s, f k = some s → ∀ Γ : SortCtx S, (∀ j, RayTyped S L Γ (s.2 j)) →
    ∀ p π q t, s.2 p = LocalisedStellar.siteRay true i π →
      s.2 q = LocalisedStellar.siteRay false o t →
      ∀ x τ, t.HasVar x → ¬ π.HasVar x → Γ x = some τ → OneValueSort S τ

variable {L : Location S} {i o : StableSite} {f : RawConstellation signature}

/-- **Fibres of at most one element force one-value fresh outputs** (generated; ledger G1.D4,
given S0.*; DT report l. 286; the review of #490: "For the necessity proof take an actual closed
sorted assignment (inhabited sorts), vary only that variable between two distinct values, and use
injectivity at its occurrence"): the sorted grounding of the star's own context, its sorts
inhabited by Z2, is a closed sorted assignment; changing it at the fresh variable `x` only, to `v`
and to `w`, keeps the input's image and gives two pairs of `R_f` with one input, whose outputs are
equal only if `v = w`, since `x` occurs in the output payload. No shape is asked of `f`. -/
theorem freshOutputsOneValue_of_functional (O : SortOracle S)
    (h : ∀ x y y', ArrowRel S L i o f x y → ArrowRel S L i o f x y' → y = y') :
    FreshOutputsOneValue S L i o f := by
  intro k s hs Γ hΓ p π q t hp hq x τ hxt hxπ hxτ v w hv hw
  have hΓ' : ∀ j, RayTyped S L (restrictCtx Γ s) (s.2 j) := RayTyped.restrictCtx hΓ
  have hσ₀ : ClosedSorted S (restrictCtx Γ s) (O.sortedGrounding (restrictCtx Γ s) Term.var) :=
    O.closedSorted_sortedGrounding (fun _ _ hz => sortInhabited_of_restrictCtx hΓ hz) _
  have hxs : x ∈ starVars s := mem_starVars.mpr ⟨q, by rw [hq]; exact hasVar_siteRay hxt⟩
  have hx' : restrictCtx Γ s x = some τ := by
    show (if x ∈ starVars s then Γ x else none) = some τ
    rw [ite_eq_left hxs]
    exact hxτ
  -- The grounding, changed at `x` only.
  have hupd : ∀ u, IsValue S τ u → ClosedSorted S (restrictCtx Γ s)
      (fun z => if z = x then u else O.sortedGrounding (restrictCtx Γ s) Term.var z) := by
    intro u hu z s' hz
    by_cases hzx : z = x
    · subst hzx
      rw [hx'] at hz
      cases hz
      show IsValue S τ (if z = z then u else _)
      rw [ite_eq_left rfl]
      exact hu
    · show IsValue S s' (if z = x then u else _)
      rw [ite_eq_right hzx]
      exact hσ₀ z s' hz
  have hπ : Term.subst (fun z => if z = x then v else O.sortedGrounding (restrictCtx Γ s) Term.var z)
        π =
      Term.subst (fun z => if z = x then w else O.sortedGrounding (restrictCtx Γ s) Term.var z)
        π :=
    Term.subst_congr_hasVar _ _ fun z hz => by
      have hzx : z ≠ x := fun e => hxπ (e ▸ hz)
      show (if z = x then v else _) = (if z = x then w else _)
      rw [ite_eq_right hzx, ite_eq_right hzx]
  have e := eq_of_subst_eq_of_hasVar
    (h _ _ _ ⟨k, s, _, hs, hΓ', p, q, π, t, hp, hq, _, hupd v hv, rfl, rfl⟩
      ⟨k, s, _, hs, hΓ', p, q, π, t, hp, hq, _, hupd w hw, hπ.symm, rfl⟩) hxt
  rwa [ite_eq_left rfl, ite_eq_left rfl] at e

/-- **One-value fresh outputs give fibres of at most one element** (generated; ledger G1.D4, given
S0.*; DT report l. 15, "R_f(c) = ⟦t_kρ⟧ for the unique k with c = π_kρ"; the review of #490: "For
sufficiency use the unique covering star, equality of guard images at occurring variables, and
uniqueness of all fresh output images"): two pairs of `R_f` with one input come from one star, the
guards of two stars of a split not unifying; at a variable of the input payload the two closed
sorted substitutions agree, since they send the input payload to the same value; at a fresh
variable they agree, since its sort, the same in both contexts, has one value. So the output
payload has one image. -/
theorem functional_of_freshOutputsOneValue (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hfs : SplitsWellShaped L f) (h : FreshOutputsOneValue S L i o f) :
    ∀ x y y', ArrowRel S L i o f x y → ArrowRel S L i o f x y' → y = y' := by
  rintro x y y' ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
    ⟨k', s', Γ', hs', hΓ', p', q', π', t', hp', hq', σ', hσ', hπ', rfl⟩
  have hk₀ : f.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  have hk'₀ : f.rayRef k' p'.val = some (LocalisedStellar.siteRay true i π') := by
    rw [rayRef_eq_rayAt hs', starRayAt_val, hp']
  have hkk : k' = k := by
    apply Decidable.byContradiction
    intro hne
    have hk : Occurs f k := by
      unfold Occurs
      rw [hs]
      rfl
    have hk' : Occurs f k' := by
      unfold Occurs
      rw [hs']
      rfl
    have halt : ∀ {j j' : Nat}, Occurs f j → Occurs f j' → j' ≠ j → IsAlternative L f j i :=
      fun {j j'} hj hj' hne' => by
        obtain ⟨p₁, π₁, h₁⟩ := hf.input j hj
        obtain ⟨p₂, π₂, h₂⟩ := hf.input j' hj'
        exact ⟨hcti, ⟨p₁, π₁, h₁⟩, j', hne', ⟨p₂, π₂, h₂⟩⟩
    exact hfs.disjoint k k' i (halt hk hk' hne) (halt hk' hk (Ne.symm hne)) (Ne.symm hne) _ _ _ _
      hk₀ hk'₀ ⟨σ, σ', hπ'.symm⟩
  subst hkk
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  have hππ : π' = π := hf.payload_eq hk'₀ hk₀
  have hq₀ : f.rayRef k' q.val = some (LocalisedStellar.siteRay false o t) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
  have hq'₀ : f.rayRef k' q'.val = some (LocalisedStellar.siteRay false o t') := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hq']
  have htt : t' = t := hf.payload_eq hq'₀ hq₀
  subst hππ htt
  obtain ⟨B, -, hB⟩ := hcto
  have htB : InT S Γ B t' := inT_of_rayTyped hB (hq ▸ hΓ q)
  refine Term.subst_congr_hasVar _ _ fun z hz => ?_
  by_cases hzπ : z ∈ π'.varList
  · exact eq_of_subst_eq_of_hasVar hπ'.symm (Term.hasVar_of_mem_varList hzπ)
  · obtain ⟨τ, hzτ, -⟩ := InTWith.exists_of_hasVar htB hz
    have hzτ' : Γ' z = some τ := by
      rw [← RayTyped.ctx_eq (hΓ q) (hΓ' q) (by rw [hq]; exact hasVar_siteRay hz)]
      exact hzτ
    exact h k' s hs Γ hΓ p π' q t' hp hq z τ hz (fun h => hzπ (Term.mem_varList h)) hzτ _ _
      (hσ z τ hzτ) (hσ' z τ hzτ')

/-- **DT's D2 (c), the fresh-variable criterion** (generated; ledger G1.D4, given S0.*; DT report
§0, ll. 59–61, and §1.8 (c), l. 286; VDT report l. 192; the review of #490): for a constellation of
the single-leaf arrow shape with well-shaped splits, at a location where its input and its output
are case-typed, every fibre of `R_f` has at most one element iff every fresh output variable has a
one-value sort. -/
theorem arrowRel_functional_iff (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hfs : SplitsWellShaped L f) :
    (∀ x y y', ArrowRel S L i o f x y → ArrowRel S L i o f x y' → y = y') ↔
      FreshOutputsOneValue S L i o f :=
  ⟨freshOutputsOneValue_of_functional O, functional_of_freshOutputsOneValue hcti hcto hf hfs⟩

end Criterion

/-! ## The copy law iff the criterion -/

/-- **The copy law holds iff every fresh output variable has a one-value sort** (generated; ledger
G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU; DT/GC record 7236434619 §1; DT report §0,
ll. 59–61): with principal unifiers, for a non-empty R_c-shaped `f : A → B` between generated types,
every execution of `δ_B ∘ f` is `≃_c` to every execution of `(f ⅋ f) ∘ δ_A`, at `copyLaw`'s
location and relocations, iff `f`'s fresh output variables have one-value sorts: `copyLaw_holds`'
copy clause, with the criterion (`arrowRel_functional_iff`). -/
theorem copyLaw_iff_freshOutputsOneValue (hMGU : HMGU)
    {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    {A B : CaseSort genSignature.Base} (hA : κ a = some A) (hB : κ b = some B)
    {f : RawConstellation signature} (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, (f k).isSome) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)) (parTwice ρ₀ ρ₁ f) E₂ →
        EquivC ((Location.single (rootSite 0) A).union
          ((Location.single (leafSite 3 .left) B).union
            (Location.single (leafSite 3 .right) B))) E₁ E₂) ↔
      FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f := by
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped hA hB
  exact (copyLaw_holds hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o).1.trans
    (arrowRel_functional_iff SortOracle.gen hcti hcto (arrowShape_of_rcShaped hA hB hf) hf.splits)

end TranscendentalSyntax.MLL.CaseTyped
