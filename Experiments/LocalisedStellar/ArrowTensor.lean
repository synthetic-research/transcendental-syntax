import Experiments.LocalisedStellar.ArrowOperad
import Experiments.LocalisedStellar.EtaExpandedCut

/-!
# The localised stellar model: the tensor and the par as a tensor and a cotensor of arrows

For the admissible arrows, `C ⊗ D` is a tensor of `C` and `D`, and `C ⅋ D` a cotensor, in the sense
of Shulman's Definition 2.9 read entries-only (`IsTensor`, `IsCotensor`,
`LocalisedStellar.CyclicOperadLaws`), in the localised stellar model ((V0) in #58, C3), under the
library's assumption on unification (`hMGU`). For all arrows the tensor's wires are not a tensor's
arrow. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *The par rule for arrows* (`isArrow_par_iff`, `isAdmissibleArrow_par_iff`): the arrows over the
  premises of a par, at its children, are the arrows over the par, the same constellations, and
  likewise the admissible ones.
- *The tensor's wires* (`tensorWires`, the canonical identity of `C ⊗ D`), read over `C^⊥, D^⊥` at
  the children of `x` by the par rule, are an admissible arrow (`tensorWires_isAdmissibleArrow`).
  Composed with an arrow over `(C ⊗ D)^⊥, Λ` that is admissible at `(C ⊗ D)^⊥`, they give the arrow
  with that entry relocated, up to presentation (`tensorWires_comp`, by the unit law). So the
  composition is injective on these arrows, up to the sites of plain rays
  (`tensorWires_comp_injective`), and onto the arrows over `C^⊥, D^⊥, Λ` admissible at `C^⊥` and
  `D^⊥` (`tensorWires_comp_surjective`); at the other entries the composite is admissible exactly
  when the arrow is (`tensorWires_comp_admissibleAt_iff`). Nothing is asked at `Λ`.
- *The tensor and the cotensor* (`tensorWires_isTensor`, `tensorArrow_isTensor`,
  `tensorArrow_isCotensor`), at any apart addresses:
  ```lean
  theorem tensorArrow_isTensor
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {C D : Formula} {a b p : SequentVertex}
      (hap : PlacedApart [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
      IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) a b p (tensorArrow C D a b p)
  ```
  The arrow `tensorArrow` is the disjoint union of the canonical identities of `C` and `D`, an
  operation that executes nothing; the bijection it gives is by composition, and its proofs use
  `hMGU`.
- *The tensor's wires on all arrows* (`tensorWires_not_isTensor`): they are not a tensor's arrow
  there. The composite of every arrow is admissible at `C^⊥` and `D^⊥`
  (`tensorWires_comp_admissible`): the composition completes these entries, and it is the relocated
  arrow exactly when the arrow is admissible at `(C ⊗ D)^⊥` (`tensorWires_comp_iff`). Every arrow
  has the composite of one that is admissible there (`tensorWires_comp_completion`). With the star
  with an inert ray, an arrow over `Xᵢ, Xⱼ^⊥` that is not admissible at `Xⱼ^⊥`
  (`inertStar_isArrow`), the composition with the wires is not surjective
  (`inertStar_not_composite`) and not injective (`exists_same_composite`).

**What it does not say.** On all arrows only the tensor's wires are excluded: whether another arrow
makes `C ⊗ D` a tensor of `C` and `D` there is not claimed either way. No units of the tensor, which
this MLL does not have, and no coherence laws (pentagon, hexagon), which by hand follow from the
universal property. The bijection is for the admissible arrows only, in arbitrary contexts `Λ`; it
is not `tensorCut_equivalent_union` (`LocalisedStellar.EtaExpandedCut`), which compares the
η-expanded cut of two separate premises, each with its own context, with their union. Admissibility
is a condition on the signs of rays, not provability. The interchange of the tensor with
composition, and the tensor of morphisms at the roots, are not used and not stated. The composition
is the wired cut, whose cuts freeze what the saturated classes leave; freezing is the model's
operation, not ES2022's. The closest precedent is Girard's explicit forms (Transcendental syntax I,
revised 2016, §2.4), which replace residual colours by uncoloured duplicates: there for the residues
of all correct diagrams, with one duplicate for each colour, here only for what the saturated
classes leave, with the site kept and the sign dropped. With them Girard states the Church–Rosser
property for several cuts and anticipates the compositionality of cut (§4.2). The model realises
that programme locally: it is neither the explicit-form construction nor ES2022's semantics, and it
is not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous category of
conducts and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7136793672). From three facts only: the par rule, which retypes the
canonical identity of `C ⊗ D` over `C^⊥, D^⊥` (`isAdmissibleArrow_par_iff`); the unit law (U2)
(`identity_comp`, `LocalisedStellar.UnitLaws`), which makes the composition a relocation on the
arrows admissible at the cut entry; and relocations, which move the tensor's wires to any apart
addresses (`IsTensor.rename`) and back. Admissibility of every entry that survives the composition
comes from the admissibility of composites (`admissibleAt_wiredCut_left`, `_right`). The cut of a
tensor with a par (`LocalisedStellar.TensorParStep`) is not used.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ArrowOperad`, `LocalisedStellar.EtaExpandedCut` and `LocalisedStellar.UnitLaws`,
through their theorems.

**Changes from the research proofs.** The probe's `admissibleAt_par_iff` is
`admissibleAt_children_iff` (`LocalisedStellar.Admissibility`), and its address bookkeeping
(`tensorWires_apart`, `tensorWires_apart_children`, `apart_of_tensorWires_children`,
`placedApart_children_iff`) comes from the main library's `PlacedApart.children`,
`placedApart_of_children` (`LocalisedStellar.Placements`) and `placedApart_of_addresses`. Its
`relocate_back` and `exists_moves` are the library's `MovesPlacement.relocate_self` and
`exists_movesPlacement`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The tensor of the definable arrows. Statements of the research probes
`Probe/PolycategoryTensor.lean` (its model sections) and `Probe/PolycategoryExamples.lean`, of
branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Arrows over the two premises of a par -/

section Connectives

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w : SequentVertex} {Γ : Placement} {Φ : RawConstellation signature}

include hMGU in
/-- **The arrows over the premises of a par, at its children, are the arrows over the par**: the
same constellations, by the par rule. -/
theorem isArrow_par_iff : IsArrow ((C, child w .left) :: (D, child w .right) :: Γ) Φ ↔
    IsArrow ((.par C D, w) :: Γ) Φ := by
  constructor
  · rintro ⟨hap, hm⟩
    have hap' : PlacedApart ((.par C D, w) :: Γ) := placedApart_of_children hap
    exact ⟨hap', by rw [← placed_par_cons hMGU hap']; exact hm⟩
  · rintro ⟨hap, hm⟩
    exact ⟨hap.children, by rw [placed_par_cons hMGU hap]; exact hm⟩

include hMGU in
/-- **The admissible ones too.** -/
theorem isAdmissibleArrow_par_iff :
    IsAdmissibleArrow ((C, child w .left) :: (D, child w .right) :: Γ) Φ ↔
      IsAdmissibleArrow ((.par C D, w) :: Γ) Φ := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨(isArrow_par_iff hMGU).mp ha, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (admissibleAt_children_iff (.inl rfl)).mpr ⟨h _ List.mem_cons_self,
        h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  · rintro ⟨ha, h⟩
    have hp := (admissibleAt_children_iff (.inl rfl)).mp (h _ List.mem_cons_self)
    refine ⟨(isArrow_par_iff hMGU).mpr ha, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp.1
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hp.2
      · exact h c (List.mem_cons_of_mem _ hc)

end Connectives

/-! ## The composition with the tensor's wires -/

section Tensor

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {x t v : SequentVertex} {Λ : Placement} {h h' k : RawConstellation signature}
  {ρ : SiteRelocation}

include hMGU in
/-- **The arrow of the tensor**: the tensor's wires, which are the canonical identity of `C ⊗ D`,
with its dual end read over two formulas, by the par rule. It is admissible. -/
theorem tensorWires_isAdmissibleArrow (hap : Apart (Below x) (Below t)) :
    IsAdmissibleArrow [(.tensor C D, t), (C.dual, child x .left), (D.dual, child x .right)]
      (tensorWires C D x t) := by
  have e : IsAdmissibleArrow ((.par C.dual D.dual, x) :: [(.tensor C D, t)])
      (tensorWires C D x t) := etaWires_isAdmissibleArrow (.tensor C D) hap
  refine ((isAdmissibleArrow_par_iff hMGU).mpr e).perm ?_
  exact List.perm_append_comm (l₁ := [(C.dual, child x .left), (D.dual, child x .right)])
    (l₂ := [(.tensor C D, t)])

/-- **The composition with the tensor's wires is the relocation**, up to presentation: for an arrow
`h` over `(C ⊗ D)^⊥, Λ` that is admissible at `(C ⊗ D)^⊥`, the composite is `h`, with that entry
relocated to `x`. Nothing is asked at `Λ`. By (U2): the wires are a canonical identity. -/
theorem tensorWires_comp (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hA : AdmissibleAt (Formula.tensor C D).dual v h)
    (hρ : MovesPlacement ρ (((Formula.tensor C D).dual, v) :: Λ)
      (((Formula.tensor C D).dual, x) :: Λ)) :
    (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h).PresentationEquivalent
      (ρ.relocate h) := by
  have e := identity_comp hMGU (A := (Formula.tensor C D).dual) (x := t) (y := x) (w := v)
    (placedApart_of_addresses hap) hh hA hρ
  rw [← etaWires_dual (.tensor C D) x t, Formula.dual_dual] at e
  exact e

/-- **The composite with the tensor's wires is an arrow over `C^⊥, D^⊥, Λ`**, for every arrow. -/
theorem tensorWires_comp_isArrow (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) :
    IsArrow ((C.dual, child x .left) :: (D.dual, child x .right) :: Λ)
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) := by
  have hc : PlacedApart ((C.dual, child x .left) :: (D.dual, child x .right) ::
      (.tensor C D, t) :: (.tensor C D, v) :: Λ) :=
    (placedApart_of_addresses hap : PlacedApart ((.tensor C D, x) :: (.tensor C D, t) ::
      (.tensor C D, v) :: Λ)).children
  have hxt : Apart (Below x) (Below t) := fun ℓ h₁ h₂ =>
    hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self) ℓ h₂ h₁
  exact IsArrow.comp hMGU (Γ := [(C.dual, child x .left), (D.dual, child x .right)])
    (placedApart_of_addresses hc) (tensorWires_isAdmissibleArrow hMGU hxt).arrow hh

/-- **It is admissible at `C^⊥` and at `D^⊥`, for every arrow `h`**, admissible or not: the
composition with the tensor's wires completes these entries. -/
theorem tensorWires_comp_admissible (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) :
    AdmissibleAt C.dual (child x .left)
        (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) ∧
      AdmissibleAt D.dual (child x .right)
        (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) := by
  have hxt : Apart (Below x) (Below t) := fun ℓ h₁ h₂ =>
    hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self) ℓ h₂ h₁
  have T := tensorWires_isAdmissibleArrow (C := C) (D := D) hMGU hxt
  have hc : PlacedApart ((C.dual, child x .left) :: (D.dual, child x .right) ::
      (.tensor C D, t) :: (.tensor C D, v) :: Λ) :=
    (placedApart_of_addresses hap : PlacedApart ((.tensor C D, x) :: (.tensor C D, t) ::
      (.tensor C D, v) :: Λ)).children
  have key : ∀ c ∈ [(C.dual, child x .left), (D.dual, child x .right)],
      AdmissibleAt c.1 c.2 (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) :=
    fun c hc' => (admissibleAt_wiredCut_left hMGU (placedApart_of_addresses hc) T.arrow.mem
      hh.mem hc').mpr (T.admissible c (List.mem_cons_of_mem _ hc'))
  exact ⟨key _ List.mem_cons_self, key _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **At the other entries it is admissible exactly when `h` is.** -/
theorem tensorWires_comp_admissibleAt_iff (hap : PlacedApart ((.tensor C D, t) ::
      (.tensor C D, v) :: (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) {c : Formula × SequentVertex}
    (hc : c ∈ Λ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) ↔
      AdmissibleAt c.1 c.2 h := by
  have hxt : Apart (Below x) (Below t) := fun ℓ h₁ h₂ =>
    hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self) ℓ h₂ h₁
  have T := tensorWires_isAdmissibleArrow (C := C) (D := D) hMGU hxt
  have h₀ : PlacedApart ((C.dual, child x .left) :: (D.dual, child x .right) ::
      (.tensor C D, t) :: (.tensor C D, v) :: Λ) :=
    (placedApart_of_addresses hap : PlacedApart ((.tensor C D, x) :: (.tensor C D, t) ::
      (.tensor C D, v) :: Λ)).children
  exact admissibleAt_wiredCut_right hMGU (placedApart_of_addresses h₀) T.arrow.mem hh.mem hc

/-- **The exact domain**: for an arrow `h` over `(C ⊗ D)^⊥, Λ`, the composite with the tensor's
wires is the relocated arrow, up to the sites of plain rays, if and only if `h` is admissible at
`(C ⊗ D)^⊥`. -/
theorem tensorWires_comp_iff (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hρ : MovesPlacement ρ (((Formula.tensor C D).dual, v) :: Λ)
      (((Formula.tensor C D).dual, x) :: Λ)) :
    PlainSiteEquivalent (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h)
        (ρ.relocate h) ↔ AdmissibleAt (Formula.tensor C D).dual v h := by
  refine ⟨fun e => ?_, fun hA => PlainSiteEquivalent.of_equivalent
    (tensorWires_comp hMGU hap hh hA hρ)⟩
  have h₁ : AdmissibleAt (Formula.par C.dual D.dual) x
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) :=
    (admissibleAt_children_iff (.inl rfl)).mpr (tensorWires_comp_admissible hMGU hap hh)
  exact (admissibleAt_relocate hh.mem.1.2 hρ.head).mp ((admissibleAt_plainSite e).mp h₁)

/-- **The relocations of `(C ⊗ D)^⊥` from `v` to `x` and back**, with `Λ` kept. -/
theorem tensorWires_moves (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ)) (E : Formula) :
    ∃ ρ σ : SiteRelocation, MovesPlacement ρ ((E, v) :: Λ) ((E, x) :: Λ) ∧
      MovesPlacement σ ((E, x) :: Λ) ((E, v) :: Λ) := by
  have h₁ : PlacedApart ((E, v) :: Λ) := placedApart_of_addresses hap
  have h₂ : PlacedApart ((E, x) :: Λ) := placedApart_of_addresses hap
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := (E, v) :: Λ) (Θ' := (E, x) :: Λ) rfl h₁ h₂ []
    fun _ _ _ hc => absurd hc List.not_mem_nil
  obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := (E, x) :: Λ) (Θ' := (E, v) :: Λ) rfl h₂ h₁ []
    fun _ _ _ hc => absurd hc List.not_mem_nil
  exact ⟨ρ, σ, hρ, hσ⟩

/-- **Injective**, on the arrows over `(C ⊗ D)^⊥, Λ` that are admissible at `(C ⊗ D)^⊥`, up to the
sites of plain rays. -/
theorem tensorWires_comp_injective (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hA : AdmissibleAt (Formula.tensor C D).dual v h)
    (hh' : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h')
    (hA' : AdmissibleAt (Formula.tensor C D).dual v h')
    (e : PlainSiteEquivalent (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h)
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h')) :
    PlainSiteEquivalent h h' := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := tensorWires_moves hap (Formula.tensor C D).dual
  have e₁ := PlainSiteEquivalent.of_equivalent (tensorWires_comp hMGU hap hh hA hρ)
  have e₂ := PlainSiteEquivalent.of_equivalent (tensorWires_comp hMGU hap hh' hA' hρ)
  have e₃ := ((e₁.symm.trans e).trans e₂).relocate σ
  rwa [SiteRelocation.relocate_comp, SiteRelocation.relocate_comp,
    (hρ.comp hσ).relocate_self hh.mem.1.2, (hρ.comp hσ).relocate_self hh'.mem.1.2] at e₃

/-- **Surjective**, onto the arrows over `C^⊥, D^⊥, Λ` that are admissible at `C^⊥` and at `D^⊥`:
each is the composite of an arrow that is admissible at `(C ⊗ D)^⊥`, its relocation, up to
presentation. -/
theorem tensorWires_comp_surjective (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hk : IsArrow ((C.dual, child x .left) :: (D.dual, child x .right) :: Λ) k)
    (hC : AdmissibleAt C.dual (child x .left) k) (hD : AdmissibleAt D.dual (child x .right) k) :
    ∃ h, IsArrow (((Formula.tensor C D).dual, v) :: Λ) h ∧
      AdmissibleAt (Formula.tensor C D).dual v h ∧
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h).PresentationEquivalent k := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := tensorWires_moves hap (Formula.tensor C D).dual
  have hk' : IsArrow (((Formula.tensor C D).dual, x) :: Λ) k := (isArrow_par_iff hMGU).mp hk
  have hA : AdmissibleAt (Formula.tensor C D).dual x k :=
    (admissibleAt_children_iff (.inl rfl)).mpr ⟨hC, hD⟩
  have hA' : AdmissibleAt (Formula.tensor C D).dual v (σ.relocate k) :=
    (admissibleAt_relocate hk'.mem.1.2 hσ.head).mpr hA
  have e := tensorWires_comp hMGU hap (hk'.relocate hσ) hA' hρ
  rw [SiteRelocation.relocate_comp, (hσ.comp hρ).relocate_self hk'.mem.1.2] at e
  exact ⟨_, hk'.relocate hσ, hA', e⟩

/-- **Every arrow has the composite of one that is admissible at the entry**: for every arrow `h`
over `(C ⊗ D)^⊥, Λ` there is one that is admissible at `(C ⊗ D)^⊥`, with the same composite with the
tensor's wires, up to presentation. It is unique up to the sites of plain rays
(`tensorWires_comp_injective`). So on all arrows the composition is not injective, as soon as some
arrow is not admissible at that entry. -/
theorem tensorWires_comp_completion (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) :
    ∃ h', IsArrow (((Formula.tensor C D).dual, v) :: Λ) h' ∧
      AdmissibleAt (Formula.tensor C D).dual v h' ∧
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h').PresentationEquivalent
        (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) := by
  have hA := tensorWires_comp_admissible hMGU hap hh
  exact tensorWires_comp_surjective hMGU hap (tensorWires_comp_isArrow hMGU hap hh) hA.1 hA.2

end Tensor

/-! ## The tensor and the cotensor of the admissible arrows -/

section Representable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {x t : SequentVertex}

/-- **`C ⊗ D` is a tensor of `C` and `D`**, for the admissible arrows: the arrow is the tensor's
wires, at the children of `x`. -/
theorem tensorWires_isTensor (hxt : Apart (Below x) (Below t)) :
    IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) (child x .left) (child x .right) t
      (tensorWires C D x t) where
  over := tensorWires_isAdmissibleArrow hMGU hxt
  injective := by
    intro v Λ h h' hap hh hh' e
    have hap' : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) :: (.tensor C D, x) :: Λ) :=
      placedApart_of_addresses (placedApart_of_children (E := .tensor C D)
        (placedApart_of_addresses hap : PlacedApart ((C.dual, child x .left) ::
          (D.dual, child x .right) :: (Formula.tensor C D, t) :: (Formula.tensor C D, v) :: Λ)))
    exact tensorWires_comp_injective hMGU hap' hh.arrow (hh.admissible _ List.mem_cons_self)
      hh'.arrow (hh'.admissible _ List.mem_cons_self) e
  surjective := by
    intro v Λ k hap hk
    have hap' : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) :: (.tensor C D, x) :: Λ) :=
      placedApart_of_addresses (placedApart_of_children (E := .tensor C D)
        (placedApart_of_addresses hap : PlacedApart ((C.dual, child x .left) ::
          (D.dual, child x .right) :: (Formula.tensor C D, t) :: (Formula.tensor C D, v) :: Λ)))
    obtain ⟨h, hh, hA, e⟩ := tensorWires_comp_surjective hMGU hap' hk.arrow
      (hk.admissible _ List.mem_cons_self)
      (hk.admissible _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have e' := PlainSiteEquivalent.of_equivalent e
    refine ⟨h, ⟨hh, fun c hc => ?_⟩, e'⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hA
    · exact (tensorWires_comp_admissibleAt_iff hMGU hap' hh hc).mp ((admissibleAt_plainSite e').mpr
        (hk.admissible _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))))

/-- **The arrow of the tensor**, at any addresses: the canonical identity of `C`, from `C^⊥` at `a`
to the left child of `p`, beside that of `D`, from `D^⊥` at `b` to the right child of `p`. -/
noncomputable def tensorArrow (C D : Formula) (a b p : SequentVertex) :
    RawConstellation signature :=
  (etaWires C.dual a (child p .left)).disjointUnion (etaWires D.dual b (child p .right))

/-- **`C ⊗ D` is a tensor of `C` and `D`**, for the admissible arrows, at any apart addresses: the
tensor's wires at the children of a fresh address, relocated. -/
theorem tensorArrow_isTensor {a b p : SequentVertex}
    (hap : PlacedApart [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
    IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) a b p
      (tensorArrow C D a b p) := by
  -- the wires at the children of a fresh address
  have hxp : Apart (Below ((p.1 + 1, []) : SequentVertex)) (Below p) :=
    apart_of_index (Nat.succ_ne_self p.1)
  have T := tensorWires_isTensor (C := C) (D := D) hMGU hxp
  have hap₀ := T.over.arrow.apart
  -- relocated
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := [(.tensor C D, p),
    (C.dual, child (p.1 + 1, []) .left), (D.dual, child (p.1 + 1, []) .right)])
    (Θ' := [(.tensor C D, p), (C.dual, a), (D.dual, b)]) rfl hap₀ hap []
    fun _ _ _ hc => absurd hc List.not_mem_nil
  have T' := IsTensor.rename (isAdmissibleArrow_closed hMGU).laws T
    ((arrowData_moves hMGU).mpr hρ)
  refine IsTensor.congr (isAdmissibleArrow_closed hMGU).laws ?_ T'
  -- the relocated wires
  have e := (PlainSiteEquivalent.of_equivalent
    (tensorWires_equivalent C D (p.1 + 1, []) p)).relocate ρ
  rw [SiteRelocation.relocate_disjointUnion,
    relocate_etaWires C.dual hρ.tail.head (hρ.head.child .left),
    relocate_etaWires D.dual hρ.tail.tail.head (hρ.head.child .right)] at e
  exact e

/-- **`C ⅋ D` is a cotensor of `C` and `D`**, for the admissible arrows, at any apart addresses: the
arrow is the canonical identity of `C`, from `C` at `a` to the left child of `p`, where `(C ⅋ D)^⊥`
is, beside that of `D`. -/
theorem tensorArrow_isCotensor {a b p : SequentVertex}
    (hap : PlacedApart [((Formula.par C D).dual, p), (C, a), (D, b)]) :
    IsCotensor (arrowData hMGU IsAdmissibleArrow) C D (.par C D) a b p
      (tensorArrow C.dual D.dual a b p) :=
  (isCotensor_iff (isAdmissibleArrow_closed hMGU).laws).mpr
    (tensorArrow_isTensor (C := C.dual) (D := D.dual) hMGU (placedApart_of_addresses hap))

end Representable

/-! ## The tensor's wires on all arrows -/

section Inert

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {x t v : SequentVertex} (i j : Nat)

/-- **The star with an inert ray is an arrow over `Xᵢ, Xⱼ^⊥`**, not admissible at `Xⱼ^⊥`. -/
theorem inertStar_isArrow (x : SequentVertex) :
    IsArrow [(.atom i, child x .left), (.negAtom j, child x .right)]
        (inertStar (child x .left) (child x .right) j) ∧
      ¬ AdmissibleAt (.negAtom j) (child x .right)
        (inertStar (child x .left) (child x .right) j) := by
  obtain ⟨h, hn⟩ := inertStar_isMorphism_at (u := child x .left) (v := child x .right) i j
    (apart_children x)
  exact ⟨isMorphism_iff_isArrow.mp h, hn⟩

/-- **It is not the composite of any arrow with the tensor's wires**, not even up to the sites of
plain rays. -/
theorem inertStar_not_composite {h : RawConstellation signature}
    (hap : PlacedApart [(.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v),
      (.tensor (.negAtom i) (.atom j), x)])
    (hh : IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h) :
    ¬ PlainSiteEquivalent
      (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
        (tensorWires (.negAtom i) (.atom j) x t) h)
      (inertStar (child x .left) (child x .right) j) := fun e =>
  (inertStar_isArrow i j x).2 ((admissibleAt_plainSite e).mp
    (tensorWires_comp_admissible hMGU hap hh).2)

/-- **Two arrows that are not equal, with the same composite with the tensor's wires**, up to
presentation. -/
theorem exists_same_composite
    (hap : PlacedApart [(.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v),
      (.tensor (.negAtom i) (.atom j), x)]) :
    ∃ h h', IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h ∧
      IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h' ∧
      (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
        (tensorWires (.negAtom i) (.atom j) x t) h').PresentationEquivalent
        (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
          (tensorWires (.negAtom i) (.atom j) x t) h) ∧
      ¬ PlainSiteEquivalent h h' := by
  -- the star, read over the par at `v`
  obtain ⟨hk, hn⟩ := inertStar_isArrow i j v
  have hh : IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)]
      (inertStar (child v .left) (child v .right) j) :=
    (isArrow_par_iff (C := .atom i) (D := .negAtom j) hMGU (Γ := [])).mp hk
  obtain ⟨h', hh', hA, e⟩ := tensorWires_comp_completion hMGU hap hh
  refine ⟨_, h', hh, hh', e, fun e' => hn ?_⟩
  have hA' : AdmissibleAt (Formula.par (.atom i) (.negAtom j)) v h' := hA
  exact (admissibleAt_plainSite e').mpr ((admissibleAt_children_iff (.inl rfl)).mp hA').2

/-- **So the tensor's wires are not a tensor's arrow for all arrows.** -/
theorem tensorWires_not_isTensor :
    ¬ IsTensor (arrowData hMGU IsArrow) (.negAtom i) (.atom j)
      (.tensor (.negAtom i) (.atom j)) (child x .left) (child x .right) t
      (tensorWires (.negAtom i) (.atom j) x t) := by
  intro T
  obtain ⟨v, Λ, hΛ, hap⟩ := IsTensor.exists_fresh_copy (arrow_laws hMGU) T []
  have hΛ' : Λ = [] := List.map_eq_nil_iff.mp hΛ
  subst hΛ'
  obtain ⟨h, hh, e⟩ := T.surjective hap (inertStar_isArrow i j x).1
  have hap' : PlacedApart [(.tensor (.negAtom i) (.atom j), t),
      (.tensor (.negAtom i) (.atom j), v), (.tensor (.negAtom i) (.atom j), x)] :=
    placedApart_of_addresses (placedApart_of_children (E := .tensor (.negAtom i) (.atom j))
      (placedApart_of_addresses hap : PlacedApart [((Formula.negAtom i).dual, child x .left),
        ((Formula.atom j).dual, child x .right), (Formula.tensor (.negAtom i) (.atom j), t),
        ((Formula.tensor (.negAtom i) (.atom j)).dual, v)]))
  exact inertStar_not_composite hMGU i j hap' hh e

end Inert

end TranscendentalSyntax.MLL.LocalisedStellar
