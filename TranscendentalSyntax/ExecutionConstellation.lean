import TranscendentalSyntax.DiagramCodes
import TranscendentalSyntax.PresentationExecution

/-!
# The execution as a constellation

#135, gate 4. The ray-injective execution (`rayInjectiveExecution`, ES2022
Def 2.27 and thesis §49.42 on the ray-injective domain) is a family indexed by the
correct saturated classes, with entries up to α and reindexing
(`UnorderedAlphaStar`). ES2022 Lemma 3.17, Thm 3.18 and Def 5.1 use it as a
constellation, and #135 decided to give it one as a chosen presentation.

A family of raw stars becomes a raw constellation by placing each star at a
number (`RawConstellation.ofFamily`). The numbering must be injective for the
occurrences to be the family's indices (`RawConstellation.ofFamilyOccurrences`):
otherwise stars that share a number are lost. Two families numbered injectively
and related by a bijection of their indices and variants of their stars give
equivalent presentations (`RawConstellation.ofFamilyEquiv`, #155). The execution
is placed at the classes' codes (`DiagramCodes`), with a chosen raw star for each
entry (`rayInjectiveExecutionRaw`, `rayInjectiveExecutionConstellation`):
- its occurrences are exactly the correct saturated classes
  (`rayInjectiveExecutionRaw_occurrences`), so classes with equal entries are
  different occurrences, and thesis §52.3's multiplicity is kept;
- its star at each occurrence presents that class's entry
  (`rayInjectiveExecutionRaw_starAt`);
- **any other numbering of the classes, and any other raw stars for the entries,
  give an equivalent presentation**
  (`rayInjectiveExecutionRaw_presentationEquivalent_of`);
- **equivalent presentations of the input give equivalent presentations of the
  execution** (`rayInjectiveExecutionConstellation_presentationEquivalent`), by
  gate 3; in particular two raw presentations of one constellation do
  (`rayInjectiveExecutionConstellation_presentationEquivalent_of_eq`).

A class can be presented on the raw constellation itself, by a chosen
representative renamed onto it (`RayInjectiveCorrectSaturatedDiagram.onRaw`, with
its class, ray-injectivity, correctness and saturation; from #189).

So the execution as a constellation is defined up to the equivalence of gate 1,
and does not depend on the choices made to build it. Not here: composition
(Lemma 3.17, Thm 3.18, Def 3.15), which is gate 5.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- A variant, as data. -/
noncomputable def RawStar.Variant.toVariantMap {a b : RawStar σ} (h : a.Variant b) :
    a.VariantMap b :=
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h)⟩

/-- A chosen raw star presenting a star up to α and reindexing. -/
noncomputable def UnorderedAlphaStar.rep (s : UnorderedAlphaStar σ) : RawStar σ :=
  Classical.choose (Quotient.exists_rep s)

theorem UnorderedAlphaStar.rep_spec (s : UnorderedAlphaStar σ) :
    (Quotient.mk _ s.rep : UnorderedAlphaStar σ) = s :=
  Classical.choose_spec (Quotient.exists_rep s)

/-! ## A family of stars as a constellation -/

section Family

variable {ι κ : Type}

open Classical in
/-- A **family of raw stars placed in a constellation**: the star of `i` at the
number `code i`, and no star elsewhere. Only an injective numbering keeps the
family: if two indices share a number, the star of one of them is chosen there
and the others are lost. So the occurrences and the equivalences below assume
`Function.Injective code`. -/
noncomputable def RawConstellation.ofFamily (code : ι → Nat) (star : ι → RawStar σ) :
    RawConstellation σ :=
  fun k => if h : ∃ i, code i = k then some (star (Classical.choose h)) else none

private theorem ofFamily_exists {code : ι → Nat} {star : ι → RawStar σ} {k : Nat}
    (h : (RawConstellation.ofFamily code star k).isSome) : ∃ i, code i = k := by
  by_cases hex : ∃ i, code i = k
  · exact hex
  · simp [RawConstellation.ofFamily, hex] at h

/-- The index placed at an occurrence. -/
noncomputable def RawConstellation.ofFamilyIndex {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) : ι :=
  Classical.choose (ofFamily_exists o.property)

theorem RawConstellation.ofFamilyIndex_code {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) :
    code (RawConstellation.ofFamilyIndex o) = o.val :=
  Classical.choose_spec (ofFamily_exists o.property)

private theorem ofFamily_eq {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) :
    RawConstellation.ofFamily code star o.val = some (star (RawConstellation.ofFamilyIndex o)) := by
  unfold RawConstellation.ofFamily
  rw [dite_eq_left (ofFamily_exists o.property)]
  rfl

/-- The star at an occurrence is the star of its index. -/
theorem RawConstellation.ofFamily_starAt {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) :
    (RawConstellation.ofFamily code star).starAt o = star (RawConstellation.ofFamilyIndex o) :=
  Option.get_of_eq_some _ (ofFamily_eq o)

private theorem ofFamily_isSome {code : ι → Nat} {star : ι → RawStar σ} (i : ι) :
    (RawConstellation.ofFamily code star (code i)).isSome := by
  unfold RawConstellation.ofFamily
  rw [dite_eq_left ⟨i, rfl⟩]
  rfl

/-- **The occurrences are the indices**, when the numbering is injective. -/
noncomputable def RawConstellation.ofFamilyOccurrences {code : ι → Nat}
    (hc : Function.Injective code) (star : ι → RawStar σ) :
    IndexBijection (RawConstellation.ofFamily code star).Occurrence ι where
  forward := RawConstellation.ofFamilyIndex
  backward i := ⟨code i, ofFamily_isSome i⟩
  leftInv o := Subtype.ext (RawConstellation.ofFamilyIndex_code o)
  rightInv i := hc (RawConstellation.ofFamilyIndex_code ⟨code i, ofFamily_isSome i⟩)

/-- **Families related by a bijection of their indices and variants of their
stars give equivalent presentations.** -/
noncomputable def RawConstellation.ofFamilyEquiv {code : ι → Nat} {code' : κ → Nat}
    (hc : Function.Injective code) (hc' : Function.Injective code')
    {star : ι → RawStar σ} {star' : κ → RawStar σ} (b : IndexBijection ι κ)
    (hv : ∀ i, (star i).Variant (star' (b.forward i))) :
    (RawConstellation.ofFamily code star).PresentationEquiv (RawConstellation.ofFamily code' star') where
  occurrence := ((RawConstellation.ofFamilyOccurrences hc star).trans b).trans
    (RawConstellation.ofFamilyOccurrences hc' star').symm
  star o := (RawStar.VariantMap.ofEq (RawConstellation.ofFamily_starAt o)).trans
    ((hv _).toVariantMap.trans (RawStar.VariantMap.ofEq
      ((RawConstellation.ofFamily_starAt _).trans (congrArg star'
        ((RawConstellation.ofFamilyOccurrences hc' star').rightInv _))).symm))

end Family

/-! ## Classes on the raw constellation -/

section OnRaw

variable {R : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A class, presented on the raw constellation**: a chosen representative,
renamed onto it. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.onRaw
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) : PresentedDiagram R S :=
  D.val.val.rep.onRaw

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_class
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    sourceDiagramOf (presentedDiagramOver D.onRaw) = D.val.val :=
  (DiagramOver.onRaw_class _).trans (SourceDiagram.rep_class _)

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_rayInjective
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    DiagramRayInjective (presentedDiagramOver D.onRaw) := by
  have h := D.val.property
  rw [← D.onRaw_class] at h
  exact h

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_correct
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    (presentedDiagramOver D.onRaw).correct2022 := by
  have h := D.property.2
  rw [← D.onRaw_class] at h
  exact h

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_saturated
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D.onRaw),
      D.onRaw_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw R) S) := by
  have h := D.property.1
  rwa [show D.val = ⟨sourceDiagramOf (presentedDiagramOver D.onRaw), D.onRaw_rayInjective⟩ from
    Subtype.ext D.onRaw_class.symm] at h

end OnRaw

/-! ## The execution -/

section Execution

variable {A : Bool → Nat → Prop} {Φ Φ' : RawConstellation σ}

/-- Different correct saturated classes have different codes. -/
theorem RayInjectiveCorrectSaturatedDiagram.natCode_injective :
    Function.Injective fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A =>
      d.val.val.natCode :=
  fun _ _ h => Subtype.ext (Subtype.ext (SourceDiagram.natCode_injective h))

/-- The **ray-injective execution as a raw constellation**: the entry of each
correct saturated class, as a chosen raw star, at the number coding the class. -/
noncomputable def rayInjectiveExecutionRaw
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : RawConstellation σ :=
  RawConstellation.ofFamily
    (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A => d.val.val.natCode)
    fun d => (rayInjectiveExecution hMGU d).rep

/-- The **ray-injective execution as a constellation.** -/
noncomputable def rayInjectiveExecutionConstellation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Constellation σ :=
  quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ A)

/-- **Its occurrences are the correct saturated classes**: classes with equal
entries are different occurrences. -/
noncomputable def rayInjectiveExecutionRaw_occurrences
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    IndexBijection (rayInjectiveExecutionRaw hMGU Φ A).Occurrence
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :=
  RawConstellation.ofFamilyOccurrences RayInjectiveCorrectSaturatedDiagram.natCode_injective _

/-- **Its star at an occurrence presents the entry of that class.** -/
theorem rayInjectiveExecutionRaw_starAt
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (o : (rayInjectiveExecutionRaw hMGU Φ A).Occurrence) :
    (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φ A).starAt o) : UnorderedAlphaStar σ) =
      rayInjectiveExecution hMGU ((rayInjectiveExecutionRaw_occurrences hMGU).forward o) :=
  (congrArg (Quotient.mk _) (RawConstellation.ofFamily_starAt
    (code := fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A => d.val.val.natCode)
    (star := fun d => (rayInjectiveExecution hMGU d).rep) o)).trans
    (UnorderedAlphaStar.rep_spec _)

/-- **Any other placement gives an equivalent presentation**: any injective
numbering of the classes, and any raw stars presenting their entries. -/
theorem rayInjectiveExecutionRaw_presentationEquivalent_of
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {code : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A → Nat}
    (hc : Function.Injective code)
    {star : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A → RawStar σ}
    (hs : ∀ d, (Quotient.mk _ (star d) : UnorderedAlphaStar σ) = rayInjectiveExecution hMGU d) :
    (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquivalent
      (RawConstellation.ofFamily code star) :=
  ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective hc
    (IndexBijection.identity _)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans (hs d).symm)⟩

/-- **Equivalent presentations of the input give equivalent presentations of the
execution**: the classes correspond, and corresponding entries are equal
(`rayInjectiveExecution_transport`). -/
theorem rayInjectiveExecutionRaw_presentationEquiv
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU Φ' A) :=
  ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.transportBijection e)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((rayInjectiveExecution_transport hMGU e d).symm.trans (UnorderedAlphaStar.rep_spec _).symm))⟩

theorem rayInjectiveExecutionConstellation_presentationEquivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    (rayInjectiveExecutionConstellation hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionConstellation hMGU Φ' A) :=
  ⟨_, _, rfl, rfl, rayInjectiveExecutionRaw_presentationEquiv hMGU e⟩

/-- **Two raw presentations of one constellation give equivalent executions.** -/
theorem rayInjectiveExecutionConstellation_presentationEquivalent_of_eq
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h : quotientOfRaw Φ = quotientOfRaw Φ') :
    (rayInjectiveExecutionConstellation hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionConstellation hMGU Φ' A) :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq h
  rayInjectiveExecutionConstellation_presentationEquivalent hMGU e

end Execution

end TranscendentalSyntax.SourceStellar
