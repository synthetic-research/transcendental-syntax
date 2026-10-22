import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.PartialExecutionSets

/-!
# Partial execution with a second constellation that has no ray for `B`

ES2022 Lemma 3.17 states `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)` under Def
3.15's condition `Φ ⋒_{A∪B} Φ′ = ∅`, and thesis Lemma 64.9 under §64.7's condition
on shared rays. `PartialExecutionSets` (#191) proves the case `Φ′ = ∅` as sets of
entries, in #184's fragment under separation (H1) and normalisation (H2). This
module proves the case where no ray of `Φ′` has a colour in `B`
(`RawConstellation.NoSelectedRay`):
- **`Φ′` stays as it is.** Nothing links `Φ′` to `Φ` for `B`, and `Φ′` has no
  link of its own for `B` (`NoSelectedRay.noLinkAcross`,
  `NoSelectedRay.no_dependencyEdge`). So executing `Φ ⊎ Φ′` for `B` executes `Φ`
  and keeps `Φ′`, up to equivalence of presentations, multiplicities included
  (`rayInjectiveExecutionRaw_disjointUnion_noSelectedRay`, by `ExecutionUnion` and
  #179).
- **The hypotheses pass to the union.** Objectivity of `Φ` and `Φ′`, and
  separation and normalisation for `B` of `Φ`, give them for `Φ ⊎ Φ′`
  (`Objective.disjointUnion`, `Separated.disjointUnion`,
  `Normalising.disjointUnion`): the stars of `Φ′` have no ray for `B`, and each is
  a class on its own.
- **Lemma 3.17 with `Φ′`, as sets.** #191's theorems for `Φ ⊎ Φ′`, with equivalent
  presentations having the same entries, give `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` and
  `Ex_{A∪B}(Φ ⊎ Φ′)` the same set of entries
  (`rayInjectiveExecutionEntries_expansion_disjointUnion`), and
  `Ex_A(Ex_B(Φ) ⊎ Φ′)` too (`rayInjectiveExecutionEntries_stages_disjointUnion`).
- **The entries of a union** with no link across are those of its two sides
  (`rayInjectiveExecutionEntries_disjointUnion`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, in
#184's fragment (objective `Φ` and `Φ′`, disjoint selections closed under `op`),
with H1 and H2 for `B` on `Φ`. The equalities are of sets of α-classes of stars up
to reindexing, so they do not compare multiplicities; only the first stage,
`Ex_B(Φ ⊎ Φ′)` against `Ex_B(Φ) ⊎ Φ′`, is an equivalence with multiplicities.
Def 3.15's condition is not assumed: `NoSelectedRay`, a different sufficient
condition, takes its place, since with no ray of `Φ′` coloured in `B`, executing `Φ`
for `B` first takes nothing that `Φ′` could link to. Neither implies the other: `Φ′`
may share variables with `Φ` through links for `A`, or have rays for `B` that link
nowhere. Nor is `NoSelectedRay` necessary: the first stage only uses that nothing
links `Φ′` to `Φ` for `B` and that `Φ′` has no link of its own for `B`
(`rayInjectiveExecutionRaw_disjointUnion_unlinked`). Not here: `Φ′` with rays
coloured in `B` that link to `Φ`, the case Lemma 5.2 uses with `B` all colours,
where Def 3.15's condition is not enough (#194); that is (P2) on #135, still open.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## A constellation with no ray for `B` -/

section NoRay

variable {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **No ray of `Φ'` has a colour in `B`.** -/
def RawConstellation.NoSelectedRay (Φ' : RawConstellation σ) (B : Bool → Nat → Prop) : Prop :=
  ∀ {j : Nat} (s : IndexedRay Φ' j), ¬ HasSelectedColour B s.value

/-- **Then nothing links `Φ'` to `Φ` for `B`**: a link needs a selected colour at
both ends. -/
theorem RawConstellation.NoSelectedRay.noLinkAcross (h : Φ'.NoSelectedRay B) :
    Φ.NoLinkAcross Φ' B :=
  fun _ s => ⟨fun hd => h s hd.2.1, fun hd => h s hd.1⟩

/-- **And `Φ'` has no link for `B`.** -/
theorem RawConstellation.NoSelectedRay.no_dependencyEdge (h : Φ'.NoSelectedRay B) :
    DependencyEdge Φ' B → False :=
  fun d => h d.left d.dual.1

/-- A ray of the union, at an even index, is a ray of `Φ`. -/
private def rayLeft {k : Nat} (r : IndexedRay (Φ.disjointUnion Φ') k) (hk : k % 2 = 0) :
    IndexedRay Φ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_even Φ Φ' hk).symm

/-- And at an odd index, a ray of `Φ'`. -/
private def rayRight {k : Nat} (r : IndexedRay (Φ.disjointUnion Φ') k) (hk : k % 2 = 1) :
    IndexedRay Φ' (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_odd Φ Φ' hk).symm

/-- **The union of objective constellations is objective.** -/
theorem RawConstellation.Objective.disjointUnion (h : Φ.Objective) (h' : Φ'.Objective) :
    (Φ.disjointUnion Φ').Objective := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact h (rayLeft r hk)
  · exact h' (rayRight r hk)

/-- **Separation passes to the union** when `Φ'` has no ray for `B`: its stars have
no ray for `B` to share a variable with. -/
theorem RawConstellation.Separated.disjointUnion (h : Φ.Separated A B) (h' : Φ'.NoSelectedRay B) :
    (Φ.disjointUnion Φ').Separated A B := by
  intro k r s x hA hB hr
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact h (rayLeft r hk) (rayLeft s hk) x hA hB hr
  · exact (h' (rayRight s hk) hB).elim

/-- **And so does normalisation for `B`**: a star of `Φ` lies in a class of `Φ`,
moved to the union (`RayInjectiveCorrectSaturatedDiagram.inl`), and a star of `Φ'`
is a class on its own (#179). -/
theorem RawConstellation.Normalising.disjointUnion (h : Φ.Normalising B) (h' : Φ'.NoSelectedRay B) :
    (Φ.disjointUnion Φ').Normalising B := by
  intro o
  rcases Nat.mod_two_eq_zero_or_one o.val with hk | hk
  · have ho : (Φ (o.val / 2)).isSome := by
      have := o.property
      rwa [RawConstellation.disjointUnion_of_even Φ Φ' hk] at this
    obtain ⟨d, δ, hδ, v, hv⟩ := h ⟨o.val / 2, ho⟩
    obtain ⟨i⟩ := Quotient.exact (hδ.trans d.onRaw_class.symm)
    refine ⟨RayInjectiveCorrectSaturatedDiagram.inl Φ' h'.noLinkAcross d,
      presentedDiagramOver (d.onRaw.inl Φ'), rfl, i.vertex.forward v, ?_⟩
    change 2 * d.onRaw.presentation.map.vertex (i.vertex.forward v) = o.val
    have hl : δ.diagram.presentation.map.vertex v =
        d.onRaw.presentation.map.vertex (i.vertex.forward v) := i.starLabel v
    change δ.diagram.presentation.map.vertex v = o.val / 2 at hv
    omega
  · have ho : (Φ' (o.val / 2)).isSome := by
      have := o.property
      rwa [RawConstellation.disjointUnion_of_odd Φ Φ' hk] at this
    let o' : Φ'.Occurrence := ⟨o.val / 2, ho⟩
    refine ⟨RayInjectiveCorrectSaturatedDiagram.inr Φ h'.noLinkAcross
        (RayInjectiveCorrectSaturatedDiagram.single h'.no_dependencyEdge o'),
      presentedDiagramOver ((PresentedDiagram.single B o').inr Φ),
      (RayInjectiveCorrectSaturatedDiagram.inr_class h'.noLinkAcross _ _ rfl).symm,
      ⟨0, Nat.zero_lt_one⟩, ?_⟩
    change 2 * (o.val / 2) + 1 = o.val
    omega

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Executing `Φ ⊎ Φ'` for `B` executes `Φ` and keeps `Φ'`**, when `Φ'` has no ray
for `B`: up to equivalence of presentations, multiplicities included. -/
noncomputable def rayInjectiveExecutionRaw_disjointUnion_noSelectedRay (h' : Φ'.NoSelectedRay B) :
    (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') B).PresentationEquiv
      ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ') :=
  rayInjectiveExecutionRaw_disjointUnion_unlinked hMGU h'.noLinkAcross h'.no_dependencyEdge

end NoRay

/-! ## The entries of a union -/

section Entries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ₁ Ψ₂ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The entries of a union with no link across are those of its two sides.** -/
theorem rayInjectiveExecutionEntries_disjointUnion (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (Ψ₁.disjointUnion Ψ₂) S s ↔
      rayInjectiveExecutionEntries hMGU Ψ₁ S s ∨ rayInjectiveExecutionEntries hMGU Ψ₂ S s := by
  constructor
  · rintro ⟨d, hd⟩
    have he := rayInjectiveExecution_split hMGU h d
    cases hs : d.split h with
    | inl c =>
        rw [hs] at he
        exact Or.inl ⟨c, he.trans hd⟩
    | inr c =>
        rw [hs] at he
        exact Or.inr ⟨c, he.trans hd⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c,
        (rayInjectiveExecution_inl hMGU h c).trans hc⟩
    · exact ⟨RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c,
        (rayInjectiveExecution_inr hMGU h c).trans hc⟩

end Entries

/-! ## Lemma 3.17 with `Φ′`, as sets -/

section Lemma

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **ES2022 Lemma 3.17 with `Φ′`, as sets, when `Φ′` has no ray for `B`**: in the
fragment, under H1 and H2 for `B` on `Φ`, `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` and
`Ex_{A∪B}(Φ ⊎ Φ′)` have the same set of entries, α-classes of stars up to
reindexing, without multiplicities. It is #191's case `Φ′ = ∅` applied to
`Φ ⊎ Φ′`, whose execution for `B` is `Ex_B(Φ) ⊎ Φ′`. -/
theorem rayInjectiveExecutionEntries_expansion_disjointUnion (hobj : Φ.Objective)
    (hobj' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hsep : Φ.Separated A B) (hnorm : Φ.Normalising B) (h' : Φ'.NoSelectedRay B) :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ')
        (fun p f => A p f ∨ B p f) =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f) :=
  (rayInjectiveExecutionEntries_presentationEquiv hMGU
      (rayInjectiveExecutionRaw_disjointUnion_noSelectedRay hMGU h')).symm.trans
    (rayInjectiveExecutionEntries_expansion hMGU (hobj.disjointUnion hobj') hA hB hdisj
      (hsep.disjointUnion h') (hnorm.disjointUnion h'))

/-- **And with `Ex_A` outside**: `Ex_A(Ex_B(Φ) ⊎ Φ′)` and `Ex_{A∪B}(Φ ⊎ Φ′)` have the
same set of entries. -/
theorem rayInjectiveExecutionEntries_stages_disjointUnion (hobj : Φ.Objective)
    (hobj' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hsep : Φ.Separated A B) (hnorm : Φ.Normalising B) (h' : Φ'.NoSelectedRay B) :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ') A =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f) :=
  (rayInjectiveExecutionEntries_presentationEquiv hMGU
      (rayInjectiveExecutionRaw_disjointUnion_noSelectedRay hMGU h')).symm.trans
    (rayInjectiveExecutionEntries_stages hMGU (hobj.disjointUnion hobj') hA hB hdisj
      (hsep.disjointUnion h') (hnorm.disjointUnion h'))

end Lemma

end TranscendentalSyntax.SourceStellar
