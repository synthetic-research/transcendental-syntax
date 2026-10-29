import Calibration.SharedRayCounterexample
import TranscendentalSyntax.Orthogonality

/-!
# Associativity and the trefoil property fail under Def 3.15's premise

ES2022 Thm 5.20 (p. 50) states `Ex_A(Φ₁ ⊎ Ex_A(Φ₂ ⊎ Φ₃)) = Ex_A(Ex_A(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` when
`Φ₁ ⋒_A Φ₂ ⋒_A Φ₃ = ∅`, which Def 3.15 defines as `⋂_{i,j} Φᵢ ⋒_A Φⱼ`, from the sets of
variables shared by two constellations. Its proof uses Lemma 3.17's reasoning twice, and
Thm 5.21, the trefoil property, is derived from it: `Φ₁ ⊥_A Ex_A(Φ₂ ⊎ Φ₃)` exactly when
`Ex_A(Φ₁ ⊎ Φ₂) ⊥_A Φ₃`. Figure 32, the paper's own example of non-associativity, is
`Φ₁ = [X, +c(X)]` with `Φ₂ = [−c(l·X)]` and `Φ₃ = [−c(r·X)]`, where the variable `X` of
`Φ₁` is shared. This module removes the variable: `Φ₁ = [+c]` and `Φ₂ = Φ₃ = [−c]`, with
every colour selected (here only `c`, so the links of `{±c}`, Figure 32's `Ex_{c}`).
- **Def 3.15 sees nothing.** No ray of `Φ₁`, `Φ₂`, `Φ₃`, or of a union of them, has a
  variable (`no_variable`). Def 3.15 is not formalised here; read as printed, it collects
  variables `X ∈ vars(r′)` of rays `r′`, so Thm 5.20's premise holds. That last step is a
  reading of the definition, not a theorem.
- **The ray `+c` is shared** (`shared_ray`): it can be linked both to `Φ₂`'s `−c` and to
  `Φ₃`'s. So thesis §64.7's set of rays shared by the three is not empty, and thesis
  §§69.43–69.44, which assume that it is empty, do not apply. Like Def 3.15, §64.7 is
  not formalised here: that `+c` is in its set is a reading of it, not a theorem.
- **The left side has only `[]`** (`left_entries`). Nothing links in `Φ₂ ⊎ Φ₃`
  (`no_link`), so `Ex(Φ₂ ⊎ Φ₃)` is `Φ₂ ⊎ Φ₃` again, up to presentation, and the proof's
  first step, `Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃)) = Ex(Φ₁ ⊎ Φ₂ ⊎ Φ₃)`, holds as sets of entries
  (`proof_first_step`). Every class of `Φ₁ ⊎ Φ₂ ⊎ Φ₃` is closed, so `[]` is the only
  entry (`SharedRayCounterexample.union_entries`).
- **The right side has `[]` and `[−c]`** (`right_entries`): `Φ₁ ⊎ Φ₂` is
  `SharedRayCounterexample`'s `Φ = [+c] + [−c]` (`union12_eq`), whose execution uses up
  the one `[+c]`, which leaves `Φ₃`'s `[−c]` alone. So the proof's second step,
  `Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃) = Ex(Φ₁ ⊎ Φ₂ ⊎ Φ₃)` "by the same reasoning", fails
  (`proof_second_step_fails`): it is Lemma 3.17 with `A = B`, which
  `SharedRayCounterexample` refutes on these stars.
- **Thm 5.20 fails**, as sets of entries (`associativity_fails`), so the two executions
  are not equivalent presentations either (`associativity_fails_presentations`).
  **Thm 5.21 fails for ⊥₁**, read on the sets of entries (`trefoil_fails`):
  `Φ₁ ⊥₁ Ex(Φ₂ ⊎ Φ₃)` holds, as the left side has one entry, but `Ex(Φ₁ ⊎ Φ₂) ⊥₁ Φ₃` does
  not.

The mechanism is Figure 32's own: `Φ₂` and `Φ₃` compete for the one `[+c]`, and the order
of execution decides which of them gets it. Figure 32's variable plays no part.

What this example does not show:
- **The trefoil property counting classes.** By hand and not formalised here,
  `Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃)` has two classes, `[+c]` linked to either `[−c]`, and
  `Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃` has two, `[]` alone and `[−c]` alone. So ⊥₁ counting classes fails
  on both sides, and Thm 5.21 is not refuted in that reading.
- **The other relations.** Only ⊥₁ is checked. By hand, ⊥^fin holds on both sides, in
  both readings, so Thm 5.21 is not refuted for it; for ⊥^R, whose star of uncoloured
  rays is `[]` here, it fails on sets of entries as it does for ⊥₁.
- **The thesis's versions.** Thesis §§69.43–69.44 state the same theorems under §64.7's
  premise, that no ray is shared by the three constellations, which excludes this
  example (`shared_ray`, read as above).

Scope: ES2022's execution (Def 2.27) on ray-injective diagrams, with ES2022's correctness
and structural saturation, as in `Execution`, under `hMGU`, placed in a constellation by
`rayInjectiveExecutionRaw` (#135, gate 4). The union is #174's
`RawConstellation.disjointUnion`, and ⊥₁ is `OrthogonalOne`, Def 5.1 on sets of entries.
The sets of entries are of α-classes of stars up to reindexing
(`rayInjectiveExecutionEntries`, #191). A calibration for #58 (B1.4).
-/

namespace TranscendentalSyntax.SourceStellar.AssociativityCounterexample

open SharedRayCounterexample

/-! ## The constellations -/

/-- `Φ₁ = [+c]`. -/
def Φ1 : RawConstellation σ := fun i => if i = 0 then some (star true) else none

/-- `Φ₂ = [−c]`, `SharedRayCounterexample`'s `Φ′`. -/
abbrev Φ2 : RawConstellation σ := Φ'

/-- `Φ₃ = [−c]`, the same. -/
abbrev Φ3 : RawConstellation σ := Φ'

/-- **`Φ₁ ⊎ Φ₂` is `SharedRayCounterexample`'s `Φ = [+c] + [−c]`.** -/
theorem union12_eq : Φ1.disjointUnion Φ2 = Φ := by
  funext k
  simp only [RawConstellation.disjointUnion, Φ1, Φ2, Φ', Φ]
  by_cases h0 : k = 0
  · subst h0
    rfl
  · by_cases h1 : k = 1
    · subst h1
      rfl
    · have ha : k / 2 ≠ 0 := by omega
      simp [h0, h1, ha]

/-! ## No variable, and one ray shared -/

/-- `R` is built from `Φ₁`, `Φ₂` and `Φ₃` by unions, in any order and bracketing. -/
inductive Built : RawConstellation σ → Prop
  | one : Built Φ1
  | two : Built Φ2
  | three : Built Φ3
  | union {R R' : RawConstellation σ} : Built R → Built R' → Built (R.disjointUnion R')

/-- Its stars are `[+c]` and `[−c]`. -/
theorem Built.ofRays {R : RawConstellation σ} (h : Built R) : OfRays R := by
  induction h with
  | one =>
      intro i s hs
      simp only [Φ1] at hs
      split at hs
      · exact ⟨true, (Option.some.inj hs).symm⟩
      · cases hs
  | two | three =>
      intro i s hs
      simp only [Φ2, Φ3, Φ'] at hs
      split at hs
      · exact ⟨false, (Option.some.inj hs).symm⟩
      · cases hs
  | union _ _ ih ih' =>
      intro i s hs
      simp only [RawConstellation.disjointUnion] at hs
      split at hs
      · exact ih _ _ hs
      · exact ih' _ _ hs

/-- **No ray of `Φ₁`, `Φ₂`, `Φ₃`, or of a union of them, has a variable.** Read as
printed, ES2022 Def 3.15 puts in `Φᵢ ⋒_A Φⱼ` only variables `X` of rays `r′` of
`Φᵢ ⊎ Φⱼ` (`X ∈ vars(r′)`), so each of these sets is empty here, and so is their
intersection `Φ₁ ⋒_A Φ₂ ⋒_A Φ₃`, Thm 5.20's premise. Def 3.15 is not formalised, so
that step is a reading of it, not a theorem. -/
theorem no_variable {R : RawConstellation σ} (hR : Built R) {i : Nat} (r : IndexedRay R i)
    (x : Nat) : ¬ r.value.HasVar x := by
  obtain ⟨n, s, hf, k⟩ := r
  obtain ⟨p, hp⟩ := hR.ofRays i _ hf
  cases hp
  exact ray_noVar p x

/-- **The ray `+c` of `Φ₁` is shared**: in `(Φ₁ ⊎ Φ₂) ⊎ Φ₃`, which puts `Φ₁`'s `[+c]` at
`0`, `Φ₂`'s `[−c]` at `2` and `Φ₃`'s at `1`, the ray of `[+c]` is linkable both to `Φ₂`'s
`−c` and to `Φ₃`'s. Read as printed, thesis §64.7 counts such a ray as shared by the
three, as it is reached from a ray of each (from its own through either link and back);
§64.7 itself is not formalised. -/
theorem shared_ray :
    (∃ d : DependencyEdge ((Φ1.disjointUnion Φ2).disjointUnion Φ3) S,
        d.source = 0 ∧ d.target = 2) ∧
      ∃ d : DependencyEdge ((Φ1.disjointUnion Φ2).disjointUnion Φ3) S,
        d.source = 0 ∧ d.target = 1 := by
  rw [union12_eq]
  exact SharedRayCounterexample.shared_ray

/-! ## The two sides -/

/-- **Nothing links in `Φ₂ ⊎ Φ₃`**: its rays are both `−c`, and a ray is not dual to
itself. -/
theorem no_link (d : DependencyEdge (Φ2.disjointUnion Φ3) S) : False := by
  have key : ∀ {i : Nat} (r : IndexedRay (Φ2.disjointUnion Φ3) i), r.value = ray false := by
    rintro i ⟨n, s, hf, k⟩
    simp only [RawConstellation.disjointUnion, Φ2, Φ3, Φ', ite_self] at hf
    split at hf
    · cases hf
      rfl
    · cases hf
  have hd := d.dual
  rw [key d.left, key d.right] at hd
  exact not_dual_self S _ hd

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The proof's first step holds here, as sets of entries**:
`Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃)) = Ex(Φ₁ ⊎ Φ₂ ⊎ Φ₃)`. With no link, `Ex(Φ₂ ⊎ Φ₃)` is `Φ₂ ⊎ Φ₃`
again, up to presentation (`rayInjectiveExecutionRaw_unlinked`), so `Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃)`
and `(Φ₁ ⊎ Φ₂) ⊎ Φ₃` are equivalent presentations (`RawConstellation.disjointUnion_assoc`),
with the same entries (`rayInjectiveExecutionEntries_presentationEquiv`). -/
theorem proof_first_step :
    rayInjectiveExecutionEntries hMGU
        (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S =
      rayInjectiveExecutionEntries hMGU ((Φ1.disjointUnion Φ2).disjointUnion Φ3) S :=
  rayInjectiveExecutionEntries_presentationEquiv hMGU
    (((RawConstellation.PresentationEquiv.refl Φ1).disjointUnion
      (rayInjectiveExecutionRaw_unlinked hMGU no_link)).trans
        (RawConstellation.disjointUnion_assoc Φ1 Φ2 Φ3).symm)

/-- **The entries of the left side, `Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))`, are exactly `[]`**: by the
first step they are those of `Ex(Φ ⊎ Φ′)` (`SharedRayCounterexample.union_entries`). -/
theorem left_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU
        (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S s ↔
      s = UnorderedAlphaStar.empty := by
  rw [proof_first_step hMGU, union12_eq]
  exact union_entries hMGU s

/-- **The right side, `Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)`, has the entries `[]` and `[−c]`**: it is
`Ex(Ex(Φ) ⊎ Φ′)` (`SharedRayCounterexample.empty_entry_after`,
`SharedRayCounterexample.minus_entry`). -/
theorem right_entries :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S
        UnorderedAlphaStar.empty ∧
      rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S
        (Quotient.mk _ (star false)) := by
  rw [union12_eq]
  exact ⟨empty_entry_after hMGU, minus_entry hMGU⟩

/-- **The proof's second step fails, as sets of entries**: "by the same reasoning",
`Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃) = Ex(Φ₁ ⊎ Φ₂ ⊎ Φ₃)`. It is ES2022 Lemma 3.17 with `A = B` for
`Φ₁ ⊎ Φ₂` and `Φ₃`, which fails here (`SharedRayCounterexample.lemma3_17_fails`). -/
theorem proof_second_step_fails :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S ≠
      rayInjectiveExecutionEntries hMGU ((Φ1.disjointUnion Φ2).disjointUnion Φ3) S := by
  rw [union12_eq]
  exact lemma3_17_fails hMGU

/-! ## Thms 5.20 and 5.21 fail -/

/-- **ES2022 Thm 5.20 fails, read on the sets of entries**, although Def 3.15's premise
holds (`no_variable`): `[−c]` is an entry of `Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` but not of
`Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))`. -/
theorem associativity_fails :
    rayInjectiveExecutionEntries hMGU
        (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S ≠
      rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S :=
  fun h => proof_second_step_fails hMGU (h.symm.trans (proof_first_step hMGU))

/-- **So the two executions are not equivalent presentations either**: an equivalence
would carry the occurrence of `[−c]` in `Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` to one of
`Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))` with a variant star. -/
theorem associativity_fails_presentations :
    ¬ (rayInjectiveExecutionRaw hMGU
        (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S))
          S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S) := by
  rintro ⟨e⟩
  obtain ⟨o, ho⟩ := (rayInjectiveExecutionEntries_iff hMGU _).mp (right_entries hMGU).2
  have h : rayInjectiveExecutionEntries hMGU
      (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S
      (Quotient.mk _ (star false)) :=
    (rayInjectiveExecutionEntries_iff hMGU _).mpr ⟨e.symm.occurrence.forward o,
      (Quotient.sound (s := RawStar.variantSetoid σ) (e.symm.star o).variant).symm.trans ho⟩
  exact empty_ne_minus ((left_entries hMGU _).mp h).symm

/-- **ES2022 Thm 5.21 fails for ⊥₁, read on the sets of entries**, although Def 3.15's
premise holds (`no_variable`): by Def 5.1, `Φ ⊥₁ Ψ` when `|Ex(Φ ⊎ Ψ)| = 1`.
`Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))` has exactly one entry, `[]`, so `Φ₁ ⊥₁ Ex(Φ₂ ⊎ Φ₃)`, while
`Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` has both `[]` and `[−c]`, so not `Ex(Φ₁ ⊎ Φ₂) ⊥₁ Φ₃`. -/
theorem trefoil_fails :
    OrthogonalOne hMGU S Φ1 (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S) ∧
      ¬ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S) Φ3 :=
  ⟨⟨UnorderedAlphaStar.empty, left_entries hMGU⟩, fun ⟨_, hs⟩ =>
    empty_ne_minus (((hs _).mp (right_entries hMGU).1).trans
      ((hs _).mp (right_entries hMGU).2).symm)⟩

end TranscendentalSyntax.SourceStellar.AssociativityCounterexample
