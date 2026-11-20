import TranscendentalSyntax.LinearLocated

/-!
# Associativity of execution, the trefoil and the adjunction for colour-separated linear triples

Part of #58's programme for C3. ES2022 Thm 5.20 (thesis §69.43), Thm 5.21 (thesis §69.44) and
Cor 5.22 (thesis §69.46) fail as printed on the library's reconstruction (#282, #283, #290). This
module proves their conclusions for one checkable class of triples: those whose union is a
colour-separated linear pair (`Locations.LinearPair`, #292).

**The setting.** `Λ` is colour-separated and `S` is closed under `op`. For constellations `Φf`,
`Φa` and `Φb`, the hypothesis is `h : Λ.LinearPair S L (Φf ⊎ Φa) Φb`. It gives the objectivity of
the three constellations (`RawConstellation.Objective.disjointUnion_left`,
`RawConstellation.Objective.disjointUnion_right`), and it is a condition on the union only:
`Locations.LinearPair` transfers along any presentation of the union
(`Locations.LinearPair.of_presentationEquiv`). So it holds for every bracketing of the triple, in
particular for `(Φa ⊎ Φb, Φf)` (`Locations.LinearPair.rotate`). #292's execution invariance then
applies to both bracketings.

**What is proved**, on the library's ray-injective execution under `hMGU`:
- **ES2022 Thm 5.20 and thesis §69.43** (associativity of execution):
  - on sets of entries, `Ex(Ex(Φf ⊎ Φa) ⊎ Φb)` and `Ex(Φf ⊎ Ex(Φa ⊎ Φb))` have the same entries
    (`Locations.LinearPair.executionAssoc_entries`), with no hypothesis on classes;
  - counting classes, when `(Φf ⊎ Φa) ⊎ Φb` has finitely many classes (so lies in `𝒰_L`), they are
    equivalent presentations, multiplicities included
    (`Locations.LinearPair.executionAssoc_presentationEquivalent`).
- **ES2022 Thm 5.21** (the trefoil, `Φf ⊥ Ex(Φa ⊎ Φb) ↔ Ex(Φf ⊎ Φa) ⊥ Φb`):
  for `⊥^fin` on sets of entries (`Locations.LinearPair.trefoil_orthogonalFin`), for `⊥^1` on sets
  of entries (`Locations.LinearPair.trefoil_orthogonalOne`), and for `⊥^fin` counting classes
  (`Locations.LinearPair.trefoil_orthogonalFinClasses`), with no hypothesis on classes.
- **ES2022 Cor 5.22 and thesis §69.46** (the adjunction, `Φf ⊥ Φa ⊎ Φb ↔ Ex(Φf ⊎ Φa) ⊥ Φb`): for
  `⊥^fin` on sets of entries (`Locations.LinearPair.adjunction_orthogonalFin`) and counting classes
  (`Locations.LinearPair.adjunction_orthogonalFinClasses`), and for `⊥^1` on sets of entries
  (`Locations.LinearPair.adjunction_orthogonalOne`).
- **ES2022 Lemma 5.12 (thesis §69.31) relative to `𝒰_SN`, for one constellation `X`**: if every
  test of a behaviour `B` relative to the normalising constellations forms a colour-separated linear
  pair with `X`, then `X ∈ B ↔ Ex(X) ∈ B`, on sets of entries
  (`Locations.LinearPair.lemma5_12_normalisingEntries`) and counting classes
  (`Locations.LinearPair.lemma5_12_normalisingClasses`). The hypothesis is stated on every test,
  `∅` among them, so it asks in particular that `X` itself be located and linear.

The three relations are handled alike: a relation that depends on the union only, up to
presentation, and that sees execution for both bracketings, satisfies the trefoil and the
adjunction (`trefoil_of_seesExecution`, `adjunction_of_seesExecution`). For `⊥^1` the predicate
comes from #292's identity on entries (`seesExecution_one_of_entries`,
`Locations.LinearPair.seesExecution_orthogonalOne`).

**What this does not claim.**
- **Not the printed premises.** `Locations.LinearPair` is a further restriction (#58's evidence
  label 6), not ES2022 Def 3.15's `Φ1 ⋒ Φ2 ⋒ Φ3 = ∅` nor thesis §64.7's shared rays. The
  calibration's triple violates both as read (`LinearLocatedExamples.shared_variable`, a reading,
  since neither definition is formalised). The condition is sufficient; it is not shown necessary.
- **Not ES2022 Prop 5.23 for general behaviours relative to `𝒰_SN`.** Lemma 5.12 above needs the
  linear-pair hypothesis on every test, which cannot be read off membership in a behaviour relative
  to `𝒰_SN`: its members and tests need be neither located nor linear. And relative to one pole,
  Prop 5.23 from left to right concerns only `A ⊆ B` (`PreBehaviour.IsPole.pretensor_subset_of_prop5_23`,
  `PreBehaviour.IsPole.pretensor_orthogonalIn_subset_iff`).
- **Not invariance for the located poles `O_L` or `O¹_L`.** Linearity of a union is not a function
  of its execution, so the identity on `Ex` cannot give it. `O_L` is #301's subject, and `O¹_L` that
  of `LocatedOneClass`, in progress elsewhere; neither is treated here.
- **Not Thm 5.20 counting classes without finitely many classes**, nor `⊥^1` counting classes.
- Not `⊥^R`, not ES2022's Def 2.16 multi-links.
- **Nothing about the associativity of `⊗` or Lemma 6.4**, which never needed Lemma 5.2
  (`PreBehaviour.IsPole.tensorIn_assoc`, `PreBehaviour.IsPole.lemma6_4_in`).

`LinearTrefoilExamples` (`Calibration`) checks a non-vacuous triple, whose variable crosses the
split, and the sharpness of each part of the condition on the known counterexamples.

Scope: the library's ray-injective execution (`rayInjectiveExecutionRaw`), objective
constellations, selections closed under `op`, entries under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Objectivity of the parts of a union -/

/-- **The left part of an objective union is objective**: its rays are rays of the union. -/
theorem RawConstellation.Objective.disjointUnion_left {X Y : RawConstellation σ}
    (h : (X.disjointUnion Y).Objective) : X.Objective := fun {a} u =>
  h (u.relabel (RawConstellation.disjointUnion_even X Y a))

/-- **And the right part.** -/
theorem RawConstellation.Objective.disjointUnion_right {X Y : RawConstellation σ}
    (h : (X.disjointUnion Y).Objective) : Y.Objective := fun {a} u =>
  h (u.relabel (RawConstellation.disjointUnion_odd X Y a))

/-! ## The trefoil and the adjunction from execution invariance -/

section Generic

variable {O : RawConstellation σ → RawConstellation σ → Prop}
  {ex : RawConstellation σ → RawConstellation σ} {Φf Φa Φb : RawConstellation σ}

/-- **The adjunction (ES2022 Cor 5.22, thesis §69.46) from the predicate for `Φf ⊎ Φa`**, for a
relation `O` that depends on the union only, up to presentation. -/
theorem adjunction_of_seesExecution
    (hO : ∀ {X Y X' Y' : RawConstellation σ},
      (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y') → (O X Y ↔ O X' Y'))
    (h : SeesExecution O ex (Φf.disjointUnion Φa) Φb) :
    O Φf (Φa.disjointUnion Φb) ↔ O (ex (Φf.disjointUnion Φa)) Φb :=
  (hO (RawConstellation.disjointUnion_assoc Φf Φa Φb).symm).trans h

/-- **The trefoil (ES2022 Thm 5.21, thesis §69.44) from the predicate for two bracketings**:
`O Φf (ex (Φa ⊎ Φb)) ↔ O (ex (Φf ⊎ Φa)) Φb`, for a relation `O` that depends on the union only, up
to presentation, when `Φb` sees `Φf ⊎ Φa` and `Φf` sees `Φa ⊎ Φb` alike with their executions. -/
theorem trefoil_of_seesExecution
    (hO : ∀ {X Y X' Y' : RawConstellation σ},
      (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y') → (O X Y ↔ O X' Y'))
    (h₁ : SeesExecution O ex (Φf.disjointUnion Φa) Φb)
    (h₂ : SeesExecution O ex (Φa.disjointUnion Φb) Φf) :
    O Φf (ex (Φa.disjointUnion Φb)) ↔ O (ex (Φf.disjointUnion Φa)) Φb :=
  (hO (RawConstellation.disjointUnion_comm _ _)).trans (h₂.symm.trans
    ((hO ((RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
      (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb))).symm).trans h₁))

end Generic

namespace Locations

variable {Loc : Type} {Λ : Locations σ Loc} {S : Bool → Nat → Prop} {L : Loc → Prop}

/-! ## The bracketing lemma -/

/-- **A colour-separated linear pair depends on its union only**: it transfers along any
presentation of the union, to any split of it into two objective parts. -/
theorem LinearPair.of_presentationEquiv {X Ψ X' Ψ' : RawConstellation σ}
    (h : Λ.LinearPair S L X Ψ)
    (e : (X.disjointUnion Ψ).PresentationEquiv (X'.disjointUnion Ψ'))
    (hX' : X'.Objective) (hΨ' : Ψ'.Objective) : Λ.LinearPair S L X' Ψ' :=
  let ⟨_, hN⟩ := h.support
  ⟨h.opClosed, h.separated, hX', hΨ',
    RawConstellation.SupportBelow.exists_of_presentationEquiv e hN,
    RawConstellation.AtMostOnePartner.of_presentationEquiv e h.linear,
    Locations.LocatedAt.of_presentationEquiv e h.located⟩

namespace LinearPair

section Pairs

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **`⊥^1` sees execution for such a pair, on sets of entries**: through #292's identity. -/
theorem seesExecution_orthogonalOne {P R : RawConstellation σ} (h : Λ.LinearPair S L P R) :
    SeesExecution (OrthogonalOne hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) P R :=
  seesExecution_one_of_entries hMGU (h.entries_eq hMGU)

/-- `⊥^1` on sets of entries depends on the union only, up to presentation. -/
private theorem orthogonalOne_congr {X Y X' Y' : RawConstellation σ}
    (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y')) :
    OrthogonalOne hMGU S X Y ↔ OrthogonalOne hMGU S X' Y' := by
  unfold OrthogonalOne
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU e]

end Pairs

variable {Φf Φa Φb : RawConstellation σ} (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
include h

/-- `Φf` is objective. -/
theorem objective_first : Φf.Objective :=
  RawConstellation.Objective.disjointUnion_left h.objective_left

/-- `Φa` is objective. -/
theorem objective_second : Φa.Objective :=
  RawConstellation.Objective.disjointUnion_right h.objective_left

/-- **The other bracketing**: `(Φa ⊎ Φb, Φf)` is a colour-separated linear pair too. -/
theorem rotate : Λ.LinearPair S L (Φa.disjointUnion Φb) Φf :=
  h.of_presentationEquiv
    ((RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
      (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb)))
    (RawConstellation.Objective.disjointUnion h.objective_second h.objective_right) h.objective_first

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **ES2022 Thm 5.20 and thesis §69.43 (associativity of execution), on sets of entries**, for a
triple whose union is a colour-separated linear pair: `Ex(Ex(Φf ⊎ Φa) ⊎ Φb)` and
`Ex(Φf ⊎ Ex(Φa ⊎ Φb))` have the same entries, with no hypothesis on classes. Both are those of
`Ex(Φf ⊎ Φa ⊎ Φb)`, by #292's execution invariance for each bracketing. -/
theorem executionAssoc_entries :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S).disjointUnion Φb) S =
      rayInjectiveExecutionEntries hMGU
        (Φf.disjointUnion (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S)) S := by
  rw [h.entries_eq hMGU, rayInjectiveExecutionEntries_presentationEquiv hMGU
      (RawConstellation.disjointUnion_comm Φf _), h.rotate.entries_eq hMGU,
    rayInjectiveExecutionEntries_presentationEquiv hMGU
      ((RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
        (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb)))]

/-- **ES2022 Thm 5.20 and thesis §69.43, counting classes**: when `(Φf ⊎ Φa) ⊎ Φb` has finitely
many classes, `Ex(Ex(Φf ⊎ Φa) ⊎ Φb)` and `Ex(Φf ⊎ Ex(Φa ⊎ Φb))` are equivalent presentations,
multiplicities included. -/
theorem executionAssoc_presentationEquivalent
    (hc : ((Φf.disjointUnion Φa).disjointUnion Φb).FiniteClasses S) :
    (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S).disjointUnion Φb)
        S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU
        (Φf.disjointUnion (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S)) S) := by
  have e := (RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
    (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb))
  obtain ⟨e₁⟩ := h.execution_presentationEquivalent hMGU hc
  obtain ⟨e₂⟩ := h.rotate.execution_presentationEquivalent hMGU
    (RawConstellation.FiniteClasses.of_presentationEquiv e hc)
  obtain ⟨e₃⟩ := rayInjectiveExecutionRaw_presentationEquiv (A := S) hMGU e
  obtain ⟨e₄⟩ := rayInjectiveExecutionRaw_presentationEquiv (A := S) hMGU
    (RawConstellation.disjointUnion_comm Φf (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S))
  exact ⟨e₁.trans (e₃.trans (e₂.symm.trans e₄.symm))⟩

/-- **ES2022 Thm 5.21 (the trefoil) for `⊥^fin`, on sets of entries**:
`Φf ⊥ Ex(Φa ⊎ Φb) ↔ Ex(Φf ⊎ Φa) ⊥ Φb`. -/
theorem trefoil_orthogonalFin :
    OrthogonalFin hMGU S Φf (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) ↔
      OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
  trefoil_of_seesExecution (isPole_normalisingEntries hMGU).rel_congr
    (h.seesExecution_orthogonalFin hMGU) (h.rotate.seesExecution_orthogonalFin hMGU)

/-- **ES2022 Thm 5.21 for `⊥^1`, on sets of entries.** -/
theorem trefoil_orthogonalOne :
    OrthogonalOne hMGU S Φf (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) ↔
      OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
  trefoil_of_seesExecution (orthogonalOne_congr hMGU)
    (seesExecution_orthogonalOne hMGU h) (seesExecution_orthogonalOne hMGU h.rotate)

/-- **ES2022 Thm 5.21 for `⊥^fin`, counting classes**, with no hypothesis on classes. -/
theorem trefoil_orthogonalFinClasses :
    OrthogonalFinClasses S Φf (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) ↔
      OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
  trefoil_of_seesExecution isPole_normalisingClasses.rel_congr
    (h.seesExecution_orthogonalFinClasses hMGU) (h.rotate.seesExecution_orthogonalFinClasses hMGU)

/-- **ES2022 Cor 5.22 and thesis §69.46 (the adjunction) for `⊥^fin`, on sets of entries**:
`Φf ⊥ Φa ⊎ Φb ↔ Ex(Φf ⊎ Φa) ⊥ Φb`. -/
theorem adjunction_orthogonalFin :
    OrthogonalFin hMGU S Φf (Φa.disjointUnion Φb) ↔
      OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
  adjunction_of_seesExecution (isPole_normalisingEntries hMGU).rel_congr
    (h.seesExecution_orthogonalFin hMGU)

/-- **ES2022 Cor 5.22 and thesis §69.46 for `⊥^fin`, counting classes**, with no hypothesis on
classes. -/
theorem adjunction_orthogonalFinClasses :
    OrthogonalFinClasses S Φf (Φa.disjointUnion Φb) ↔
      OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
  adjunction_of_seesExecution isPole_normalisingClasses.rel_congr
    (h.seesExecution_orthogonalFinClasses hMGU)

/-- **ES2022 Cor 5.22 for `⊥^1`, on sets of entries.** -/
theorem adjunction_orthogonalOne :
    OrthogonalOne hMGU S Φf (Φa.disjointUnion Φb) ↔
      OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb :=
  adjunction_of_seesExecution (orthogonalOne_congr hMGU) (seesExecution_orthogonalOne hMGU h)

end LinearPair

/-! ## ES2022 Lemma 5.12 relative to `𝒰_SN`, for one constellation -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **ES2022 Lemma 5.12 (thesis §69.31) relative to `𝒰_SN`, on sets of entries, for one `X`**: if
every test of a behaviour `B` relative to the normalising constellations forms a colour-separated
linear pair with `X`, then `X ∈ B` exactly when `Ex(X) ∈ B`. The hypothesis is on every test,
`∅` among them; it is not read off membership. -/
theorem LinearPair.lemma5_12_normalisingEntries {B : PreBehaviour σ}
    (hB : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B)
    {X : RawConstellation σ}
    (h : ∀ Ψ, PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B Ψ →
      Λ.LinearPair S L X Ψ) :
    B X ↔ B (rayInjectiveExecutionRaw hMGU X S) :=
  PreBehaviour.lemma5_12_in (isPole_normalisingEntries hMGU) hB fun Ψ hΨ =>
    (h Ψ hΨ).seesExecution_orthogonalFin hMGU

/-- **And counting classes.** -/
theorem LinearPair.lemma5_12_normalisingClasses {B : PreBehaviour σ}
    (hB : PreBehaviour.IsBehaviourIn (NormalisingClasses (σ := σ) S) (OrthogonalFinClasses S) B)
    {X : RawConstellation σ}
    (h : ∀ Ψ, PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S) B Ψ →
      Λ.LinearPair S L X Ψ) :
    B X ↔ B (rayInjectiveExecutionRaw hMGU X S) :=
  PreBehaviour.lemma5_12_in isPole_normalisingClasses hB fun Ψ hΨ =>
    (h Ψ hΨ).seesExecution_orthogonalFinClasses hMGU

end Locations

end TranscendentalSyntax.SourceStellar
