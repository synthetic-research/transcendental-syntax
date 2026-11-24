import Probe.SequentStarPartition
import Probe.RelocParPartitions

/-!
# Probe (research only, #58 C3): bridges between the sequent's placement and track B's families

Stage G1 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). The
member-side results of stages 1–7 are stated for the placement `rootPlacement [C₁, C₂, C₃] 0`, its
sites `placedSites`, its signs `placedSign` and the family `DualWitFamily`; track B's partition
results (`Probe/RelocPar*.lean`) for the sites `rootRightSites`, `rootLeftSites`, the families
`rootRightWit`, `rootRightWitDual`, `rootLeftWit`, `rootLeftWitDual`, and any sign map with the
leaf signs at the three roots. This module matches them.

- Sites (`placedSites_rootPlacement_three`, `placedSites_rootPlacement_three_left`): the sequent's
  sites are `rootRightSites C₁ C₂ C₃`, and `rootLeftSites C₁ C₂ C₃`, equal as predicates.
- Signs (`hasLeafSigns_rootPlacement_three`): the sequent's signs have the leaf signs of `C₁` at
  `(0, [])`, `C₂` at `(1, [])` and `C₃` at `(2, [])`, the hypotheses of track B's interface results;
  on the sites of `P₂₃` they are `rootParSign C₂ C₃` (track B's `placedSign_eq_rootParSign`).
- The members' family (`dualWitFamily_rootPlacement_three`,
  `dualWitFamily_rootPlacement_three_left`, `orth_rootRightWitDual_of_dualWitFamily`,
  `orth_rootLeftWitDual_of_dualWitFamily`). Stage 7's
  family ends with `∪ ∅`; with `union_empty` (and `union_assoc` for the left bracketing) it is
  `rootRightWitDual C₁ C₂ C₃`, and `rootLeftWitDual C₁ C₂ C₃`, equal as predicates on partitions.
- The tests' family (`orth_rootRightWit_of_testFamily`, `orth_rootLeftWit_of_testFamily`). A test
  partition of the sequent's placement (the library's `TestFamily`, which `placedTests_facts`
  gives for every placed test) is orthogonal to every witness of `C₁ ⅋ (C₂ ⅋ C₃)`, and of
  `(C₁ ⅋ C₂) ⅋ C₃`, at the root placement: track B's gluing (`union_orth_rootRight`,
  `union_orth_rootPar`, and `union_orth_fuseFamily` for the left bracketing).

Scope: partition combinatorics and the definitions of the localised stellar model, unchanged. No
`hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open SitePartition (Part IsPart Tree Orth Wit)
open SitePartition.RelocPar (rootParSites rootRightSites rootParWit rootParWitDual rootRightWit
  rootRightWitDual FuseFamily UnionFamily rootSites_apart rootParSites_apart onSites_wit
  isPart_union_of_apart union_orth_rootPar union_orth_rootRight union_orth_fuseFamily)
open LocalisedStellar.RelocPar (rootLeftSites rootLeftWit rootLeftWitDual hasLeafSigns_placedSign)

variable (C₁ C₂ C₃ : Formula)

/-! ## Sites and signs -/

section Sites

/-- **The sequent's sites are `rootRightSites`.** -/
theorem placedSites_rootPlacement_three :
    placedSites (rootPlacement [C₁, C₂, C₃] 0) = rootRightSites C₁ C₂ C₃ := by
  funext ℓ
  apply propext
  constructor
  · rintro ⟨c, hc, h⟩
    simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩
    · exact ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩
    · exact ⟨(C₃, (2, [])), by simp [rootPlacement], h⟩

/-- **The sequent's sites are `rootLeftSites`.** -/
theorem placedSites_rootPlacement_three_left :
    placedSites (rootPlacement [C₁, C₂, C₃] 0) = rootLeftSites C₁ C₂ C₃ := by
  rw [placedSites_rootPlacement_three]
  funext ℓ
  exact propext or_assoc.symm

/-- **The sequent's signs have the leaf signs of its three formulas at their roots.** -/
theorem hasLeafSigns_rootPlacement_three :
    HasLeafSigns (placedSign (rootPlacement [C₁, C₂, C₃] 0)) C₁ (0, []) ∧
      HasLeafSigns (placedSign (rootPlacement [C₁, C₂, C₃] 0)) C₂ (1, []) ∧
      HasLeafSigns (placedSign (rootPlacement [C₁, C₂, C₃] 0)) C₃ (2, []) :=
  ⟨hasLeafSigns_placedSign (c := (C₁, (0, []))) (by simp [rootPlacement]),
    hasLeafSigns_placedSign (c := (C₂, (1, []))) (by simp [rootPlacement]),
    hasLeafSigns_placedSign (c := (C₃, (2, []))) (by simp [rootPlacement])⟩

end Sites

/-! ## The members' family: stage 7's family is track B's dual family -/

section Members

/-- **Stage 7's family at the sequent's placement is `rootRightWitDual`**, as predicates on
partitions: its trailing `∪ ∅` is removed by `union_empty`. -/
theorem dualWitFamily_rootPlacement_three :
    DualWitFamily (rootPlacement [C₁, C₂, C₃] 0) = rootRightWitDual C₁ C₂ C₃ := by
  funext W
  apply propext
  constructor
  · rintro ⟨W₁, R, h₁, ⟨W₂, R', h₂, ⟨W₃, R'', h₃, hR'', e₃⟩, e₂⟩, e₁⟩
    change R'' = SitePartition.empty at hR''
    subst hR'' e₃ e₂ e₁
    rw [SitePartition.union_empty]
    exact ⟨W₁, _, h₁, ⟨W₂, W₃, h₂, h₃, rfl⟩, rfl⟩
  · rintro ⟨W₁, R, h₁, ⟨W₂, W₃, h₂, h₃, rfl⟩, rfl⟩
    refine ⟨W₁, _, h₁, ⟨W₂, _, h₂, ⟨W₃, SitePartition.empty, h₃, rfl, rfl⟩, rfl⟩, ?_⟩
    rw [SitePartition.union_empty]

/-- **And it is `rootLeftWitDual`**: `union_empty` and `union_assoc`. -/
theorem dualWitFamily_rootPlacement_three_left :
    DualWitFamily (rootPlacement [C₁, C₂, C₃] 0) = rootLeftWitDual C₁ C₂ C₃ := by
  rw [dualWitFamily_rootPlacement_three]
  funext W
  apply propext
  constructor
  · rintro ⟨W₁, R, h₁, ⟨W₂, W₃, h₂, h₃, rfl⟩, rfl⟩
    exact ⟨_, W₃, ⟨W₁, W₂, h₁, h₂, rfl⟩, h₃, (SitePartition.union_assoc W₁ W₂ W₃).symm⟩
  · rintro ⟨R, W₃, ⟨W₁, W₂, h₁, h₂, rfl⟩, h₃, rfl⟩
    exact ⟨W₁, _, h₁, ⟨W₂, W₃, h₂, h₃, rfl⟩, SitePartition.union_assoc W₁ W₂ W₃⟩

variable {C₁ C₂ C₃}

/-- **G1, right bracketing**: orthogonality to stage 7's family is orthogonality to
`rootRightWitDual`. -/
theorem orth_rootRightWitDual_of_dualWitFamily {N : Nat} {P : Part}
    (h : Orth N (DualWitFamily (rootPlacement [C₁, C₂, C₃] 0)) P) :
    Orth N (rootRightWitDual C₁ C₂ C₃) P := by
  rwa [dualWitFamily_rootPlacement_three] at h

/-- **G1, left bracketing**: and to `rootLeftWitDual`. -/
theorem orth_rootLeftWitDual_of_dualWitFamily {N : Nat} {P : Part}
    (h : Orth N (DualWitFamily (rootPlacement [C₁, C₂, C₃] 0)) P) :
    Orth N (rootLeftWitDual C₁ C₂ C₃) P := by
  rwa [dualWitFamily_rootPlacement_three_left] at h

end Members

/-! ## The tests' family: test partitions of the sequent are orthogonal to track B's witnesses -/

section Tests

variable {C₁ C₂ C₃}

/-- **A test partition of the sequent's placement, as three orthogonals**: one on the sites of each
formula, in the orthogonal of its witnesses. -/
theorem testFamily_rootPlacement_three {N : Nat} {P : Part}
    (hP : SitePartition.TestFamily N (rootPlacement [C₁, C₂, C₃] 0) P) :
    ∃ P₁ P₂ P₃, IsPart P₁ ∧ (∀ ℓ, P₁ ℓ ℓ → formulaSites C₁ (0, []) ℓ) ∧
      Orth N (Wit C₁ (0, [])) P₁ ∧ IsPart P₂ ∧ (∀ ℓ, P₂ ℓ ℓ → formulaSites C₂ (1, []) ℓ) ∧
      Orth N (Wit C₂ (1, [])) P₂ ∧ IsPart P₃ ∧ (∀ ℓ, P₃ ℓ ℓ → formulaSites C₃ (2, []) ℓ) ∧
      Orth N (Wit C₃ (2, [])) P₃ ∧ P = SitePartition.union P₁ (SitePartition.union P₂ P₃) := by
  obtain ⟨P₁, R, p₁, d₁, o₁, ⟨P₂, R', p₂, d₂, o₂, ⟨P₃, R'', p₃, d₃, o₃, hR'', e₃⟩, e₂⟩, e₁⟩ := hP
  change R'' = SitePartition.empty at hR''
  subst hR'' e₃ e₂ e₁
  exact ⟨P₁, P₂, P₃, p₁, d₁, o₁, p₂, d₂, o₂, p₃, d₃, o₃, by rw [SitePartition.union_empty]⟩

/-- **G1 on the tests' side, right bracketing**: for `N` bounding the keys of the sequent's sites,
a test partition of the sequent's placement is orthogonal to every witness of `C₁ ⅋ (C₂ ⅋ C₃)` at
the root placement. -/
theorem orth_rootRightWit_of_testFamily {N : Nat}
    (hN : ∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → ℓ.key < N) {P : Part}
    (hP : SitePartition.TestFamily N (rootPlacement [C₁, C₂, C₃] 0) P) :
    Orth N (rootRightWit C₁ C₂ C₃) P := by
  obtain ⟨P₁, P₂, P₃, p₁, d₁, o₁, p₂, d₂, o₂, p₃, d₃, o₃, rfl⟩ := testFamily_rootPlacement_three hP
  obtain ⟨p₂₃, d₂₃⟩ := isPart_union_of_apart (rootSites_apart C₂ C₃ (by decide)) p₂ p₃ d₂ d₃
  exact union_orth_rootRight hN p₁ p₂₃ d₁ d₂₃ o₁
    (union_orth_rootPar (fun ℓ h => hN ℓ (.inr h)) p₂ p₃ d₂ d₃ o₂ o₃)

/-- **G1 on the tests' side, left bracketing**: and to every witness of `(C₁ ⅋ C₂) ⅋ C₃` at the
root placement, by track B's gluing applied twice (`union_orth_fuseFamily`). -/
theorem orth_rootLeftWit_of_testFamily {N : Nat}
    (hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N) {P : Part}
    (hP : SitePartition.TestFamily N (rootPlacement [C₁, C₂, C₃] 0) P) :
    Orth N (rootLeftWit C₁ C₂ C₃) P := by
  obtain ⟨P₁, P₂, P₃, p₁, d₁, o₁, p₂, d₂, o₂, p₃, d₃, o₃, rfl⟩ := testFamily_rootPlacement_three hP
  have a₁₂ := rootSites_apart C₁ C₂ (k := 0) (k' := 1) (by decide)
  have a₁₂₃ : Apart (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
      (formulaSites C₃ (2, [])) := fun ℓ h h₃ =>
    h.elim (fun h₁ => rootSites_apart C₁ C₃ (k := 0) (k' := 2) (by decide) ℓ h₁ h₃)
      (fun h₂ => rootSites_apart C₂ C₃ (k := 1) (k' := 2) (by decide) ℓ h₂ h₃)
  obtain ⟨p₁₂, d₁₂⟩ := isPart_union_of_apart a₁₂ p₁ p₂ d₁ d₂
  have o₁₂ := union_orth_fuseFamily a₁₂ (onSites_wit C₁ _) (onSites_wit C₂ _)
    (fun ℓ h => hN ℓ (.inl h)) p₁ p₂ d₁ d₂ o₁ o₂
  rw [← SitePartition.union_assoc]
  exact union_orth_fuseFamily a₁₂₃ ((onSites_wit C₁ _).fuseFamily (onSites_wit C₂ _) a₁₂)
    (onSites_wit C₃ _) hN p₁₂ p₃ d₁₂ d₃ o₁₂ o₃

end Tests

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
