import TranscendentalSyntax.PartialExecutionUnion
import TranscendentalSyntax.ExecutionRecolouring
import TranscendentalSyntax.Orthogonality

/-!
# Executing a part first, for the same selection, and the adjunction

ES2022 Lemma 3.17 executes a part `Φ` first for a selection `B`, and then the whole for
`A ∪ B`. Associativity (ES2022 Thm 5.20, thesis §69.43) and the adjunction (ES2022
Cor 5.22, thesis §69.46) execute the part first for the same selection `A` as the whole:
they compare `Ex_A(Ex_A(Φ) ⊎ Φ′)` with `Ex_A(Φ ⊎ Φ′)`. Both fail as printed
(`Calibration.AssociativityCounterexample`, `Calibration.AdjunctionCounterexample`): in those
triples a ray of `Φ` can be linked both inside `Φ` and to `Φ′`, and executing `Φ` first uses
it up. This module reduces the case of one selection to #195's case of `Φ′`
(`rayInjectiveExecutionEntries_stages_disjointUnion`), by a recolouring (#205) that gives
the links inside `Φ` colours of their own.

- **The links split** (`RawConstellation.SplitsLinks`): a constellation `Φt` and a
  selection `B` such that `Φ ⊎ Φ′` for `A` recolours into `Φt ⊎ Φ′` for `A ∪ B`, and `Φ` for
  `A` into `Φt` for `B`. So the links inside `Φ` become the `B`-links of `Φt`, and the links
  from `Φ` to `Φ′` stay `A`-links. By hand: in the fragment, no such `Φt` exists when a ray
  of `Φ` can be linked both inside `Φ` and to `Φ′`, since a ray has one colour; and one
  needs colours to spare in the signature.
- **Executing a part first** (`rayInjectiveExecutionEntries_preExecution`): then, in the
  fragment (objective constellations, disjoint selections closed under `op`), under H1′
  (`RawConstellation.RenamesSelected`) and H2 (`RawConstellation.Normalising`) for `B` on
  `Φt`, and when `Φ′` has no ray for `B`, `Ex_A(Ex_A(Φ) ⊎ Φ′)` and `Ex_A(Φ ⊎ Φ′)` have the
  same set of entries. Along the recolouring of `Φ`, `Ex_A(Φ)` is `Ex_B(Φt)` up to
  presentation (`rayInjectiveExecutionRaw_recolour`); #195 compares `Ex_A(Ex_B(Φt) ⊎ Φ′)`
  with `Ex_{A∪B}(Φt ⊎ Φ′)`; and along the recolouring of the union, that is
  `Ex_A(Φ ⊎ Φ′)` (`rayInjectiveExecutionEntries_recolour`).
- **The adjunction** (`orthogonalOne_adjunction`, `orthogonalFin_adjunction`): with
  `Φ = Φf ⊎ Φa` and `Φ′ = Φb`, the union being associative up to presentation,
  `Φf ⊥ Φa ⊎ Φb` exactly when `Ex_A(Φf ⊎ Φa) ⊥ Φb`, for `⊥^1` and `⊥^fin` on sets of
  entries (ES2022 Def 5.1, with Def 2.27's execution as a set).
- **The hypotheses are not vacuous**: `Calibration.AdjunctionExample` meets them all with an
  axiom-shaped star whose variable is in a link inside `Φf ⊎ Φa` and in a link to `Φb`. The
  split is shown sufficient, with the other hypotheses; whether it, or something like it, is
  needed is not shown.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, and sets of
entries only. With multiplicities, Lemma 3.17 fails even under H1′ and H2
(`Calibration.MultiplicityCounterexample`), so the class-counting readings of the thesis
(§69.4) are not reached. The hypotheses are #195's, on `Φt`, together with the split. The
sources state none of them: the split replaces ES2022's premise on shared variables
(Def 3.15) and the thesis's on shared rays (§64.7). Neither Prop 5.23 nor the
interpretation of formulas (ES2022 §6) is treated here.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {A B : Bool → Nat → Prop}

/-- **The links inside `Φ` take colours of their own**, `B`, and the links from `Φ` to `Φ′`
keep theirs, `A`: `Φ ⊎ Φ′` for `A` recolours into `Φt ⊎ Φ′` for `A ∪ B` (#205), and `Φ` for
`A` into `Φt` for `B`. -/
structure RawConstellation.SplitsLinks (Φ Φ' Φt : RawConstellation σ)
    (A B : Bool → Nat → Prop) : Prop where
  /-- The union recolours: its links are those of `Φt ⊎ Φ′` for `A ∪ B`. -/
  union : (Φ.disjointUnion Φ').Recolouring (Φt.disjointUnion Φ') A (fun p f => A p f ∨ B p f)
  /-- The part recolours: its links for `A` are those of `Φt` for `B`. -/
  inner : Φ.Recolouring Φt A B

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Executing a part first, for the same selection, as sets** (ES2022 Lemma 3.17 with
`Φ′` and `A = B`, repaired): when the links split, in the fragment, under H1′ and H2 for `B`
on `Φt`, and when `Φ′` has no ray for `B`, `Ex_A(Ex_A(Φ) ⊎ Φ′)` and `Ex_A(Φ ⊎ Φ′)` have the
same set of entries, α-classes of stars up to reindexing. -/
theorem rayInjectiveExecutionEntries_preExecution {Φ Φ' Φt : RawConstellation σ}
    (hs : Φ.SplitsLinks Φ' Φt A B) (hobj : Φt.Objective) (hobj' : Φ'.Objective)
    (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φt.RenamesSelected A B) (hnorm : Φt.Normalising B) (h' : Φ'.NoSelectedRay B) :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU Φ A).disjointUnion Φ') A =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') A :=
  (rayInjectiveExecutionEntries_presentationEquiv hMGU
      ((rayInjectiveExecutionRaw_recolour hMGU hs.inner).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ'))).trans
    ((rayInjectiveExecutionEntries_stages_disjointUnion hMGU hobj hobj' hA hB hdisj hren hnorm
        h').trans (rayInjectiveExecutionEntries_recolour hMGU hs.union).symm)

/-- **The two sides of the adjunction have the same entries**: with `Φ = Φf ⊎ Φa` and
`Φ′ = Φb`, `Ex_A(Ex_A(Φf ⊎ Φa) ⊎ Φb)` and `Ex_A(Φf ⊎ (Φa ⊎ Φb))` have the same set of
entries, the union being associative up to presentation. -/
theorem rayInjectiveExecutionEntries_adjunction {Φf Φa Φb Φt : RawConstellation σ}
    (hs : (Φf.disjointUnion Φa).SplitsLinks Φb Φt A B) (hobj : Φt.Objective)
    (hobj' : Φb.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φt.RenamesSelected A B) (hnorm : Φt.Normalising B) (h' : Φb.NoSelectedRay B) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) A).disjointUnion Φb) A =
      rayInjectiveExecutionEntries hMGU (Φf.disjointUnion (Φa.disjointUnion Φb)) A :=
  (rayInjectiveExecutionEntries_preExecution hMGU hs hobj hobj' hA hB hdisj hren hnorm h').trans
    (rayInjectiveExecutionEntries_presentationEquiv hMGU
      (RawConstellation.disjointUnion_assoc Φf Φa Φb))

/-- **ES2022 Cor 5.22 for `⊥^1`, on sets of entries, when the links split**: under the
hypotheses of `rayInjectiveExecutionEntries_adjunction`, `Φf ⊥^1 Φa ⊎ Φb` exactly when
`Ex_A(Φf ⊎ Φa) ⊥^1 Φb`. -/
theorem orthogonalOne_adjunction {Φf Φa Φb Φt : RawConstellation σ}
    (hs : (Φf.disjointUnion Φa).SplitsLinks Φb Φt A B) (hobj : Φt.Objective)
    (hobj' : Φb.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φt.RenamesSelected A B) (hnorm : Φt.Normalising B) (h' : Φb.NoSelectedRay B) :
    OrthogonalOne hMGU A Φf (Φa.disjointUnion Φb) ↔
      OrthogonalOne hMGU A (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) A) Φb := by
  unfold OrthogonalOne
  rw [rayInjectiveExecutionEntries_adjunction hMGU hs hobj hobj' hA hB hdisj hren hnorm h']

/-- **ES2022 Cor 5.22 for `⊥^fin`, on sets of entries, when the links split**: under the
same hypotheses, `Φf ⊥^fin Φa ⊎ Φb` exactly when `Ex_A(Φf ⊎ Φa) ⊥^fin Φb`. -/
theorem orthogonalFin_adjunction {Φf Φa Φb Φt : RawConstellation σ}
    (hs : (Φf.disjointUnion Φa).SplitsLinks Φb Φt A B) (hobj : Φt.Objective)
    (hobj' : Φb.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φt.RenamesSelected A B) (hnorm : Φt.Normalising B) (h' : Φb.NoSelectedRay B) :
    OrthogonalFin hMGU A Φf (Φa.disjointUnion Φb) ↔
      OrthogonalFin hMGU A (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) A) Φb := by
  unfold OrthogonalFin
  rw [rayInjectiveExecutionEntries_adjunction hMGU hs hobj hobj' hA hB hdisj hren hnorm h']

end TranscendentalSyntax.SourceStellar
