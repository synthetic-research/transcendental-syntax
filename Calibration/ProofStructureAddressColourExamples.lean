import Calibration.ProofStructureTestUnionExamples
import TranscendentalSyntax.ProofStructureAddressColour

/-!
# `⊢ X⊥ ⅋ X` coloured by address, in a linear located universe

A calibration of `ProofStructureAddressColour` on #201's `parAxiom` (`⊢ X⊥ ⅋ X`: the axiom
`(0, 1)` and the par `2 = 0 ⅋ 1`), for either switching `b`.

- **The coloured test and vehicle.** The atoms `0` and `1` have the addresses `p₂(l·X)` and
  `p₂(r·X)`, coloured `t₀` (symbol `11`) and `t₁` (symbol `19`); the positions `0`, `1` and `2`
  colour their `c`-rays `c₀`, `c₁` and `c₂` (symbols `7`, `15` and `23`). Switched left, the test
  `[−t.p₂(l·X), +c.p₀(g·X)] + [−t.p₂(r·X), +c.p₁(g·X)] + [−c.p₀(g·X), +c.p₂(g·X)] + [−c.p₁(g·X)]
  + [−c.p₂(g·X), p₂(X)]` becomes `[−t₀.p₂(l·X), +c₀.p₀(g·X)] + [−t₁.p₂(r·X), +c₁.p₁(g·X)]
  + [−c₀.p₀(g·X), +c₂.p₂(g·X)] + [−c₁.p₁(g·X)] + [−c₂.p₂(g·X), p₂(X)]`, and the vehicle
  `[+t₀.p₂(l·X), +t₁.p₂(r·X)]` (`addressTest_left`, `addressVehicle`), by `rfl`.
- **The bridge's hypotheses hold**: the structure is well formed and cut-free, and its switching
  graph is a forest for either switching (`forest`, by `decide`). So the coloured pair is a
  colour-separated linear pair (`linearPair`) and its union lies in #292's `𝒰_L` (`linearAt`).
- **#292's invariance gives a concrete conclusion** (`entries_testFirst`): executing the
  coloured test first, then with the coloured vehicle, has exactly one entry, the root `[p₂(X)]`,
  the star of the conclusions' roots. It is the general theorem's entry of the original union
  (`ProofStructureTestUnionExamples.entries_general`) brought back through the recolouring. So
  `⊥^1` on sets of entries holds after executing the coloured test (`orthogonalOne_testFirst`).

Scope: the ray-injective reconstruction, under `hMGU` for entries.
-/

namespace TranscendentalSyntax.MLL.ProofStructureAddressColourExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples TestMembershipExamples
  ProofStructureTestUnionExamples

/-- `±t_v.p₂(path · X)`, for the atom `v`. -/
private def tRay (v : Fin 3) (positive : Bool) (path : List Branch) : Term signature :=
  addressRay v positive (2 : Fin 3) path

/-- **The test switched left, coloured by address.** -/
theorem addressTest_left :
    parAxiom.addressTest? [false] = some (RawConstellation.ofList
      [binaryStar (tRay 0 false [.left]) (positionRay true (0 : Fin 3)),
        binaryStar (tRay 1 false [.right]) (positionRay true (1 : Fin 3)),
        binaryStar (positionRay false (0 : Fin 3)) (positionRay true (2 : Fin 3)),
        unaryStar (positionRay false (1 : Fin 3)),
        binaryStar (positionRay false (2 : Fin 3)) (located (2 : Fin 3) X)]) :=
  rfl

/-- **The vehicle coloured by address**, `[+t₀.p₂(l·X), +t₁.p₂(r·X)]`. -/
theorem addressVehicle :
    parAxiom.addressVehicle? = some (RawConstellation.ofList
      [binaryStar (tRay 0 true [.left]) (tRay 1 true [.right])]) :=
  rfl

/-- The coloured test of the switching `b`. -/
theorem exists_addressTest (b : Bool) : ∃ Φ', parAxiom.addressTest? [b] = some Φ' := by
  obtain ⟨Φ', h, -⟩ := addressTest?_of_test? parAxiom_cutFree (parAxiom_test b)
  exact ⟨Φ', h⟩

/-- The coloured vehicle. -/
abbrev Ψ' : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (tRay 0 true [.left]) (tRay 1 true [.right])]

/-- **The switching graph is a forest**, for either switching. -/
theorem forest (b : Bool) : (parAxiom.switching [b]).forest = true := by
  cases b <;> decide

/-- **The coloured pair is a colour-separated linear pair.** -/
theorem linearPair {b : Bool} {Φ' : RawConstellation signature}
    (h : parAxiom.addressTest? [b] = some Φ') :
    parAxiom.addressLocations.LinearPair selectAddress (fun _ => True) Φ' Ψ' :=
  addressColoured_linearPair wellFormed parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle h
    addressVehicle

/-- **Its union lies in #292's linear located universe.** -/
theorem linearAt {b : Bool} {Φ' : RawConstellation signature}
    (h : parAxiom.addressTest? [b] = some Φ') :
    parAxiom.addressLocations.LinearAt selectAddress (fun _ => True) (Φ'.disjointUnion Ψ') :=
  addressColoured_linearAt wellFormed parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle h
    addressVehicle (forest b)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Executing the coloured test first gives the one entry `[p₂(X)]`**, by #292's invariance on
the coloured pair, brought back to the original union. -/
theorem entries_testFirst {b : Bool} {Φ' : RawConstellation signature}
    (h : parAxiom.addressTest? [b] = some Φ') :
    ∀ s, rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ' selectAddress).disjointUnion Ψ') selectAddress s ↔
      s = rootsStar parAxiom := by
  rw [addressColoured_entries_eq wellFormed parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle h
    addressVehicle hMGU]
  exact entries_general hMGU b

/-- **So `⊥^1` holds on sets of entries after executing the coloured test.** -/
theorem orthogonalOne_testFirst {b : Bool} {Φ' : RawConstellation signature}
    (h : parAxiom.addressTest? [b] = some Φ') :
    OrthogonalOne hMGU selectAddress (rayInjectiveExecutionRaw hMGU Φ' selectAddress) Ψ' :=
  ⟨_, entries_testFirst hMGU h⟩

end TranscendentalSyntax.MLL.ProofStructureAddressColourExamples
