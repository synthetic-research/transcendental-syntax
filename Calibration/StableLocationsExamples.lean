import Calibration.ProofStructureTestUnionExamples
import TranscendentalSyntax.StableRelocation

/-!
# Stable sites on `⊢ X⊥ ⅋ X`, a relabelled copy, and a shifted copy

A calibration of `ProofStructureStableLocations` and `StableRelocation` on #201's `parAxiom`
(`⊢ X⊥ ⅋ X`: the axiom `(0, 1)` and the par `2 = 0 ⅋ 1`), for either switching `b`.

- **Names and sites** (`names`, by `decide`). The conclusion `2` is named `(0, ε)`, and the
  atoms `0` and `1` `(0, l)` and `(0, r)`, which are also their address sites. The site colours
  are computed (`colours`, by `decide`): the position `(0, ε)` takes `15`, the positions `(0, l)`
  and `(0, r)` take `31` and `47`, and the addresses `(0, l)` and `(0, r)` take `35` and `51`.
- **The stable pair is a colour-separated linear pair** at the sites `parAxiom` uses, and its
  union lies in #292's `𝒰_L` (`linearPair`, `linearAt`).
- **Invariance under relabelling** (`relabelled_names`, `relabelled_stableTest`,
  `relabelled_stableVehicle`). Rotating the vertices (`0 ↦ 1 ↦ 2 ↦ 0`) gives an isomorphic
  presentation: its atoms are `1` and `2` and its par concludes at `0`. Names are kept, so the
  stable test and vehicle are equal. #293's colours are not kept: the atom first in the axiom has
  #293's address colour `11` before and `19` after (`addressColour_moves`).
- **Identification and freshness** (`same_sites`, `shifted_sites`, `fresh`, `context`). Two copies
  of `parAxiom` use the same sites, as two proofs of one sequent should. Shifted past `parAxiom`'s
  one conclusion, the second copy's address sites are `(1, l)` and `(1, r)`, disjoint from the
  first's; the first's stable pair and the shifted second's are colour-separated linear pairs at
  disjoint sets of sites, in the one system `stableLocations`. Both copies keep the root
  `q_(0, ε)(X)`, as the shift moves only coloured rays: this places two pairs side by side, it does
  not assemble the sequent of two conclusions.

Scope: the ray-injective reconstruction; no execution is computed here.
-/

namespace TranscendentalSyntax.MLL.StableLocationsExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples TestMembershipExamples
  ProofStructureTestUnionExamples

/-- **The names of `parAxiom`'s positions**: `(0, l)`, `(0, r)` and `(0, ε)`. -/
theorem names :
    parAxiom.name? 0 = some (0, [.left]) ∧ parAxiom.name? 1 = some (0, [.right]) ∧
      parAxiom.name? 2 = some (0, []) := by
  decide

/-- Every live position has a name. -/
theorem named : parAxiom.Named := by
  unfold ProofStructure.Named
  decide

/-- **The site colours**, computed. -/
theorem colours :
    (StableSite.position (0, [])).colour = 15 ∧ (StableSite.position (0, [.left])).colour = 31 ∧
      (StableSite.position (0, [.right])).colour = 47 ∧
      (StableSite.address (0, [.left])).colour = 35 ∧
      (StableSite.address (0, [.right])).colour = 51 := by
  decide

/-- The stable test of the switching `b`. -/
theorem exists_stableTest (b : Bool) : ∃ Φ', parAxiom.stableTest? [b] = some Φ' := by
  obtain ⟨Φ', h, -⟩ := stableTest?_of_test? wellFormed parAxiom_cutFree (parAxiom_test b)
  exact ⟨Φ', h⟩

/-- The stable vehicle. -/
theorem exists_stableVehicle : ∃ Ψ', parAxiom.stableVehicle? = some Ψ' := by
  obtain ⟨Ψ', h, -⟩ := stableVehicle?_of_testVehicle? parAxiom_vehicle
  exact ⟨Ψ', h⟩

/-- **The switching graph is a forest**, for either switching. -/
theorem forest (b : Bool) : (parAxiom.switching [b]).forest = true := by
  cases b <;> decide

/-- **The stable pair is a colour-separated linear pair**, at the sites `parAxiom` uses. -/
theorem linearPair {b : Bool} {Φ' Ψ' : RawConstellation signature}
    (h : parAxiom.stableTest? [b] = some Φ') (h' : parAxiom.stableVehicle? = some Ψ') :
    stableLocations.LinearPair selectStable parAxiom.UsesSite Φ' Ψ' :=
  stable_linearPair wellFormed parAxiom_cutFree named (parAxiom_test b) parAxiom_vehicle h h'

/-- **Its union lies in #292's linear located universe.** -/
theorem linearAt {b : Bool} {Φ' Ψ' : RawConstellation signature}
    (h : parAxiom.stableTest? [b] = some Φ') (h' : parAxiom.stableVehicle? = some Ψ') :
    stableLocations.LinearAt selectStable parAxiom.UsesSite (Φ'.disjointUnion Ψ') :=
  stable_linearAt wellFormed parAxiom_cutFree named (parAxiom_test b) parAxiom_vehicle h h'
    (forest b)

/-! ## A relabelled copy -/

/-- The rotation `0 ↦ 1 ↦ 2 ↦ 0`. -/
def rotate (v : Fin 3) : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

theorem rotate_injective : ∀ a b : Fin 3, rotate a = rotate b → a = b := by
  decide

/-- **The relabelled copy**: atoms `1` and `2`, the par concluding at `0`. -/
theorem relabelled :
    (parAxiom.relabel rotate).axioms = [(1, 2)] ∧
      (parAxiom.relabel rotate).pars = [⟨0, 1, 2⟩] := by
  decide

/-- **Its names are `parAxiom`'s**, at the relabelled positions. -/
theorem relabelled_names :
    (parAxiom.relabel rotate).name? 1 = some (0, [.left]) ∧
      (parAxiom.relabel rotate).name? 2 = some (0, [.right]) ∧
      (parAxiom.relabel rotate).name? 0 = some (0, []) := by
  decide

/-- **The same stable test**, for either switching. -/
theorem relabelled_stableTest (b : Bool) :
    (parAxiom.relabel rotate).stableTest? [b] = parAxiom.stableTest? [b] :=
  stableTest?_relabel rotate_injective [b]

/-- **The same stable vehicle.** -/
theorem relabelled_stableVehicle :
    (parAxiom.relabel rotate).stableVehicle? = parAxiom.stableVehicle? :=
  stableVehicle?_relabel rotate_injective

/-- **#293's colours move**: the atom first in the axiom is `0` in `parAxiom` and `1` in the
copy, with the address colours `11` and `19`. -/
theorem addressColour_moves :
    (parAxiom.relabel rotate).axioms.map (fun e => addressColour e.1.val) = [19] ∧
      parAxiom.axioms.map (fun e => addressColour e.1.val) = [11] := by
  decide

/-! ## Two copies, the second shifted -/

/-- **Two copies use the same sites**: the sites are the sequent's, so proofs of one sequent
identify them. -/
theorem same_sites : parAxiom.UsesSite (.address (0, [.left])) :=
  .inl ⟨0, 2, [.left], by decide, rfl⟩

/-- **The second copy's address sites, shifted past one conclusion.** -/
theorem shifted_sites :
    (SiteRelocation.shift parAxiom.conclusions.length).map (.address (0, [.left])) =
        .address (1, [.left]) ∧
      (SiteRelocation.shift parAxiom.conclusions.length).map (.address (0, [.right])) =
        .address (1, [.right]) := by
  decide

/-- **The shifted sites are fresh**: no site of the first copy is a shifted site of the second. -/
theorem fresh {ℓ : StableSite} (h : parAxiom.UsesSite ℓ) :
    ¬ ∃ ℓ', parAxiom.UsesSite ℓ' ∧
      (SiteRelocation.shift parAxiom.conclusions.length).map ℓ' = ℓ :=
  usesSite_disjoint_shift wellFormed parAxiom_cutFree named h

/-- **The first copy's stable pair and the shifted second's** are colour-separated linear pairs,
at disjoint sets of sites, in one system of locations. -/
theorem context {b b' : Bool} {Φ' Ψ' Χ' : RawConstellation signature}
    (h : parAxiom.stableTest? [b] = some Φ') (h' : parAxiom.stableVehicle? = some Ψ')
    (hΧ : parAxiom.stableTest? [b'] = some Χ') :
    stableLocations.LinearPair selectStable parAxiom.UsesSite Φ' Ψ' ∧
      stableLocations.LinearPair selectStable
        (fun ℓ' => ∃ ℓ, parAxiom.UsesSite ℓ ∧
          (SiteRelocation.shift parAxiom.conclusions.length).map ℓ = ℓ')
        ((SiteRelocation.shift parAxiom.conclusions.length).relocate Χ')
        ((SiteRelocation.shift parAxiom.conclusions.length).relocate Ψ') ∧
      ∀ ℓ, parAxiom.UsesSite ℓ →
        ¬ ∃ ℓ', parAxiom.UsesSite ℓ' ∧
          (SiteRelocation.shift parAxiom.conclusions.length).map ℓ' = ℓ :=
  stable_context wellFormed parAxiom_cutFree named wellFormed parAxiom_cutFree named
    (parAxiom_test b) parAxiom_vehicle h h' (parAxiom_test b') parAxiom_vehicle hΧ h'

end TranscendentalSyntax.MLL.StableLocationsExamples
