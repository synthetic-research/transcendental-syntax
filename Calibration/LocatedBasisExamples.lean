import Calibration.ContextualFresheningExamples
import TranscendentalSyntax.LocatedBasis

/-!
# A located basis of interpretation in the linear universe

A calibration of `LocatedBasis` (#58, C3): a basis exists, so the conditions of the reconstructed
ES2022 Def 6.1 are not vacuous, in #292's linear base at the stable sites.

- **The basis** (`top`, `Ω`): every atom gets `𝒰` at the address site of the reference address
  `(0, [])`, the members of the linear base located there, as the behaviour `∅^⊥` (`top`; it is
  also `{∅}^⊥`, since `∅` meets every member of `𝒰`), relocated to each address by
  `LocatedBasis.ofReference`. The adapter condition, in its relocation reading, holds by
  construction. It is too large for the axiom, by hand: the positive star `[+s₀(X), +s₁(X)]` is not
  in the axiom's par (see `LocatedBasis`), so this basis shows the conditions are not vacuous, not
  that they support soundness.
- **What it gives** (`behaviour_carrier`, `single_mem`, `empty_mem`): at each address `w`, `Ω i w`
  is `𝒰` at `w`'s address site; it holds `∅` and the one-ray stars `[±w(X)]`
  (`ContextualFresheningExamples.single`), so it is not `{∅}`.
- **The printed condition fails** (`not_printed`): for this basis, as for any, no star `φ` makes
  `Ω i w'` equal to `Ω i w + φ` (`not_printedAdapter`).
- **Def 6.2 on an example** (`interp_sites`): `⟦X₀ ⊗ X₀^⊥⟧` at `(0, [])` sits at the address
  sites of `(0, [l])` and `(0, [r])`.
- **Remark 6.3** (`axiom_eq`): `⟦⊢ X₀, X₀^⊥⟧` is the par of `𝒰` at `(0, [])` and the negation of
  `𝒰` at `(1, [])`.

Scope: the linear base, counting classes, on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for. The basis is a reconstruction (#58's evidence label 6) under the
readings named in `LocatedBasis`: occurrences by atom index and sequent address, the adapter as
relocation, disjointness as apart sites. It is not a basis in ES2022's sense: the printed
condition has no instance among indexed behaviours (`not_printed`), which is not shown for
ES2022's unrestricted behaviours, and nothing about soundness is claimed.
-/

namespace TranscendentalSyntax.MLL.LocatedBasisExamples

open SourceStellar ContextualFresheningExamples RelocationNaturalityExamples

/-- The reference address: the first conclusion. -/
abbrev w₀ : SequentVertex := (0, [])

/-- **`𝒰` at the reference address site**, as `∅^⊥`. -/
def top : IndexedBehaviour linearBase :=
  ⟨addressSite w₀, negAt linearBase (addressSite w₀) fun _ => False,
    isBehaviourAt_negAt fun _ h => h.elim⟩

/-- **The basis**: `top` relocated to every address, for every atom. -/
noncomputable def Ω : LocatedBasis linearBase :=
  LocatedBasis.ofReference (fun _ _ h => SiteRelocation.linearConstellations_relocate_iff h) w₀ (fun _ => top)
    fun _ => rfl

/-- **At each address, `𝒰` at its address site.** -/
theorem behaviour_carrier (i : Nat) (w : SequentVertex) :
    (Ω.behaviour i w).carrier = negAt linearBase (addressSite w) fun _ => False := by
  show PreBehaviour.image (SiteRelocation.swap (.address w₀) (.address w)).relocate
      (negAt linearBase (addressSite w₀) fun _ => False) = _
  rw [SiteRelocation.image_negAt _ (fun _ h => SiteRelocation.linearConstellations_relocate_iff h)
      (fun _ h => h.elim),
    imageSites_addressSite (SiteRelocation.swap_map_left _ _)]
  congr 1
  funext Φ
  exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩

/-- **It holds the one-ray stars at the site.** -/
theorem single_mem (i : Nat) (w : SequentVertex) (b : Bool) :
    (Ω.behaviour i w).carrier (single b (.address w)) := by
  rw [behaviour_carrier]
  exact ⟨⟨single_linear, single_locatedAt (L' := addressSite w) rfl⟩, fun _ h => h.elim⟩

/-- **And `∅`.** -/
theorem empty_mem (i : Nat) (w : SequentVertex) :
    (Ω.behaviour i w).carrier (emptyConstellation signature) :=
  (Ω.behaviour i w).empty_mem baseUniverse_linearBase

/-- **The printed condition, read literally, fails for this basis.** -/
theorem not_printed (i : Nat) (w w' : SequentVertex) (φ : RawStar signature) :
    (Ω.behaviour i w').carrier ≠
      PreBehaviour.image (fun Φ => addStar Φ φ) (Ω.behaviour i w).carrier :=
  not_printedAdapter baseUniverse_linearBase _ _ φ

/-- **`⟦X₀ ⊗ X₀^⊥⟧` at `(0, [])` sits at `(0, [l])` and `(0, [r])`.** -/
theorem interp_sites :
    (Ω.interp (.tensor (.atom 0) (.negAtom 0)) w₀).sites =
      fun ℓ => ℓ = .address (0, [.left]) ∨ ℓ = .address (0, [.right]) :=
  rfl

/-- **Remark 6.3 for this basis**: the axiom `⊢ X₀, X₀^⊥` is the par of `𝒰` at `(0, [])` and the
negation of `𝒰` at `(1, [])`. -/
theorem axiom_eq :
    (Ω.sequent [.atom 0, .negAtom 0]).carrier =
      parAt linearBase (addressSite (0, [])) (addressSite (1, []))
        (negAt linearBase (addressSite (0, [])) fun _ => False)
        (negAt linearBase (addressSite (1, []))
          (negAt linearBase (addressSite (1, [])) fun _ => False)) := by
  rw [Ω.sequent_axiom 0]
  show parAt linearBase (Ω.behaviour 0 (0, [])).sites (Ω.behaviour 0 (1, [])).sites
      (Ω.behaviour 0 (0, [])).carrier
      (negAt linearBase (Ω.behaviour 0 (1, [])).sites (Ω.behaviour 0 (1, [])).carrier) = _
  rw [Ω.sites_eq, Ω.sites_eq, behaviour_carrier, behaviour_carrier]

end TranscendentalSyntax.MLL.LocatedBasisExamples
