import Probe.ReusableObjects
import Probe.ReusableShape

/-!
# Research probe (#58, C3), review 29: Theorem D4, what is proved

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

The two halves of agent D's Theorem D4 (§5) that are formalised, put together (`d4_proved`):
- **(iii) ⇒ (ii) ⇒ (i)**, with the canonical structure: a `⅋` of negative literals carries the
  commutative `⅋`-comonoid `δ_A`, `ε_A` in 𝐀, every law up to `~ps` (`d4_forward`,
  `Probe.ReusableObjects`), so also one counit law and cocommutativity up to `~E`
  (`counitCocomm_of_commParComonoid`, `Probe.ReusableShape`).
- **(i) ⇒ no tensor**: one counit law and cocommutativity up to `~E` force `A` to be a `⅋` of
  literals (steps 1–5, `copy_noTensor`), and so does a commutative `⅋`-comonoid in 𝐀.

**Not here** (D's steps 6–8): that the literals are negative (`D4SignStatement`), the payloads
(`D4PayloadStatement`) and the uniqueness of the structure. The gap between `d4_proved` and
`D4Statement` is exactly the signs and the uniqueness. Steps 6 and 7 are proved in
`Probe.ReusablePayloads` (`copy_payloads`, `copy_signs`), step 8 and `D4Statement` itself (`d4`) in
`Probe.ReusableUniqueness`.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar

/-- **A `⅋` of negative literals has no tensor.** -/
theorem IsNegPar.tensorCount_eq_zero : ∀ {A : Formula}, IsNegPar A → tensorCount A = 0
  | _, .negAtom _ => rfl
  | _, .par h₁ h₂ => by
      simp only [tensorCount, h₁.tensorCount_eq_zero, h₂.tensorCount_eq_zero]

/-- **D4, as far as it is formalised**: (iii) gives (ii) with the canonical structure, hence (i);
and (i), or (ii), gives a formula with no tensor. -/
theorem d4_proved (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (A : Formula) :
    (IsNegPar A → CommParComonoid hMGU A (copyArrow A) (discardArrow A)) ∧
    (IsNegPar A → CounitCocomm hMGU A (copyArrow A) (discardArrow A)) ∧
    ((∃ δ ε, CounitCocomm hMGU A δ ε) → tensorCount A = 0) ∧
    ((∃ δ ε, CommParComonoid hMGU A δ ε) → tensorCount A = 0) :=
  ⟨fun h => d4_forward hMGU A h,
    fun h => counitCocomm_of_commParComonoid hMGU (d4_forward hMGU A h),
    fun ⟨_, _, h⟩ => copy_noTensor hMGU A _ _ h,
    fun ⟨_, _, h⟩ => tensorCount_eq_zero_of_commParComonoid hMGU h⟩

end TranscendentalSyntax.MLL.ProbeR00
