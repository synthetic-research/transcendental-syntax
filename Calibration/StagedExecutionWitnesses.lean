import Calibration.AssociativityWithoutSharingCounterexample
import Calibration.LocatedBehavioursExamples
import Calibration.StuckStarCounterexample
import TranscendentalSyntax.StagedExecutionClasses

/-!
# The conditions of staged execution are irredundant: rows 2, 5, 6 and 7

The paper's Proposition `prop:irredundance` says that none of the conditions of staged execution
can be dropped, and its Table `tab:irredundance` gives, for each, a pair `Ψ`, `Ψ′` where that
condition fails, the others hold, and the conclusion fails. `StagedExecution` states the
conditions: (Sep) (`RawConstellation.SeparatedFrom`), (L1) (`RawConstellation.ExposedLinkable`)
and (L2) (`RawConstellation.PartnersSurvive`); `StagedExecutionClasses` states (Rig)
(`RawConstellation.Rigid`) and proves the conclusions: equal sets of entries under (Sep), (L1)
and (L2) (`stagedEntriesAgree_holds`), and an injective expansion on classes under (L1), (L2) and
(Rig) (`stagedExpansionInjective_holds`). This module states the table's rows 2, 5, 6 and 7 as
targets, each with every hypothesis of the general theorem except the one condition, that
condition's failure, and the failure of the conclusion:

- **Row 2, "(Sep), sets"** (`SeparationIrredundant`), over #291's signature with plain constants
  `d` and `e`: `Ψ = [+c, d] + [−c]` and `Ψ′ = [−c, e] + [+c]`. `[]` is an entry of `Ex(Ψ′ ⊎ Ψ)`
  and not of `Ex(Ψ′ ⊎ Ex(Ψ))`.
- **Row 5, "(L1) only"** (`ExposedLinkableIrredundant`), over #290's signature:
  `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]` and `Ψ′ = [−e(b)] + [d]`. `[+e(a)]` is an entry of
  `Ex(Ψ′ ⊎ Ex(Ψ))` and not of `Ex(Ψ′ ⊎ Ψ)`.
- **Row 6, "(L2) only, by instantiation"** (`PartnersSurviveIrredundant`), over #290's
  signature: `Ψ = [−c(X), +e(X)] + [+c(a)]` and `Ψ′ = [−e(b)] + [−e(a)] + [d]`. `[−e(b)]` is an
  entry of `Ex(Ψ′ ⊎ Ex(Ψ))` and not of `Ex(Ψ′ ⊎ Ψ)`.
- **Row 7, "(Rig), counts"** (`RigidIrredundant`), over #291's signature with plain constants `a`
  and `d`: `Ψ = [+b, −b, +e]` and `Ψ′ = [−e, a] + [−e, d]`. The expansion on classes
  (`stagedExpansionClass`) is not injective.

The proofs follow the statements.

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality, under any `hMGU`, on sets of entries (rows 2, 5 and 6)
and on classes up to isomorphism (row 7). Every colour of each signature is selected. The results
are original, not a source's claim (#58 record 7523996610, with the conditions as #58 records
7524947836 and 7525354140 set them).
-/

namespace TranscendentalSyntax.SourceStellar.StagedExecutionWitnesses

/-! ## The fixtures -/

/-! ### Row 2: without (Sep) -/

namespace SepFails

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- The plain constant `d`. -/
def plainD : Term σ := .app (.plain 4) Fin.elim0

/-- The plain constant `e`, not the colour `e`. -/
def plainE : Term σ := .app (.plain 5) Fin.elim0

/-- The rays of `[+c, d]`, by position. -/
def rayCD : Nat → Term σ
  | 0 => ray c true
  | _ => plainD

/-- `[+c, d]`. -/
def starCD : RawStar σ := ⟨2, fun j => rayCD j.val⟩

/-- The rays of `[−c, e]`, by position. -/
def rayCE : Nat → Term σ
  | 0 => ray c false
  | _ => plainE

/-- `[−c, e]`. -/
def starCE : RawStar σ := ⟨2, fun j => rayCE j.val⟩

/-- `Ψ = [+c, d] + [−c]`: its `−c` is dual to a ray of `Ψ` and to a ray of `Ψ′`. -/
def Ψ : RawConstellation σ := RawConstellation.ofList [starCD, starC false]

/-- `Ψ′ = [−c, e] + [+c]`. -/
def Ψ' : RawConstellation σ := RawConstellation.ofList [starCE, starC true]

end SepFails

/-! ### Row 5: without (L1) -/

namespace L1Fails

open LocatedBehavioursExamples

/-- `[+e(b)]`. -/
def starPlusEB : RawStar σ := ⟨1, fun _ => col true 1 .b⟩

/-- `[+e(a)]`, the star of `Ex(Ψ)` whose ray is no longer dual to a ray of `Ψ′`. -/
def starPlusEA : RawStar σ := ⟨1, fun _ => col true 1 .a⟩

/-- `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]`. -/
def Ψ : RawConstellation σ := RawConstellation.ofList [starCE, starCA, starPlusEB]

/-- `Ψ′ = [−e(b)] + [d]`, #290's `R`. -/
abbrev Ψ' : RawConstellation σ := R

end L1Fails

/-! ### Row 6: without (L2) -/

namespace L2Fails

open LocatedBehavioursExamples

/-- `[−e(a)]`. -/
def starMinusEA : RawStar σ := ⟨1, fun _ => col false 1 .a⟩

/-- `Ψ = [−c(X), +e(X)] + [+c(a)]`, #290's `P`. -/
abbrev Ψ : RawConstellation σ := P

/-- `Ψ′ = [−e(b)] + [−e(a)] + [d]`. -/
def Ψ' : RawConstellation σ := RawConstellation.ofList [starEB, starMinusEA, starD]

end L2Fails

/-! ### Row 7: without (Rig) -/

namespace RigFails

open StuckStarCounterexample

/-- The tags of `[+b, −b, +e]`. -/
def listBBE : List Tag := [(b, true), (b, false), (e, true)]

/-- `[+b, −b, +e]`: its `b`-rays link its copies into cycles. -/
abbrev starBBE : RawStar σ := starOf listBBE

/-- The plain constant `a`. -/
def plainA : Term σ := .app (.plain 4) Fin.elim0

/-- The plain constant `d`. -/
def plainD : Term σ := .app (.plain 5) Fin.elim0

/-- The rays of `[−e, a]`, by position. -/
def rayEA : Nat → Term σ
  | 0 => ray e false
  | _ => plainA

/-- `[−e, a]`. -/
def starEA : RawStar σ := ⟨2, fun j => rayEA j.val⟩

/-- The rays of `[−e, d]`, by position. -/
def rayED : Nat → Term σ
  | 0 => ray e false
  | _ => plainD

/-- `[−e, d]`. -/
def starED : RawStar σ := ⟨2, fun j => rayED j.val⟩

/-- `Ψ = [+b, −b, +e]`. -/
def Ψ : RawConstellation σ := RawConstellation.ofList [starBBE]

/-- `Ψ′ = [−e, a] + [−e, d]`. -/
def Ψ' : RawConstellation σ := RawConstellation.ofList [starEA, starED]

end RigFails

/-! ## The targets -/

open StuckStarCounterexample SepFails in
/-- **Row 2 of Table `tab:irredundance`, "(Sep), sets"** (target): for every `hMGU`, with
`Ψ = [+c, d] + [−c]` and `Ψ′ = [−c, e] + [+c]` over #291's signature (`d` and `e` plain), `Ψ` and
`Ψ′` are objective, `S` is closed under `op`, (L1) and (L2) hold and (Sep) fails, and the
conclusion of `stagedEntriesAgree_holds` fails: `[]` is an entry of `Ex(Ψ′ ⊎ Ψ)` and not of
`Ex(Ψ′ ⊎ Ex(Ψ))`. -/
def SeparationIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ ¬ Ψ.SeparatedFrom Ψ' S ∧
      Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S ∧
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S UnorderedAlphaStar.empty ∧
      ¬ rayInjectiveExecutionEntries hMGU
        (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S UnorderedAlphaStar.empty

open LocatedBehavioursExamples L1Fails in
/-- **Row 5 of Table `tab:irredundance`, "(L1) only"** (target): for every `hMGU`, with
`Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]` and `Ψ′ = [−e(b)] + [d]` over #290's signature, `Ψ` and
`Ψ′` are objective, `S` is closed under `op`, (Sep) and (L2) hold and (L1) fails, and the
conclusion of `stagedEntriesAgree_holds` fails: `[+e(a)]` is an entry of `Ex(Ψ′ ⊎ Ex(Ψ))` and not
of `Ex(Ψ′ ⊎ Ψ)`. -/
def ExposedLinkableIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ Ψ.SeparatedFrom Ψ' S ∧
      ¬ Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S ∧
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
        (Quotient.mk _ starPlusEA) ∧
      ¬ rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S (Quotient.mk _ starPlusEA)

open LocatedBehavioursExamples L2Fails in
/-- **Row 6 of Table `tab:irredundance`, "(L2) only, by instantiation"** (target): for every
`hMGU`, with `Ψ = [−c(X), +e(X)] + [+c(a)]` and `Ψ′ = [−e(b)] + [−e(a)] + [d]` over #290's
signature, `Ψ` and `Ψ′` are objective, `S` is closed under `op`, (Sep) and (L1) hold and (L2)
fails, and the conclusion of `stagedEntriesAgree_holds` fails: `[−e(b)]` is an entry of
`Ex(Ψ′ ⊎ Ex(Ψ))` and not of `Ex(Ψ′ ⊎ Ψ)`. -/
def PartnersSurviveIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ Ψ.SeparatedFrom Ψ' S ∧
      Ψ.ExposedLinkable Ψ' S ∧ ¬ Ψ.PartnersSurvive hMGU Ψ' S ∧
      rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S
        (Quotient.mk _ starEB) ∧
      ¬ rayInjectiveExecutionEntries hMGU (Ψ'.disjointUnion Ψ) S (Quotient.mk _ starEB)

open StuckStarCounterexample RigFails in
/-- **Row 7 of Table `tab:irredundance`, "(Rig), counts"** (target): for every `hMGU`, with
`Ψ = [+b, −b, +e]` and `Ψ′ = [−e, a] + [−e, d]` over #291's signature (`a` and `d` plain), `Ψ`
and `Ψ′` are objective, `S` is closed under `op`, (Sep), (L1) and (L2) hold and (Rig) fails, and
the conclusion of `stagedExpansionInjective_holds` fails: the expansion on classes is not
injective. -/
def RigidIrredundant : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    Ψ.Objective ∧ Ψ'.Objective ∧ OpClosed S ∧ Ψ.SeparatedFrom Ψ' S ∧
      Ψ.ExposedLinkable Ψ' S ∧ Ψ.PartnersSurvive hMGU Ψ' S ∧ ¬ Ψ.Rigid hMGU Ψ' S ∧
      ∀ (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S),
        ¬ Function.Injective (stagedExpansionClass hMGU hL1 hL2)

end TranscendentalSyntax.SourceStellar.StagedExecutionWitnesses
