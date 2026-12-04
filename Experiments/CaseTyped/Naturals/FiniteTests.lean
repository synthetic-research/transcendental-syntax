import Experiments.CaseTyped.Naturals.Sorts
import Experiments.CaseTyped.Realisation

/-!
# R_c⁺ with N: no finite family of placed sequent tests certifies membership at `⊢ N^⊥, 1`, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the smallest
Lean experiment of agent FC's conjecture FG (#58, question III, judgment: when finite evidence
justifies orthogonality to every test): in R_c⁺, some finite family of sequent tests is passed only
by members exactly when the input type has finitely many closed values. It states FG's direction at
`N`, at the sequent `⊢ N^⊥, 1`, and, as the contrast, its other direction at the finite generated
types. Statement first: this module holds the definitions and every target as a `def … : Prop`,
with no proof; the statements were committed before any proof (0e1f2510). All six are proved, in
`CaseTyped.Naturals.FiniteTestsProofs`, each as stated. Every name is in the namespace
`Naturals.FiniteTests`.

**The regime.** R_c⁺ at `N` (`natSignature`), with its own pole `P_sh` (`PSh`: in `𝒰_c`, the correct
saturated `D_c`-diagrams of the pair form exactly one trace-shadow class, with finitely many),
convention (b) of RJ's record; the sequent `⊢ N^⊥, 1` at the arrows' placement
(`arrowPlacement a b`, with `κ a = N` and `κ b = 1`), whose tests are, as `arrowSequentTests`
characterises them (proved in `CaseTyped.Roles`), the unions `P ⊎ (Q ⊎ ∅)` of a member `P` of
`⟦N⟧` at the input `(0, [])` and a co-point `Q` of `1` at the output `(1, [])`. By IC3 at N
(`typeMembersNat`), `P` is, up to `~E`, a point `[−i(t)]` with `t ∈ T_N`, a numeral `sⁿ(z)` or a
tail `sⁿ(y)`: the test's point (`SequentTestPoint`).

**The hole arrow** (`holeArrow m`; FC §5): `f_m = Σ_{j<m} [+i(sʲ0), −o(⋆)] + [+i(s^{m+1}x), −o(⋆)]`,
DT's split (`groundSplit`) of the guards `holeGuards m`, the numerals below `m` and the tail
`s^{m+1}(x₀)`, each with the output `⋆`. Its guards are pairwise apart, and cover every closed
value of `N` but `m`.

**The statements**, numbered by the brief's items.
1. `holeArrowNonMember`: `holeArrow m` is R_c-shaped, is not exhaustive at its input, and is not a
   member of `⊢ N^⊥, 1`.
2. `holeArrowPasses`: it passes every sequent test whose point has a closed instance other than `m`
   (`AvoidsAt m`): FC's step 2. A failed test of that kind would refute FC's argument.
3. `holeArrowFailsAt`: it fails every sequent test whose point is the closed numeral `m`
   (`PointAt m`), whatever its co-point: FC's step 3, which cites the case of the co-point `∅`.
   With items 2 and 3, `holeArrowVerdict`: against the sequent tests it fails exactly those, a
   sequent test being passed iff its point is not the closed numeral `m`; FC's "only".
4. `noFiniteGabaritNat`: for every finite family of sequent tests of `⊢ N^⊥, 1`, given as a list,
   some R_c-shaped constellation that is not a member passes all of them: FC's conclusion, the
   direction (⇒) of FG at `N → 1`.
5. `finiteGabaritGen`, the contrast: between generated types, some list of `2|V_A|` sequent tests is
   passed exactly by the members (`arrowSequent_iff_pointTests`, `CaseTyped.Members`): FG's
   direction (⇐) at the generated types.

**What it means.** At `⊢ N^⊥, 1`, under `P_sh`, no finite family of placed sequent tests, a fixed
gabarit in Girard's sense, certifies membership; between the original generated types a finite
family does (item 5). Membership at `N` is still characterised by `RcShaped ∧ ExhaustiveAt`
(`arrowSequent_iff_rcShaped_exhaustiveAt_nat`), a candidate symbolic certificate instead of a fixed
finite battery of sequent tests; a decidable checker for it, and the soundness, completeness and
composition of its certificates, are separate claims. The witness of item 4 is R_c-shaped, so
shape alone is not enough: exhaustiveness is what the tests cannot see. The failure is not only
`N`'s cardinality: a test whose point has a variable observes that some instance succeeds, not that
every instance is covered. Nothing here excludes raw tests outside `placedTestsC`, an
object-dependent testing procedure, another observation or a compound test language.

**Source contract.**
- FC's study (#58 record 7411803118), `evidence/certification-FC/certification.md` on
  `research/c3-judgment-evidence` at 37800462, read from the copy in the porter's notes: §5, ll.
  221–246 (conjecture FG, l. 223; the hole fixture and its three steps, ll. 227–234; the dependence
  on the regime, l. 235; what would refute it, l. 237; the experiment, ll. 239–246); §2, R2, ll.
  103–113 (members by shape, and the finite criterion at the generated types, l. 105).
- The Lean lemmas FC's argument cites, at main e4b29ddb: `CaseTyped.InternalCompleteness`'s
  `exists_correctSaturated_arrowPair` (l. 1489), `pSh_arrowPair` (l. 1580) and
  `not_shadowClassCount_one_arrowPair` (l. 1599); `CaseTyped.ErasureInvariance`'s
  `psh_iff_of_erasedEquivalent` (l. 1302); `CaseTyped.Roles`' `arrowSequentTests_holds` (l. 707);
  `CaseTyped.Naturals.Members`' `arrowSequent_iff_rcShaped_exhaustiveAt_nat` (l. 72);
  `CaseTyped.Members`' `arrowSequent_iff_pointTests` (l. 1353).

**What is not claimed.**
- *Nothing about RJ's convention (a)*, counting per closed instance, under which, FC notes, one
  generic test would see every hole (FC §5, l. 235): every statement here is under `P_sh`.
- *Nothing about P4's extension* E-rec, its internal sites or B_rec.
- *Nothing beyond `⊢ N^⊥, 1` and the finite generated types*: not FG at other types of `M_c^N`, not
  its direction (⇐) at N's finite types, which needs a transfer through conservativity (FC §5, l.
  226, "[to do]"), and not FG as an iff.
- *No minimality* of the `2|V_A|` tests at the generated types.
- *No closure of any gate*, and no change to Gate 0, to any target, or to the statements of #557 to
  #577: every declaration here is new.

**Reading choices.**
- *A finite family of tests is a list* of constellations, each a sequent test
  (`placedTestsC κ (arrowPlacement a b)`); repetitions do no harm.
- *A test's point* is read through `arrowSequentTests`' decomposition and IC3: `T = P ⊎ (Q ⊎ ∅)`
  with `P ~E [−i(t)]`, `t ∈ T_N` under `Γ` (`SequentTestPoint T Γ t`). Its closed instances are
  `t`'s instance set under `Γ`, which at `N` does not depend on `Γ`.
- *The tests at the closed point `m`* (`PointAt m`) are those whose point is `[−i(sᵐz)]` up to `~E`,
  with any co-point; FC writes them `[−i(sᵐ0)] ⊎ Q`.
- *The hole arrow's tail variable* is `x₀`, under `tailCtx`, every variable of sort `N`, and its
  output is `⋆` (`unitTerm`), with no variable.
- *The witness of item 4 is asked to be R_c-shaped*, a strengthening of the brief's "some
  constellation that is not a member".
- *`holeArrowVerdict` is added* beside the brief's items: FC's step 3 says "only", which items 2 and
  3 give with the dichotomy of a test's point.
- *The contrast's family* is given by its length, `2 * (genValues A).length`, `genValues A` listing
  `V_A` once each (`mem_genValues_iff`, `genValues_nodup`).

**Choice.** No proof here. `~E` (`LocalisedStellar.ErasedEquivalent`) is defined through R00's
classical erasure, so `SequentTestPoint`, `AvoidsAt` and `PointAt`, and the statements that read
them, `holeArrowPasses`, `holeArrowFailsAt` and `holeArrowVerdict`, depend on `Classical.choice`
through their definitions; by the axiom probe, `holeGuards`, `holeArrow`, `holeArrowNonMember`,
`noFiniteGabaritNat` and `finiteGabaritGen` do not.

**Ledger** (plan §4). Scope: naturals. Support, definitions of a specification (lean target):
`holeGuards` and `holeArrow` (S3.N), `SequentTestPoint`, `AvoidsAt` and `PointAt` (S0.sequent).
Targets (generated, lean proved, each by its `X_holds` in `CaseTyped.Naturals.FiniteTestsProofs`):
`holeArrowNonMember`, `holeArrowPasses`, `holeArrowFailsAt`, `holeArrowVerdict` and
`noFiniteGabaritNat` (G3.PM, given S0.* and S3.N); `finiteGabaritGen` (G1.rel, given S0.*).
Records: FC's, 7411803118.

**Imports.** `CaseTyped.Naturals.Sorts`, for N's signature, its numerals and tails; and
`CaseTyped.Realisation`, for DT's split `groundSplit`, and through it the regime's definitions
(`placedTestsC`, `arrowPlacement`, `arrowSequent`, `arrowLocation`, `caseType`, `coPoints`, `PSh`,
`RcShaped`, `ExhaustiveAt`, `point`) and the generated types' values `genValues`. No proof module
of this experiment, and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace FiniteTests

/-! ## The hole arrow (FC §5) -/

/-- **The guards of the hole arrow** (support; ledger S3.N; FC §5, l. 229): the numerals `sʲ(z)`,
`j < m`, then the tail `s^{m+1}(x₀)`. They cover every closed value of `N` but `m`. No choice. -/
def holeGuards (m : Nat) : List (Term signature) :=
  (List.range m).map numeral ++ [succIter (m + 1) (.var 0)]

/-- **The hole arrow `f_m`** (support; ledger S3.N; FC §5, l. 229: "f_m = Σ_{j<m} [+i(s^j 0), −o(⋆)]
+ [+i(s^{m+1} x), −o(⋆)]"): DT's split `groundSplit` of `holeGuards m`, each guard with the output
`⋆`, the star of the `k`-th guard at `k`. A constellation at the arrows' input `(0, [])` and output
`(1, [])`; its tail guard is not ground, so `groundSplit`'s lemmas that ask closed guards are not
used for it. No choice. -/
def holeArrow (m : Nat) : RawConstellation signature :=
  groundSplit (holeGuards m) fun _ => unitTerm

/-! ## The sequent tests of `⊢ N^⊥, 1` and their points -/

/-- **A sequent test of `⊢ N^⊥, 1` with the point `[−i(t)]`** (support; ledger S0.sequent;
`arrowSequentTests`, B18; IC3 at N, `typeMembersNat`): `T = P ⊎ (Q ⊎ ∅)` with `P` a member of
`⟦N⟧` at the input `(0, [])` and `Q` a co-point of `1` at the output `(1, [])`, as
`arrowSequentTests` characterises the sequent's tests, and `P` erasure-equivalent to the point
`[−i(t)]`, `t ∈ T_N` under `Γ`. It reads `~E`, so it depends on `Classical.choice` through `~E`'s
definition. -/
def SequentTestPoint (T : RawConstellation signature) (Γ : SortCtx natSignature)
    (t : Term signature) : Prop :=
  ∃ P Q, caseType sortNat (rootSite 0) P ∧ coPoints (S := natSignature) .one (rootSite 1) Q ∧
    T = P.disjointUnion (Q.disjointUnion (emptyConstellation signature)) ∧
    InT natSignature Γ sortNat t ∧ LocalisedStellar.ErasedEquivalent P (point (rootSite 0) t)

/-- **A sequent test whose point has a closed instance other than `m`** (support; ledger S0.sequent;
FC §5, l. 232, step 2): some point `[−i(t)]` of the test, `t` under `Γ`, has a closed instance `v`
(`InstanceSet`) other than the numeral `m`. Choice through `SequentTestPoint`. -/
def AvoidsAt (m : Nat) (T : RawConstellation signature) : Prop :=
  ∃ Γ t v, SequentTestPoint T Γ t ∧ InstanceSet natSignature Γ t v ∧ v ≠ numeral m

/-- **A sequent test at the closed point `m`** (support; ledger S0.sequent; FC §5, l. 233, step 3,
"[−i(s^m 0)] ⊎ Q"): its point is the closed numeral `sᵐ(z)`, with any co-point. Choice through
`SequentTestPoint`. -/
def PointAt (m : Nat) (T : RawConstellation signature) : Prop :=
  ∃ Γ, SequentTestPoint T Γ (numeral m)

/-! ## The statements at `⊢ N^⊥, 1` -/

/-- **The statement: the hole arrow is an R_c-shaped non-member** (target, proved in
`CaseTyped.Naturals.FiniteTestsProofs`: `Naturals.FiniteTests.holeArrowNonMember_holds`; ledger
G3.PM, given S0.* and S3.N; FC §5, l. 231, step 1: "f_m is R_c-shaped and misses exactly m, so it is
no member (R2)"): at every assignment with `κ a = N` and `κ b = 1`, and every `m`, `holeArrow m` is
R_c-shaped at the arrows' placement, is not exhaustive at its input, and is not a member of
`⊢ N^⊥, 1`. -/
def holeArrowNonMember : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat), κ a = some sortNat →
    κ b = some .one → ∀ m : Nat,
      RcShaped κ (arrowPlacement a b) (holeArrow m) ∧
        ¬ ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) sortNat (holeArrow m) ∧
        ¬ arrowSequent κ a b (holeArrow m)

/-- **The statement: the hole arrow passes every sequent test whose point has a closed instance
other than `m`** (target, proved in `CaseTyped.Naturals.FiniteTestsProofs`:
`Naturals.FiniteTests.holeArrowPasses_holds`; ledger G3.PM, given S0.* and S3.N; FC §5, l. 232,
step 2: "Some guard covers that instance and gives a correct saturated diagram, so f_m passes"),
under `P_sh` at `{i : N, o : 1}`. A test of that kind that `holeArrow m` fails would refute FC's
argument. -/
def holeArrowPasses : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat), κ a = some sortNat →
    κ b = some .one → ∀ (m : Nat) (T : RawConstellation signature), AvoidsAt m T →
      PSh (arrowLocation κ a b) (holeArrow m) T

/-- **The statement: the hole arrow fails every sequent test at the closed point `m`** (target,
proved in `CaseTyped.Naturals.FiniteTestsProofs`: `Naturals.FiniteTests.holeArrowFailsAt_holds`;
ledger G3.PM, given S0.* and S3.N; FC §5, l. 233, step 3: "Only [−i(s^m 0)] ⊎ Q is failed
[not_shadowClassCount_one_arrowPair]"), under `P_sh`, whatever the test's co-point: `∅`, the case
that `not_shadowClassCount_one_arrowPair` reads, `ε`, or an exhaustive split. -/
def holeArrowFailsAt : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat), κ a = some sortNat →
    κ b = some .one → ∀ (m : Nat) (T : RawConstellation signature), PointAt m T →
      ¬ PSh (arrowLocation κ a b) (holeArrow m) T

/-- **The statement: against the sequent tests, the hole arrow fails exactly the tests at `m`**
(target, proved in `CaseTyped.Naturals.FiniteTestsProofs`:
`Naturals.FiniteTests.holeArrowVerdict_holds`; ledger G3.PM, given S0.* and S3.N; FC §5, l. 233,
"Only [−i(s^m 0)] ⊎ Q is failed"): every sequent test of `⊢ N^⊥, 1` is passed by `holeArrow m`
under `P_sh` iff its point is not the closed numeral `m`. -/
def holeArrowVerdict : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat), κ a = some sortNat →
    κ b = some .one → ∀ (m : Nat) (T : RawConstellation signature),
      placedTestsC κ (arrowPlacement a b) T →
        (PSh (arrowLocation κ a b) (holeArrow m) T ↔ ¬ PointAt m T)

/-- **The statement: no finite family of sequent tests certifies membership at `⊢ N^⊥, 1`**
(target, proved in `CaseTyped.Naturals.FiniteTestsProofs`:
`Naturals.FiniteTests.noFiniteGabaritNat_holds`; ledger G3.PM, given S0.* and S3.N; FC §5,
l. 234, step 4: "A finite 𝒯₀ names finitely many closed numerals, so some f_m passes it"; l. 223,
conjecture FG, its direction (⇒) at `N → 1`): for every list of sequent tests of `⊢ N^⊥, 1`, some
R_c-shaped constellation that is not a member passes every test of the list under `P_sh`. -/
def noFiniteGabaritNat : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat), κ a = some sortNat →
    κ b = some .one → ∀ l : List (RawConstellation signature),
      (∀ T ∈ l, placedTestsC κ (arrowPlacement a b) T) →
        ∃ f, RcShaped κ (arrowPlacement a b) f ∧ ¬ arrowSequent κ a b f ∧
          ∀ T ∈ l, PSh (arrowLocation κ a b) f T

/-! ## The contrast at the finite generated types -/

/-- **The statement: at the generated types, `2|V_A|` sequent tests certify membership** (target,
proved in `CaseTyped.Naturals.FiniteTestsProofs`: `Naturals.FiniteTests.finiteGabaritGen_holds`;
ledger G1.rel, given S0.*; FC §5, l. 226, "(⇐) is `arrowSequent_iff_pointTests` at the generated
types"; FC §2, R2, l. 105): between generated types `A` and `B`, at every assignment, some list of
`2 * (genValues A).length` sequent tests of `⊢ A^⊥, B` is passed under `P_sh` exactly by the
members. `genValues A` lists `V_A` once each, so the length is `2|V_A|`. -/
def finiteGabaritGen : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B →
      ∃ l : List (RawConstellation signature), l.length = 2 * (genValues A).length ∧
        (∀ T ∈ l, placedTestsC κ (arrowPlacement a b) T) ∧
        ∀ f, arrowSequent κ a b f ↔ ∀ T ∈ l, PSh (arrowLocation κ a b) f T

end FiniteTests

end TranscendentalSyntax.MLL.CaseTyped.Naturals
