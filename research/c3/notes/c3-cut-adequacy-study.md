# C3: cut elimination against execution and the located semantics (scoping study)

Base: main `2cd73b0` (after #337), worktree `$S/f-adeq`. Probes: `$S/f-adeq/Probe/CutAdequacyProbe.lean` and `$S/f-adeq/Probe/LocatedViciousProbe.lean`. Both compile with `lake env lean` against the built `.lake`. They contain no `sorry` and no `native_decide`, and `#print axioms` on their headline theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

Evidence labels: **Lean (main)** means a declaration on main; **Lean (probe)** means one of the two probes; **by hand** means an argument not checked in Lean; **source** means a quotation.

## 1. The question

What is the first theorem to prove that connects cut elimination with execution or with the located semantics, aiming at ES2022 Thm 6.12 and thesis §70.5? Three pieces are missing:
- the existence of a reduction to a cut-free normal form (`executionEntries_cutElimination` assumes a supplied `CutStep.Reduces R S`);
- a relation between the located composite `Ex(P ⊎ K_A ⊎ Q)` of #312–#330 and the vehicle of the cut-eliminated structure;
- any cut rule in #321's `Derivation`.

## 2. The statements as printed

**ES2022 (arXiv 2207.08465; printed page numbers):**
- **Lemma 4.18** (p. 36): "Let R be a proof-structure such that R ↝ S. We have Ex(Φ^comp_R) = Ex(Φ^comp_S)."
- **Thm 4.19** (p. 37): "For an MLL+MIX proof-net R of normal form S, we have Ex(Φ^comp_R) = Φ^ax_S." Its proof: "a consequence of Lemma 4.18 by induction of the number of cut-elimination steps from R to S". The existence of `S` is presupposed ("of normal form S").
- **Example 4.21** (pp. 37–38), the incorrect cut elimination: the cycles of `D[Φ^comp_S]` "yield infinitely many saturated correct diagrams, all actualising into []". Thesis Example 67.5 (p. 310) is the same.
- **Thm 6.7** (p. 54): "Let ⊢ S : Γ be an MLL+MIX proof-net and Ω a basis of interpretation. We have Ex(Φ^ax_S ⊎ Φ^cut_S) ∈ ⟦⊢ Γ⟧_Ω." Its cut case (p. 55): "If the proof has cuts, then by Theorem 4.19, we can execute its translation … so that the normal form corresponds to the normal form of the proof."
- **Thm 6.12** (p. 56): "Full soundness for MLL. Let ⊢ S : Γ be an MLL proof-net and Ω a basis of interpretation. We have Ex(Φ^ax_S ⊎ Φ^cut_S) ∈ ⟦⊢ Γ⟧_Ω." The orthogonality is `⊥^1` or `⊥^R` (§6.2: "we only mean ⊥1 or ⊥R whenever ⊥ is written"). The proof is "exactly the same as for Theorem 6.7" except for the axiom case, so its cut case also rests on Thm 4.19.
- **§6.3 Adequacy** (pp. 57–58): "Adequacy is therefore a direct consequence of full soundness (cf. Theorem 6.12) since: we are able to simulate cut-elimination for proof-structures (cf. Theorem 4.18); … the cut-elimination is known to hold for proof-nets." The source writes "Theorem 4.18"; it means Thm 4.19. No separate adequacy theorem is stated.

**Thesis v2 (HAL tel-04179276v2; printed page numbers):**
- **§67.10** (p. 314): "For an MLL+MIX proof-net R such that R ⇝* S with S in normal form, we have AEx(Φ^comp_R) ≃_S Φ^ax_S." Here `≃_S` is §67.7's structural equivalence: a bijection of stars that keeps star sizes and the matchability relation ▷◁. That is closer to counting classes up to presentation than to sets.
- **§70.4** (p. 333): cut elimination means "for all well-formed vehicles Φ, Φ′, we have Φ ⊥R Φ′. This is not always the case … This is where correctness tests are needed."
- **§70.5** (p. 333): "Theorem (Multiplicative adequacy). Let Φ and Φ′ be two well-formed vehicles. If ⊢ Φ⁺ : Γ and Φ′⁺ : Γ⊥, then Φ ⊥R Φ′ ⊎ Ψ where Ψ is a constellation of fully negative adapters (representing cuts). Proof. This is another formulation of Theorem 67.10."
  - `⊢ Φ : Γ` is §69.22's Usine typing (p. 327): Φ is in `Ex(Φ^φ_⊢Γ ⊎ Φ_µ)^⊥` for all switchings `φ`.
  - "Well-formed vehicle" is §69.27 (p. 328): finite, binary stars, pairwise non-unifiable rays, and so on.
  - `⊥R` (§70.2, p. 332) asks that "the normal form is the star of roots".
- **§70.17** (p. 335) and **§70.23** (p. 338) are Thms 6.7 and 6.12 with `Ex(Φ^comp_S)`. Their cut case cites §67.10.

**The precise relation all four rely on** is Thm 4.19 / §67.10: `Ex(Φ^comp_R) ⋈ Φ^ax_nf(R)`, where `⋈` is `=` in ES2022 (no reading stated) and `≃_S` in the thesis, and `R` is assumed to have a normal form. Thm 6.12 and §70.5 add nothing about cut elimination itself. They compose Thm 4.19 with cut-free soundness, and §70.5 with Usine typing as well.

## 3. What main has (Lean (main))

- **Thm 4.19 as a simulation along a supplied reduction**, on sets of entries, for `{±c}`, under `hMGU` (`executionEntries_cutElimination{,_vehicle}`). Its hypotheses are `computationalContent? = some ΦR`, `CutStep.Reduces R S` and `S.cuts = []`. No typing or correctness is assumed. Typed implies the content is constructed (`computationalContent?_isSome_of_wellTyped`).
- **Steps keep the shape:** `CutStep.wellTyped` and `CutStep.wellFormed` (typed), and `CutStep.conclusions`.
- **The ax/cut step needs `u ≠ y`.** Example 4.21's reduct is irreducible (`example421_irreducible`), and `compoundAxiom_no_cutFree` is the untyped failure.
- **The located cut:** `cutWiring A k m` is leafwise, one star `[−(k,π), −(m,π)]` per leaf route.
  - `Consumes`.
  - #322–#330's membership `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦⊢ Γ, Δ⟧` for cut-free derivation vehicles, counting classes, linear base, over flip-closed axiom-adequate bases.
- **Composite against normal form, instance by instance:** the composite has been computed against a separately computed normal form only in calibrations:
  - #312 `LocatedCompositionExamples.composite_execution` (atomic cut, tied to `CutStep` by `cutPair_reduces`);
  - #324 `DerivationCutExamples.composite_execution` (a ⊗/⅋ cut on `A = (X₀^⊥⊗X₀) ⅋ (X₁^⊥⊗X₁)`; its normal form is computed by hand, not by `CutStep`).
- **Tools:** #335's `ComponentEntries` (tree components' entries, execution by fibres, counting classes) and `AtMostOnePartner.finiteClasses_iff_dependencyAcyclic` (#292).

## 4. Gap analysis

### 4.1 Termination and normal forms (question 2)

**Termination and progress are cheap.** Lean (probe):
- `live_length_lt`: every `CutStep` shortens `live`. The ends of a cut are live; no typing is needed.
- `exists_irreducible_reduct`: every structure reduces to an irreducible one, by well-founded recursion, with no hypothesis.
- `exists_step_of_cut`: a well-formed structure with a cut and `NoViciousCircle` (no cut joins the two ends of one axiom) has a step. Def 4.1 allows only par/tensor and atom/atom cuts, so these are the only stuck shapes.
- `exists_cutFree_of_invariant`: any predicate kept by `CutStep` that gives `WellFormed ∧ NoViciousCircle` yields a cut-free reduct.

Size, not link count, is the measure: each step removes two live positions.

**The missing piece is the invariant.** Two candidates:
- **(I-a) `WellTyped ∧ CorrectMIX`.** ES2022's own hypothesis ("proof-net"). `CorrectMIX ⇒ NoViciousCircle` is cheap (by hand: an axiom and a cut on the same pair are parallel edges in every switching, and `HasCycle` counts them). Preservation of `CorrectMIX` by both steps is the classical argument (by hand; sketch: a cycle in the reduct's switching through one or both new edges lifts to one in `p`'s, with the par switched to the side the cycle uses). In Lean it is walk surgery on `SwitchingGraphWalks`' dart lists, through `List.erase` and the re-indexed `choices` of `pars.erase q`. Cost: medium–heavy.
- **(I-b) `WellTyped ∧ CutAcyclic`**, where `CutAcyclic` is the absence of cycles in the **atom/cut graph**: atoms, axiom edges, and leaf-cut edges `a — b` when `address? a = (x, π)`, `address? b = (y, π)` and `(x, y)` is a cut.
  - The ⊗/⅋ step leaves this graph unchanged: by hand, from `address?_reduceTensorPar` (Lean (main)).
  - The ax/cut step contracts the path `u – x – y – v` to `u – v`: by hand, from `address?_reduceAxiom`.
  - A vicious circle is a 2-cycle.
  - Every vertex has one axiom edge and at most one cut edge, so cycles alternate and acyclicity is the absence of a periodic point of the partial map `σ = ax ∘ cut`, which is decidable.
  - Cost: medium. It is cheaper than (I-a) because it needs no switchings.

**Characterisation** (by hand). For a well-typed `R`, `R` reduces to a cut-free structure ⇔ every maximal reduction from `R` ends cut-free ⇔ `CutAcyclic R`.
- (⇐) by (I-b).
- (⇒): a cycle keeps its parity and shrinks by two at each contraction through it. It never vanishes, and a cut-free structure has no cut edges. So any cycle eventually becomes a vicious circle that stays.

`CorrectMIX ⇒ CutAcyclic` follows (by hand) from (I-a)'s preservation and this characterisation. It is not cheaper than (I-a).

**Confluence or uniqueness is not needed.** Existence and Thm 4.19 already make the normal form's vehicle unique on sets of entries: `vehicle_starEntries_unique`, Lean (probe), is two lines from `executionEntries_cutElimination_vehicle`. Syntactic uniqueness up to isomorphism holds by hand (the normal form's axioms are the path composition of the atom/cut graph, invariant under both steps) but is not needed for Thm 4.19, 6.7, 6.12 or §70.5.

### 4.2 Does Thm 4.19 with `cutWiring` give `Ex(V ⊎ K) ≃ V_nf` at the located level? (question 3)

**Not by composition.** By hand, three mismatches:
1. **Colours and terms differ.** Thm 4.19 is about Def 4.17's content: rays `±c.p_v(π·X)` at position colours (`selectC`), one cut star per cut at its root, duplicated by unification (the source's Lemma 4.18 proof). The located composite has stable sites `(k, π)` and one cut star per leaf.
2. **Readings differ.** Thm 4.19 is on sets of entries (Lemma 4.18's ax/cut case is proved as sets, #191/#195). The located results are counting classes, so composition would at best give sets.
3. **No structure is built.** No proof structure with a cut is built from two linkings, so "the cut-eliminated structure" of `P ⊎ K_A ⊎ Q` is not yet an object.

**The direct route is shorter**, and it uses the same hypothesis as (I-b) (by hand). `P ⊎ K_A ⊎ Q` is a list of binary stars, each signed site at most once, so `D[·; selectStable]` has degree ≤ 2.
- Its graph is the atom/cut graph of the cut structure: `K_A` is leafwise. So `DependencyAcyclic (P ⊎ K_A ⊎ Q) ⇔ CutAcyclic`.
- Acyclic components are paths with two free ends, which is `ComponentEntries`' tree case. With the fibre map "star ↦ its path", `Ex(P ⊎ K_A ⊎ Q) ≃ linkingVehicle (L_P ⋈_A L_Q)`, counting classes, up to presentation. Here `⋈_A` composes paths, and `linkingVehicle` is #315's vehicle of a linking.
- The syntactic counterpart is that the normal form's axioms are `L_P ⋈_A L_Q`: the path-composition invariant of §4.1.

So a located Thm 4.19 is: (I-b) existence, plus the path-composition invariant, plus the fibre computation. It is stronger than main's version (classes, not sets). The cycle case fails on both sides, in matching ways:
- **Syntax:** a stuck vicious circle. Lean (main): `example421_irreducible`; Lean (probe): `doubleCut_no_cutFree`.
- **Located:** `¬ FiniteClasses`. Lean (probe): `vicious_not_finiteClasses`, the 2-cycle `[+s₀,+s₁] ⊎ [−s₀,−s₁]`. Covers give infinitely many `[]` classes (Lean (main), `CyclicCovers`).
- **Sets of entries** see only `{[]}` (Lean (main), `CyclicCoversExamples.loop_singleEntry` for #202's loop). So the sets reading cannot tell a stuck cut from an empty normal form.

Hypotheses needed: `CutAcyclic` (equivalently `DependencyAcyclic` of the composite), binary one-variable stars at distinct signed sites, and typing (so that leaf routes of `A` and `A^⊥` match). Correctness is needed only to *derive* `CutAcyclic` (by hand, via (I-a)). For #330's derivation inputs, `CutAcyclic` holds by hand (the cut of two correct nets is correct) but is not proved in Lean.

### 4.3 Derivations with a cut rule (question 4)

- **Adding a rule.** `Derivation.cut : Derivation (A :: Γ) → Derivation (A.dual :: Δ) → Derivation (Γ ++ Δ)` is easy to add.
- **Cut elimination there** is Gentzen's argument: key cases for ax, and for ⊗/⅋ against ⅋/⊗, plus commutations past ⅋, ⊗, MIX and the position-indexed `exch`. Its termination measure is lexicographic (cut rank, heights). By hand it is heavy: list contexts and `exch` multiply the commutative cases, about 2000+ lines.
- **It does not avoid the located computation.** To say that the *execution* of a derivation with cuts is the cut-free vehicle, one still needs `Ex(P ⊎ K_A ⊎ Q) ≃ linkingVehicle(…)` and that derivation cut elimination composes linkings. Neither is cheaper than §4.2.
- **Its gain is the root of Fig 24.** Figure 24 with cuts, and Def 4.24's certifiability with cuts, become statable.

The structure-level route reuses `CutStep`, Lemma 4.18, Thm 4.19, `address?` transport and the probe's skeleton. **Structure-level first; derivations later**, and only for Fig 24.

### 4.4 Thm 6.12 and §70.5 themselves

- **Thm 6.12's orthogonality is out of the located model's reach.** Its `⊥^1`/`⊥^R` has no located behaviour (the located pole is `O_L`, MIX; #337's `StrictOne` is a set, not a behaviour). The honest located target is **Thm 6.7 with cut** (MIX): for a typed `CorrectMIX` structure with cuts, its located execution is in `⟦⊢ Γ⟧`. That is located Thm 4.19 + #328's cut-free soundness + presentation invariance of membership.
- **§70.5 read formula by formula is false** (by hand, half in Lean). Read with one adapter per formula of `Γ` against `Γ⊥`, it fails for `Γ = X₀, X₀^⊥`. Both axiom vehicles are typed, yet the composite structure (`doubleCut`) is well typed, not `CorrectMIX`, and has no cut-free reduct (Lean (probe)). Its located composite is a closed 4-cycle with infinitely many `[]` classes, so it is not `⊥R` counting classes (by hand, from `CyclicCovers`).
- **Read with `Γ⊥` as `(⅋Γ)⊥`**, Φ′ is a test, not a proof's vehicle, and the statement is §68's testing direction, not cut elimination.

Either way, §70.5 should not be a target as printed. The adequacy content worth formalising is ES2022 §6.3's: "Thm 6.12 because Thm 4.19 and normal forms exist".

## 5. Candidate statements

| # | Statement (reading) | Status |
| --- | --- | --- |
| C1 | `WellTyped ℓ R ∧ CutAcyclic R → ∃ S, Reduces R S ∧ S.cuts = [] ∧ WellTyped ℓ S` | **true**, by hand (§4.1); the skeleton is Lean (probe), the invariant open |
| C2 | C1 + main's Thm 4.19: entries of `Ex(Φ^comp_R)` = `starEntries` of `S`'s vehicle, no supplied reduction (sets of entries) | **true** given C1; Lean (probe) `cutElimination_vehicle_of_invariant` |
| C3 | Two cut-free reducts' vehicles have equal entries (sets) | **true**, Lean (probe) `vehicle_starEntries_unique` |
| C4 | `WellTyped R → ¬ CutAcyclic R → ∀ S, Reduces R S → S.cuts ≠ []` | **true**, by hand; instances Lean (`example421`, `doubleCut`) |
| C5 | `WellTyped ∧ CorrectMIX → CutAcyclic` (hence C1 for proof-nets, ES2022's hypothesis) | **true**, by hand; open, medium–heavy |
| C6 | Located: `DependencyAcyclic (P ⊎ K_A ⊎ Q) → Ex(P ⊎ K_A ⊎ Q) ≃ linkingVehicle (L_P ⋈_A L_Q)`, counting classes, up to presentation | **true**, by hand (paths via `ComponentEntries`); instances Lean (#312, #324) |
| C7 | C6 without acyclicity | **false**: `vicious` has infinitely many classes, Lean (probe) |
| C8 | Thm 4.19 lifted to counting classes via main's sets result | **open/unsuited**: the ax/cut case is only sets (#191); go through C6 instead |
| C9 | §70.5 formula by formula, `⊥R` counting classes | **false**, by hand (`doubleCut`; its syntactic half Lean (probe)) |
| C10 | Located Thm 6.7 with cut: typed `CorrectMIX` `R` with cuts, located execution `∈ ⟦⊢ Γ⟧` | **true**, by hand, from C5 + C6 + the path invariant + #328; open |
| C11 | Thm 6.12 as printed (`⊥^1`/`⊥^R`) in the located model | **open/blocked**: no MLL located behaviour |

## 6. Probes

- `Probe/CutAdequacyProbe.lean` (about 230 lines), on `ProofStructure`/`CutStep` as on main:
  - `live_length_lt`, `exists_irreducible_reduct`, `exists_step_of_cut`, `cuts_nil_of_irreducible`, `reduces_invariant`, `exists_cutFree_of_invariant`;
  - `cutElimination_vehicle_of_invariant` (C2) and `vehicle_starEntries_unique` (C3);
  - the calibration `doubleCut`: axioms `(0,1)`, `(2,3)`, cuts `(0,2)`, `(1,3)`. Its facts are `doubleCut_wellTyped`, `doubleCut_not_correctMIX`, `doubleCut_step`, `doubleCut₁_vicious`, `doubleCut₁_irreducible`, `doubleCut_step_cases`, `doubleCut_no_cutFree` and `doubleCut_content`.
- `Probe/LocatedViciousProbe.lean` (about 40 lines): `vicious_not_acyclic` (by `not_dependencyAcyclic_of_parallel`) and `vicious_not_finiteClasses` (by `AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`), on #317's `ofEnds` helpers.
- Not probed: the invariant (I-b) itself, C6's fibre computation, and C5.

## 7. Calibration summary (question 5)

| Example | Normal form | Located composite | Evidence |
| --- | --- | --- | --- |
| Axiom cut `cutPair` (#312) | the axiom `(0,3)` by one `CutStep` | `≃ ξ`, classes | Lean (main) |
| ⊗/⅋ cut, `A = (X₀^⊥⊗X₀)⅋(X₁^⊥⊗X₁)` (#324) | `dQ`'s vehicle | `≃` it, classes | Lean (main); normal form not via `CutStep` |
| Typed compound cut `X₀^⊥ ⊗ X₀` (#322) | axiom `[+(1,l), +(1,r)]` | membership only | Lean (main) |
| Example 4.20 | reduces fully | not built | Lean (main) |
| Example 4.21 | stuck vicious circles | 2-cycle per circle: `¬ FiniteClasses` | Lean (main) + Lean (probe) |
| `doubleCut` (§70.5 shape) | none cut-free | closed 4-cycle | Lean (probe); located half by hand |
| `compoundAxiom` | none cut-free (untyped) | excluded by `WellTyped` | Lean (main) |

## 8. Recommendation: one next PR

**Cut elimination reaches a cut-free normal form on typed structures whose atom/cut graph is acyclic; ES2022 Thm 4.19 without a supplied reduction.** It is new P-modules in the main library (e.g. `ProofStructureNormalisation`), plus one calibration module.

**Statement:**
```lean
def ProofStructure.cutPartner? (p) (a : Fin n) : Option (Fin n)  -- via address? and p.cuts
def ProofStructure.axiomPartner? (p) (a : Fin n) : Option (Fin n)
def ProofStructure.CutAcyclic (p) : Prop   -- no atom a, k ≥ 1 with (axiomPartner? ∘ cutPartner?)^k a = some a; Decidable
theorem CutStep.cutAcyclic (h : CutStep p q) (hT : p.WellTyped ℓ = true) : p.CutAcyclic → q.CutAcyclic
theorem noViciousCircle_of_cutAcyclic : p.CutAcyclic → NoViciousCircle p
theorem exists_cutFree (hT : R.WellTyped ℓ = true) (hA : R.CutAcyclic) :
    ∃ S, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.WellTyped ℓ = true ∧ S.conclusions = R.conclusions
theorem cuts_ne_nil_of_not_cutAcyclic (hT) (hA : ¬ R.CutAcyclic) (h : CutStep.Reduces R S) : S.cuts ≠ []
theorem executionEntries_cutElimination_of_cutAcyclic (hT) (hA) :   -- Thm 4.19, no supplied reduction
    ∃ S V, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.vehicle? = some V ∧
      ∀ ΦR, R.computationalContent? = some ΦR → rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries
theorem vehicle_starEntries_unique …                                -- C3
```
Every theorem also takes `hwf : R.WellFormed = true`, which `WellTyped` does not include.

**Hypotheses:** `WellFormed` and `WellTyped ℓ` (atomic axioms: without them the steps leave Def 4.1, #250), and `CutAcyclic`. There is no correctness hypothesis. The theorem is stronger than ES2022's on incorrect structures without cut cycles, and weaker than "every proof-net" until C5.

**Calibration** (a `Calibration` module):
- Example 4.20 and `cutPair` are `CutAcyclic` (by `decide`), with normal forms obtained from the theorem.
- Example 4.21 and `doubleCut` are not, and have no cut-free reduct (`cuts_ne_nil_of_not_cutAcyclic`, cross-checked against `example421_irreducible` and the probe).
- `compoundAxiom` is outside the hypotheses.
- A cut-free incorrect structure (Figure 29's `figure29`) is `CutAcyclic` but not `CorrectMIX`, to show the hypothesis is not correctness.

**Non-claims:**
- `CorrectMIX ⇒ CutAcyclic` (C5), so not "every MLL+MIX proof-net normalises" as ES2022 presupposes;
- confluence, and syntactic uniqueness of normal forms;
- counting classes for Thm 4.19 (it stays sets of entries);
- any located statement (C6, C10);
- Fig 24 with cuts; Thm 6.7 with cut; Thm 6.12; §70.5.

The docstring should name ES2022 Thm 4.19 / thesis §67.10 and the reading (sets of entries, library ray-injective execution, `hMGU`).

**Cost: medium**, about 1100–1400 lines, one PR:
- the probe's skeleton (about 200 lines, reused);
- the partial maps and decidability (about 150);
- invariance under ⊗/⅋ via `address?_reduceTensorPar`, both directions, plus the typed completeness of trees above cut ends (about 400);
- contraction under ax/cut via `address?_reduceAxiom` (about 250);
- C4 (about 150);
- the Thm 4.19 corollary (about 30);
- the calibration (about 150).

**Why this first:**
- It is the hypothesis Thm 4.19, 6.7, 6.12, §67.10 and §70.17/§70.23 all presuppose.
- It is self-contained on main's `CutStep` and `address?` lemmas.
- Its `CutAcyclic` is, by hand, exactly `DependencyAcyclic` of the located composite. So the next PRs reuse it:
  - (2) the path-composition invariant (normal-form axioms `= L_P ⋈_A L_Q`) and C6 through `ComponentEntries`, giving a located Thm 4.19 counting classes;
  - (3) C5 by `CorrectMIX` preservation;
  - (4) C10, located Thm 6.7 with cut.
