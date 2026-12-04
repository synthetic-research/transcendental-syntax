# Finite correctness: when can finite evidence justify unrestricted usage?

Research agent FC, 2026-12-04. No Lean was built or written. Every Lean reference is at main `e4b29ddb`, read through `git show`; modules are under `TranscendentalSyntax/`, `Experiments/CaseTyped/` (namespace `TranscendentalSyntax.MLL.CaseTyped`, abbreviated `CaseTyped`) or `Calibration/`. Labels: [published] with a quote, [Lean] module and declaration, [record] #58 comment id, [hand] argument written out, [hypothesis], [to do]. Thesis pages are PDF pages (printed page = PDF page − 1). In quotes, mathematical glyphs are transcribed into Unicode.

## 1. The problem, precisely

**Usage.** Let 𝒰 be the finite raw constellations. A judgment `⊢ Φ : Γ` read as usage is

  U(Φ) :⟺ ∀ T ∈ 𝒯(Γ), O(Φ, T),

so the behaviour is 𝒯(Γ)^⊥. Girard: the type is known by "a set of factory tests: this is l’usine" (TS I p. 4), and the programme's aim is "to knit blocks 3 and 4 by showing that l’usine justifies l’usage" (TS I p. 5) [published].

**The tests 𝒯(Γ) in this programme.**
- *MLL, usage:* the pre-tensor of the formulas' tests, `⟦⊢ Γ⟧¹ = negOneAt (placedSites Θ) (placedTests Θ)` [Lean `LocatedOneClassSoundness`: `OneClassBasis.placedTests`, `OneClassBasis.sequent`]. Infinite in general.
- *MLL, usine:* one test per switching, Def 4.27's `p.test? choices`, or the polarised tests of `StrictOneP` [Lean `LocatedOneClassTests`: `StrictOneP`]. Finite: 2^{#⅋}.
- *R_c⁺:* B18's sequent tests `placedTestsC`, a member of ⟦A⟧ at the input with a co-point of B at the output [Lean `Roles`: `arrowSequentTests_holds`]. At N there are infinitely many: closed numerals, `s^k(x)`, `x`; `∅`, `ε`, exhaustive splits.
- *E-rec, convention (b):* the closed sequent tests `(Bas_A ⊙ B^⊥)^⊥` [record 7239353499 §2].
- *B1.5:* the selected subfamilies `TestClass`, `ClosedTestClass`, `SplitOrVarPointTestClass` [Lean `ContextualSufficiency`, `ContextualSufficiencyFull`].

**The observations O.** On `Ex_A(Φ ⊎ T)`, with the colours `A`:
- `⊥fin`: finitely many entries, or finitely many correct saturated classes;
- `⊥1`: exactly one entry, or exactly one class;
- `⊥R`: the entries are exactly the roots' star, or one class whose entry is it.

These are [Lean `Orthogonality`: `OrthogonalFin`, `OrthogonalOne`, `OrthogonalRoots`, `OrthogonalFinClasses`, `OrthogonalOneClasses`, `OrthogonalRootsClasses`] and thesis §69.4 [published]. R_c⁺ uses its own pole `P_sh`: the pair is in 𝒰_c and has exactly one trace-shadow class, with finitely many classes (plan B15, [Lean `Shadows`: `PSh`]).

Which instance uses which observation:
- M1 counts classes, with `⊥R`, and `⊥fin` for MIX;
- M2 uses the one-class pole of the linear universe;
- R1–R3 and E-rec use `P_sh`;
- B1.5 uses the raw observations in both readings.

The reading matters to soundness. On sets of entries, a closed cycle collapses to the one entry `[]`. So the vicious circle is not `CorrectMLL`, yet it passes all its tests for `⊥R` on sets [Lean `Calibration/ProofStructureTestUnionCutsExamples`: `vicious_set_reading`].

**Finite evidence, three grades.**
- **(G) A gabarit:** a finite 𝒯₀ ⊆ 𝒯(Γ) fixed by Γ alone. Verification runs Φ against 𝒯₀. Girard: "The finite set of these ordeals, called the gabarit, depends on the sole conclusions of the net" (TS I p. 10). Eng: "We define a type as a syntactic expression A (representing a type label) associated with a finite set of tests Tests(A) and fix a decidable orthogonality relation ⊥" (thesis §43.13, p. 215) [published].
- **(O) Object-indexed tests:** a finite 𝒯_Φ ⊆ 𝒯(Γ), computable from Φ.
- **(C) A certificate:** a finite object c, with Verify(Φ, c) computable. Examples are a derivation, a size-change closure, or a coverage proof. A fragment F of candidates is fixed, and F must be decidable.

(G) gives (O), and (O) gives (C) when single verdicts against 𝒯_Φ are decidable on F. (O) does not give (G). At N, closed-point tests up to a bound read off the guards decide membership [record 7238822093 §1, compression; hand], but by §5 no gabarit does.

**The properties, relative to F.**
- *Soundness:* Φ ∈ F and Verify(Φ, c) imply U(Φ).
- *Completeness:* Φ ∈ F and U(Φ) imply that Verify(Φ, c) for some c.
- *Decidability:* Verify is computable and F is decidable.
- *Composition:* for Φ : ⊢ Γ, A and Ψ : ⊢ A^⊥, Δ, certificates of Φ and Ψ give one of Cut(Φ, Ψ) : ⊢ Γ, Δ, computably. Cut is a fixed operation: execution of a wired cut, or the cut-union. The usage counterpart is that U of the parts gives U of the cut, which is Girard's adequation, "but a cut-elimination" (TS I p. 5) [published].
- *Invariance* under the equality used for substitution (`≃_c`, `≃_in`). This is where incomplete certificates pay (§3.2).

[hand] If Verify is sound, complete and decidable, then U ∩ F is Σ₁: search for c. It is decidable when c is computable from Φ. So a judgment that is not Σ₁ on F has no such certificates. This is the shape of the limits in §3.1(a)–(c).

**Why this is not the finiteness of one execution.** `⊥fin` and "finitely many classes" observe one pair. Usage is a universal over 𝒯. In R_c⁺ with N, a single verdict against an interface test is undecidable. Yet `≃_c`, a universal over all interface tests, is decidable, and so is membership:
- "f_M ⊥_c T_M ⟺ M does not halt from c₀";
- "membership stays decidable (exhaustiveness, by VIK's compression lemma), and so does ≃_c (equality of computed functions, by Result S)" [record 7238822093 §2, Theorem U].

Eng foresaw it: "it is possible to “trick” tests so to create infinite loops and make effective type checking impossible" (thesis §69.13, p. 326) [published]. Finite evidence for usage therefore cannot simply mean "run finitely many executions".

## 2. The instances already here

| Instance | Usage judgment | Certificate and verification | Sound | Complete | Decidable | Compositional |
|---|---|---|---|---|---|---|
| M1 MLL usine (Thm 4.31) | the switching tests | the structure; `CorrectMLL : Bool` | yes | yes, typed and cut-free | yes, exponential | yes [hand] |
| M2 MLL usage (§6) | `⟦⊢ Γ⟧¹`, all tests | M1 on linking vehicles | yes | on linking vehicles | yes | for derivation vehicles |
| M3 sequentialisation | as M2 | a MIX-free derivation | yes | yes | yes [hand] | yes |
| R1 types at N | `⟦τ⟧ = Bas_τ^⊥⊥` | a sort derivation of `t` | yes | yes | yes [hand] | — |
| R2 arrows at N | `⊢ A^⊥, B` | the syntax: `RcShaped ∧ ExhaustiveAt` | yes | yes, every constellation | yes [hand, record] | yes, for `CaseArrow` |
| R3 semantic determinacy | functional members | the normal form `f°` | yes | for functional members | yes [hand] | yes, via R2 |
| R4 B1.5 census | raw ⊥1, ⊥R, multiplicity over a class | the guarded partition | yes | on the fragment | yes [hand] | yes; minimal kernels no |
| E E-rec | (b)-membership | the size-change closure (SCT) | yes [record] | no (§3) | yes, PSPACE | yes, by cut-union [record] |

**M1. ES2022 Thm 4.31, gate C2 (#214, #240, #242–#244).**
- *Source.* "A proof-structure S such that Concl(S) = {v1, ..., vn} is MLL-certifiable if and only if for all switchings ϕ, we have: Ex(+t.Φ^ax_S ⊎ Φ_S^test(ϕ)) = [p_v1(X), ..., p_vn(X)]" (ES2022 p. 43) [published]. ES2022 frames it as certification: "If testing proof-structures is seen as certifying products in a factory, the correctness criterion also gives them a label/certificate: the sequent they prove" (p. 39) [published].
- *Lean.* For a well-formed, well-typed, cut-free `p`:
  - `p.CorrectMLL = true ↔ p.live ≠ [] ∧ ∀ choices R V, … → PassesTest hMGU p R V`: one correct saturated class, whose entry is the roots' star [Lean `StellarCorrectness`: `ProofStructure.correctMLL_iff_passesTest`];
  - the `⊥R` form [`ProofStructure.correctMLL_iff_orthogonalRootsClasses`];
  - MIX with `⊥fin` [`ProofStructure.correctMIX_iff_orthogonalFinClasses`];
  - with "MLL-certifiable" on the left [Lean `Certifiability`: `ProofStructure.thm4_31_certifiable`, via `thm4_26`].
- *The verification.* `CorrectMLL` is a `Bool` that checks a tree over `allChoices p.pars.length` [Lean `ProofStructures`: `ProofStructure.CorrectMLL`]. The Danos–Regnier switchings are the finite tests.
- *Boundaries.* With cuts and no typing, a structure passes every test and has no labelling [Lean `Calibration/CertifiabilityExamples`: `untypedCorrect_passes`, `untypedCorrect_no_labelling`]. With cuts, the sets-of-entries reading is unsound (`vicious_set_reading`).
- *Supplied:* the gabarit itself. It is "spiritual: depending upon the formula, distinct links will be drawn" (TS I p. 4) [published]. Also supplied are the typing, the colours `±c, ±t`, `hMGU` and the ray-injective execution.
- *Derived:* that the finite gabarit decides correctness and certifiability.

**M2. ES2022 §6, the usage side.**
- *Source.* Soundness, "Ex(Φ^ax_S ⊎ Φ^cut_S) ∈ ⟦⊢ Γ⟧_Ω" (Thm 6.7, p. 54; Thm 6.12, p. 56). The finite tests lie among the tests: "Tests(⊢ Γ) ⊆ ⟦⊢ Γ⟧_Ω^⊥fin" (Lemma 6.8, p. 55). Completeness: "If a constellation Φ ∈ ⟦⊢ Γ⟧_Ω is proof-like w.r.t. ⊢ Γ, then there exists an MLL+MIX proof-net ⊢ S : Γ such that Φ = Φ^ax_S" (Thm 6.11, p. 56; MLL in Thm 6.14, p. 57) [published].
- *Lean, a reconstruction.* Take a one-class basis with `AxiomRealised` and `AtomicTests`, `Γ ≠ []`, and a linking `L` joining dual atoms. Then `Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) ↔ (structureOf Γ L).CorrectMLL = true` [Lean `LocatedOneClassCompleteness`: `OneClassBasis.mem_iff_correctMLL`]. The finite tests are among the tests [`OneClassBasis.polarisedTest_mem_tests`], and usage implies the usine for every constellation [`OneClassBasis.sequent_subset_strictOneP`]. On linkings the usine is `CorrectMLL` [Lean `LocatedOneClassTests`: `correctMLL_iff_strictOneP_of_linking`].
- *The gabarit is dense, on this fragment only.* On linking vehicles, 𝒯₀^⊥ = 𝒯^⊥: Girard's "dense subset, some C0 such that C = C0⊥⊥" and "the adequation of l’usine (C0) w.r.t. l’usage (C)" (TS II pp. 15–16) [published].
- *Off the fragment it fails.* The module records, by hand, that over `atomBasis` `StrictOneP [X]` holds `∅` while `⟦⊢ X⟧¹ = {[+s]}` (docstring of `LocatedOneClassCompleteness`) [hand]. In this reconstruction, that is a counterexample to the analogue of the thesis's unrestricted "Tests(⊢ Γ)⊥ ⊆ ⟦⊢ Γ⟧" (§70.6, p. 334) [published], not to the thesis's statement in its own encoding.
- *Supplied:* the basis conditions; the linear universe; and the typing, since "Membership does not supply `JoinsDual`" [Lean `FixedLabelCertification`: `LocatedBasis.mixCertifiedAs_iff_joinsDual_of_proofLike`]. ES2022 calls even "the wrong linking" proof-like (Example 6.10, p. 56) [published].
- *Derived:* usage ⟺ usine on linking vehicles.

**M3. The derivation as certificate.**
- *Lean.* `(structureOf Γ L).CorrectMLL = true ↔ ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L` [Lean `DerivationConnectedness`: `correctMLL_iff_mixFree_derivable`].
- *Supplied:* the sequent calculus (atomic axioms, list sequents) and `JoinsDual`.
- *Derived:* sequentialisation.
- *Girard demotes it:* "The criterion for a good proof-net is thus not sequentialisation, but cut-elimination" (TS II p. 3) [published].

**R1. Internal completeness at N.**
- *Lean.* At every type of `M_c^N`, the members of `⟦τ⟧` are exactly the points `[−o(t)]` with `t ∈ T_τ`, up to pads. These include the generic, partial and correlated points [Lean `Naturals/InternalCompletenessAt`: `Naturals.typeMembersNat_holds`].
- *The certificate:* a sort derivation of `t`, checked by sort checking.
- *Supplied:* S0.*, the sort N (S3.N), Z2 and the basis of closed points.
- *Derived:* the members.
- *Comparison.* Basaldella and Terui give internal completeness the same role: completeness "is easy once internal completeness (a form of completeness which does not refer to any proof system [21]) for each logical connective has been established" (p. 2) [published].

**R2. Members by syntactic shape (D1-a).**
- *At N.* `arrowSequent κ a b f ↔ RcShaped κ (arrowPlacement a b) f ∧ ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) A f`, for every constellation `f` [Lean `Naturals/Members`: `Naturals.arrowSequent_iff_rcShaped_exhaustiveAt_nat`, with `arrowMembersRcShapedNat_holds`].
- *At the generated types, a finite gabarit for every constellation.* Membership holds iff `f` passes `[−i(c)] ⊎ ∅` and `[−i(c)] ⊎ ε` at every closed `c`, which is 2|V_A| tests [Lean `Members`: `CaseTyped.arrowSequent_iff_pointTests`].
- *Verification.*
  - `RcShaped` is a finite check on finite syntax. Its disjointness clause needs Robinson unification, and its branches are finitely many [hand].
  - At `A = N`, exhaustiveness is a shape check: "a well-sorted family of pairwise non-unifiable guards of N is exhaustive iff it is, up to order, the numerals below some k and one tail s^k(y)" [Lean `Naturals/SplitLemma`: `Naturals.splitLemma_holds`].
  - In general, exhaustiveness is decided by VIK's compression lemma [record 7238822093 §1].
  - No Lean `Decidable` instance exists; the decidability is [hand]/[record].
- *Supplied:* S0.* (typed duality, H3_c, trace shadows, B17–B18) and S3.N.
- *Derived:* the shape, exhaustiveness and the finite criterion.
- *The ceiling.* Members compute only PM functions: "every member computes, on closed inputs, a function in PM" (J1) [record 7239353499 §1]. In Lean, parity has no member [Lean `Naturals/Parity`: `Naturals.parityNoMember_holds`].

**R3. Semantic determinacy at N.**
- *Lean.* An R_c-shaped, exhaustive arrow with a functional relation is `≃_c` to a case-defined arrow with the same relation. The witness is the computable normal form `freshNormalNat` [Lean `Naturals/Normalisation`: `Naturals.semanticDeterminacyNat_holds`, `caseArrow_freshNormalNat`].
- *Functionality is syntactic:* every fresh output variable has a one-value sort [Lean `FreshVariables`: `arrowRel_functional_iff`], decided at N by an explicit classifier [`Naturals.oneValueSort_nat_iff`].
- *What it gives:* certificate synthesis. From usage-level facts it computes a canonical certified representative.
- *Supplied:* as for R2, and the classifier's structural definition.
- *Derived:* that `f°` is determinate, typed and R_c-shaped, has `f`'s relation, and is `≃_c` to `f`.

**R4. B1.5's census.**
- *Lean.* The guarded partition, the function with the blocks `⟦g_k⟧`, meets the contract for class multiplicity and `⊥1` counting classes [Lean `ContextualSufficiencyFullTable`: `ContextualSufficiencyFull.splitOrVarPointMultiplicity_holds`], and for `⊥R` in both readings [`ContextualSufficiencyFull.splitOrVarPointRoots_holds`]. `⊥fin` always holds [`splitOrVarPointFin_holds`]. Over #564's direct class, `⊥1` agreement is exactly agreement of `oneStar` [Lean `ContextualSufficiencyKernels`: `ContextualSufficiency.orthogonalOneKernel_holds`].
- *What it gives.* A universal raw judgment over the class becomes a decidable predicate of a finite summary. It is a certificate for the whole observation profile, not only for pass or fail.
- *Supplied:* the fragment (case-defined arrows between generated types, so finite types), the restricted test class, the raw observations, and `hMGU` for entries.
- *Derived:* the censuses and the separators.

**E. P4's E-rec.**
- *The class.* B_rec: two-ray stars, disjoint guards, internal sites with caller and head, and RJ's three relaxations of H3_c [record 7239589034 §1].
- *The certificate.* SCT: "a program terminates on all inputs if every infinite call sequence (following program control flow) would cause an infinite descent in some data values" (LJBA, abstract) [published]. The check is Theorem 4: "Program p is not size-change terminating iff S contains G : f → f such that G = G;G and G has no arc of form x →↓ x" (p. 7). "Size-change termination can be decided in space polynomial in the size of program p" (Thm 3, p. 6), and the problem is "complete for PSPACE" (abstract) [published].
- *Soundness in the regime.* Each closed input has exactly one correct saturated diagram, its run: "Ex(Φ ⊎ [−i(c)]) = [−o(f̄(c))]" [record 7239589034 §1 E2]. Verified with the caveat that "L3 and L4 rest on Lee, Jones and Ben-Amram's closure theorem, which RE cites without re-proving it" [record 7240128805 §1].
- *Supplied:* "SCT, as the certificate that defines the class" (plan-7284732686.md l. 136; [record 7239589034 §3]), the internal sites, B_rec's clauses, convention (b), `≃_in` and the cut-union.
- *Derived:* the runs, finiteness per closed input, and membership ⟺ totality.
- *Not in Lean.* The thesis notes "there is no termination analysis for constellations" (p. 384) [published].

## 3. Limits

### 3.1 Where completeness must fail

**(a) Recursive membership is Π₂-complete [hand].** This step depends on B_rec's final clauses, which FS is transcribing [to do: re-check against them].
1. *The machine.* Take a deterministic counter machine M with input in counter 1; three counters suffice for universality, by Minsky's encoding (standard).
2. *The constellation.* Build Φ_M at `{i : N, o : 1; K}` with one internal site `k_q : N^{r+1}` per state q: r counters and a time counter that every step increments, as in VIK's f_M.
   - Load: `[+i(x), −k_{q₀}(⟨x, 0, …, 0⟩)]`.
   - An increment: one star.
   - A zero test: two stars with the disjoint guards `0` and `s y`.
   - Halting: `[+k_h(…), −o(⋆)]`.
   - Guards are disjoint and exhaustive at every site, and tail variables occur in heads.
3. *Only runs from the point are classes.* Under typed duality every head has a dual: an i-head has the point's ray, and an internal head has its callers. So a finite saturated diagram is either a path from the point or a closed cycle.
4. *No closed cycle is correct.* The time counter makes cyclic equations unsolvable (occurs check).
5. *Hence membership is totality.* Against `[−i(n)] ⊎ Q` there is exactly one correct saturated diagram if M halts on n, and none otherwise. This is RE's "membership ⟺ totality" [record 7239589034 §3].
6. *Hence Π₂-completeness.* Φ_M is a (b)-member iff M is total. Totality of counter machines is Π₂-complete (standard), and membership is Π₂ (∀n ∃ a halting run). By §1, no sound, complete and decidable certificate exists for (b)-membership of B_rec candidates.

**(b) Every decidable sound certificate is extensionally incomplete [hand].**
1. Let Verify be decidable and sound for (b)-membership at `{i : N, o : N}`.
2. The certified constellations with a head at i form an r.e. list Φ₀, Φ₁, …. For these, membership is totality [record 7239589034 §3], so each computes a total function f_j. A member with no head at i computes the empty function (VNF's f₀, same record), so it cannot compute d.
3. d(n) = f_n(n) + 1 is total recursive.
4. A counter-machine member with an output star `[+k_h(⟨r, …⟩), −o(r)]` computes d, so d is the function of some (b)-member.
5. No certified member computes d.

So incompleteness survives passage to `≃_in`-classes. For SCT this answers RE's open problem 1 in part: M^rec's functions are a proper subclass of the total recursive ones, whatever that subclass is [hand].

**(c) Equality on certified members has no complete certificate.** "≃_in is undecidable. By VIK's 2-counter encoding, f_M ≃_in s iff M does not halt" [record 7239589034 §1 E5; verified, 7240128805 §1]. So `≃_in` on M^rec is Π₁-complete. A sound, complete and decidable certificate would make it Σ₁ as well, hence decidable [hand].

**(d) Running interface tests is not available as evidence at N.** Their single verdicts are undecidable (Theorem U, §1). Membership is decidable there through R2's symbolic check, not by running tests.

**(e) The sources.**
- Girard: "The gap between l’usine et l’usage is known as incompleteness — with an analytic conterpart, undecidability" (TS I p. 5); "Incompleteness forbids any elementary cut-elimination theorem for full — second order — logic" (p. 14); "Since it deals with the potential infinity of all uses, this a priori cannot be completely justified" (p. 13).
- Eng: "Our choice of effective tests in Usine leads either to a lack of consistency or a lack of completeness (it is either too strict or too lax)" (§43.19, p. 217); for realisability, "it is undecidable in general to tell whether we have t ⊩ A" (§22.3, p. 102).
- Basaldella–Terui: refutations may need infinite evidence, "we cannot anymore assume the finiteness of models, since they are not sufficient to refute infinite proof attempts" (p. 3). Finite countermodels exist "when P is linear" (Cor 3.12 (2), p. 27). Their positive result is a complete certificate for proofs: "A sequent D ⊢ Λ is derivable in the proof system if and only if D |= Λ" (Thm 3.8, p. 24), with deterministic proof search (p. 24).

All quotes are [published].

### 3.2 What a sound but incomplete certificate costs (SCT)

1. **The class is supplied, not derived.** M^rec is "the total, deterministic SCT members" [record 7239589034 §1 E4]. Interaction no longer fixes which constellations are arrows.
2. **Certification is a property of presentations.**
   - *The presentation* [hand]. Φ_sum at `{i : N, o : 1; k : N × N}` has the stars:
     - `[+i(x), −k(⟨x, 0⟩)]`;
     - `[+k(⟨s x, y⟩), −k(⟨x, s y⟩)]` (G₁);
     - `[+k(⟨0, s y⟩), −k(⟨y, 0⟩)]` (G₂);
     - `[+k(⟨0, 0⟩), −o(⋆)]`.
   - *It is a member.* Guards at k are disjoint and exhaustive. It terminates on every input, since the pair (x + y, x) decreases lexicographically, and no closed cycle is solvable. So it is a (b)-member computing `const ⋆`, provided B_rec admits it as it admits is-even (an outside caller and a loop at k, uneven alternatives).
   - *Its size-change graphs,* with a and b the two components at k: G₁ = {a →↓ a} and G₂ = {b →↓ a, a →≤ b, b →↓ b}.
   - *It is not SCT.* G₁;G₂;G₁ = ∅, which is idempotent with no arc x →↓ x. By LJBA Thm 4 it is not SCT.
   - *Yet its function is certified.* The one-star `[+i(x), −o(⋆)]` computes the same function and is SCT.
   - *So:* SCT is flow-insensitive to guards, and certification is not `≃_in`-invariant. By §3.1(b), re-presentation cannot always repair this.
3. **Equality needs evidence of its own** (§3.1(c)). Uniqueness of folds is "by induction on the numerals and separation" [record 7239589034 §1 E4]: meta-level reasoning, supplied.
4. **Every composition must preserve the certificate, and execution does not.**
   - The cut-union does preserve it.
   - "Full execution leaves the class" [record 7239589034 §1 E3].
   - Partial execution needs pruning [record 7240128805 §2].
5. **Verification is PSPACE-complete** (LJBA, abstract) [published].

## 4. Composition

**MLL, the usine [hand; the juxtaposition step is to do in Lean].**
1. Let S₁ : ⊢ Γ, A and S₂ : ⊢ A^⊥, Δ be `CorrectMLL`, and S = S₁ ⊎ S₂ with one cut edge (A, A^⊥).
2. A switching of S is a pair of switchings, one per side.
3. Its graph is the two trees plus one edge between them, so a tree. S is `CorrectMLL`.
4. Lean then gives a cut-free `CorrectMLL` reduct with the same conclusions [Lean `ProofStructureCorrectMLLReduction`: `exists_cutFree_of_correctMLL`, `CutStep.correctMLL`]. This is Girard's adequation at the usine level ("the output (normal form) is correct in the usine sense", TS I p. 5).

Girard keeps cut inside the gabarit: "This way of expressing the cut has the advantage to keep the cut rule in l’usine" (TS I p. 12) [published].

**MLL, usage composes for certified inputs.**
- *For derivation vehicles.* For cut-free derivations of ⊢ A, Γ and ⊢ A^⊥, Δ with vehicles P and Q, `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦Θ_Γ, Θ_Δ⟧`, over flip-closed bases realising every atomic axiom [Lean `DerivationCutContext`: `LocatedBasis.cut_mem_of_derivations_context`].
- *For arbitrary members, the naive cut fails* [Lean `LocatedCut`: `IndexedBehaviour.not_cut_of_unlinked`].
- *The general rule needs conditions on the union*: objective, one variable, at most one partner, consumption [Lean `ContextualCut`: `cut_mem_of_three`]. Certified inputs meet these conditions; members as such need not.
- *The thesis.* Eng states the unlocated form, "Let Φ and Φ′ be two well-formed vehicles", with "Φ ⊥R Φ′ ⊎ Ψ where Ψ is a constellation of fully negative adapters (representing cuts)" (§70.5, p. 334) [published].

**R_c⁺.**
- *Certified arrows compose.* Every composite of case-defined `f` and `g` is case-defined, with relation `R_g ∘ R_f`, and nothing is frozen [Lean `Composition`: `CaseTyped.compositionLemmaA_holds`; at N, `Naturals/Composition`: `Naturals.compositionLemmaANat_holds`]. Composites exist under `HMGU` [`compositionExecutions_holds`]. The composite's guards are the principal cases of the unifiable pairs, so its certificate is computed from the factors' [Lean `ContextualCutsProofs`: `ContextualCuts.compositeStars_holds`].
- *Per-star factors compose relatively.* The composite is R_c-shaped and exhaustive iff `ContextOK p M` [Lean `ContextComposition`: `composite_rcShaped_exhaustive_iff_contextOK`]. The certificate is relative to the pair, not factor-wise.

**B1.5.** The guarded partition is compositional [Lean `ContextualCutsProofs`: `ContextualCuts.guardedPartitionLaw_holds`, `guardedPartitionCongruence_holds`]. The minimal summaries that decide multiplicity and `⊥1` are not: the constant and the identity on 2, each followed by the split identity, give one class against two [Lean `ContextualCutsCalibration`: `ContextualCuts.splitCutSeparator_holds`]. Nor are the entry kernels [`entryCutSeparator_holds`]. So the coarsest certificate that decides an observation need not compose; a finer compositional one exists here.

**E-rec.**
- *By cut-union.* "SCT is preserved by cut-union, since no arc leads from g back into f" [record 7239589034 §6, checked by hand; confirmed 7240128805 §1].
- *[hand]* Every cycle of the union's call graph lies inside f or inside g. Arcs through the wiring lie on no cycle. So any idempotent composite with a loop is a composite inside one factor, and SCT carries over.
- *By execution, no.* Composition is a supplied operation (cut-union, or pruned partial execution), not execution, which leaves finite support [records 7239589034 §1 E3; 7240128805 §2].

## 5. A falsifiable conjecture and its smallest experiment

**Conjecture FG (finite gabarits exist exactly at finite input types).** Take R_c⁺ as fixed (`P_sh` through trace shadows, B17–B18) and types A, B of `M_c^N`. Some finite family 𝒯₀ of sequent tests of ⊢ A^⊥, B is passed only by members iff V_A is finite. When V_A is infinite, membership is still decided, by the symbolic certificate `RcShaped ∧ ExhaustiveAt` (R2).

**Evidence.**
- *(⇐)* is `arrowSequent_iff_pointTests` at the generated types [Lean]. Its transfer to N's finite types through conservativity is [to do].
- *(⇒) [hand]: the hole fixture.* At A = N, B = 1, let

  f_m = Σ_{j<m} [+i(s^j 0), −o(⋆)] + [+i(s^{m+1} x), −o(⋆)].

  1. *f_m is R_c-shaped and misses exactly m*, so it is no member (R2).
  2. *Tests whose point has a closed instance other than m.* Some guard covers that instance and gives a correct saturated diagram, so f_m passes [Lean `InternalCompleteness`: `exists_correctSaturated_arrowPair`, `pSh_arrowPair`]. Points with variables never see a hole: they have instances beyond m, which the tail covers, and alternatives share one shadow.
  3. *The test at m.* Only `[−i(s^m 0)] ⊎ Q` is failed [`not_shadowClassCount_one_arrowPair`].
  4. *Conclusion.* A finite 𝒯₀ names finitely many closed numerals, so some f_m passes it.
- *The regime matters.* Under RJ's convention (a), counting per closed instance, one generic test would see every hole. But that single verdict then quantifies over all instances [hand; record 7239353499 §2]. Finiteness of tests is bought with an infinitary verdict.

**What would refute it.** A finite family of sequent tests at an infinite type that excludes every non-member; concretely, a test whose point is not `s^m(0)` that f_m fails.

**The smallest Lean experiment** (one role-X module in `Experiments/CaseTyped/Naturals/`, a fixture and five statements, about 400–600 lines, reusing only existing lemmas):
1. `holeArrow m`, with `κ 0 = N` and `κ 1 = 1`;
2. `rcShaped_holeArrow`, via `rcShaped_of_arrowShape` and the non-unifiability of numerals with `s^{m+1}(x)`;
3. `not_arrowSequent_holeArrow`: `numeral m` is uncovered, then `arrowSequent_iff_rcShaped_exhaustiveAt_nat`;
4. `pSh_holeArrow_of_ne`: every `T` in `placedTestsC κ (arrowPlacement 0 1)` whose point has a closed instance other than `numeral m` is passed. The proof normalises `T` with `arrowSequentTests_holds` and `psh_iff_of_erasedEquivalent`, then applies `exists_correctSaturated_arrowPair` and `pSh_arrowPair`;
5. `noFiniteGabaritNat`: every finite list of sequent tests is passed by some non-member `holeArrow m`.

If step 4 cannot be proved, the obstruction is a hole-detecting test: a candidate finite gabarit at N.

**What each outcome means.**
- *If it holds:* Girard's and Eng's "type = finite set of tests" (TS I p. 10; thesis §43.13) reaches only finite input types here, though usage stays decidable at N. Finite evidence must then be carried by the object as a certificate, like Eng's mould, where "the computational object now comes with a test ΨT (called mould) for the existential witness T" (§44.19, p. 222) [published]. The judgment layer would be certificate-based, not test-based.
- *If it fails:* inductive types have finite factory tests, a strong positive result for usine/usage by testing.

**Overall answer [hand, from §§2–4].**
- Sound, complete, decidable and compositional finite evidence exists for MLL linking vehicles, with the typing supplied, and for R_c⁺'s members up to PM.
- With recursion, completeness is impossible for (b)-membership of B_rec candidates (Π₂) and for `≃_in` on certified members (Π₁). What must be supplied is the certificate class itself (SCT), the composition operation, and separate evidence for equality.

## Sources read, with URLs

- Girard, *Transcendental syntax I: deterministic case*, §§1.4–1.5, 3.3, 4.1–4.4: https://girard.perso.math.cnrs.fr/trsy1.pdf
- Girard, *Transcendental syntax II: non-deterministic case*, pp. 2–3, §3.3 (p. 9), Annex A.4 (pp. 15–16): https://girard.perso.math.cnrs.fr/trsy2.pdf
- Eng, *An exegesis of transcendental syntax* (tel-04179276v2), §§22.3, 43, 44.12–44.20, 61.3–62.3, 69.1–69.23, 70.1–70.18, p. 384. The brief's URL https://hal.science/tel-04179276v2/document returned an anti-bot page; the same PDF came from https://hal.science/tel-04179276v2/file/main.pdf.
- Eng and Seiller (ES2022), §4.3 (pp. 39–43) and §6 (pp. 53–57): https://arxiv.org/pdf/2207.08465v1
- Basaldella and Terui, *On the meaning of logical completeness*, LMCS 6(4:11), 2010: abstract, pp. 1–3, 19, 21, 24, 27–28: https://arxiv.org/pdf/1011.1625
- Lee, Jones and Ben-Amram, *The size-change principle for program termination*, POPL 2001 (doi:10.1145/360204.360210): abstract, pp. 4–7: https://khoury.northeastern.edu/~pete/courses/Formal-methods/2008-Fall/readings/lee01sizechange.pdf
- #58 records: 7238107856 (IK), 7238822093 (VIK), 7239353499 (RJ), 7239589034 (RE), 7240128805 (VR), 7240184179 (P1–P4 synthesis). Notes: plan-7284732686.md, issue58-body.md, reviews-shared.md, lit-earlier.md.
- Lean at `e4b29ddb`: the modules named above.
