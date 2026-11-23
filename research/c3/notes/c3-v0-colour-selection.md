# C3 study: (V0) under all colours, against ES2022's disjoint behaviours

*2026-11-23. Branch `research/c3-v0-colour-selection` (never merged), from `939514a`, the head of
`research/c3-v0-sequent-soundness`. A source-fidelity study, with Lean only where a small check
decides a question: `Probe/V0ColourSelection.lean`, first committed at `7ccf32d`. The verdict is
given at three levels, as asked: selector invariance inside `𝒰ᵒ`, behavioural extension to larger
universes, and correspondence with the source. Posted on #58 as issuecomment-7095535266, and edited there after review.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/V0ColourSelection.lean`, namespace `ProbeV0Colour`.
  - `Probe/V0ColourSelectionAxioms.lean` prints the axioms of its 49 headline facts. Each depends
    on `propext`, `Classical.choice` and `Quot.sound` at most.
  - No `sorry`, no `native_decide`, no new axiom. `bash research/c3/check.sh` passes at this
    branch's head.
- *Probe-prev (name)*: a declaration of an earlier probe on this branch (`V0Objective`, `V0SelC`,
  `V0Ident`, `V0Generic`, `V0SequentSoundness`). *Library (name)*: a declaration on `main`, or a
  merged calibration such as #298's `ParDisjointnessExamples`.
- *Source (page)*: ES2022, Eng–Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile
  System*, arXiv 2207.08465v1. Every formula with `⊥` is quoted from the rendered PDF.
- *[98] (page)*: Seiller, *Interaction graphs: multiplicatives*, APAL 163(12):1808–1837, 2012,
  read in arXiv 1205.6558v1 and quoted from the rendered PDF. It is ES2022's reference [98].
- *By hand*: argued here only. *Open*: not settled here.

**Scope.**
- **(V0)** lives in the reconstructed objective-instance universe `𝒰ᵒ` (`OU`).
  - It counts classes: `SingleClass` is exactly one correct saturated class.
  - It runs on the library's ray-injective execution, in #292's linear base, at stable sites.
- **Its counterparts** live in larger universes, named with each result.
- **Not ES2022 as printed.**
  - Def 3.15 is formalised here in two readings, and in no library module.
  - Execution is the library's, not Def 2.27's: ES2022 Def 2.16 does not ask diagrams to be
    ray-injective.
- **Equality.** Level 1's equalities are equalities of pre-behaviours as predicates (`funext`,
  `propext`).
- **Status.** (V0) is experimental. (c), syntactic typing under `JoinsDual`, stays the
  established reconstruction.

## The source, and the readings used

- **Def 2.11 (p. 11).** Two rays are dual w.r.t. `A` "when both have at least one colour `c ∈ A`"
  and `r = op(r′)` has a solution. Read as the library's `Dual`: renamed apart, with a selected
  colour anywhere in each ray.
- **Def 5.1 and its convention (pp. 44–45).**
  - Def 5.1: `Φ₁ ⊥¹_A Φ₂` when `|Ex_A(Φ₁ ⊎ Φ₂)| = 1`.
  - The orthogonal: "`A^{⊥A} := {Φ | ∀Φ′ ∈ A, Φ ⊥_A Φ′}`".
  - The convention: "the orthogonality relation `⊥_A` has to be parametrised by a set of colours
    `A` but we omit this parameter when considering all colours in `C`".
  - Read as counting classes, with all colours (`allSel`). The orthogonal ranges over all
    constellations.
- **Defs 5.10–5.11 (p. 48).** "A pre-behaviour `A` is a behaviour when there exists a
  pre-behaviour `B` such that `A = B^⊥`." The orthogonal is Def 5.1's, over all constellations.
- **Def 3.15 (p. 28).**
  - The text: "`acc^A_{Φω}(X^i_j, Φ)` … when there is an edge path `e₁, …, eₙ` in `𝔇[Φω; A]` from
    some `φ ∈ Φ` to `Φω[i]` such that `ℓ(eₙ) = r ⋈ r′` with `r′ ∈ Φω[i]` and `X ∈ vars(r′)`".
  - And "`X^i_j ∈ Φ₁ ⋒_A Φ₂` when `acc^A_{Φ₁⊎Φ₂}(X^i_j, Φ₁)` and `acc^A_{Φ₁⊎Φ₂}(X^i_j, Φ₂)`".
  - The printed text leaves three things open. May a path repeat stars? Is `r′` the ray `j`? Does
    a constellation access its own variables?
  - Two readings bracket every combination:
    - **Strict** (`SharedStrict`): nonempty, vertex-simple paths from each side, landing on the
      variable's own ray.
    - **Weak** (`SharedWeak`): a variable of a star that a star of each side reaches, its own side
      by the empty path.
  - A variable shared in the strict reading is shared in every reading, and one not shared in the
    weak reading is shared in none (*Lean* `SharedStrict.weak`; the readings in between by hand).
- **The gloss after Def 5.14 (p. 49).** "When two behaviours `A` and `B` are disjoint, for any pair
  of constellations `Φ_A ∈ A` and `Φ_B ∈ B`, there is no path from one constellation to the other
  in `𝔇[Φ_A ⊎ Φ_B]`: for instance, if we had a path from `Φ₁` to a variable `X` in `Φ₂`, this
  variable is still accessible from `Φ₂`, hence `X` is shared by the two constellations."
  - It holds in the weak reading.
  - It fails in the strict one (*by hand*): two linked one-star constellations share nothing
    there, since a vertex-simple path cannot return to its start.
  - No verdict below depends on this: the witnesses share in the strict reading too.
- **Def 5.14 (p. 49).** "Let `A` and `B` be two behaviours and a set of colours `C′ ⊆ C`. They are
  disjoint when for all `Φ_A ∈ A` and `Φ_B ∈ B`, we have `Φ_A ⋒_{C′} Φ_B = ∅`."
  - Formalised as `Disjoint315 share S A B`, for a reading `share` and colours `S` as `C′`.
- **`C′` is left unspecified in Defs 5.15–5.18.** I fix it to `C`, all colours:
  - that is p. 45's convention for an omitted colour parameter;
  - sharing grows with the colours (*Lean* `SharedStrict.mono`, `SharedWeak.mono`), so reading it
    as "for every `C′`" gives the same condition;
  - reading it as "for some `C′`" is vacuous: with no colour nothing is shared, even in the weak
    reading (*Lean* `not_sharedWeak_none`).
  - Every negative result below holds for each `C′` that selects the relevant site colour, and
    every positive one for every `C′`.
- **Defs 5.15–5.18 (p. 49).**
  - Def 5.15: "Let `A` and `B` be disjoint pre-behaviours. … `A ⊙ B = {Φ₁ ⊎ Φ₂ | Φ₁ ∈ A, Φ₂ ∈ B}`".
  - Def 5.16: "Let `A` and `B` be disjoint behaviours. … `A ⊗ B = (A ⊙ B)^⊥⊥`".
  - Def 5.18: "Let `A`, `B` be disjoint behaviours. We define: `A ⅋ B = (A^⊥ ⊗ B^⊥)^⊥`".
  - The connectives are partial. Following #298's gap, Def 5.18 is read two ways:
    - **(R1)**, Def 5.16's hypothesis checked on the tensor's operands `A^⊥` and `B^⊥`;
    - **(R2)**, only Def 5.18's printed hypothesis on `A` and `B`.
  - Results are stated for both.
- **Def 6.1 (p. 53, rendered).** "A basis of interpretation has to satisfy the condition that
  `Ω(A, i, t) + [+t.p_A(t), +t.p_B(u)] = Ω(B, j, u)` when `i = j` and otherwise `Ω(A, i, t)` and
  `Ω(B, j, u)` are disjoint, such that `A + φ = {Φ + φ | Φ ∈ A}`".
  - No `⊥` appears in the condition (#302).
  - Disjointness is read through Def 5.14 (#58's correction, issuecomment-7075854781).
- **Def 6.2 and Remark 6.3 (p. 53).**
  - Def 6.2: "`⟦C, Xᵢ^⊥, t⟧_Ω = Ω(C, i, t)^⊥`", and "`⟦⊢ C₁, …, Cₙ⟧_Ω := ⟦C₁⟧_Ω ⅋ … ⅋ ⟦Cₙ⟧_Ω`".
  - Remark 6.3: "`⟦⊢ X₁, X₁^⊥⟧_Ω = ⟦X₁⟧_Ω ⅋ ⟦X₁^⊥⟧ = Ω(X₁, 1, X) ⅋ Ω(X₁^⊥, 1, X)^⊥`".

## Verdicts

| Level | Question | Verdict | Evidence |
| --- | --- | --- | --- |
| 1 | Q0: do the selections differ on `𝒰ᵒ`? | No. All colours and the site colours give one semantics on `𝒰ᵒ`. This says nothing about larger universes. | Lean |
| 2 | Q1, Q2, Q2b: which universes keep (V0)? | `𝒰ᵒ`, with each operand's negation at its own sites, is the one universe here that keeps the source's hypotheses and (V0)'s soundness. Free colours, the joint universe and all constellations break Def 5.14. Address-disciplined colours keep Def 5.14; whether they keep the laws is open. | Lean, Probe-prev, by hand |
| 3 | Q3, Q4: how does that universe stand to ES2022? | **Conditional.** It is a localised, restricted reconstruction of the formulas of Defs 5.15–5.18 and 6.2, with relative orthogonality and a modified basis and execution domain, under four named hypotheses. Two are supported by [98], which §6 cites; two are not in either source. In ES2022's own universe the source's ⅋ is undefined on this basis already for the axiom sequent. | Lean, Source, [98] |

## Level 1. Selector invariance inside `𝒰ᵒ` (Q0)

**Verdict: the selection is not the difference** (*Lean*).

- **The links.** On `𝒰ᵒ` every coloured ray is a site ray `±ℓ(t)` with `t` plain, so it carries its
  site's colour and no other; padding carries no colour.
  - So a ray has a site colour exactly when it has a colour (`hasSel_iff`).
  - Hence `Φ.SameLinks selectStable allSel` for every `Φ` with `OLocated L Φ` (`sameLinks_all`).
- **The rest follows.**
  - The same linear base and class count (`singleClass_all_iff`, by Probe-prev `linear_of_sameLinks`
    and `singleClass_of_sameLinks`).
  - Equal predicates:
    - `OUall_eq : OUall L = OU L`;
    - `OOneAll_eq : OOneAll L = OOneAt L`;
    - `onegAll_eq : onegAll L = oneg L`;
    - `OΩall_eq : OΩall i ℓ = OΩ i ℓ`;
    - `ointerpAll_eq : ∀ C w, ointerpAll C w = ointerp C w`;
    - `oitestsAll_eq`, `oplacedTestsAll_eq`, `osequentAll_eq : osequentAll Γ = osequent Γ`, and
      `oaxiomParAll_eq`.
- **The results transfer.**
  - `sequent_osequentAll (d : Derivation Γ) (hm : d.MixFree) : osequentAll Γ d.oneVehicle`;
  - `identity_osequentAll C : osequentAll [C, C.dual] (idVehicle C r₀ (swapRel 0 1))`;
  - `typed_realisedAll` and `mistyped_rejectedAll`.
- **What this means.** Inside one universe, equal links give equal behaviours, because the universe
  and the relation are the same. So (V0) is already an all-colour semantics on its own universe.
  - The earlier calibration's selection `selectStable ∪ {c}` also changed the universe, to `𝒰ᵒ⁺`
    with free `c`-rays.
  - On `𝒰ᵒ` the selection is not what separates (V0) from ES2022. What does:
    - the universe: no rays of non-site colours, no rays at sites outside the location, no internal
      colours;
    - where orthogonals are taken: inside `𝒰ᵒ` at each formula's sites;
    - the linear base;
    - the observation: one class on ray-injective diagrams.
  - Levels 2 and 3 are therefore about universes and poles.

## Level 2. Behavioural extension to larger universes (Q1, Q2, Q2b)

Equal links on the constellations of `𝒰ᵒ` (level 1) give neither which constellations a larger
universe admits nor its orthogonals: a larger universe supplies new tests. #298 is the template.
For each candidate `U′` the table compares (a) the links on `𝒰ᵒ`'s constellations, (b) what `U′`
admits, and (c) the orthogonals, the source's hypotheses and (V0)'s results.

| Universe for a formula's negation | (a) links on `𝒰ᵒ` | (b) admits | (c) Def 5.14 at the connectives | (c) laws and soundness |
| --- | --- | --- | --- | --- |
| `𝒰ᵒ` at the operand's own sites ((V0)) | same | site rays at those sites, padding | holds, every reading, every `C′` (*Lean*) | soundness, identity, typing (*Probe-prev*, all colours by level 1) |
| `𝒰ᵒ` at the sequent's sites (joint, #298's global par) | same | tests of `Xᵢ` at `u` with rays at `v` | fails at the axiom (*Lean*) | the axiom is not sound (*Lean*) |
| `𝒰ᵒ⁺`, free `±c` (`V0SelC`) | same | `±c(t)`, `±t(t)` anywhere | atoms hold, tests fail (*Lean*) | ⅋ of positive atoms empty (*Probe-prev*); compound soundness fails (*by hand*) |
| address-disciplined `±k(ℓ°(t))` | same | located `c`, `t` rays at the formula's own location | holds at apart locations (*Lean*) | open |
| all constellations (ES2022) | same | everything | fails at the axiom, both readings (*Lean*) | the source's ⅋ is undefined; the total ⅋ loses the wire (*by hand*) |

### 2.1 `𝒰ᵒ`, each negation at its operand's own sites: (V0)

- **Def 5.14 holds at every connective** (*Lean*), in the weak reading, so in every reading, for
  every `C′`. Constellations located at apart sites have no link across (`noLinkAcross_of_apart`),
  hence no shared variable (`not_sharedWeak`). The general form is `disjoint_of_apart`; its
  instances:
  - `tensor_operands_disjoint (a b w S)`: the operands of every ⊗, and the pair Def 5.18 names
    (R2): `Disjoint315 SharedWeak S (ointerp a (child w .left)) (ointerp b (child w .right))`;
  - `par_operands_disjoint (a b w S)`: the operands of the tensor inside every ⅋ (R1),
    `oneg (formulaSites a _) (ointerp a _)` and `oneg (formulaSites b _) (ointerp b _)`;
  - `conclusions_disjoint`: the interpretations and the tests of two conclusions;
  - `basis_disjoint (i j) (hℓ : ℓ ≠ ℓ′) S`: `Ωᵒ_i(ℓ)` and `Ωᵒ_j(ℓ′)`.
- **The clauses are the source's formulas** (*by hand*, by unfolding):
  - `ointerp`'s ⊗ is `(A ⊙ B)^⊥⊥` at the union of the sites;
  - its ⅋ is `(A^⊥ ⊗ B^⊥)^⊥`, with `A^⊥` and `B^⊥` at their own sites and the rest at the union.
- **The laws and soundness hold, for all colours by level 1.**
  - The generic ⊗/⅋ interface: *Probe-prev* `Iface.tensor`, `Iface.par`, `fuse_glue_gen`.
  - Cut-free MIX-free MLL soundness: *Probe-prev* `sequent_osequent`.
  - Identity for every formula: *Probe-prev* `identity_osequent_seq`.
  - The typed axiom: *Probe-prev* `typed_realised`; mistyped axioms rejected:
    `mistyped_rejectedO`.
- **Not checked for the one-class pole:** associativity of ⊗ (Prop 5.17(2)). Commutativity follows
  from presentation invariance (*by hand*).

### 2.2 The joint universe of the axiom's two sites: #298's template, for (V0)'s basis

- **(a)** The same links on `𝒰ᵒ`'s constellations: they do not depend on the universe.
- **(b)** *Lean*: `𝒰ᵒ_{u,v}` holds tests of `Xᵢ` at `u` that sit at `v`. These are #298's
  `crossed_test` for this basis.
  - `junk u v = [−u(X), −v(X)] ⊎ [+v(X)]` is in `𝒰ᵒ_{u,v}` (`junk_OU`). It is orthogonal there to
    every member of `Ωᵒ_i(u)` (`junk_joint_test`): each member is a side at `u` (Probe-prev
    `member_sideΩ`), and the union is the path `member — [−u, −v] — [+v]` (Probe-prev
    `glue_oneClass`).
  - `freeTest u v = [+v(X), −u(X)]` likewise (`freeTest_joint`).
- **(c) Def 5.14 fails for the axiom** (*Lean* `joint_axiom_not_disjoint`). Take Def 5.18's
  negations in `𝒰ᵒ_{u,v}`. Then `junk u v` and the member `[+v(X)]` of
  `(⟦Xᵢ^⊥⟧_v)^⊥` (`gen_joint`) share a variable in the strict reading, for every `S` selecting
  `v`'s colour.
- **(c) The axiom is not sound for the global par** (*Lean* `wire_not_gpar`).
  - `gpar u v A B` is `((A^⊥ ⊙ B^⊥)^⊥⊥)^⊥`, every negation in `𝒰ᵒ_{u,v}`.
  - The statement: `¬ gpar u v (OΩ i (.address u)) (oneg (addressSite v) (OΩ i (.address v))) (wire u v)`.
  - The test `[+v(X), −u(X)] ⊎ [+v(X)]` lies in `𝒰ᵒ_{u,v}` and in `A^⊥ ⊙ B^⊥`, and gives the
    wire's `−v(X)` two partners.
  - (V0)'s local par realises the wire (Probe-prev `typed_realised`). So the global and the local
    par differ at the axiom, as #298's `localParAt_not_parIn` found for its pair.
- **So locality must be per formula, not per sequent.** A located, linear universe is not enough.

### 2.3 Free `±c` rays: `V0SelC`'s `𝒰ᵒ⁺`

- **(a)** The links are the same on `c`-free constellations (Probe-prev `singleClass_congr`), and
  `𝒰ᵒ`'s are `c`-free. Under all colours `t` would be selected too; by hand the same mechanism
  applies to it.
- **(c) Q2: which pair fails in `par_atoms_empty`? The tests, not the atoms.**
  - The atoms `Ωᵒ⁺_i(u)` and `Ωᵒ⁺_j(v)`, `u ≠ v`, are disjoint (*Lean* `selc_atoms_disjoint`). Their
    members have no `c`-ray (Probe-prev `orth_noC`) and sit at their own sites.
  - Their tests are not disjoint (*Lean* `selc_tests_not_disjoint`). The tests
    `[−u(X), +c(X), +c(X)]` and `[−v(X), −c(X), −c(X)]` of Probe-prev `tests_link` share `X` in the
    weak reading.
  - In the strict reading these one-star tests share nothing. The two-star tests
    `[−u(X), +c(l·X), +c(r·X)] ⊎ [−c(r·X)]` and `[−v(X), −c(l·X)]` do share (*by hand*).
  - So `par_atoms_empty` computes `(A^⊥ ⊙ B^⊥)^⊥` for a pair that satisfies Def 5.18's printed
    hypothesis while its tensor's operands violate Def 5.16's: exactly #298's gap.
- **(c) What follows, by reading.**
  - Under (R1) the ⅋ of two positive atoms is undefined.
  - Under (R2) it is a **counterexample that satisfies the printed hypothesis**:
    - the atoms are disjoint (*Lean*);
    - their ⅋ is empty: *Probe-prev* `par_atoms_empty` for the pretensor-orthogonal form, *by
      hand* (`c3-v0-selected-colour.md` §3(c)) for Def 5.18's biorthogonal form;
    - (V0)'s ⅋ of two positive atoms in `𝒰ᵒ` holds the fused generic member (Probe-prev
      `fuse_glue_gen`, `Iface.par`).
  - With (V0)'s total connectives in `𝒰ᵒ⁺`, compound soundness fails (*by hand*). In
    `⊢ X₀^⊥ ⊗ X₁^⊥, X₀ ⅋ X₁`, the second conclusion's ⅋ is empty, so its tests are all of `𝒰ᵒ⁺`
    at its sites. Among them is `[−v₀(X)] ⊎ [−v₀(X)]`, which gives a wire end two partners.

### 2.4 Address-disciplined colours (Q1)

- **What they are.** ES2022 §4.3 colours addressed terms: `±t.p_A(t)` at addresses (Def 4.9) and
  `±c.p_v(g·X)` at positions (Def 4.27). Here `ℓ°(t)` is `t` under the plain symbol of `ℓ`'s colour
  (`addrTerm`), and an address-disciplined ray is `±k(ℓ°(t))` with `k ∈ {c, t}` (`AddrAt`).
- **(a)** `𝒰ᵒ`'s constellations are address-disciplined (`AddrLocated.of_OLocated`), with the same
  links.
- **(b) In the library's encoding they are extra sites of the same location.**
  `ProofStructureStableLocations`:
  - it sends `±t.p_c(π·X)` to the atom's address site and `±c.p_w(g·X)` to `w`'s position site;
  - the links and solutions are the same (*Library* `ProofStructure.RayStable.dual_iff`,
    `ProofStructure.RayStable.solutions`).
  - So the encoded enlargement is `𝒰ᵒ` at "fat" locations: each formula's address and position
    sites.
  - The library's located switching tests are the contracted form: "one star for each component
    of the switching graph", every ray at a leaf (*Library* `locatedTest`).
- **(c) Def 5.14 holds at apart locations, for every selection** (*Lean*):
  - `addr_dual_site`: two address-disciplined rays linked for any colours lie at one site of each
    location;
  - hence `addr_noLinkAcross` and `addr_disjoint`. In the encoded form, `disjoint_of_apart`
    applies directly.
  - Free `±c(t)` differ exactly here: `c(X)` unifies with every `c`-ray, so Probe-prev `tests_link`
    links tests of different premises. That mechanism is blocked here.
- **(c) The laws and soundness: open.** Tests gain linked junk at their own location (*by hand*).
  - Examples: `[−u(X), +c(u°(X))] ⊎ [−c(u°(Y))]` is a test of `Xᵢ` at `u`, and so is a
    `K`-like classless constellation of addressed `c`-rays.
  - So Probe-prev `test_side` and the `PreTest` behind `sequent_osequent` fail. Those proofs do not
    apply, and no counterexample was found.
  - Members stay `c`-free (*by hand*). `orth_noC`'s detecting test, addressed, is
    `[−u(X), kc(u°(X)), kc(u°(X))]`, with `k` opposite to the sign of the member's `c`-ray.
  - We expect soundness to survive by contracting each test's internal links (*by hand*, not
    proved). That is the contraction behind the library's located tests, and the relocation
    argument of `c3-v0-selected-colour.md`, step 2.

### 2.5 All constellations: the source's universe (Q2b)

The counterpart: `ΩU i ℓ = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`, with orthogonals over all constellations, all
colours and `⊥¹` counting classes (`OOneU`, `onegU`, `ΩU`).

- **(a)** The same links on `𝒰ᵒ`'s constellations (level 1).
- **(b), (c) More tests** (*Lean*).
  - Whatever is orthogonal in `𝒰ᵒ` to a pre-behaviour is orthogonal to it here (`onegU_of_oneg`).
    With `testU_of_gens`, `∅` is a test of every atom here (`empty_testU`).
  - So are `junk u v` (`junk_test`) and `[+v(X), −u(X)]` (`freeTest_testU`), which are not in
    `𝒰ᵒ_u`.
- **Q2b, the vacuity check: Def 5.14 fails already at the axiom** (*Lean*), in the strict reading,
  so in every reading.
  - **(R1)** `axiom_tests_not_disjoint`:
    `¬ Disjoint315 SharedStrict S (onegU (ΩU i (.address u))) (onegU (onegU (ΩU i (.address v))))`
    for `u ≠ v` and `hS : ∀ b, S b (StableSite.address v).colour`. The witness is
    `junk_shares_member`.
  - **(R2)** `axiom_members_not_disjoint`: `⟦Xᵢ⟧_u = ΩU i u` and `⟦Xᵢ^⊥⟧_v = (ΩU i v)^⊥` share a
    variable through `[+u(X)]` and `junk v u` (`member_shares_junk`).
  - **Two positive atoms, (R1)** `atoms_tests_not_disjoint`: the tests `⟦Xᵢ⟧_u^⊥` and `⟦Xⱼ⟧_v^⊥`
    share, through `junk u v` and `[−v(X)]` (`junk_shares_test`).
  - **The colours do not matter** (`axiom_not_disjoint_all` for `C′ = C`,
    `axiom_not_disjoint_sites` for the site colours alone). Only the site colours of `u` and `v` are
    used. So the failure comes from the universe, not from selecting `c` or `t`, as level 1 implies.
- **So the source's ⅋ never applies to the counterpart's interpretation of an axiom.** Def 6.2
  interprets `⊢ Xᵢ, Xᵢ^⊥` as a ⅋ whose hypotheses fail in both readings. Whether the ⊗ of two
  atoms applies is open: it needs their members disjoint. This is the
  mechanism of #298's `junk_not_disjoint`, now for the tests of a basis and in the strict reading.
- **A source-faithful reading needs a repair.** The tests of an operand must not reach the other
  operand. The one repair found keeps each operand's orthogonal at its own location (2.1). It is
  the reading of [98] (level 3).
- **With total connectives** (*by hand*):
  - **The wire is not in the ⅋.** The test `[+v(X), −u(X)] ⊎ [+v(X)]` lies in
    `⟦Xᵢ⟧_u^⊥ ⊙ ⟦Xᵢ^⊥⟧_v^⊥` (*Lean* `wire_testU`). Against it, the wire and `[+v(X), −u(X)]` form a
    2-cycle.
    - Its covers are correct saturated classes of every length.
    - The second `[+v(X)]` is in no saturated diagram: counting the `±u` and `±v` rays forces it
      out.
    - So there are infinitely many classes: neither `⊥¹` nor `⊥^fin` holds.
  - **The ⅋ of two positive atoms is empty.**
    - `∅` is a test of each atom (*Lean* `empty_testU`). So, against `∅ ⊎ ∅`, a candidate has
      exactly one class `D` on its own.
    - Against `junk u v ⊎ [−v(X)]`, the closed link `[+v(X)] — [−v(X)]` is a class, whatever the
      candidate.
    - `D` stays a second class, unless one of its free rays links into the test. Then a copy of
      `[−v(X)]`, of `[+v(X)]`, or of `[−u(X), −v(X)]` with `[+v(X)]`, extends `D` to a correct
      saturated diagram, which is a second class.
    - In this universe `P^⊥⊥⊥ = P^⊥`, so Def 5.18's form is empty too.
  - (R2)'s hypothesis for two positive atoms, disjoint members, is open: the members of `ΩU` are not
    characterised. By hand, junk-carrying tests force them clean.

### Answer to the acceptance criterion

"Either establish the correspondence or provide a counterexample satisfying the source's
hypotheses":

- **In `𝒰ᵒ`, the correspondence is established.**
  - The source's hypotheses hold at every connective (*Lean*, 2.1).
  - The all-colour counterpart is (V0) itself (*Lean*, level 1), with its positive laws and
    soundness (*Probe-prev*).
- **In the source's own universe there is neither.** The hypotheses fail at the axiom in both
  readings (*Lean*, 2.5), so the source's interpretation is undefined there: vacuity, not a
  counterexample.
- **In the joint universe** the hypotheses fail too (*Lean*), and the total connective is unsound
  at the axiom (*Lean*).
- **A counterexample satisfying the hypotheses was found only under (R2), in `𝒰ᵒ⁺`.** The atoms are
  disjoint and their ⅋ is empty (*Lean* and *Probe-prev*, biorthogonal form by hand). Under (R1)
  the same ⅋ is undefined. Over all constellations, (R2) for two positive atoms would give another
  if their members are disjoint (*open*; their ⅋ is empty by hand, 2.5).
- **For address-disciplined colours, open.** The hypotheses hold (*Lean*); the laws are open.

## Level 3. Correspondence with the source (Q3, Q4)

### 3.1 Q4: the source's pointer, [98] Def 46

ES2022 §6 (p. 53): "Following previous works of Seiller [98, Definition 46], the behaviours
corresponding to formula labels are localised formulas …". [98] is accessible (arXiv 1205.6558v1),
and these are its notions, quoted from the rendered PDF:
- **Def 18 (p. 13).** A project `𝔞 = (a, A)`, with `A` a graph over a finite set of vertices `V_A`:
  "The set `V_A` of vertices of `A` will be called the carrier of `𝔞`."
- **Def 20 (p. 13).** "Two projects `𝔞` and `𝔟` of same carrier are said to be orthogonal when
  `⟪𝔞, 𝔟⟫ ∉ {0, ∞}` … and we define the orthogonal set of a set `A` of projects of same carrier as
  `A^⊥ = {𝔟 | ∀𝔞 ∈ A, 𝔞 ⊥ 𝔟}`."
- **Def 21 (p. 13).** "A non-empty set of projects `S` of same carrier `X` equal to its
  biorthogonal `S^⊥⊥` is called a conduct. We will call `X` the carrier of the conduct `S`."
- **Defs 23 and 26, Thm 27 (p. 14), Prop 28 (p. 15).** "Let `A`, `B` be conducts of disjoint
  carrier": then `A ⊗ B = {𝔞 ⊗ 𝔟 | 𝔞 ∈ A, 𝔟 ∈ B}^⊥⊥` and `A ⊸ B = (A ⊗ B^⊥)^⊥`. Prop 28 adds
  "`A ⅋ B = A^⊥ ⊸ B` for any conducts `A`, `B` of disjoint carriers".
- **Def 29 (p. 15).** Delocations: the same graph moved along a bijection of carriers.
- **Def 46 (pp. 23–24).** Localised variables `Xᵢ(j)` with a size `nᵢ`. "the location `♯Xᵢ(j)` of
  the variable `Xᵢ(j)` [is] the set `{(i, m) | jnᵢ ≤ m ≤ (j + 1)nᵢ − 1}`". Footnote 7: "The size
  allows us to interpret atoms as complex conducts and not only by conduct of carrier of
  cardinality 1."
- **Def 47 (p. 24).** "If `A`, `B` are formulas of locations `X`, `Y` such that `X ∩ Y = ∅`, then
  `A ⊗ B` (resp. `A ⅋ B`) is a formula of location `X ∪ Y`." Sequents ask "pairwise disjoint
  locations".
- **Defs 51–52 (p. 26).**
  - The basis associates to each name `Xᵢ` "a conduct of carrier `{0, …, nᵢ − 1}`".
  - `I_Φ(Xᵢ(j))` is "the delocation … of `Φ(Xᵢ)` along the bijection `x ↦ (i, jnᵢ + x)`".
  - `I_Φ((Xᵢ(j))^⊥) = (I_Φ(Xᵢ(j)))^⊥`.

**The verdict on Q4.**
- **[98] licenses orthogonals relative to a location.** Orthogonality exists only between projects
  of the same carrier, so `A^⊥` is taken among projects on `A`'s carrier.
  - Disjointness is disjointness of carriers, a property of locations. It passes to orthogonals:
    `A^⊥` and `B^⊥` have the carriers of `A` and `B`.
  - The ⅋ of disjoint conducts is `(A^⊥ ⊗ B^⊥)^⊥` with each negation on its operand's carrier.
    That is (V0)'s local par (2.1), and not #298's global par (2.2).
- **ES2022 adopts [98]'s localised syntax but not its carriers** (*Source*).
  - Its orthogonals range over all constellations (Defs 5.1, 5.10–5.11).
  - It replaces disjoint carriers by Def 5.14's condition on interaction, which does not pass to
    orthogonals (2.5; #298).
  - The source's intended reading supports relative orthogonals through this citation. It is not
    printed.
- **Precedent, not correspondence.** [98]'s projects, measurements and conducts are not
  constellations with ES2022's execution and class counting. The citation supports the architecture
  (localised objects, relative orthogonality, relocated occurrences); it does not make the two
  models equivalent.
  - A second, weaker pointer, about the finite tests of §5.1 and not about behaviours (p. 45): "we
    need to consider testing w.r.t. a specific class of objects (for instance the universe of
    proof-structures)".
- **`𝒰ᵒ` against [98].**

  | [98] | `𝒰ᵒ` |
  | --- | --- |
  | a project's carrier | a site set `L`, with `OU L` as "projects on `L`" |
  | Def 20's same-carrier orthogonal | `oneg L` |
  | `♯A` | `formulaSites` |
  | delocation | `SiteRelocation` |
  | size `nᵢ > 1` | the fat locations of 2.4 |

  - The differences: [98] measures interaction by `⟪·,·⟫ ∉ {0, ∞}` with a wager, where (V0) counts
    one class in a linear base; [98]'s graph lives on its whole carrier, while `OU L` admits
    constellations using part of `L`; and (V0) has padding.

### 3.2 Q3: Def 6.1 for (V0)'s basis

- **Disjointness: holds** (*Lean* `basis_disjoint`). `Ωᵒ_i(ℓ)` and `Ωᵒ_j(ℓ′)` at distinct sites are
  disjoint in every reading, for every `C′`. This covers Def 6.1's case `i ≠ j` at distinct
  addresses, and `i = j` as well.
  - **Not covered:** Def 6.1 as printed asks disjointness for `i ≠ j` at any addresses, the same
    one included. `basis_disjoint` says nothing there. The case does not arise in Def 6.2's
    interpretation, whose occurrences sit at distinct addresses, but (V0)'s basis is not shown to
    meet Def 6.1's disjointness clause in full.
- **The printed adapter: no instance** (*Lean* `printed_adapter_fails`).
  - The statement: `addStar (OΩ i ℓ) φ ≠ OΩ i ℓ′` for every star `φ` and `ℓ ≠ ℓ′`.
  - The member `[+ℓ(X)] + φ` keeps a ray at `ℓ`.
  - The thesis's executed form also keeps it (*by hand*). The source's adapter
    `[+t.p_A(t), +t.p_B(u)]` has two positive rays, so it does not link to a member's positive ray
    and `Ex` leaves the member's `+ℓ` ray in place.
- **Relocation: holds** (*Probe-prev* `image_OΩ`, `ointerp_reloc`). `Ωᵒ_i(ρ(ℓ))` is the relocation
  of `Ωᵒ_i(ℓ)`.
  - This is [98]'s delocation (Def 52) and ES2022's "same behaviour modulo conjugation" (§6), not
    Def 6.1's printed `+ … =`.
  - In #302's review's words, it is "a different located basis".
- **The unrestricted counterpart `ΩU`.**
  - The printed adapter fails (*by hand*, for the source's adapter, encoded as
    `φ = [+ℓ(X), +ℓ′(X)]`). The test `[−ℓ′(X), −ℓ(Y)]` of `Xᵢ` at `ℓ′` closes a 2-cycle with `φ`,
    so `[+ℓ(X)] + φ` has infinitely many classes against it.
  - Disjointness of its members is open (2.5).

### 3.3 Obstacles that no choice of universe fixes

| Obstacle | What it is | Effect on this verdict |
| --- | --- | --- |
| #194 | Def 3.15 tracks variables, so a shared ground ray escapes it; Lemmas 3.17, 5.2 and 5.12 inherit this as printed | **None.** The positive results use the stronger "no link across". The negative witnesses link rays that carry `X`. (V0)'s proofs do not use Lemmas 3.17, 5.2 or 5.12. |
| #298 | Def 5.18 states disjointness of `A`, `B`, but its tensor needs `A^⊥`, `B^⊥` disjoint | **Formulation only.** Both readings are checked. Both hold in `𝒰ᵒ` (2.1) and both fail at the axiom in the joint and unrestricted universes (2.2, 2.5). In `𝒰ᵒ⁺` the reading decides between "undefined" and "counterexample" (2.3). The printed gap remains. |
| #302 | Def 6.1's printed adapter has no instance among indexed behaviours | **Affects it.** (V0)'s basis is not a Def 6.1 basis as printed (*Lean*). It satisfies the relocation reading, which [98] supports and the print does not. |
| #337, issuecomment-7045643463 | ES2022's MLL observation (Def 6.13, Thm 6.14) uses switching tests and no basis, and switching correctness does not give typing (`Lx_strictOne`, `typed_candidate_false`) | **Limits its scope.** (V0)'s semantic typing (`mistyped_rejectedAll`) corresponds to no source theorem. The correspondence is with the basis interpretation of Defs 6.1–6.2, not with Def 6.13 or Thm 6.14. Soundness is not affected. |

Further assumptions, outside that list:
- **The pole.** (V0)'s `OOneAt` asks for one class *and* the union in the linear base: at most one
  partner per ray, finitely many classes. Neither ES2022's `⊥¹` nor [98] asks for this.
- **The execution** is the library's ray-injective one, in #58's scope.
- **The sequent par.** Def 6.2's `⟦⊢ C₁, …, Cₙ⟧ = ⟦C₁⟧ ⅋ … ⅋ ⟦Cₙ⟧` is a binary iterate, while (V0)'s
  `osequent` is the n-ary `(T₁ ⊙ ⋯ ⊙ Tₙ)^⊥`.
  - For two conclusions they agree (*by hand*): the pretensor of tests at apart sites lies in
    `𝒰ᵒ`, so `P^⊥⊥⊥ = P^⊥`.
  - For more it needs associativity of the one-class ⅋ (*open*).

### 3.4 Classification: conditional

**The universe that supports (V0)'s soundness results** is `𝒰ᵒ`, with each formula's orthogonal
taken at its own leaf sites, the linear base, and one class on ray-injective diagrams. The
selection does not matter there (level 1). Against ES2022, (V0) is a **localised, restricted
reconstruction** of the multiplicative connective formulas of Defs 5.15–5.18 and Def 6.2, using
relative orthogonality and a modified basis and execution domain. It is not the source's closure
cut down to a smaller universe: a relative orthogonal also asks the union to stay in the linear
base, and `onegU_of_oneg` gives one inclusion only. Four named hypotheses:

| | Hypothesis | Support |
| --- | --- | --- |
| H1 | Orthogonals relative to each formula's location, locations apart | [98] Defs 20–21, 23, 26, 46–47, which §6 cites. Not printed in ES2022. Necessary in the sense shown here: dropping it to the joint or the unrestricted universe breaks Def 5.14 at the axiom (*Lean*). |
| H2 | The relocation basis instead of Def 6.1's printed adapter | [98] Defs 29 and 52, and §6's "modulo conjugation". The printed condition has no instance (*Lean*). |
| H3 | The linear base and one class on ray-injective diagrams | Neither source: an additional assumption. |
| H4 | Site rays at the formula's leaf sites | The library's stable encoding of ES2022's addressed rays, with tests contracted. Address-disciplined enlargements keep Def 5.14 (*Lean*); the laws there are open. |

**Why conditional rather than positive or negative.**
- **Not positive.** ES2022 as printed does not interpret even the axiom sequent on this basis:
  Def 5.14 fails there in its universe (*Lean*). H3 has no source support.
- **Not negative.** (V0) does not use different connectives. Its clauses are the source's
  Defs 5.15, 5.16 and 5.18, under the located reading of the source's own citation, and its
  hypotheses hold at every connective (*Lean*).
- **Under H1–H4 the correspondence holds** (levels 1 and 2.1). It is not an equivalence with ES2022
  as printed.

## Answers in brief

- **Q0.** The selection is not the difference: all colours and `selectStable` give the same `OU`,
  `OOneAt`, `oneg`, `Ωᵒ`, interpretation and sequent behaviours (*Lean*). (V0) differs from ES2022
  in its universe, in where it takes orthogonals, in its linear base and in its observation.
- **Q1.** It depends on whether the extra rays can link across formulas.
  - Free extra colours break Def 5.14 at ⅋ (*Lean*, *Probe-prev*). So do rays at other sites:
    the joint universe and all constellations (*Lean*).
  - Address-disciplined colours (ES2022 §4.3's `c`, `t` on addressed terms) cannot link across
    apart locations, for any selection (*Lean*). They amount to more sites per location, which
    [98]'s sizes `nᵢ` also allow.
  - Whether (V0)'s laws survive them is open.
- **Q2.**
  - **`C′` = all colours**, by p. 45's convention. The universal reading is the same condition, and
    the existential one is vacuous (*Lean*).
  - **The failing pair in `par_atoms_empty`** is the tests `A^⊥`, `B^⊥` that Def 5.18's tensor
    needs (*Lean*, weak reading; strict reading with two-star tests by hand). The atoms are
    disjoint (*Lean*).
  - **#194** plays no part: the links carry `X`.
- **Q2b.**
  - **Vacuity.** Over all constellations, the tests of an atom carry junk at other sites. Def 5.14
    fails at the axiom for both readings of Def 5.18, in every reading of Def 3.15, for every `C′`
    with the site colours (*Lean*). So the source's ⅋ never applies to this interpretation of the
    axiom, as printed.
  - **The repair** is to take each operand's orthogonal at its own location, as [98] does.
- **Q3.** (V0)'s basis satisfies Def 6.1's disjointness (*Lean*) and the relocation reading of its
  adapter (*Probe-prev*). It does not satisfy the printed adapter (*Lean*).
- **Q4.** [98] is accessible. Its conducts have carriers, orthogonals are taken on the same carrier,
  and ⊗ and ⅋ need disjoint carriers.
  - So the source's pointer licenses relative orthogonals and (V0)'s local par, as a precedent for
    the architecture, not a correspondence of models.
  - ES2022 does not print this: it takes orthogonals over all constellations, and its Def 5.14
    replaces carrier disjointness by an interaction condition that does not pass to orthogonals.
- **Outcome (level 3): conditional**, on H1–H4: H1 and H2 are supported by [98], H3 and H4 are
  additional.

## What the open items would need

- **Laws and soundness with address-disciplined colours (2.4):**
  - contract a test's internal located links to a `PreTest`, keeping orthogonality to the formula
    and the class count with the vehicle;
  - drop classless components (Probe-prev `singleClass_union_classless`);
  - derive acyclicity from one class without a solving family given in advance. This is the
    general gap of `c3-v0-selected-colour.md`, step 2.
- **The total ⅋ over all constellations (2.5):** infinitely many classes from a cycle when a ray
  has two partners. The library's tools (`AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`,
  `not_finiteEntries_of_closedWalk`) assume one partner. The diagrams of `wire ⊎ freeTest` would
  have to be lifted into the larger union.
- **The members of `ΩU`**, for (R2) with two positive atoms: a characterisation of the unrestricted
  biorthogonal.
- **Associativity of the one-class ⅋**, for Def 6.2's iterated sequent par with three or more
  conclusions. Until it is settled, (V0)'s soundness is soundness for `osequent`, the n-ary
  `(T₁ ⊙ ⋯ ⊙ Tₙ)^⊥`, and for the iterated ⅋ only with two conclusions. For three it reduces to
  inner closure, `(T₁ ⊙ X^⊥⊥)^⊥ = (T₁ ⊙ X)^⊥` with `X` the other conclusions' tests, whose
  standard proof curries a test through partial execution (*by hand*).

## Deviations from the brief

- **The three levels.** The note follows the refinement sent during the work. A joint-universe
  section (2.2) was added as #298's template, which that refinement names.
- **The table's scope line.** The closing sentence of `research/c3/README.md` said (V0) has "a
  site-only selection, not ES2022's all-colour model". Level 1 shows the selection does not matter
  on `𝒰ᵒ`, so it now names the universe instead.
- **No other probe or note was changed.**
