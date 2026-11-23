# C3 study: cut for (V0)

*2026-11-23. Branch `research/c3-v0-cut` (never merged), from `afdcd25`, the head of
`research/c3-v0-colour-selection`. A scoping study, with Lean where an assembly or a small check
decides a question: `Probe/V0Cut.lean`, first committed at `bdee9cd`. It answers C1–C3 of the
brief, with the coordinator's three refinements (the axiom–cut fusions discharged hypothesis by
hypothesis; C1 and C2 stated for `osequent`; the curried form behind associativity). Posted on #58 as issuecomment-7096695393. R1 added after posting.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/V0Cut.lean`, namespace `ProbeV0Cut`.
  - `Probe/V0CutAxioms.lean` prints the axioms of its 26 headline facts. Each depends on
    `propext`, `Classical.choice` and `Quot.sound` at most.
  - No `sorry`, no `native_decide`, no new axiom. `bash research/c3/check.sh` passes at this
    branch's head.
- *Probe-prev (name)*: a declaration of an earlier probe on this branch (`V0Objective`,
  `V0Coverage`, `V0Partitions`, `V0WireIdentity`, `V0SequentSoundness`, …).
- *Library (name)*: a declaration on `main`, in `TranscendentalSyntax`, or a calibration in
  `Calibration`.
- *Source (page)*: ES2022 (arXiv 2207.08465), quoted as `c3-cut-adequacy-study.md` quotes the
  rendered PDF, with its page numbers.
- *By hand*: argued here only. *Open*: not settled here.

**Scope.**
- **The universe:** the reconstructed `OU` (`𝒰ᵒ`), with each formula's orthogonal at its own
  sites, the linear base and one class (`OOneAt`).
- **Counting classes**, on the library's ray-injective execution (under its standing `hMGU`),
  at stable sites.
- **The sequent interpretation** is `osequent`, the n-ary `(T₁ ⊙ ⋯ ⊙ Tₙ)^⊥` at the root
  placement. Nothing is claimed about Def 6.2's iterated ⅋ for three or more conclusions: its
  equality with `osequent` waits on associativity of the one-class ⅋. At placements other than
  the root, `oplaced Θ` is the same formula (Lean `oplaced`, `osequent_eq_oplaced`).
- **Not ES2022 as printed:** not Def 4.17's `±c` content, and not Thms 4.19, 6.7 or 6.12.
- **Status:** (V0) is experimental; (c), syntactic typing under `JoinsDual`, stays the
  established reconstruction.

## Verdicts

| | Question | Verdict | Evidence |
| --- | --- | --- | --- |
| C1 | Cut of MIX-free derivation vehicles | **Holds.** `Ex(P ⊎ K^pol_A ⊎ Q)` presents the vehicle of a MIX-free derivation of `⊢ Γ, Δ`, so it lies in `osequent (Γ ++ Δ)`. The cut wiring must be polarised. Route (a) is an assembly of about 520 lines. Route (b) does not apply: (V0) has no located basis and no flip-closure, and it lacks the modus ponens. | Lean |
| C2 | Cut of arbitrary members | **Fails as stated**, with a nonempty context, against the axiom's own vehicle. It needs consumption at the interface; coverage is not enough. Under consumption and an identification at each cut wire, it reduces to a one-class execution invariance in `𝒰ᵒ` for non-wire stars, which is open. | Lean, by hand, open |
| C3 | Class correspondences | `WireFusion` applies wire by wire: the axiom–cut step is two fusions, each hypothesis discharged, in either order. #220 and #342 need renaming links, which (V0)'s payload links break. The new correspondence is needed at **non-wire stars**, not at compound cut formulas: with the leafwise wiring every cut wire has one partner per ray. | Lean, Library, by hand |

## C1. Cut for proof-like derivation vehicles

### The statements (Lean)

```lean
theorem cut_execution (hMGU) (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    ∃ d₀ : Derivation (Γ ++ Δ), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable).PresentationEquivalent
        d₀.oneVehicle
theorem cut_osequent (hMGU) (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    osequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable)
```

- **What they depend on:**
  - `hMGU`, the library's standing hypothesis;
  - cut-free MIX-free derivations of `⊢ A, Γ` and `⊢ A^⊥, Δ`, with `A` first, as in the library's
    cut theorems;
  - their polarised vehicles, placed as #330 and #351 place them. `cutLeft` puts `A` at
    `n = |Γ| + |Δ|` and `Γ` at `0, …`; `cutRight` puts `A^⊥` at `n + 1` and `Δ` at `|Γ|, …`;
  - the polarised cut wiring `K^pol_A` (below).
- **The conclusion:**
  - an equivalence of presentations: one star per correct saturated class, multiplicities
    included;
  - membership of `osequent` at `⊢ Γ, Δ`'s root placement.
- `Γ ++ Δ ≠ []` is derived, not assumed: a contraction never ends at `[]` (Lean
  `pairReduces_nil`), and a derivation has a link (Probe-prev `links_ne_nil`).

### The cut wiring must be polarised

- **(c)'s `K_A` does not fit** (*by hand*). `cutWiring` has one star `[−(k, π)(X), −(m, π)(X)]` per
  leaf route `π`. The polarised vehicle `P` has `−(k, π)(X)` wherever `A` has `Xᵢ^⊥` at `π`. Two
  negative rays do not link, so `K_A` leaves that leaf unconsumed.
- **`K^pol_A = oneCutWiring A k m`** is `K_A` with each star's sign flipped at its negative leaf
  (Lean `oneCutWiring_eq_flipAt`). Its wire at `π` is:
  - `[−(k, π)(X), +(m, π)(X)]` where `A` has `Xᵢ`;
  - `[+(k, π)(X), −(m, π)(X)]` where `A` has `Xᵢ^⊥`.
- **It is (V0)'s own identity.** It is the polarised η-vehicle of `A^⊥` between `k` and `m`, up to
  the order of each wire's rays (Lean `oneCutWiring_eta`). So at the root placement it lies in
  `⟦⊢ A^⊥, A⟧ᵒ`, by identity soundness (Lean `oneCutWiring_osequent`, from Probe-prev
  `sequent_osequent` and `etaDer_links`). No flip is involved.

### Route (a), the proof (Lean)

1. **The flip on lists of binary stars** (section A, `flipSS`, `flipSP`). A sign flip at a set
   of sites `N`:
   - is the flip of the constellation (`flipAt_ofPairs`);
   - commutes with #347's contractions (`pairStep_flipSP`, `pairReduces_flipSP`), since it
     keeps the two signs of a site opposite;
   - keeps linklessness and distinct signed sites (`linkless_flipSP`, `nodup_flipSP`);
   - does not change the multigraph (`vertexEdges_map_flipSP`).
2. **The composite** (`oneCompositePairs_eq`). The polarised composite of the two derivations'
   links is #347's `cutCompositePairs` flipped at the negative leaves of the whole placement:
   - every link joins a positive leaf to a negative one (Probe-prev `links_lit`, `psg_lit`);
   - at the interface the whole placement's signs are the cut formulas' (`allNeg_iff_cutNeg`,
     `cutPairs_flip`).
3. **Finitely many classes.** The flip keeps #351's multigraph forest, so finitely many classes
   follow (Library `multiForest_cutComposite`, `finiteClasses_of_multiForest`).
4. **The execution.**
   - #351 gives the composed linking `L` (Library `exists_correct_composition`): a linking of
     `Γ, Δ`, joining dual atoms, `CorrectMIX`, with #347's contractions to it.
   - Flipped, those contractions contract the polarised composite.
   - #347 computes the execution as the flipped stars of `L` (Library `PairReduces.execution`).
5. **The derivation.** #327 gives `d₀` with `LinkEquiv d₀.linking L` (Library
   `exists_derivation_of_correctMIX`). The flipped `L` presents `d₀`'s polarised vehicle
   (Lean `flipped_vehicle`), since `d₀`'s links put the positive leaf first.
6. **MIX-free** (Lean `mixFree_of_cut`).
   - The library's edge count `Derivation.edges_length` is applied to `d'`, `d` and `d₀`.
   - The leaf counts give `|L| = |L₁| + |L₂| − #leaves(A)`.
   - A binary connective of `A` is a ⊗ on one side of the cut and a ⅋ on the other
     (`switchedEdges_dual`).
   - Together they leave `d₀` no MIX rule.
   - This is the one new combinatorial fact: the library proves `CorrectMIX` of the composition,
     not `CorrectMLL`.
7. **Membership** (Lean `cut_osequent`): Probe-prev `sequent_osequent` for `d₀`, moved along the
   presentation (Probe-prev `osequent_of_equiv`).

**Size.** About 520 lines: the flip 126, the composite 165, the count 95, the assembly 136. The
library supplied every hard step: composition, correctness, finiteness, execution and
sequentialisation.

### Route (b): does (c)'s `DerivationCutContext` apply? No

| (c)'s hypothesis | In (V0) | Evidence |
| --- | --- | --- |
| a located basis of the linear base (#302) | fails: the generator `[+ℓ(i·X)] ∈ Ωᵒ_i(ℓ)` is located at no sites, its payload not being a variable; and the poles differ: (c)'s `O_L` holds `∅` in every orthogonal (MIX), (V0)'s `OOneAt` asks one class | Lean `OΩ_not_located`; Library `IndexedBehaviour.empty_mem`; Probe-prev `member_sideΩ` (`∅ ∉ Ωᵒ_i`) |
| flip-closure (#317), for `K_A ∈ ⟦A⟧^⊥ ⅋ ⟦A⟧` (`cutWiring_mem`) | fails: `[+ℓ(X)] ∈ Ωᵒ_i(ℓ)`, its flip `[−ℓ(X)]` is not; **and not needed**: `K^pol_A` is (V0)'s identity vehicle | Lean `not_flipClosed_OΩ`, `oneCutWiring_osequent` |
| every atomic axiom realised (#303), for the unpolarised `[+u(X), +v(X)]` | (V0) realises the polarised wire; the unpolarised one fails the test `[−u(X)] ⊎ [+v(X)]`, two classes | Probe-prev `typed_realised`; *by hand* |
| `cut_mem_of_three`: objective rays, one variable per ray, at most one partner, consumption, and its modus ponens through #292's execution invariance and #320's freezing | objective: yes (Probe-prev `OU.objective`); one variable: no, payloads are plain terms; the modus ponens for `O¹` in `𝒰ᵒ` is missing (C2) | Library `ContextualCut` header; *by hand* |

**What would replace them.**
- The polarised wiring replaces the flip.
- (V0)'s identity soundness replaces `cutWiring_mem` (Lean).
- A one-class execution invariance in `𝒰ᵒ` would replace the modus ponens (*open*, C2).

**Which route is shorter.** (a): it is an assembly, done here. (b) needs new mathematics, the
execution invariance of C2.

## C2. The semantic cut rule for arbitrary members

### It fails as stated (Lean)

```lean
theorem naive_cut_fails (hMGU) (i : Nat) :
    oplaced (cutLeft [] [.negAtom i] (.negAtom i)) (emptyConstellation signature) ∧
      oplaced (cutRight [] [.negAtom i] (.negAtom i))
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))) ∧
      ¬ osequent [.negAtom i] (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)
```

- **The instance.** Cut `⊢ Xᵢ^⊥` (`A = Xᵢ^⊥`, `Γ` empty) against the axiom `⊢ Xᵢ, Xᵢ^⊥`
  (`Δ = Xᵢ^⊥`), at C1's placements.
- **The premises.**
  - The left member is `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` (Lean `empty_oplaced_negAtom`, from Probe-prev
    `negAtom_empty_member`).
  - The right one is the axiom's own polarised vehicle (Lean `wire_oplaced`, Probe-prev
    `typed_realised`).
- **The failure.** The wire `[+(1)(X), −(2)(X)]` of `K^pol` has no partner at `A`'s leaf. It joins
  the axiom, and `Ex ≃ [+(1)(X), −(0)(X)]` (Library `twoStar_execution`). Its ray at the consumed
  site `(1, ε)` is outside `⟦⊢ Xᵢ^⊥⟧ᵒ`'s universe.

**`LocatedCut`'s failure transfers, in part.**
- (c)'s `IndexedBehaviour.not_cut_of_unlinked` uses `∅` as a test of every behaviour, and a
  member's own unlinked ray (Library).
- In (V0), `∅` is a test of `Xᵢ` and a member of `Xᵢ^⊥` (Probe-prev `negAtom_empty_member`), but
  not a member of `Ωᵒ_i` (Probe-prev `member_sideΩ`). So `∅` is not everywhere.
- The mechanism transfers wherever a member omits an interface leaf: a ray without partner
  survives the execution, here the cut wire's.
- Per formula, a ⊗-leaf and the root of `Xᵢ^⊥` are covered by every test, not by every member
  (Probe-prev `side_cover`). Those are the leaves where it can happen.

### A second failure, with coverage and the identification (by hand)

- **The premises.**
  - Left: `V = [+k(X)] ∈ ⟦⊢ Xᵢ⟧ᵒ` at `k`.
  - Right: `W = [−m(i·U), +d(i·U), +m(j·V)]`, `j ≠ i`, a member of `⟦⊢ Xᵢ^⊥, Xᵢ⟧ᵒ` at `(m, d)`.
  - The wiring: `K^pol = [−k(X), +m(X)]`.
- **Why `W` is a member.** A test is `b ⊎ a`:
  - `b` is a member of `Ωᵒ_i` at `m`: one star `[+m(s)]` with `s` unifying with every `t ~ i·Y`.
    This is the hand classification of `c3-v0-experiment.md` §2; Probe-prev `member_sideΩ` gives
    the shape.
  - `a` is a test of `Ωᵒ_i` at `d` (Probe-prev `test_side`).
  - The union is the path `b — W — a`, and it is solvable. `b` has no negative ray, so `+m(j·V)`
    has no partner.
- **The failure.** `Ex(V ⊎ K^pol ⊎ W) = [+d(i·U), +m(j·V)]`: the junk ray stays at the
  interface site `m`.
- **What it shows.** Signed coverage holds at both ends, and the identification `X ~ i·U` holds.
  Consumption is what fails. So the rule needs consumption itself, not coverage: a member may
  carry rays of the test sign at its own sites, rays that no member of the dual ever meets.

### Hypotheses under which the rule holds

Let `V ∈ oplaced ((A, k) :: Θ_Γ)` and `W ∈ oplaced ((A^⊥, m) :: Θ_Δ)`, at apart addresses. The hypotheses are labelled K1–K5 (K for cut), apart from the model's H1–H4 in `v0-specification.md`; `H1′` is the library's renaming condition (#199).

| | Hypothesis | Status |
| --- | --- | --- |
| K1 | **Consumption**: every ray of `V ⊎ K^pol ⊎ W` at `A`'s or `A^⊥`'s leaves has a partner | needed (Lean `naive_cut_fails`; the junk example, *by hand*) |
| K2 | **At most one partner** in `V ⊎ K^pol ⊎ W ⊎ T`, for every test `T` of `Θ_Γ ++ Θ_Δ` | needed for every class tool here; holds for vehicle–test unions (Probe-prev `gl_partner`); *open* for members |
| K3 | **Identification at each cut wire**: fusing the wire into `V`'s ray `±(k, π)(t)`, every ray dual to its other end is dual to it with `t` for `X` | needed for the fusion (Library `WireFusionExamples.mismatch_changes_classes`). Under K1–K3 the wires fuse away one by one, as in C3, and `V ⊎ K^pol ⊎ W ⊎ T` has the classes of `V′ ⊎ W ⊎ T`, `V′` being `V` moved to `m` (*by hand*, on the pattern of Lean `axCut_fusion₁`, `axCut_fusion₂`) |
| K4 | **The direct cut**: `Ex(V′ ⊎ W) ⊎ T` has the classes of `V′ ⊎ W ⊎ T` | *open*. By hand it holds under E1–E4 below. E3 and E4 fail in general in `𝒰ᵒ`: the payload unification that types atoms in (V0) is the instantiation that H1′ forbids. |
| K5 | **The composition**: `V′ ⊎ W ⊎ T` has one class for every test | *open*. In (c) it is `cut_mem_of_three`'s modus ponens, applied twice. In (V0) it needs K4 for member–test unions, plus the erasure of partnerless rays, which may become padding in `𝒰ᵒ`. |

**K4 by hand.** Take `P ⊎ R`, executing `P`. The count is kept when:
- E1: at most one partner;
- E2: `P ⊎ R` is acyclic, so its components, and `P`'s, are trees, and classes are components;
- E3: each component of `P` is correct;
- E4: no link to `R` is lost when a component's free rays take its most general unifier.

*By hand* the reason is this:
- Contracting `P`'s components keeps a forest, and E1 and E4 keep the links.
- A correct component of `P ⊎ R` contracts to a correct one, since a solution of the whole
  instantiates each part's most general unifier.
- E3 and E4 stop an incorrect component from splitting into correct pieces once `P` is executed.

Derivation vehicles meet K1 and K3 at once: each interface leaf is consumed (Library
`freeEnds_cutCompositePairs`), and the payload is `X`, so the identifications are trivial and E4
is automatic. C1 proves their cut directly (Lean), without going through K4 and K5.

**Against `cut_mem_of_three`'s side conditions.**

| `cut_mem_of_three` (c) | (V0) |
| --- | --- |
| objective rays | automatic (Probe-prev `OU.objective`) |
| one variable in every ray, for #320's freezing and the one-variable forms | false in `𝒰ᵒ`; its role, that execution only renames the remaining rays, becomes E3 and E4 |
| at most one partner in `P ⊎ K` and `P ⊎ K ⊎ Q` | K2, also against the tests |
| `P ⊎ K ⊎ Q` consumes `C₁` and `C₂` | K1, the same condition, and needed (Lean) |
| the modus ponens through #292's invariance | K4 and K5, *open* |

**What (V0)'s members satisfy.**
- **Signed coverage** (Probe-prev `side_cover`, per formula, not per sequent):
  - every member covers the ⅋-leaves and the root of `Xᵢ`;
  - every test covers the ⊗-leaves and the root of `Xᵢ^⊥`.
  - So K1 can fail where members need not cover (the Lean counterexample), and through junk rays
    of the test sign (the hand example). Coverage is not consumption.
- **`PreTest`**: a formula's tests have at most one test-sign ray per site and no internal link
  (Probe-prev `Iface.tests`, `PreTest.uniq`, `PreTest.free`).
  - Members have no such normal form; derivation vehicles do (Probe-prev `vehicle_vside`).
  - So K2 holds for vehicles (Probe-prev `gl_partner`), and is open for members with the cut
    wires.
- **Trees**: a member–test union of one formula is a spanning tree (Probe-prev `tree_glue`). For a
  one-formula cut of members satisfying K1, subdividing its links by the cut wires keeps a tree
  (*by hand*). For sequents this is open.

### The curried form, for associativity (remark)

- **What associativity needs.** For three conclusions it reduces to the inner closure
  `(T₁ ⊙ X^⊥⊥)^⊥ = (T₁ ⊙ X)^⊥`, `X` being the other conclusions' tests. Its standard proof
  curries a test through partial execution: `f ⊥ (x ⊎ c)` iff the partial execution of `f ⊎ c`
  is orthogonal to `x`, for `f ∈ (T₁ ⊙ X)^⊥`, `c ∈ T₁` and `x ∈ X` or `X^⊥⊥`.
- **This study does not give it for (V0)'s located pairs.**
  - Its class-level results are C1's contraction computation and `WireFusion` under the
    identification. Both need the executed part to be wires. Here `f` is an arbitrary member and
    `c` an arbitrary test.
  - Their hypotheses point at what is missing. (V0)'s links at `T₁`'s sites instantiate `f`'s rays
    at `X`'s sites: H1′ fails, and E4 becomes a real condition.
- **The currying direction** (`f ⊥ (c ⊎ x)` ⇒ `Ex(f ⊎ c)° ⊥ x`, `°` erasing partnerless rays)
  holds *by hand* when `f ⊎ c ⊎ x` is one correct tree component. Then E3 and E4 hold, since
  `x` is in that component. This is what `tree_glue` gives for one formula. For sequents it is
  open.
- **The uncurrying direction**, which inner closure uses for `x′ ∈ X^⊥⊥`, needs E4 for `x′`: no
  link of `x′` lost under `c`'s instantiation. Nothing here supplies that for the closure. It is
  *open*, and it is where (V0)'s payload typing meets associativity.

## C3. Class correspondences

| Tool | Its hypotheses | C1's composites, against (V0) tests | Arbitrary members (C2) |
| --- | --- | --- | --- |
| #220 `PartialExecutionTrees` | #184's fragment (objective, disjoint op-closed selections); H1′ (executing `B` only renames the other rays, Library `RawConstellation.RenamesSelected`); unique partners and correct diagrams for `B`; tree components for `B` | applicable, *by hand*, with `B` the interface colours: the components are paths (Lean `oneComposite_atMostOnePartner`, Library `multiForest_cutComposite`), the links rename (payload `X`), and tests have no ray of an interface colour. **Not needed**: #347 computes the execution directly. | H1′ fails: interface links instantiate the remaining rays. Trees: a one-formula cut has them (*by hand*, from `tree_glue`); for sequents, *open*. |
| #342 `MergeSetup` | the union located (stable locations, so renaming links), bounded support, at most one partner, the merged rays each other's only partners | does not apply against (V0) tests. A test ray whose payload is not a variable is at no stable location (the mechanism of Lean `OΩ_not_located`). So `MergeSetup.singleClass_iff`'s locatedness fails for the union. | does not apply: a merge without substitution loses the link's equation |
| #362 `WireFusion` | wire shape (two rays, one variable `X`, in `x`); a partner, unique by at most one partner; a plain equation `X = t`; the identification | **applies to every contraction step**: each `PairStep` fuses a wire into its partner with `t = X`, and its identification holds trivially (`y′ = y`). *By hand*; the axiom–cut step is in Lean. | applies to the cut wires (fusing them into `V` moves `V` to `m`), with the identification a payload condition (K3); **not** to the direct cut `V′ ⊎ W`, whose stars are not wires |

### The axiom–cut step is two wire fusions (Lean)

- **The configuration** (`axCut`): `R = ((P ⊎ K) ⊎ W) ⊎ T`, where
  - `P = [+u(X), −k(X)]` is the left premise's axiom, with `A = Xᵢ^⊥` at `k`;
  - `K = [+k(X), −m(X)]` is `K^pol` for `Xᵢ^⊥` (Lean `oneCutWiring_negAtom`);
  - `W` is any right premise whose star `jw` carries `+m(t)` at `pw`, `t` plain;
  - `T` is any rest: the tests, and other stars.

**Fusion 1, `K` into `W`'s `+m(t)`** (`axCut_fusion₁`, through Library
`RawConstellation.WireFusion.of_fuseWireAt`):

| Obligation | Discharged by |
| --- | --- |
| the wire's shape: `x = −m(X)`, `y = +k(X)`, the only variable `X`, occurring in `x` | the configuration (`hasVar_X'`, `vars_X`) |
| the partner `z = +m(t)`, dual to `x` | `hW`, `dual_neg_pos` |
| unique partner | `hone : R.AtMostOnePartner selectStable`, **assumed** |
| the plain equation `X = t` | `PlainTerm t`, Probe-prev `link_eq_ray` |
| the identification: every ray dual to `+k(X)` is dual to `+k(t)` | from `hone`: the only such ray is the axiom's `−k(X)`, dual to `+k(t)` |

**Fusion 2, `P` into the fused star, in `R₁` (the constellation fusion 1 leaves)**
(`axCut_fusion₂`):

| Obligation | Discharged by |
| --- | --- |
| the wire's rays `−k(X)`, `+u(X)` in `R₁` | Library `ref_eq`: `P` is neither fusion 1's wire nor its partner |
| the partner `+k(t)` in `R₁` | Library `partner_ref` |
| unique partner in `R₁` | Library `atMostOnePartner_fused`, from `hone` |
| the plain equation | as before |
| the identification in `R₁`: every ray dual to `+u(X)` is dual to `+u(t)` | Library `ref_unfuse` brings each ray of `R₁` back to `R`. The fused ray `+k(t)` has the same sign as `+u(X)`, so it is not dual to it. Every other ray is `R`'s, where `AxIdent` (**assumed**) applies. |

**The other order**, as the brief words it: `K` into the axiom, then the axiom that results into
`W` (`axCut_fusionK`, `axCut_fusionAx`).
- Fusion 1's identification is trivial here, since `t = X`.
- Fusion 2's is `AxIdent` again. The fused ray `−m(X)` is dual to `+u(X)` only if `u = m`, and
  then it is dual to `+u(t)` too.
- The wire's rays come from `partner_ref` and `partner_other`, its shape from `partner_shape`.
- Both orders reach one constellation (`axCut_orders_agree`).

**The correspondence** (`axCut_singleClass_iff`): exactly one class, and finitely many classes, in
`R` exactly when in the twice-fused constellation. That constellation has no star at `P`'s or
`K`'s place, and `W`'s `+m(t)` replaced by `+u(t)` (`axCut_fused_ref`): the right premise moved
from the cut's leaf to the axiom's other leaf. That is the axiom–cut reduction.

**What stays assumed.**
- **`hone`**, at most one partner in the union. For vehicles against (V0) tests it holds *by
  hand*: `PreTest` has at most one test-sign ray per site, as in Probe-prev `gl_partner`. For an
  arbitrary `W` it is *open*.
- **`AxIdent`**: every ray dual to the axiom's free end `+u(X)` is dual to `+u(t)`.
  - It is trivial when `t = X` (Lean `axIdent_X`), the derivation case.
  - For an arbitrary member `W` it is a payload condition: `W`'s payload at `m` must unify with
    every test payload at `u`.
  - *By hand* it holds when that payload unifies with every term unifying with `i·Y`, as the
    payloads of `Ωᵒ_i`'s members do (Probe-prev `member_sideΩ`). In general it is *open*.

### A compound cut formula is not where a new correspondence is needed

- **The brief's claim was:** "a cut star with one partner per atom breaks `WireFusion`'s
  at-most-one-partner hypothesis".
- **That does not happen with the library's leafwise wiring.** `cutWiring` is "Lemma 4.18's
  duplicated cut star", one star per leaf route (Library `cutWiring`). So is `K^pol`. Each cut
  wire has one partner per ray, and the polarised composite has at most one partner per ray for
  every `A` (Lean `oneComposite_atMostOnePartner`, from distinct signed sites).
- **For derivation vehicles a compound cut is still a list of wires.** Its execution is #347's
  contraction sequence (Lean `cut_execution`), and each step is a wire fusion with `t = X`
  (*by hand*, after the Lean axiom–cut template).
- **Where a star could have one partner per atom.** Def 4.17 has one cut star per cut,
  `[p_{←e}(X), p_{→e}(X)]` at the cut formulas' addresses, which the library's cut star
  transcribes (Library `cutStar`'s docstring; Source, Def 4.17, p. 36). That its rays unify with
  the address of every atom below the cut, so that it has one partner per atom before Lemma
  4.18's duplication, is *by hand*. Neither (c) nor (V0) uses the unduplicated star.
- **Where a new correspondence is needed: at non-wire stars**, atomic or compound.
  - After the cut wires fuse away, the direct cut `V′ ⊎ W` of two arbitrary members executes stars
    with several rays and several variables.
  - `WireFusion`'s shape hypothesis fails there, and H1′ fails with it.
  - The missing tool is a component contraction: fuse a correct tree component along an explicit
    unifier, under E1–E4.

## The cut theorem (V0) has now

1. **`cut_execution` and `cut_osequent`** (Lean), for MIX-free cut-free derivations, at #330's
   and #351's placements, with `K^pol_A` and under `hMGU`. The execution of the cut presents the
   polarised vehicle of a MIX-free derivation of `⊢ Γ, Δ`, counting classes with multiplicities,
   and lies in `osequent (Γ ++ Δ)`. This is the exact cut-elimination simulation of (c)'s #347
   and #351, polarised, for MLL without MIX.
2. **`oneCutWiring_osequent`** (Lean): the cut wiring is the identity of `⟦A⟧`, as a member of
   `⟦⊢ A^⊥, A⟧ᵒ`, with no flip.
3. **`axCut_singleClass_iff`** (Lean): at the class level, the axiom–cut step against any right
   premise `W` and any rest `T`. It assumes at most one partner and `AxIdent`.
4. **Not available.** The rule for arbitrary members fails (Lean `naive_cut_fails`). Under K1–K3
   it reduces to K4 and K5, which are open.

## The plan for the rest, with sizes

- **R1. Proof nets as premises.** Take `CorrectMLL` typed linkings moved to C1's placements, with
  the library's `placedCorrect_left_of_correctMIX` and `placedCorrect_right_of_correctMIX` and the
  MLL sequentialisation. A corollary of `cut_execution`: about 60–100 lines.
- **R2. The class-level simulation against tests.** `Ex(P ⊎ K^pol ⊎ Q) ⊎ T` has the classes of
  `P ⊎ K^pol ⊎ Q ⊎ T` for every test `T`, by fusing wires along #347's contractions. Each step is a
  fusion with `t = X`; at most one partner comes from `PreTest`. About 400–700 lines: the stages
  are dependent, unlike Probe-prev `WireData`'s, and presentations must be moved between `ofPairs`
  and `fuseWireAt`. It is the semantic cross-check of C1 and the template for members.
- **R3. Placement-parametric soundness**, `oplaced Θ` at apart placements. Generalise Probe-prev
  `union_oneClass` from root placements: G1's `links_tree` already takes a placement. About
  200–400 lines. It gives `P` and `K^pol` as members at the cut placements: the semantic route's
  first two ingredients.
- **R4. A one-class execution invariance in `𝒰ᵒ`** for located pairs: K4 under E1–E4. Contract a
  correct tree component along an explicit unifier per star. Then the (V0) modus ponens with
  erasure into padding, and the analogue of `cut_mem_of_three`. Large:
  - `WireFusion` alone is 3120 lines for one wire, so the component version is estimated at
    2000–4000;
  - the modus ponens and the cut rule, a further 600–1100.
  - This gives C2 under K1–K3 and E1–E4.
- **R5. Associativity of the one-class ⅋**, the next milestone. Its uncurrying direction needs E4
  on the closure `X^⊥⊥` (above). That is open in content, not only in size, and it should be
  settled by hand before any Lean.

## Deviations from the brief

- **The cut wiring.** C1 is stated with `K^pol_A`, not (c)'s `K_A`, which does not link the
  negative leaves of polarised vehicles (*by hand*). `K^pol_A` is `K_A` flipped at its negative
  leaves, and (V0)'s own identity (Lean).
- **The order of conclusions.** The premises are `⊢ A, Γ` and `⊢ A^⊥, Δ`, `A` first, as in the
  library's cut theorems; exchange is in the calculus.
- **Size of C1.** The assembly is about 520 lines. That is not small, but every hard step was a
  library theorem, so it was done rather than stopped at the plan.
- **Extra Lean, beyond C1's assembly.**
  - Section G (210 lines) checks route (b)'s hypotheses and proves that `K^pol` is (V0)'s
    identity vehicle.
  - The C2 counterexample takes 97 lines.
  - The axiom–cut fusions (271 lines, both orders) follow the coordinator's first refinement.
- **The coordinator's refinements.**
  - The axiom–cut fusions are in Lean, each obligation discharged, the second in the first one's
    result.
  - C1 and C2 are stated for `osequent` and `oplaced`, the n-ary interpretation.
  - The curried form is a remark, under C2.
- **The README** gets a row for `V0Cut`, and its base line names `V0Cut` beside
  `V0WireIdentity`, which it imports. No earlier probe or note was changed.

## R1: proof nets as premises (Lean)

*Added after posting: item R1 of the plan above. `Probe/V0CutProofNets.lean`, namespace
`ProbeV0CutProofNets`, first committed at `ffbd49c`.*

- **Evidence labels.** In this section the label Lean (name) is a declaration of that module, and
  C1's declarations carry the prefix `ProbeV0Cut.`. The other labels are as at the top of this
  note.
- **Axioms.** `Probe/V0CutProofNetsAxioms.lean` prints the axioms of its 7 headline facts. Each
  depends on `propext`, `Classical.choice` and `Quot.sound` at most.

### The statements (Lean)

```lean
def moveLeft (Γ Δ : List Formula) (L : Links) : Links :=
  L.map fun e => (cycleVertex (Γ.length + Δ.length) e.1, cycleVertex (Γ.length + Δ.length) e.2)
def moveRight (Γ Δ : List Formula) (L : Links) : Links :=
  L.map fun e => (shiftVertex (Γ.length + Δ.length + 1) Γ.length e.1,
    shiftVertex (Γ.length + Δ.length + 1) Γ.length e.2)
theorem cut_execution_nets (hMGU) {L₁ L₂ : Links}
    (hL₁ : IsLinking (A :: Γ) L₁) (hd₁ : JoinsDual (A :: Γ) L₁)
    (hc₁ : (structureOf (A :: Γ) L₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) L₂) (hd₂ : JoinsDual (A.dual :: Δ) L₂)
    (hc₂ : (structureOf (A.dual :: Δ) L₂).CorrectMLL = true) :
    ∃ d₀ : Derivation (Γ ++ Δ), d₀.MixFree ∧
      (rayInjectiveExecutionRaw hMGU
        (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
          (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
          (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂))))
        selectStable).PresentationEquivalent d₀.oneVehicle
theorem cut_osequent_nets (hMGU) {L₁ L₂ : Links}
    (hL₁ : IsLinking (A :: Γ) L₁) (hd₁ : JoinsDual (A :: Γ) L₁)
    (hc₁ : (structureOf (A :: Γ) L₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) L₂) (hd₂ : JoinsDual (A.dual :: Δ) L₂)
    (hc₂ : (structureOf (A.dual :: Δ) L₂).CorrectMLL = true) :
    osequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂))))
      selectStable)
```

**The hypotheses.**
- `hMGU`, the library's standing hypothesis, as in C1.
- `L₁` is a linking of the leaves of `⊢ A, Γ` at its root placement (`IsLinking`). It joins dual
  atoms (`JoinsDual`), and its structure is `CorrectMLL`: every switching graph is a tree, so the
  net is MLL-correct, with no MIX. The same for `L₂` and `⊢ A^⊥, Δ`.
- Nothing else. `Γ ++ Δ ≠ []` is derived, as in C1.
- `CorrectMLL` can be read semantically. By #337's `correctMLL_iff_strictOne_of_linking` it is
  equivalent to `StrictOne (A :: Γ) Φ`, for any presentation `Φ` of `linkingVehicle L₁` (Library).

**The vehicles, at C1's placements.**
- Each premise's polarised vehicle is that of its oriented linking: the leaf of `Xᵢ` first in each
  pair (Library `orient`, #353), as Probe-prev `correctMLL_osequent` takes it.
- It is moved to C1's placement by the maps of Library `placedCorrect_left_of_correctMIX` and
  `placedCorrect_right_of_correctMIX`:
  - `moveLeft` takes `A` from `0` to `n = |Γ| + |Δ|`, and `Γ` down by one;
  - `moveRight` takes `A^⊥` from `0` to `n + 1`, and `Δ` from `1, …` to `|Γ|, …`.
- The composite is C1's, at C1's placements, with C1's `K^pol_A`.
- **The orientation is needed.** `JoinsDual` allows either end of a pair first, since `Xᵢ^⊥` is
  atomic, and the polarised vehicle sees the order (Library `oneLinkingVehicle_not_swap`).
  - *By hand*: take `A = X₀`, `Γ = X₀^⊥`, `Δ = X₀`, and `L₁` the axiom with its pair reversed.
  - Its star at `cutLeft` is `[+(0)(X), −(2)(X)]`, negative at `A`'s leaf, as `K^pol_A`'s wire
    `[−(2)(X), +(3)(X)]` is. Nothing links at that site.
  - The execution has two stars, each with a ray at `(2, ε)`. A vehicle of `⊢ X₀^⊥, X₀` has one
    star, and a plain ray at `(2, ε)` is outside `osequent`'s universe, as in C2. Both conclusions
    fail for the unoriented linking.
- For a linking whose pairs already have the leaf of `Xᵢ` first, `orient` is the identity (Library
  `orient_eq_self`). The statements then read with `moveLeft Γ Δ L₁`, as R1's brief wrote them.

### The proof (Lean)

1. **Sequentialisation.** Library `exists_mixFree_derivation_of_correctMLL` (#329) gives MIX-free
   derivations `d'` of `⊢ A, Γ` and `d` of `⊢ A^⊥, Δ`, with `LinkEquiv d'.linking L₁` and
   `LinkEquiv d.linking L₂`. It goes through Library `exists_derivation_of_correctMIX` (#327) and
   the edge count `Derivation.mixFree_of_correctMLL`.
2. **The placements.** At `cutLeft`, `d'`'s links are its linking moved (Lean `links_cutLeft`). At
   `cutRight`, `d`'s are (Lean `links_cutRight`). Both use Library `Derivation.links_map`, with
   `rootPlacement_cycle` and `rootPlacement_shift`, as the proofs of
   `placedCorrect_left_of_correctMIX` and `placedCorrect_right_of_correctMIX` do.
3. **No flips.** A derivation's linking is the net's oriented linking, up to order (Lean
   `perm_orient`, from Library `orient_signed` and `Derivation.orient_linking`). Moved: Lean
   `perm_cutLeft` and `perm_cutRight`.
4. **Presentations.** The polarised vehicles present each other (Library
   `oneLinkingVehicle_presentationEquivalent`). So do the composites (Library
   `RawConstellation.PresentationEquiv.disjointUnion`) and their executions (Library
   `rayInjectiveExecutionRaw_presentationEquiv`).
5. **C1.** Lean `ProbeV0Cut.cut_execution` for `d'` and `d` gives Lean `cut_execution_nets`. Lean
   `cut_osequent_nets` follows by Probe-prev `sequent_osequent` and `osequent_of_equiv`, as Lean
   `ProbeV0Cut.cut_osequent` does.

- **Size.** 143 lines: the header 28, the moves and the bridge to the derivations 54, the two
  theorems 51.
- **Not used as theorems:** `placedCorrect_left_of_correctMIX` and
  `placedCorrect_right_of_correctMIX`. C1 takes derivations, not `PlacedCorrect` linkings, so R1
  needs only their maps.

**Scope.** C1's:
- `𝒰ᵒ`, counting classes, on the library's ray-injective execution under `hMGU`, at stable
  sites;
- equivalence of presentations, multiplicities included;
- `osequent` at the root placement of `⊢ Γ, Δ`.

It covers one cut, given by its two cut-free premises, as in Library `LocatedSoundnessWithCut`. It
is not a proof structure with cuts, and not Def 4.17's `Φ^ax_S ⊎ Φ^cut_S`.
