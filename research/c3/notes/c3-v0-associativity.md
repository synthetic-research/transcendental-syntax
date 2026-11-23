# C3 study: associativity of (V0)'s connectives

*2026-11-23. Branch `research/c3-v0-associativity` (never merged), from `57bbe43`, the head of
`research/c3-v0-cut`. A scoping study, with Lean for decisive checks and one assembly:
`Probe/V0Associativity.lean`, first committed at `27d12a0`. It answers Q1–Q4 of the brief and the
coordinator's refinement, in the user's words: "Can closure at a formula's sites be extended to a
larger location without changing the interpretation of that formula?" Posted on #58 as issuecomment-7098578076.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/V0Associativity.lean`, namespace `ProbeV0Assoc`.
  - `Probe/V0AssociativityAxioms.lean` prints the axioms of its 19 headline facts. Each depends on
    `propext`, `Classical.choice` and `Quot.sound` at most.
  - No `sorry`, no `native_decide`, no new axiom. `bash research/c3/check.sh` passes at this
    branch's head.
- *Probe-prev (name)*: a declaration of an earlier probe on this branch (`V0Objective`,
  `V0Generic`, `V0Nested`, `V0Ident`, `V0Partitions`, `V0Cut`, …).
- *Library (name)*: a declaration on `main`, in `TranscendentalSyntax`, or a calibration in
  `Calibration`.
- *By hand*: argued here only. *Open*: not settled here.
- No source is quoted: every claim is about the reconstruction.

**Scope.**
- **The universe:** the reconstructed `OU` (`𝒰ᵒ`), each formula's orthogonal at its own sites, the
  linear base, and one class (`OOneAt`).
- **Counting classes**, on the library's ray-injective execution, at stable sites.
- **Not ES2022 as printed:** not Prop 5.17(2), and not Def 6.2's iterated ⅋ as printed. "The local
  par" is `ointerp`'s ⅋ clause (`opar` below).
- **Status:** (V0) is experimental. (c), syntactic typing under `JoinsDual`, stays the established
  reconstruction.

**Labels.** A1–A5 are this study's statements (below), apart from the model's H1–H4
(`v0-specification.md`) and the cut rule's K1–K5 (`c3-v0-cut.md`).

**Notation.** For a sequent `⊢ C₁, C₂, C₃` at its root placement: `Lₖ = formulaSites Cₖ (k, ε)`,
`Tₖ = oitests Cₖ (k, ε)`, `M = L₂ ∪ L₃`, `L = L₁ ∪ M`. `X^⊥_N` is `oneg N X`, so `X^⊥⊥_N` is the
closure of `X` at `N`. Then:
- the right-nested par `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)` is `(T₁ ⊙ (T₂ ⊙ T₃)^⊥⊥_M)^⊥_L` (by hand: unfold
  `opar` and use `A^⊥⊥⊥ = A^⊥`, Library `PreBehaviour.triorthogonalIn`);
- `osequent [C₁, C₂, C₃]` is `(T₁ ⊙ T₂ ⊙ T₃ ⊙ {∅})^⊥_L` (Probe-prev `osequent`).

## Verdicts

| | Question | Verdict | Evidence |
| --- | --- | --- | --- |
| — | Does closure at a formula's sites extend to a larger location? | **No**, already for a formula behaviour. `∅` lies in `⟦Xᵢ ⊗ Xⱼ^⊥⟧` at its sites. It is not in the closure of `⟦Xᵢ⟧ ⊙ ⟦Xⱼ^⊥⟧` at one more site. Single orthogonals are location-stable; closures are not. | Lean, by hand |
| Q1 | Which route applies? | (c)'s one-class located route (`LocatedOneClass`, `LocatedOneClassConnectives`): it has (V0)'s pole. Its abstract steps re-run for `OU` and `OOneAt`. Its two concrete inputs fail. Elimination and closure extension (A4, A2) fail in Lean. Sub-union closure (A3) fails in general, by hand. | Lean, Library, by hand |
| Q2 | Do the hypotheses hold? | **Fail**, also for the formula behaviours. `hBC` fails for every sequent `⊢ C₁, Xᵢ^⊥, Xⱼ`. The `𝒰ᵒ` form of `SitesEliminable` fails. Associativity itself fails for (V0)'s tensor and local par on behaviours at pairwise apart sites. The obstruction is a **black hole**: a component at a foreign site with no solution. | Lean |
| Q3 | Formula behaviours | **Open**, not refuted. Every sequent member links every conclusion (generic tests), so the black hole cannot be the member and test associativity needs. By hand, A1 holds when `C₂` and `C₃` are atoms (any `C₁`). That includes the family where `hBC` fails. | Lean, by hand, open |
| Q4 | `osequent` and Def 6.2's iterated ⅋ | Two conclusions: **equal**. Three: both bracketings **lie in** `osequent`, and equality is **open for every bracketing**. By hand it holds when the inner pair are atoms. No bracketing is singled out. | Lean, by hand, open |

## The refined question: does closure at a formula's sites extend?

**No, for the formula behaviours too** (Lean).

```lean
theorem tensor_closure_not_local (i j : Nat) (w₀ : SequentVertex) {k : StableSite}
    (hk : ¬ formulaSites (.tensor (.atom i) (.negAtom j)) w₀ k) :
    ointerp (.tensor (.atom i) (.negAtom j)) w₀ (emptyConstellation signature) ∧
      ¬ oneg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
          (oneg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
            ((ointerp (.atom i) (child w₀ .left)).pretensor
              (ointerp (.negAtom j) (child w₀ .right))))
        (emptyConstellation signature)
```

- `tensor_closure_not_local_here` takes for `k` the tensor's own address, a site of no leaf.
- The generic form is `closure_not_extend`. Take `A ∋ [+v(X)]` whose members are sides at `v`, with
  a star and a special `+v` ray, and `B ∋ [−w(X)]` whose members are sides at `w`, with special
  `−w` ray. Then the closure of `A ⊙ B` at `S = {v, w}` contains `∅`. Its closure at any
  `L ⊇ S ∪ {k}` with `k ∉ S` does not. The formula instance has `A = Ωᵒ_i`, `B = ¬Ωᵒ_j`.

**Why `∅` is in the closure at `S`** (Lean `test_one_star`).
- A test `σ` of `A ⊙ B` at `S` is orthogonal to the generic member `[+v(X)] ⊎ [−w(X)]`. Its
  variable payloads link to every ray of `σ` of the other sign at their site.
- So `σ` has no internal link: any link of `σ` at `v` or `w` would give one of its rays a second
  partner (`pg_noLink`).
- One class with the generic member then makes `σ` a single star (`pg_linked`, the reach argument).
  A single star with no link is one class alone, and that is orthogonality to `∅`.

**Why it is not in the closure at `L`** (Lean `hole_test`).
- **The black hole** is `hole w k = [+w(X), +k(l·X), −k(X·r)]`.
  - Its two rays at `k` are each other's only partners.
  - At any copy of the star, the two link equations put `X := r` and `X := l`.
  - So no correct saturated diagram has a vertex there (`no_vertex_at_hole`, on the pattern of
    Probe-prev `ProbeV0.ghost_noClass`). It has no class (`hole_noClass`).
- It swallows any test `n` of `Xⱼ`: `n ⊎ hole` has no class (`hole_side_noClass`). A diagram at
  `n`'s star reaches the hole through `−w(t)` and `+w(X)`.
- Against `m ⊎ n`, `m ∈ A` stays one class alone and `n ⊎ hole` has none: one class
  (`hole_meets`). So the hole is a test of `A ⊙ B` at `L`, and `∅ ⊎ hole` has no class.
- At `S` no test can do this: every test there is one star with no link.

**What is location-stable** (by hand).
- **Single orthogonals are.** For `Y ⊆ 𝒰ᵒ_S` and `S ⊆ L`, `Y^⊥_L` restricted to `𝒰ᵒ_S` is
  `Y^⊥_S`. For a member of `𝒰ᵒ_S`, a union lies in `𝒰ᵒ_L` exactly when it lies in `𝒰ᵒ_S`.
- **Closures are not.** Library `biorthogonalIn_restrict` gives one inclusion. The other is
  `tensor_closure_not_local`'s counterexample.
- **Where `ointerp` closes:**
  - at the atoms (`OΩ`): extension holds there (by hand).
    - A member of `Ωᵒ_i` is one star whose `+ℓ` payload unifies with every typed payload
      (Probe-prev `member_side_of`).
    - It has no negative ray: a test with positive junk of a unifying payload would link it
      twice.
    - So a test at `L` meets it as it meets a generator.
  - at a ⊗, its members: extension fails (Lean).
  - at a ⅋, the tests of its inner tensor: extension fails (Lean, `hBC_fails` below).

**By-product** (Lean, `tensor_closure_not_local`'s first half; Probe-prev `negAtom_empty_member`
for `⟦Xⱼ^⊥⟧`).
- `∅ ∈ ⟦Xᵢ ⊗ Xⱼ^⊥⟧`.
- By the same one-star argument, `∅ ∈ ⟦Xₐ ⊗ X_b⟧` (by hand).
- So `∅` is a member of one-conclusion sequents that have no proof (by hand,
  `osequent [C] = ⟦C⟧` by `A^⊥⊥⊥ = A^⊥`).
- Gate 3 of the specification concerns proof-like vehicles, so this does not touch it. A
  full-completeness reading ("every member is a proof") would fail.

## Q1. Which route applies

**The library has three associativity routes.**

| Route (Library) | Pole | Fit for (V0) |
| --- | --- | --- |
| `BehaviourConnectives.orthogonal_pretensor_biorthogonal`, `tensor_assoc` | one universe, any symmetric, presentation- and union-invariant relation | one location only; the pole-free form `PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty` needs (D), below |
| `IndexedAssociativity`, `LinearAssociativity` (`sitesEliminable_linear`, `biorthogonalIn_extend_linear`, `tensorAt_assoc_linear`) | (c)'s `O_L`: the union lies in the linear base (finitely many classes) | not (V0)'s pole |
| `LocatedOneClass`, `LocatedOneClassConnectives` (`sitesEliminable_oneAt`, `biorthogonalIn_extend_oneAt`, `tensorOneAt_subset_closure`, `tensorOneAt_assoc`, `parOneAt_assoc`) | (c)'s `OneAt`: exactly one class in the located linear universe | **the exact analogue**: `OOneAt` is `OneAt` with `𝒰ᵒ` for the stable-located universe |

**Re-running it for `OU` and `OOneAt`.** Step by step:

| Step (Library) | In (c) | In (V0) | Evidence |
| --- | --- | --- | --- |
| Symmetry, presentation and union invariance | `oneAt_symm`, `presentationInvariant_oneAt`, `unionInvariant_oneAt` | hold: `OOneAt` depends on `X ⊎ Y` up to presentation | Probe-prev `OOneAt.symm`, `OOneAt.of_equiv` |
| A foreign link joins two distinct stars | the test is acyclic, as finitely many classes is acyclicity | **fails** for the black hole: its foreign link joins its star to itself. A cyclic test lies in `𝒰ᵒ` when no cover of its cycle is correct | Lean `hole_noClass`; soundness-scope §5 item 4, by hand |
| Merge two stars along a foreign link, erasing both rays (`RawStar.mergeErasing`, `MergeSetup`) | keeps the links, at most one partner and acyclicity (`MergeSetup.walk_lift`, `walk_delete`) | the graph steps survive, being payload-free; the erasure drops the link's equation | Library; soundness-scope §5 item 1, by hand |
| "Merging keeps one class" (`MergeSetup.singleClass_iff`) | classes are components: every located diagram is correct at stable sites (#337) | **fails**: a component can be incorrect, and erasing an equation can make it correct. A unifying merge (`WireFusion` for wires) needs the identification, and an unsolvable foreign component has nothing to merge into | soundness-scope §5 item 1, by hand; Library `WireFusionExamples.mismatch_changes_classes`; Lean `hole_noClass` |
| Erase the foreign rays left without partner (`eraseForeign`) | keeps one class | survives: a ray without partner enters no edge | by hand; Library `linkCorrespondence_eraseUnlinked` is the same move |
| Elimination (`sitesEliminable_oneAt`) | holds | **fails** (A4) | Lean `not_eliminable` |
| Closure extension (`biorthogonalIn_extend_oneAt`) | holds | **fails** (A2) | Lean `closure_extension_fails`, `tensor_closure_not_local` |
| `hAB`, `hBC` (`tensorOneAt_subset_closure`) | holds | **fails** for (V0)'s sequent tests | Lean `hBC_fails` |
| Sub-union closure (D) (`oneAt_down`) | holds: finitely many classes is acyclicity, which passes to sub-unions | **fails in general** (A3, example below); holds for the triples A1 uses (Q3) | by hand |
| The between-lemma without a pole (`PreBehaviour.orthogonalIn_pretensor_between_of_nonempty`) and the pre-tensors' associativity (`PreBehaviour.orthogonalIn_pretensor_assoc`) | used | survive: generic in the universe and the relation; they need (D) only at the triples used | Library |

**(D) fails in `𝒰ᵒ`** (by hand).
- Take `X = [+a(V), +b(V), +c(V), +d(V)]`, `Y = [−a(W), −b(W)]` and
  `Z = [−c(e₁)] ⊎ [−d(e₂)] ⊎ [p]`, with `e₁ ≠ e₂` ground and `p` padding.
- `X ⊎ Y` is a consistent 2-cycle. Its covers of every degree are correct saturated classes, so
  it has infinitely many and is not in `𝒰ᵒ`.
- In `X ⊎ Y ⊎ Z` every copy of `X` gets `V := e₁` and `V := e₂`. So the cycle's component has no
  class, `[p]` has one, and `OOneAt L X (Y ⊎ Z)` holds.
- This is the soundness-scope note's item 4 (inconsistent cycles in the linear base), used against
  (D).

**What (V0) needs, exactly.** For the right-nested ⅋ of `⊢ C₁, C₂, C₃`:
- **A1 (inner closure, the content):** `(T₁ ⊙ (T₂ ⊙ T₃)^⊥⊥_M)^⊥_L = (T₁ ⊙ T₂ ⊙ T₃)^⊥_L`.
  Equivalently, `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) = osequent [C₁, C₂, C₃]`. The inclusion `⊆` holds (Lean,
  Q4); `⊇` is the content.
- **A2 (the library's `hBC`):** `(T₂ ⊙ T₃)^⊥⊥_M ⊆ (T₂ ⊙ T₃)^⊥⊥_L`. With A3 it gives A1, by
  the between-lemma at `L`.
- **A3 ((D), restricted):** `OOneAt L Φ (t₁ ⊎ (t₂ ⊎ t₃)) → t₁ ⊎ Φ ∈ 𝒰ᵒ_L`. This is the currying
  step, and it needs a nonempty `T₂ ⊙ T₃`, which generic tests give.
- **A4 (elimination):** `OSitesEliminable M L`. It is the `𝒰ᵒ` form of `SitesEliminable` and
  implies A2 (Lean `extend_of_eliminable`).
- **The left-nested ⅋** needs the same with `T₁ ⊙ T₂` closed at `L₁ ∪ L₂`. A longer bracketing
  needs one A1 at each inner node.

**The cut study's remark** (`c3-v0-cut.md`, "The curried form").
- That remark curried through partial execution. The library's route curries by union, with no
  execution, so the obstacle it named drops out of the route: E4 on the closure.
- The route does not change the verdict for the formula behaviours, which stays open. It sharpens
  it:
  - the route's own input, A2, is false (Lean);
  - so the closure at `M` really differs from the part at `M` of the closure at `L`;
  - no route through A2 or A4 can work.
- The route of Q3 needs no partial execution either.

## Q2. Do the hypotheses hold? No

**`hBC` fails for (V0)'s sequent par** (Lean).

```lean
theorem hBC_fails (C₁ : Formula) (i j : Nat) :
    oneg (sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
        (oneg (sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
          ((oitests (.negAtom i) (1, [])).pretensor (oitests (.atom j) (2, []))))
        (emptyConstellation signature) ∧
      ¬ oneg (placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
          (oneg (placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
            ((oitests (.negAtom i) (1, [])).pretensor (oitests (.atom j) (2, []))))
        (emptyConstellation signature)
```

- The tests of `Xᵢ^⊥ ⅋ Xⱼ`, closed at their sites, contain `∅`. Their closure at the sequent's
  sites does not, for every `C₁`: the hole sits at any site of `C₁`.
- `∅` is not in `T₂ ⊙ T₃`: the tests of `Xᵢ^⊥` are one-star members of `Ωᵒ_i` (Probe-prev
  `member_side`).

**Elimination fails** (Lean).
- `OSitesEliminable M L`: every member `τ` of `𝒰ᵒ_L` has a member `σ` of `𝒰ᵒ_M` that meets every
  member of `𝒰ᵒ_M` as `τ` does.
- It implies closure extension (`extend_of_eliminable`, the proof of Library
  `biorthogonalIn_extend`).
- So it fails from a tensor's sites to those sites plus its own address (`not_eliminable`).
- `closure_extension_fails` refutes extension as a universal statement.

**Associativity fails on behaviours at pairwise apart sites** (Lean).

```lean
theorem tensor_not_assoc (i j : Nat) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    oitensor (· = v) (sitesUnion (· = w) (· = k)) (OΩ i v)
        (oitensor (· = w) (· = k) (oneg (· = w) (OΩ j w)) (emptyB k)) ≠
      oitensor (sitesUnion (· = v) (· = w)) (· = k)
        (oitensor (· = v) (· = w) (OΩ i v) (oneg (· = w) (OΩ j w))) (emptyB k)
theorem par_not_assoc (i j : Nat) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    opar (· = v) (sitesUnion (· = w) (· = k)) (oneg (· = v) (OΩ i v))
        (opar (· = w) (· = k) (OΩ j w) (oneg (· = k) (emptyB k))) ≠
      opar (sitesUnion (· = v) (· = w)) (· = k)
        (opar (· = v) (· = w) (oneg (· = v) (OΩ i v)) (OΩ j w)) (oneg (· = k) (emptyB k))
```

- **The operands.** Two are formula behaviours, `⟦Xᵢ⟧` and `⟦Xⱼ^⊥⟧`. The third is
  `emptyB k = {∅}^⊥⊥` at `k`, a behaviour at `k` whose members have no star (`emptyB_none`).
- **The tensor.** `∅` lies in `(⟦Xᵢ⟧ ⊗ ⟦Xⱼ^⊥⟧) ⊗ {∅}^⊥⊥`, as it lies in the inner tensor. It is not
  in `⟦Xᵢ⟧ ⊗ (⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥)`, which the hole at `k` tests.
- **That test needs the inner tensor's members** (`inner_tensor_sides`).
  - `[+w(X), +k(X)] ⊎ [−k(X)]` meets every test of `Xⱼ` in one class (Probe-prev `glue_oneClass`).
  - Its internal link leaves no partner to a ray at `k`.
  - So these members have no ray at `k`. They lie in the closure at `w`, so they are tests of `Xⱼ`.
- **The par.** Its operands are `⟦Xᵢ^⊥⟧`, `⟦Xⱼ⟧` and `{∅}^⊥` at `k`, whose negations are the
  tensor's operands. The hole lies in the right bracketing and not in the left one, whose tests
  include `∅ ⊎ ∅`.
- **The model.** This is modelled on Library `IndexedAssociativityExamples` (`not_hAB`,
  `not_assoc`). There the base was artificial. Here it is (V0)'s own, and the separating test is
  the black hole.
- **Why the third operand matters.** It is the only one that leaves its site free: nothing in
  `{∅}^⊥⊥` occupies `k`, so the hole has room there.

**The `IndexedAssociativity` header's by-hand concern** (a test star at foreign sites that never
closes into a saturated diagram, yet makes a site two-sided).
- **The linear base excludes the ray-counting version**: at most one partner (Library
  `LinearAssociativity`'s docstring).
- **(V0) readmits it through payloads.** The black hole never closes into a *correct* saturated
  diagram, and it absorbs whatever links to its free ray.
- **The site-ray shape does not exclude it.** The hole is three site rays with plain payloads
  (`X`, `l·X`, `X·r`).
- **`PreTest` does not exclude it.**
  - `PreTest` constrains a formula's tests at the formula's own sites (Probe-prev `Iface.tests`,
    `PreTest`).
  - The hole lies at a foreign site, in a test at the larger location.
  - At the formula's own sites the generic members do exclude black holes: every test there is
    one star with no link (Lean `test_one_star`).

**Can the foreign part be solved inside the test first?** Only in two conditions:
- each foreign component is solvable;
- no link to the smaller location is lost under its unifier.

These are the cut study's E3 and E4, which its K4 asks of stars that are not wires, and
`WireFusion`'s identification for wires (Library). So the unifier must be applied, not erased.

Then the solved test meets every member at the smaller location as before (by hand). A black hole
has no solution, so there is nothing to solve it to. No test at the smaller location imitates it
(Lean `test_one_star`).

## Q3. The formula behaviours

**Why the counterexamples do not reach A1** (by hand).
- **The tests A1 needs.** At the larger location they are `Φ ⊎ t₁`, with `Φ ∈ osequent` and
  `t₁ ∈ T₁`.
- **Every conclusion has a generic test**: one ray of the test sign at each of its sites, with a
  variable payload. For atoms these are `[−ℓ(X)]` and `[+ℓ(X)]`. In general they are relocated
  generic members of `C^⊥` (Probe-prev `oitests_dual_reloc`, `Iface.gen`).
- **Against the all-generic test, `Φ` has no internal link.** Each such link would give one of `Φ`'s
  rays a second partner.
- **Every equation is solvable**, the test's variables being fresh.
- **So one class makes the union connected.** `Φ` links every conclusion, in particular the
  `C₂`-test.
- **The hole needs the reverse.** It works by leaving `T₂`'s part isolated and swallowing `T₃`'s.
  `Φ ⊎ t₁` never does that.

**A1 when `C₂` and `C₃` are atoms, any `C₁`** (by hand). The steps:
1. **The tests of the inner par.**
   - The generic par member is one star with variable payloads at `v` and `w`.
   - Against it, a test `x′` of `⟦C₂⟧ ⅋ ⟦C₃⟧` has three properties:
     - at most one ray of the test sign at each site;
     - no internal link;
     - no star with both: two parallel links to the generic star make a consistent cycle.
   - With the typed members and the members carrying test-sign junk, one gets
     `T₂₃ ⊆ (T₂ ∪ {∅}) ⊙ (T₃ ∪ {∅})`, up to rays of the member sign at a positive leaf of the
     other atom.
   - `∅` enters only for a negative atom, whose tests (`Ωᵒ_i`, Probe-prev `member_sideΩ`) are
     never empty. That is `hBC_fails`'s witness.
2. **Junk is inert.**
   - A sequent member has no ray of the test sign at a positive leaf. A test of that atom carrying
     junk with a unifying payload would close a cycle: with the generic tests of the other
     conclusions the union is connected (above).
   - So the extra rays of `x′` meet nothing in `Φ ⊎ t₁`. The union has the classes of
     `Φ ⊎ t₁ ⊎ x`, with `x ∈ T₂ ⊙ T₃`.
3. **A missing negative-atom test is a free leaf.**
   - `[+v(X), v°(X)]` is a member of `Ωᵒ_i`, hence a test of `Xᵢ^⊥`.
   - `Φ ⊎ t₁ ⊎ [+v(X), v°(X)] ⊎ x₃` is one class.
   - Fusing that wire into `Φ`'s only `−v` ray is Library `WireFusion`, with a trivial
     identification. It turns the ray into padding.
   - So it gives the classes of `Φ ⊎ t₁ ⊎ x₃`, by Library `linkCorrespondence_eraseUnlinked`.

So the witness `∅` of `hBC_fails` passes every `Φ ⊎ t₁`, and A1 holds there. The steps are by hand
and should be checked before any reliance.

**What a proof for all formulas would take.**
- **A5 (decomposition, open):** every test `x′` of `C₂ ⅋ C₃` at `M` is a union `x₂ ⊎ x₃`, up to rays
  of the member sign at positive leaves of the other conclusion. Each `xₖ` is a test of every
  *nonempty* member of `⟦Cₖ⟧`.
  - **The route** (by hand):
    - a fusion `m₂ ⋈ G₃` of any nonempty member with a generic member of `⟦C₃⟧` is a par member,
      by gluing as Probe-prev `Iface.par`'s fusions;
    - `G₃ ⊎ x₃` is one correct tree (Probe-prev `gen_tree`, `gen_cons`, `tree_glue`);
    - so `x′ ⊥ m₂ ⋈ G₃` gives `x₂ ⊥ m₂`;
    - a star with test-sign rays on both sides double-links a fused generic member.
  - **The gap:** junk of `x₃` at `L₂` may link a test-sign ray of `m₂`. Members at negative leaves
    carry such rays, so another par member must exclude this.
- **From A5 to A1.**
  - `x₂` differs from a test of `C₂` only when `∅ ∈ ⟦C₂⟧` and `x₂` is not one class alone.
  - For atoms that is the missing leaf of step 3. In general a leaf-completion lemma is open.
- **What helps:**
  - `PreTest`: the inner par's tests have no internal links, so no black hole inside them;
  - generic witnesses: they make sequent members link every conclusion;
  - `tree_glue`: the gluing.
- **What is not needed:** typing against `t₁`'s instantiation (E4). The route compares
  `Φ ⊎ t₁ ⊎ x′` with `Φ ⊎ t₁ ⊎ x` directly and contracts nothing.

## Q4. The sequent interpretation

**What holds** (Lean).

```lean
theorem osequent_two :
    osequent [C₁, C₂] = opar (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))
      (ointerp C₁ (0, [])) (ointerp C₂ (1, []))
theorem right_subset_osequent :
    ∀ Φ, opar (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) (ointerp C₁ (0, []))
        (opar (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (ointerp C₂ (1, []))
          (ointerp C₃ (2, []))) Φ →
      osequent [C₁, C₂, C₃] Φ
theorem left_subset_osequent :
    ∀ Φ, opar (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        (formulaSites C₃ (2, []))
        (opar (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (ointerp C₁ (0, []))
          (ointerp C₂ (1, [])))
        (ointerp C₃ (2, [])) Φ →
      osequent [C₁, C₂, C₃] Φ
```

- **`opar`** is `ointerp`'s ⅋ clause on behaviours (`ointerp_par`, `rfl`).
- **They depend on** nothing beyond the definitions:
  - formulas at distinct roots have apart sites (`roots_apart`);
  - a union of `𝒰ᵒ` members at apart sites is in `𝒰ᵒ` (`OU_union`);
  - each closure contains its pre-tensor (Probe-prev `mem_biorthO`);
  - `A^⊥⊥⊥ = A^⊥` (Library `PreBehaviour.triorthogonalIn`).
- **Two conclusions:** `osequent` is the local par.
- **Three conclusions:**
  - `osequent` contains both bracketings.
  - Equality is A1 at the inner node. It is open for both bracketings, and by hand it holds when
    the inner pair are atoms.
- **`n` conclusions:** every bracketing lies in `osequent` (by hand: the same argument at each
  node). Equality is open.
- **No bracketing is singled out.** Each needs its own inner closure.
- **No proof can go through the library's route** (Lean `hBC_fails`). The specification's choice
  stands: the n-ary `osequent` is the definition, and no claim about Def 6.2's iterated par for
  three or more conclusions is available.
- **Lean size of the positive part:** about 120 lines, section G of the probe. With its two helpers
  (`roots_apart`, `OU_union`) it is about 150.

## The associativity theorem (V0) can have now

1. **Positive** (Lean):
   - `osequent_two`;
   - `right_subset_osequent`, `left_subset_osequent`.
2. **Negative, on behaviours** (Lean):
   - `tensor_not_assoc`, `par_not_assoc`. (V0)'s connectives are not associative as operations on
     behaviours at pairwise apart sites, even with two formula operands.
   - `hBC_fails`, `closure_extension_fails`, `not_eliminable`. The library's hypotheses fail for
     (V0).
3. **Candidate** (open). For all formulas `C₁, C₂, C₃` at root placements,
   `opar L₁ (L₂ ∪ L₃) ⟦C₁⟧ (opar L₂ L₃ ⟦C₂⟧ ⟦C₃⟧) = osequent [C₁, C₂, C₃]`, and the same for the
   left bracketing.
   - It depends on A5 and a leaf-completion lemma.
   - It does not depend on A2, A3 in general, or A4.
   - It holds by hand when the inner pair are atoms.

**What it would take in Lean** (estimates).

| Piece | Statement | Lines | Reuses |
| --- | --- | --- | --- |
| P1 | A1 for atomic inner pairs: steps 1–3 above | 600–1000 | `WireFusion`, `linkCorrespondence_eraseUnlinked`, `Iface.gen`, `oitests_dual_reloc`, `side_of_orth` |
| P2 | A5 for all formulas | 800–1500 | `Iface.tensor`, `Iface.par`, `gen_tree`, `gen_cons`, `tree_glue` |
| P3 | leaf completion, then A1 for all formulas | 400–800 | P1's leaf removal |

The whole is 1800–3300 lines. P1 alone would make the atomic case a theorem and test the junk
analysis. P2 is where a counterexample would show, if A1 fails.

## Deviations from the brief

- **Lean size.** The probe has 1319 lines, more than "small decisive checks":
  - the black hole and its swallowing, 260;
  - the hole as a test at `L`, 110;
  - the one-star argument at `S`, 290;
  - the generic theorem and the formula instances, 170;
  - the positive part, 120;
  - associativity on behaviours, 330.

  Each counterexample needs a class-level computation: a no-class proof, and a one-class proof
  over all tests. The associativity counterexample answers Q2's request, a counterexample modelled
  on `IndexedAssociativityExamples`, at the level of associativity itself, not only `hAB`.
- **The library already has (c)'s one-class located route.**
  - The brief says no instance of `SitesEliminable` is proved for the library's bases.
  - `LinearAssociativity` proves `sitesEliminable_linear`, and `LocatedOneClass` proves
    `sitesEliminable_oneAt`, both for (c)'s stable-located linear universe.
  - Q1 compares (V0) with those, as the coordinator's message asked.
- **The refined target is answered first**, before Q1–Q4, as the coordinator asked.
- **The positive part is in Lean**, though the brief asked only for its size: it is an assembly of
  about 150 lines.
- **No earlier probe or note was changed.** The README gets a row, marked "not posted".
