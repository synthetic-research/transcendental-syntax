# C3 study: can the one-class observation carry an MLL model with laws?

*2026-11-20. Base: PR #337's head `f3cc70b` (main `4ea82b1` plus #337). Raised by #337's review. A study: no PR, nothing pushed.*

**Evidence labels.**
- *Lean (name)*: a library theorem at `f3cc70b`.
- *Probe (file: name)*: checked by `lake env lean` in `$S/f-mlllaws/Probe/`, outside the library. It uses no `sorry` and no `native_decide`; `#print axioms` shows at most `propext`, `Classical.choice` and `Quot.sound`.
- *By hand*: argued here and not formalised.
- *Source*: an item and its rendered page.

**Probe scope.** The finite probes (`PartitionModel.lean`, `PartialModel.lean`) are abstractions, not the library's constellations. §2 states the correspondence, by hand. Their equalities are equalities of finite sets of partitions, checked by `decide +kernel`, and they hold only on the sizes stated.

## 1. The question

`⟦⊢Γ⟧` is an MLL+MIX semantics:
- Its universe `𝒰_L` is the pole of `O_L` and is closed under unions with no link across. *Lean (#334: `not_baseUniverse_of_atMostOneClass`, `not_isPole_orthogonalOneClasses`)*
- #337's `StrictOne Γ` characterises `CorrectMLL` for eligible structures (*Lean, `correctMLL_iff_strictOne`*). It is a bare set, with no connectives.

The question: under what hypotheses does "exactly one class" support an MLL model? That means orthogonality, closure, `⊗`/`⅋` at the right sites, duality, associativity, MIX refuted, and cut. And which object should be studied?

## 2. What the sources do, and the key reduction

**ES2022.**
- **Def 5.1 (p. 44).** `Φ₁ ⊥¹ Φ₂` iff `|Ex(Φ₁ ⊎ Φ₂)| = 1`, among all constellations with no universe.
- **Lemma 5.2 (p. 45).** Orthogonality is invariant under execution, proved through Lemma 3.17.
- **§6.2 (pp. 56–57).**
  - Thm 6.12, soundness, is claimed "with the same arguments".
  - The source says Lemma 6.8 (p. 55) fails for MLL, because its base case is an arbitrary atomic sequent.
  - Def 6.13 sets `⟪⊢Γ⟫¹ = Tests(⊢Γ)^{⊥¹}`, with no closure and no connectives.
  - Thm 6.14 asks for a proof-like vehicle of a *provable* sequent.
  - Observation 6.15: the tests lie in `⟪⊢Γ⟫^⊥`.
- **Summary.** The source never defines `⊗`/`⅋` on `⟪·⟫` and never proves a cut law for `⊥¹`. *Source*

**Thesis v2.**
- **§33.7 (p. 164).** Girard's GoI with permutations: `σ ⊥ τ` iff `στ` is cyclic (one cycle). §§33.17–33.29 (pp. 169–170) build behaviours, `⊗` and `⅋` on disjoint supports. *Source*
- **§§37.21–37.31 (pp. 188–191).** Partitions, after Danos–Regnier [DR89] and Acclavio–Maieli [AM20]. Def 37.28: `P ⊥ Q` when the connexion graph `G(P,Q)` (blocks as vertices, one edge per shared element) is a tree containing all roots, or a forest for MLL+MIX. §37.31: `⅋(1,2) = {{1,2}}` and `⊗(1,2) = {{1},{2}}`. *Source*
- **§37.32 (p. 191).** "cut-elimination has never been expressed directly on partitions", as far as the author knows. *Source*

**The reduction.** Take a union `V ⊎ W` in the linear base at the stable sites. It has at most one partner per ray and is acyclic.
- **Classes are components there.** *Lean (`AtMostOnePartner.singleClass_iff`, `classes_components`, used in `switchingTest_singleClass_iff`)*
- **What "exactly one class and in `𝒰_L`" is.** Read the stars as vertices and the links as edges. The condition says this graph is a nonempty tree, with parallel links counting as cycles. *By hand, from the Lean lemmas*
- **The exact case.** Suppose every leaf site carries exactly one positive ray (vehicle) and one negative ray (test). Then this is the thesis's partition orthogonality with the roots erased, and `PartitionModel.lean` models it.
- **The partial case.** Suppose instead a site may be unused, or the member is `∅`, both of which happen in `𝒰_L`. Then it is `PartialModel.lean`.
- **What neither probe models.** Inert stars, stars with both signs at a site, and the terms themselves.

## 3. Candidates, defined in the library's terms

Write `𝒰_L := stableLocations.LinearAt selectStable L`. All orthogonals below are `PreBehaviour.orthogonalIn`.

**(a) Def 6.13 style.** `⟪⊢Γ⟫¹_L := Tests(⊢Γ)^{⊥¹}`, taken in `𝒰_{leafSites Γ}`.
- The relation is `OrthogonalOneClasses selectStable`, and `Tests Γ := {switchingTest Γ ϕ}`.
- This is #337's `StrictOne`. *Probe (RelativeOneClass: `strictOne_eq_orthogonalIn`)*
- Closing it adds nothing: it is a behaviour relative to `𝒰_L` and equals its own bi-orthogonal. *Probe (`strictOne_isBehaviourIn`, `strictOne_biorthogonal`)*
- So "`Test^{⊥1}` then close" is just `StrictOne`. It is defined per sequent, and its "connectives" are syntactic.

**(b) A relative one-class orthogonality.**
- **The relation.** `O¹_L X Y := 𝒰_L(X ⊎ Y) ∧ SingleClass(X ⊎ Y)` (Probe: `OneAt`). Behaviours are `A = A^{⊥⊥}` inside `𝒰_L`.
- **Connectives.** `negAt¹`, `tensorAt¹` and `parAt¹` are #299's definitions with `OrthogonalAt` replaced by `OneAt` (`IndexedBehaviours.lean`, lines 209–223).
- **The relation's properties.**
  - Symmetric, presentation invariant and union invariant. *Probe (`oneAt_symm`, `presentationInvariant_oneAt`, `unionInvariant_oneAt`)*
  - It has no empty test, so it has no pole. *Probe (`not_oneAt_empty`), and #334*
- **Which tests are allowed.** All of `𝒰_L`, including `∅`. Nothing is excluded by fiat. What replaces the pole's empty test is two hypotheses, taken together:
  - **(N)** the behaviours used are nonempty, and their orthogonals too ("proper");
  - **(D)** sub-union closure: `O X (Y ⊎ Z) → 𝒰(X ⊎ Y)`. For `O¹_L` it holds because support, at most one partner, location and acyclicity pass to a sub-union. *By hand*
- **Precedents.**
  - In ludics the daimon makes every behaviour nonempty (thesis §28.5, p. 132, *Source*).
  - #255–#278's `tensorIn`/`limpIn` are relative to a universe, but they use `IsPole`.
  - Here `∅ ∈ A^⊥` happens exactly when every member of `A` is a tree on its own. It is not a daimon: `∅ ∈ ⟦X^⊥⟧` but `∅ ∉ ⟦X⟧`. *Probe (PartialModel: `atoms`)*

**(c) Two levels.** `R_F := ⟦F⟧_{O_L} ∩ StrictOne F`, with connectives `tensorAt`/`parAt` (MIX) followed by intersection.
- **The predicate commutes with neither connective.**
  - The forest `⅋` of the refined atoms holds the MIX vehicle `{x}{y}`. *Probe (PartitionModel: `par_not_commute`)*
  - The forest `⊗` at `(X⅋Y)⊗Z` leaves `Tests^{⊥¹}`. *Probe (`tensor_not_commute`)*
- **With re-intersection after every connective it is (b).** This holds in the exact model with at most 4 leaves. *Probe (`refined_eq`)*
- So (c) is (b) with extra bookkeeping.

**(d) Others.**
- **(d1) Ranked behaviours.** In the exact model every member of `⟦F⟧` has `#⊗(F) + 1` stars, that is `#leaves − #⅋`. *Probe (`rank`, at most 4 leaves)*
  - So `ρ(A⊗B) = ρA + ρB`, `ρ(A⅋B) = ρA + ρB − 1` and `ρ(A^⊥) = n_A + 1 − ρA`. This is the Danos–Regnier count, read as Euler's `#stars − #links = 1`.
  - MIX would need `ρA + ρB = ρA + ρB − 1`.
  - In `𝒰_L` no rank exists: `⟦X^⊥⊗X^⊥⟧` has members with 0, 1 and 2 stars, `∅` among them. *Probe (PartialModel: `partial_members`)*
  - So the rank explains MIX's failure, but the laws must not depend on it.
- **(d2) Rooted tests or `⊥^R`.** Already assessed in `c3-mll-observation.md` §3(b). Not pursued: it is presentation dependent and not needed when counting classes.

## 4. Law by law

Sizes in the probe columns: "≤4" is the exact model with at most 4 leaves; "≤3" is the partial model with at most 3 atoms of either polarity.

| Law | (a) `StrictOne` | (b) `O¹_L` in `𝒰_L` | (c) two-level |
| --- | --- | --- | --- |
| Behaviour (`A = A^⊥⊥`) | yes: *Probe (`strictOne_biorthogonal`)* | yes by definition: *Lean (`isBehaviourIn_iff`, generic)* | only after re-intersection |
| `⊗`, `⅋` defined at sites `L₁ ⊎ L₂` | no operation, per sequent only | yes, as sets: *Lean (`tensorIn_isBehaviourIn`, generic)* | must re-intersect: *Probe (`par_not_commute`, `tensor_not_commute`)* |
| Duality `⟦F⟧^⊥ = ⟦F^⊥⟧` | exact ≤4: *Probe (`interp_eq_strict` + `duality`)*; partial ≤3: fails only at a lone `X`, as `StrictOne` is polarity-blind (*Probe (PartialModel: `interp_vs_strict`)*) | ≤4 and ≤3: *Probe (`duality`, both files)*; with the located flip: *open* (by hand, a ray bijection keeping links keeps classes) | as (b) |
| Associativity, one universe | — | under (N)+(D): *Probe (`tensorIn_assoc_of_nonempty`)* | as (b) |
| Associativity at located sites (`𝒰_{L₁}` ⊂ `𝒰_L`) | by syntax, up to relocation: *by hand* | ≤4 and 3 atoms: *Probe (`assoc`)*; in the library: *open*, needs §5's foreign-site elimination for `O¹` | as (b) |
| No MIX | *Lean (`mixAxioms_not_strictOne`)* | ≤4 and ≤3: *Probe (`no_mix`, `mixAxioms_partition`)*; in the library by hand from `mixAxioms_two_classes` | refuted only after re-intersection |
| #337 completeness | *Lean* (#337) | lifts, by hand: `⟦⊢Γ⟧¹ ⊆ Tests^{⊥O¹} ⊆ StrictOne` via a Lemma 6.8 analogue, the ⊗ test joining one star of each tree (≤3: *Probe (`interp_subset_strict`)*). Equality fails in `𝒰_L` (`interp_vs_strict`) | as (b) |
| #337 soundness (MIX-free) | *Lean (`Derivation.strictOne_of_mixFree`)* | by hand, needs Lemma 5.2 for `O¹_L`: *open* in Lean | as (b) |
| Cut (behaviours) | cut-free only; *open* | ≤4 and ≤3: no closed component and the composite in `⟦G⅋D⟧`: *Probe (`cut`, both files)*; by hand under (N) and Lemma 5.2 for `O¹_L`; Lean: *open* | as (b) |
| Cut (raw unions) | — | **refuted**: one star on each side of a two-site cut gives parallel links, a cycle (*Probe (`raw_cut_cycle`)*) | — |
| Units | none | exact model: `1 = {∅-partition}`, `⊥ = ∅` (*Probe (`units`)*); in `𝒰_L` (inert stars): *open* | — |

**The cut argument, by hand, for (b).** Take `V ∈ ⟦⊢Γ, A⟧¹`, `W ∈ ⟦⊢A^⊥, Δ⟧¹`, a test `t` for `Γ` and a test `s` for `Δ`.

1. **`W ⊎ s` is a forest, and every component reaches a site of `A`.** For each `a ∈ A`, `W ⊎ a ⊎ s` is a tree. Pick an `a` by (N): a component without an `A` site would be isolated from it.
2. **Its execution lies in `A^⊥`.** Execution contracts each component to one star at `A`'s sites. Contracting a connected, acyclic part keeps "tree" both ways.
3. **Apply `V`.** Then `V ⊎ t ⊎ Ex(W ⊎ s)` is a tree, and un-contracting gives `V ⊎ W ⊎ t ⊎ s`. A second contraction gives `Ex(V ⊎ W) ∈ ⟦⊢Γ, Δ⟧¹`.

The converse direction of execution invariance fails in general (`LinearFreezing`: a ray of `T` dual to a ray linked inside `R`). Here it is safe because `W ⊎ s` is linked internally only at sites of `Δ`, which `V ⊎ t` does not use.

This is #301's "contracting foreign links" plus one fact: contracting a link keeps the number of components. **So composition of two single-class unions stays single-class for typed members, not for raw ones.** The typing excludes the double link of `raw_cut_cycle`; in the exact model that is the rank count.

## 5. The key obstruction, located

1. **Not the pole, and not MIX closure.** (b) needs only the downward half (D) of what #334 forbids. (N) replaces the empty test. The generic associativity proof goes through. *Probe (`orthogonalIn_pretensor_biorthogonalIn_of_nonempty`, `tensorIn_assoc_of_nonempty`)*
2. **Not cut as such.** Composition stays single-class on typed members (probes, and the by-hand argument).
3. **The missing library fact is Lemma 5.2 for `O¹_L` across sites.** That is, contracting a foreign link whose two rays are each other's only partners keeps `SingleClass`.
   - **What #301 already gives.** `MergeSetup.linearConstellations_iff`, `walk_lift` and `walk_delete` keep one partner and acyclicity both ways, with closed walks only.
   - **What is missing.** Open walks, that is reachability between stars.
   - **What depends on it.** Every remaining row of (b): located associativity (`biorthogonalIn_extend`), soundness for `⊗` and cut.

## 6. Lean probes

`$S/f-mlllaws/Probe/`, checked against `f3cc70b` with `lake env lean`.

- **`RelativeOneClass.lean`**, which imports `LocatedStrictMLL`, with 11 theorems:
  - `StrictOne` is a relative `⊥¹` behaviour equal to its own bi-orthogonal: `strictOne_eq_orthogonalIn`, `strictOne_isBehaviourIn` and `strictOne_biorthogonal`.
  - A generic inner closure and tensor associativity under symmetry, presentation and union invariance, (D) and nonemptiness, with no empty test: `orthogonalIn_pretensor_biorthogonalIn_of_nonempty` and `tensorIn_assoc_of_nonempty`.
  - The relation `OneAt L`: symmetric, presentation and union invariant, and `¬ OneAt L ∅ ∅`.
- **`PartitionModel.lean`.** The exact model, Danos–Regnier with roots erased. It has 15 theorems over every skeleton with at most 4 leaves; the enumeration count is checked: 1, 2, 8 and 40 skeletons. It checks the following, in a 1.5–2 minute kernel run:
  - `interp_eq_strict` ((a) = (b)), `duality`, `proper` and `rank`;
  - `no_mix` (the forest model has MIX: `mix_forest`), and `mixAxioms_partition`: `{0,1}{2,3}` is in the forest interpretation and not in the tree one;
  - `assoc` (7 triples), and `cut` (147 sequent triples, 740 pairs);
  - `refined_eq`, `par_not_commute`, `tensor_not_commute`, `raw_cut_cycle` and `units`.
- **`PartialModel.lean`.** Members may leave sites out, and `∅` is allowed. Atoms are polarised, with `⟦X^⊥⟧ = ⟦X⟧^⊥`, over at most 3 atoms. It has 8 theorems:
  - `atoms`: `⟦X⟧ = {[+x]}` and `⟦X^⊥⟧ = {∅, [−x]}`;
  - `partial_members`: no rank;
  - `duality`, `interp_subset_strict`, `interp_vs_strict` ((a) and (b) differ only at a lone `X`), `no_mix`, `assoc` and `cut`.

**Not checked anywhere.**
- Any law of `negAt¹`/`tensorAt¹`/`parAt¹` on the library's located constellations beyond the one-universe generic lemma.
- Lemma 5.2 for `O¹_L`.
- The flip.
- Units in `𝒰_L`.
- Sizes beyond those stated.
- The sets-of-entries reading.

## 7. Recommendation: one next PR

**What to study.** Study (b): a relative orthogonality that is not a pole, inside the MIX-closed `𝒰_L`. Treat (a) (`StrictOne`) as its test-generated instance, and (c) as (b) with bookkeeping.

**The PR: "One-class contraction of foreign links in the linear base"** (a new module, say `LocatedOneClass`, after `LinearAssociativity`). It is Lemma 5.2's located analogue for `⊥¹`, counting classes, and it is the gate for every open row of (b).

**Statements.** Each item is a reconstruction (evidence label 6) on the ray-injective execution at the stable sites.
1. `OneAt L` and its three invariances, plus the generic `…_of_nonempty` inner closure and associativity. Move them in from the probe.
2. `MergeSetup.singleClass_iff`. Take a merge of two stars of `τ ∈ 𝒰_L` along a link at a site outside `M`, with the link's rays each other's only partners. Then for every `Φ ∈ 𝒰_M`, `SingleClass(Φ ⊎ τ) ↔ SingleClass(Φ ⊎ merge τ)`. Also: erasing partnerless foreign rays keeps `SingleClass`.
   - **Proof route.** Classes are components (`AtMostOnePartner.singleClass_iff`), plus open-walk analogues of `walk_lift` and `walk_delete`.
3. The corollary `sitesEliminable_oneAt`: every `τ ∈ 𝒰_L` has `σ ∈ 𝒰_M` with `OneAt M Φ τ ↔ OneAt M Φ σ` for all `Φ ∈ 𝒰_M`. Hence `biorthogonalIn_extend_oneAt`.

**Hypotheses.**
- `M ⊆ L`.
- The stable sites.
- `linearBase`.
- For associativity, (N): nonempty operands.
- No `hMGU` beyond what `MergeSetup` already uses.

**Calibration** (`Calibration/LocatedOneClassExamples.lean`).
- `not_oneAt_empty`: no pole.
- `StrictOne Γ` as a `⊥¹` behaviour, from `strictOne_isBehaviourIn`.
- `mixAxioms`: its two classes survive contraction, and `tensorAxioms` keeps one class.
- An explicit test with a third ray at the foreign site, showing the "only partners" hypothesis cannot be dropped. This is the shape of #300's doubted test and of `LinearFreezing`'s converse failure.

**Not claimed.**
- `tensorAt¹`/`parAt¹` associativity at located sites. It should follow next, from item 3 and the generic lemma.
- Soundness or cut for `⟦⊢Γ⟧¹`.
- Units, and the flip.
- Any equality between `⟦⊢Γ⟧¹` and `StrictOne`. The partial probe shows they differ at a lone atom.
- ES2022 Lemma 5.2, Def 6.13 or Thm 6.14 as printed. Those use `⊥¹` among all constellations with execution through Lemma 3.17, not ray-injective execution in `𝒰_L`.
- The sets-of-entries reading.
- Thesis Def 37.28 with roots.
