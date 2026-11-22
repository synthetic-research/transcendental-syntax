# C3: which conditions on a pair make Lemma 5.2's identity hold? (a scoping study)

*Written 2026-11-20 against main `2cd73b0`. This is a study: no PR, no push, no comments. The probes are in `$S/f-l52/Probe/L52Conditions.lean`; `lake env lean` checks the whole file with exit 0. No probe uses `sorry`, `native_decide` or an axiom beyond `propext`, `Classical.choice` and `Quot.sound` (checked with `#print axioms` on every probe theorem).*

Evidence labels:
- **[Lean-main]**: a theorem on main.
- **[Probe]**: checked in `Probe/L52Conditions.lean`, not merged.
- **[hand]**: argued by hand.
- **[open]**: not settled either way.

## 1. The question, and two corrections to its premise

**The identity.** `Lemma52Pair X Ψ` is `Ex_S(Ex_S(X) ⊎ Ψ) = Ex_S(X ⊎ Ψ)`. Its setting:
- the library's ray-injective execution (`rayInjectiveExecutionRaw`), under `hMGU`;
- objective constellations, with a selection `S` closed under `op`;
- **on sets of entries**: α-classes of stars, with no multiplicities.

Its **counting-classes form** is that the two sides are equivalent presentations (`PresentationEquivalent`), multiplicities included.

**The sources.**
- **ES2022 Lemma 5.2** has the premise `Φ ⋒ Φ′ = ∅` (Def 3.15) and the conclusion `Φ ⊥ Φ′ ⇔ Ex(Φ) ⊥ Φ′`, through Lemma 3.17's identity.
- **Thesis Lemma 69.8** has the same conclusion, with the premise `⋒_C(Φ, Φ′) = ∅` (§64.7), through Lemma 64.9.
- **Thm 5.20, Thm 5.21 and Cor 5.22** are the same identity for triples.
- Every one of these fails as printed on the reconstruction (#175, #180, #194, #282, #283, #290, #291). Neither Def 3.15 nor §64.7 is formalised.

**The question.** Which natural, checkable conditions give the identity? Are those conditions closed under what the connectives need? What do they then give?

**Correction 1: (L′) no longer exists.** **[Lean-main]**
- The connectives are #285–#289, not #255–#278. The modules are `BehaviourConnectives`, `RelativeBehaviours` and `RelativeConnectives`.
- Associativity (`IsPole.tensorIn_assoc`, #288/#289) uses **no** instance of Lemma 5.2. Neither does Lemma 6.4 (`IsPole.lemma6_4_in`). Both go by currying, under pre-tensor-in-`U` hypotheses only.
- Step 2's planned (L′) was never needed. **Only Prop 5.23** (`prop5_23_in`, `prop5_23_normalisingEntries`), Lemma 5.12 (`lemma5_12_in`) and the adjunction (`SeesExecution.adjunction`) consume (L).
- So discharging (L) cannot improve associativity or Lemma 6.4. Their remaining hypotheses are disjointness (pre-tensors in `U`), not Lemma 5.2.

**Correction 2: relative to one pole, Prop 5.23 only concerns `A ⊆ B`.**
- Prop 5.23 from left to right, together with (L) at `Φf = ∅`, forces `A ⊆ B`. **[Probe `prop5_23_forces_subset`]**, combining main's `pretensor_subset_of_prop5_23` and `pretensor_orthogonalIn_subset_iff`.
- So even a full discharge of (L) in `𝒰_SN` yields Prop 5.23 only for `A ⊆ B`, for example `A ⊸ A`.
- In the located, indexed semantics (#299 onwards), Prop 5.23 fails from left to right for another reason, **locality**. That failure is independent of Lemma 5.2: the counterexample pairs satisfy (L) (#309's `IndexedBehaviour.not_limp_of_unlinked`, `seesExecution_of_unlinked`). **[Lean-main]**

**What is left to gain.** The constellation-level laws are where a condition on pairs pays off directly:
- Thm 5.20 (execution associativity);
- Thm 5.21 (the trefoil);
- Cor 5.22 (the adjunction);
- Lemma 5.12 for a given `X` and behaviour.

## 2. The candidates, defined

- **(a) Non-competition.** No ray of `Ψ` is dual to a ray of `X` that is linked inside `X`, so no ray is linked both inside and across. This is the graph-theoretic reading. #195's library form is a colour form: `Ψ.NoSelectedRay B` for the colours `B` of `X`'s inner links, and it must be paired with H1′ and H2 (`rayInjectiveExecutionEntries_expansion_disjointUnion`).
- **(b) Tree or linear.** `X ⊎ Ψ` has at most one partner for each ray (`AtMostOnePartner`), finite support, and an acyclic dependency graph. These are #292's, #335's and #337's shape hypotheses, without locations.
- **(c) Site discipline.** `Locations.LinearPair Λ S L X Ψ` (#292):
  - `Λ` is colour-separated, and `S` is closed under `op`;
  - `X` and `Ψ` are objective;
  - `X ⊎ Ψ` is located at `L`, has finite support and has at most one partner for each ray.

  A pair whose union lies in `𝒰_L` (`linearBase`) is one (`LinearPair.of_linearAt`).
- **(d) #284's split.** `SplitsLinks X Ψ Xt A B` holds: a recolouring gives the inner links of `X` fresh colours `B`. It comes with H1′ (`RenamesSelected`) and H2 (`Normalising`) on `Xt`, and `Ψ.NoSelectedRay B`.

## 3. Each candidate

**(a) Non-competition: refuted on its own.**
- *#290's pair* is `P = [−c(X), +e(X)] + [+c(a)]` against `R = [−e(b)] + [d]`.
  - Its links split (`links_split`).
  - Every ray has at most one partner. **[Probe `LocatedBehavioursExamples.union_atMostOnePartner`]**
  - Yet `¬ Lemma52Pair P R`. **[Probe `not_lemma52Pair_renaming`]**
  - Through a new bridge, `Lemma52Pair → SeesExecution` for `⊥^1` **[Probe `seesExecution_one_of_lemma52Pair`]**, this refutes the conclusion for `⊥^1` on entries.
  - The cause: the inner link is not a renaming, so H1′ fails.
- *#291's stuck star* is located, its links split, and H1′ holds. Yet `¬ Lemma52Pair P R` **[Probe `not_lemma52Pair_stuck`]**, for `⊥^fin`, on entries and counting classes (main's `not_seesExecution`, `not_seesExecution_classes`). Here H2 fails.
- **Closure.** Not closed under `⊎`: adding a star can create competition. **[hand]**
- **Verdict.** Necessary in spirit (every known failure but these two is competition), but not sufficient. It needs H1′ and H2, and then it is (d).

**(b) Tree or linear, without locations: refuted for the identity.**
- #290's pair has at most one partner for each ray **[Probe]**, finite support, and a tree: a path of three stars plus an isolated `[d]` **[hand]**. Yet `¬ Lemma52Pair` **[Probe]**.
- **What is missing** is renaming or equal links. #335's `ComponentEntries` asks for `EqualLinked` and `OneVariable` for that reason.
- **With renaming links but no colour separation:**
  - `R` may carry a ray whose colour is that of an inner link of `X` without being dual to it. #195's `NoSelectedRay` then fails, though the identity should still hold.
  - Route: a #284 recolouring of each inner link to a spare colour. **[hand]** Not in Lean, and it needs colours to spare in `σ`. **[open]**
- **Closure.**
  - Under `⊎`: with no link across, yes (`AtMostOnePartner.disjointUnion`). **[Lean-main]**
  - Under execution, from left to right: freezing (#320's `AtMostOnePartner.executionRaw_disjointUnion`), under `OneVariable`, `EqualLinked` and acyclicity. **[Lean-main]**
  - The converse fails. **[hand, `LinearFreezing`]**

**(c) The site discipline, `LinearPair`: proved, and the best checkable condition.**
- **The identity on entries**, with no hypothesis on classes: `LinearPair.entries_eq` (#292). **[Lean-main]** Restated as `lemma52Pair_of_linearPair`. **[Probe]**
- **Counting classes:** the two sides are equivalent presentations when `X ⊎ Ψ` has finitely many classes (`execution_presentationEquivalent`). **[Lean-main]**
- **`SeesExecution`**, for `⊥^fin`, with no hypothesis on classes, on entries (`seesExecution_orthogonalFin`) and counting classes (`seesExecution_orthogonalFinClasses`). **[Lean-main]**
- **What the located setting gives for free:**
  - H1′: located rays have renaming links;
  - the split: colour separation and one partner put `R` off the inner colours (`noSelectedRay`);
  - H2: linearity (`AtMostOnePartner.normalising`);
  - trees: finitely many classes mean acyclicity.

  All four are derived, not assumed.
- **New: it depends on the union only.** `LinearPair` transfers along any presentation of `X ⊎ Ψ` **[Probe `linearPair_of_union`]**. So one condition on a triple's union gives the identity for **every bracketing**. From that:
  - **Thm 5.20 on entries** (`thm5_20_entries`): `Ex(Ex(Φf⊎Φa)⊎Φb) = Ex(Ex(Φa⊎Φb)⊎Φf)`. **[Probe]**
  - **Thm 5.20 counting classes**, given finitely many classes (`thm5_20_classes`). **[Probe]**
  - **The trefoil and the adjunction for `⊥^fin`**, on entries (`trefoil_adjunction_fin`) and counting classes, with no hypothesis on classes (`trefoil_adjunction_classes`). **[Probe]**
  - **The trefoil for `⊥^1` on entries** (`trefoil_one`). **[Probe]**
  - **Not vacuous:** `Φf = [−c(X), +e(X)]`, `Φa = [+c(X)]`, `Φb = [−e(X)]` (from #292's `LinearLocatedExamples.pair`; `triple_trefoil`). Its variable is in a link inside and a link across. **[Probe]**
- **Closure:**
  - *`⊎` and rebracketing:* yes, for any regrouping of one union **[Probe]**. A union of two located linear constellations stays linear exactly when no ray gains a second partner across. With no link across it does (`AtMostOnePartner.disjointUnion`). **[Lean-main]**
  - *Execution:* `(R, T)` in `𝒰_L` gives `(Ex R, T)` in `𝒰_L`, under `OneVariable` (#320's `OrthogonalLinearAt.executionRaw`). **[Lean-main]** The converse fails. **[hand]**
  - *Behaviours relative to `𝒰_SN`:* **no.** (L) quantifies over every `Φf ∈ 𝒰_SN` and every test `Φb ∈ B^⊥`, and these need be neither located nor linear. So `LinearPair` cannot be read off membership in `𝒰_SN`-behaviours. **[hand]**
  - *Behaviours relative to `𝒰_L`:* a related member and test have their union in `𝒰_L`, so `LinearPair` holds. But that universe's pole is `O_L`, not `⊥^fin`, and `SeesExecution` for `O_L` fails from right to left (`LinearFreezing`). **[hand]** Linearity of the union is not a function of `Ex(X ⊎ Ψ)` (#309's `[+s]` against `[−s]+[−s]`). **[hand, `LocatedCut` docstring]** So the identity, which speaks of `Ex` only, cannot give `O_L`-invariance by itself.
- **Relation to #301 and the ⊥¹ contraction** (`LocatedOneClass`, `MergeSetup.singleClass_iff`, in progress elsewhere):
  - #301's `MergeSetup.linearConstellations_iff` is Lemma 5.2 for `O_L` **in both directions**, for one foreign link whose rays are each other's only partners. That is exactly what defeats `LinearFreezing`'s counterexample, where a ray of `T` would be a second partner.
  - The new ⊥¹ result is the same for `SingleClass`, so for `O¹_L`.
  - (c) here is the converse trade-off: **a whole part** is executed, but only for relations that are functions of `Ex`, namely `⊥^1` and `⊥^fin` on entries and `⊥^fin` counting classes.
  - **Overlap:** `⊥^1` counting classes (`OrthogonalOneClasses`) under `LinearPair`. With finitely many classes the presentation equivalence should transfer one class both ways. **[hand; not probed]** That is the non-located shadow of `singleClass_iff`. The recommendation below leaves it out so as not to collide.

**(d) #284's split.**
- **The identity:** proved on entries under the split, H1′ and H2 (`rayInjectiveExecutionEntries_preExecution`). **[Lean-main]** Not on counting classes: Lemma 3.17 fails there even under H1′ and H2 (`MultiplicityCounterexample`). **[Lean-main]**
- **Each extra hypothesis is needed:**
  - without H1′, #290's pair fails (the split exists by hand, given a spare colour);
  - without H2, the stuck star fails. **[Probe, for the identity]**
- **Closure:** none. The witness `Xt` is per pair, and adding or rebracketing stars needs a new one. It is an *engine*, not a checkable class. (c) implies it with no recolouring: inner colours by `reselect` in place of fresh colours (#292's proof). **[Lean-main]**

## 4. Conditions against laws

The laws are taken on the reconstruction. "Entries" means sets of entries and "classes" means counting classes. "—" means the law needs no condition of this kind.

| Law | (a) alone | (b) alone | (c) `LinearPair` (union) | (d) split + H1′ + H2 |
| --- | --- | --- | --- | --- |
| `Lemma52Pair`, entries | refuted [Probe] | refuted [Probe] | proved [Lean-main] | proved [Lean-main] |
| identity, classes | refuted [Lean-main, stuck star] | refuted (entries already) | proved with finite classes [Lean-main] | refuted in general (`MultiplicityCounterexample`) [Lean-main] |
| Thm 5.20, entries | refuted (#282, #283) | refuted [hand, via #290's triple] | proved [Probe `thm5_20_entries`] | one bracketing only, a split per pair [hand] |
| Thm 5.20, classes | refuted | refuted | proved with finite classes [Probe] | open |
| Thm 5.21, ⊥^fin and ⊥^1 | refuted | refuted for ⊥^1 [hand]; ⊥^fin open | proved, entries; ⊥^fin also classes [Probe] | needs three splits [hand] |
| Cor 5.22 | refuted (#290's `adjunction_fails`, #283) | refuted for ⊥^1 [Lean-main, `adjunction_fails`] | proved, ⊥^fin entries and classes [Probe] | proved, entries [Lean-main, #284] |
| Prop 5.23 in `𝒰_SN` | — | — | only for triples assumed `LinearPair`, and only for `A ⊆ B` [Probe P10]; not dischargeable from membership [hand] | same |
| Prop 5.23, located | fails by locality, not by Lemma 5.2 [Lean-main #309] | same | same | same |
| associativity of ⊗ (`tensorIn_assoc`) | — (no Lemma 5.2 used) [Lean-main] | — | — | — |
| Lemma 6.4 (`lemma6_4_in`) | — (no Lemma 5.2 used) [Lean-main] | — | — | — |
| `SeesExecution` for `O_L` | — | from left to right only (#320) [Lean-main] | from left to right only [hand] | open |

## 5. The probes (`$S/f-l52/Probe/L52Conditions.lean`, 236 lines)

| Name | What it checks |
| --- | --- |
| P0 `seesExecution_one_of_lemma52Pair` | the identity gives `SeesExecution` for `⊥^1` (main has it for `⊥^fin` only) |
| P1 `not_lemma52Pair_renaming` | #290's pair fails the identity |
| P9 `LocatedBehavioursExamples.union_atMostOnePartner` | #290's pair has at most one partner for each ray, so it refutes (a) and (b) alone |
| P2 `not_lemma52Pair_stuck` | #291's pair fails the identity |
| P3 `lemma52Pair_of_linearPair` | a colour-separated linear pair satisfies the identity |
| P4 `linearPair_of_union` | `LinearPair` transfers along any presentation of the union |
| P5 `thm5_20_entries` | Thm 5.20 on entries for a `LinearPair` triple |
| P11 `thm5_20_classes` | Thm 5.20 counting classes, with finitely many classes |
| P6 `trefoil_adjunction_fin` | the trefoil and the adjunction, `⊥^fin`, on entries |
| P8 `trefoil_adjunction_classes` | the same counting classes |
| P7 `trefoil_one` | the trefoil, `⊥^1`, on entries |
| P10 `prop5_23_forces_subset` | Prop 5.23 with (L) forces `A ⊆ B` |
| P12 `triple_trefoil` | non-vacuity on #292's instance, split as a triple |
| helpers | `objective_of_equiv`, `objective_left`, `objective_right` (main has a presentation-invariance lemma for objectivity; reuse it in a PR) |

## 6. Recommendation: one next PR

**Title:** "Prove associativity of execution, the trefoil and the adjunction for colour-separated linear triples".

**The module** is `LinearTrefoil`, in the main library, next to `LinearLocated`. Fix:
- a colour-separated `Λ`, with `S` closed under `op`;
- objective `Φf`, `Φa` and `Φb`;
- `h : Λ.LinearPair S L (Φf ⊎ Φa) Φb`. This is a condition on the union only, so any bracketing will do: state the bracketing lemma `LinearPair.of_presentationEquiv`.

**What it proves:**
1. **ES2022 Thm 5.20 / thesis §69.43**, on entries: `Ex(Ex(Φf⊎Φa)⊎Φb)` and `Ex(Φf⊎Ex(Φa⊎Φb))` have the same entries. Counting classes, under `FiniteClasses` of the union (equivalently, the union is in `𝒰_L`), they are equivalent presentations.
2. **ES2022 Thm 5.21**, for `⊥^1` and `⊥^fin` on entries, and for `⊥^fin` counting classes.
3. **ES2022 Cor 5.22 / thesis §69.46**: `Φf ⊥ Φa ⊎ Φb ↔ Ex(Φf ⊎ Φa) ⊥ Φb`, for `⊥^fin` on entries and counting classes, and for `⊥^1` on entries.
4. **Lemma 5.12 for `𝒰_SN` and one `X`.** If every test of `B` relative to `𝒰_SN` forms a `LinearPair` with `X`, then `X ∈ B ↔ Ex(X) ∈ B` (`lemma5_12_in` plus `seesExecution_orthogonalFin`). It is stated with that hypothesis explicit.

**Calibration**, in `LinearTrefoilExamples`:
- *non-vacuity*: P12's triple, whose variable crosses the split;
- *sharpness*:
  - #290's triple is linear and splits its links but is not located (`not_locatedAt`), and the adjunction fails there (`adjunction_fails`);
  - the stuck star is located but not linear (`not_atMostOnePartner_of_starK`), and fails;
  - #283's triples have competition, hence two partners [hand; a short Lean check of `¬ AtMostOnePartner` would make this a theorem].

**Reuse:** `LinearPair.entries_eq`, `execution_presentationEquivalent`, `seesExecution_orthogonalFin(Classes)`, `isPole_normalising{Entries,Classes}`, `SupportBelow.exists_of_presentationEquiv`, `AtMostOnePartner.of_presentationEquiv` and `LocatedAt.of_presentationEquiv`. The probe proofs are 5–15 lines each.

**What it does not claim:**
- **Not the printed premises.** P12's triple violates Def 3.15 and §64.7 as read (`LinearLocatedExamples.shared_variable`). `LinearPair` is a separate sufficient condition, a further restriction (label 6). It is not shown necessary.
- **Not Prop 5.23 in `𝒰_SN` for general behaviours.** (L) cannot be read off membership, and relative to one pole Prop 5.23 concerns only `A ⊆ B` (P10).
- **Not `O_L` or `O¹_L` invariance.** Those are #301 and the in-progress `LocatedOneClass`.
- **Not counting-class Thm 5.20 without finite classes.**
- Not `⊥^R`; not ES2022's Def 2.16 multi-links; nothing beyond the ray-injective reconstruction under `hMGU`.
- It changes nothing in associativity or Lemma 6.4, which never needed (L).

**Why this PR and not another.** It turns three printed failures (#282, #283, #290) into positive laws on one stated, checkable class, by short proofs from merged results. The alternatives either do not pay off or are taken:
- discharging (L) for `BehaviourConnectives` in `𝒰_SN` pays only for `A ⊆ B`;
- Lemma 5.2 for the located poles is being done as `LocatedOneClass`.

**Open, for later:**
- (b) with renaming links but without colour separation, through a #284 recolouring;
- `⊥^1` counting classes under `LinearPair`, the overlap with `singleClass_iff`;
- whether `OneVariable` can be dropped from #320's freezing.
