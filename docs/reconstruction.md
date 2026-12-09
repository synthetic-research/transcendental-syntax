# Reconstructing the library

*Proposal for review, 9 December 2026, from `main` at `5991ff9d`.*

On 9 December 2026 the user decided to rebuild the Lean library in plain mathematical language before rewriting the paper. This note proposes the design: what the objects are, what must be proved again, and how the change happens. Once approved, it replaces the migration plan of [the architecture document](architecture.md). That plan moves modules into theories without reconsidering their definitions, and its module moves (steps M1–M6) have not started.

Marks: **[Lean]** proved in the library; **[hand]** proved by hand in #58 notes or the paper; **[to do]** to be proved; *(choice)* a decision listed for review in §6.

## 1. Aim and scope

- **Aim.** One library whose core definitions a mathematician can read without knowing transcendental syntax: terms and substitution, clauses, interactions between clauses, which interactions count as finished, and composition. Girard's and Eng and Seiller's vocabulary appears in one place, `Sources/`, which relates their definitions to these.
- **Mathematical scope.** The objective fragment of Eng and Seiller's 2022 paper (ES2022), which the paper studies: each term of a clause is either uncoloured, or a coloured term ±c(t) whose argument t contains no colour. Nested colours, features found only in the 2020 paper, and Girard's later systems are out of scope.
- **Vocabulary.** On 9 December 2026 the user chose *term* for ray, *clause* for star and *programme* for constellation (§3).
- **Not an aim.** Porting all 946 modules (298 in the main library, 156 in `Calibration` and 492 in `Experiments`). §4 lists what is rebuilt; everything else stays in the archive.
- **The archive.** A tag on `5991ff9d`, the commit the paper cites *(choice: its name)*. Everything proved there stays checkable there.

## 2. The objects

Each subsection answers one question and states the decision.

### 2.1 Terms

A term is a variable, a constant, or a pair of terms:

```lean
inductive Term (Const : Type) where
  | var : Nat → Term Const
  | const : Const → Term Const
  | pair : Term Const → Term Const → Term Const
```

This is the type of the certified unifier in `FiniteModel/Term.lean`, with `atom` renamed `const`. Its 18 modules prove the unifier total and its result principal [Lean]. It becomes the only term type. The signature-based terms of `Syntax.lean`, where a star is a function `Fin n → Term σ`, are retired, together with the five `BinaryUnifier*` modules that translate between the two.

- **Lists are notation.** With a designated constant `nil`, the list `[t₁, …, tₙ]` is `pair t₁ (pair t₂ (… (pair tₙ nil)))`. When `nil` is the only constant, terms are exactly the nested lists of the simplification series.
- **No grammar restriction** *(choice)*. Pairs whose second part is not a list, such as variable tails, are terms too. Unification is closed on all terms and no result needs proper lists, so restricting the grammar would only add preservation lemmas.
- **Constants are a parameter.** They are the function symbols, and for each colour c the two coloured constants +c and −c (§2.2). The list-only reading has `nil` as its only function symbol. The correspondence with ES2022 uses ES2022's function symbols as constants, so it needs no encoding of symbols as lists.

### 2.2 Coloured terms and clauses

As in ES2022, where a ray is a term whose head may be a coloured symbol, the members of a clause are terms:

```lean
inductive Sign where
  | pos
  | neg

inductive Const (Symbol Colour : Type) where
  | symbol : Symbol → Const Symbol Colour
  | colour : Sign → Colour → Const Symbol Colour

abbrev Clause (Symbol Colour : Type) := List (Term (Const Symbol Colour))
```

- A term is **coloured** when it is a coloured constant applied to an argument, `pair (const (colour s c)) u`, written ±c(u). ES2022's ±c(t₁, …, tₙ) is ±c([t₁, …, tₙ]). Every other term is **uncoloured**, and uncoloured terms never link.
- The **objective** fragment: coloured constants occur only at the head of a coloured term. Substitutions then never colour an uncoloured term.
- **op** exchanges +c and −c at the head. Two coloured terms t and t′ are **complementary** when t and op(t′) unify after renaming apart. This is ES2022's duality: r and s are dual when r = op(s) is solvable. No term is complementary to itself, because t and op(t) have different heads.
- **Signs and colours are constants, not an encoding in lists** (this follows from the user's choice of *term* for ray). The simplification series encodes them in lists: ±c(t) as `[c, [t]]` or `[[t], c]`, linked through the pattern `[[x, y], [y, x]]`. That encoding needs side conditions in every proof: no bare variable as a linking term, and no colour that is a one-element list. With coloured constants, a bare variable is simply uncoloured. The encoding becomes a theorem in `Examples/`, not the definition.
- A **clause** is a finite list of terms. Its variables are local: each use of a clause renames them apart.
- A **programme** is a finite list of clauses when written. Theorems are stated for a **family** of clauses indexed by any type, because an execution (§2.6) can have infinitely many results and staging feeds them back as a programme.

### 2.3 Interactions

An interaction over a family `P : ι → Clause` is finite data, the `[I, M]` of the simplification series:

- **instances**: a list of indices i₀, …, iₖ into the family. Instance n is a copy of the clause P iₙ, and its variable x is the variable (n, x) of the interaction;
- **links**: a list of pairs of occurrences. An occurrence is an instance number and a position in that instance's clause.

It is **admissible** when:

1. every occurrence it names exists;
2. its links are **disjoint**: no occurrence is in two links, and no link joins an occurrence to itself (ES2022's ray-injectivity);
3. each link joins two coloured terms of opposite signs and equal colours;
4. it is **connected**: the multigraph on the instances, with one edge per link, is connected and has at least one instance.

Loops (a link between two positions of one instance) and parallel links are allowed: correct diagrams need not be trees.

An interaction is **solvable** when its equations, one per link between the two arguments, have a common unifier; the certified unifier then gives a principal one. Its **resolvent** *(choice: the name)* is the list of its unlinked terms, ordered by instance and then by position, with the principal unifier applied. It is defined up to renaming of variables, and it depends on the order of the instances: exchanging two instances permutes it. So isomorphic interactions (§2.4) have resolvents equal up to permutation and renaming. Execution fixes one representative of each class, and the class's resolvent is the representative's. This is ES2022's correctness, and the star of the free rays of its actualisation.

### 2.4 When two interactions are the same

Two interactions over the same family are **isomorphic** when a bijection of their instances preserves the family index of each instance and carries links to links, positions included. Equal clauses at two different indices stay distinct, as stars at different indices do in the current library's `DiagramOverIsomorphism`. An isomorphism may exchange two instances of one index, but never two positions of one clause. Execution counts isomorphism classes. This is the paper's convention (Definitions 2.6 and 2.8) and Maestracci's (his thesis, Definitions 405 and 419). The results on witness symmetry depend on it.

### 2.5 Completion

Which interactions count as finished is a predicate on interactions, separate from the theory of interactions:

| Completion | Condition on an interaction over P | In the sources |
| --- | --- | --- |
| all | none | resolution |
| closed on A | every coloured term with a colour in A is linked | Maestracci's saturation (thesis, Definition 431); Girard's normal forms |
| maximal on A *(choice: the name)* | no unlinked coloured term with a colour in A is complementary to a term of P | ES2022's saturation (paper, Fact 2.10) |

Execution on the colours A with a completion keeps the solvable interactions whose links all have colours in A and that satisfy the completion.

### 2.6 Execution

The execution is the collection of accepted interactions up to isomorphism, each with its resolvent. It is not a list of resolvents: two classes with equal resolvents stay two, because ES2022's tests count classes and merging them changes those tests. The set of resolvents and the number of classes are observations of the execution (§2.8).

Families and executions may be infinite, but every interaction is finite. Lean states this with types of interactions and their quotient by isomorphism; no infinite list is ever formed.

### 2.7 Composition

Staging executes the colours A first and then the colours B. The second stage runs over the family indexed by the classes of the first execution, each class standing for its resolvent. Two operations relate staged and direct interactions. Both are defined for interactions before any completion is chosen:

- **expansion** replaces each instance of a first-stage class by a copy of a representative of that class;
- **contraction** cuts a direct interaction into its components of A-links and replaces each by its class.

Each completion then adds its own hypotheses. For closure, the colours executed first must be private to their part. For maximality, the paper's conditions (Sep), (L1) and (L2) apply. Rigidity, meaning that no automorphism of a component moves its unlinked occurrences, concerns how classes are represented and is the same for every completion.

### 2.8 Observations

- the set of resolvents, compared up to permutation and renaming;
- the number of classes: finite, or exactly one;
- ES2022's orthogonalities: ⊥fin (finitely many classes), ⊥1 (exactly one class) and ⊥R (exactly one class, whose resolvent is, up to permutation and renaming, the clause of all uncoloured terms of the programme). When the programme has infinitely many uncoloured terms, they form no clause, and ⊥R fails.

Under closure, staging preserves ⊥fin and ⊥1 but not ⊥R (§4.2).

## 3. Vocabulary

Three rules: use the established mathematical word where one exists; drop words that only transcendental syntax uses; give each word one meaning. The user chose the first three rows on 9 December 2026: the objects of the theory are syntax. The other rows are *(choice)*.

| ES2022 and Eng's thesis | Here | Note |
| --- | --- | --- |
| ray | term | chosen; in ES2022 too, a ray is a term |
| star | clause | chosen; a list of terms, with no disjunctive reading intended |
| constellation | programme | chosen; a family of clauses in theorems |
| coloured ray ±c(t) | coloured term | |
| uncoloured ray | uncoloured term | |
| polarity | sign | |
| colour | colour | |
| dual | complementary | resolution's word |
| diagram | interaction | |
| ray-injective | with disjoint links | |
| correct | solvable | |
| actualisation, output star | resolvent | what resolution leaves; "residual" already means something else in rewriting |
| fusion | resolution step | |
| free ray | unlinked term | |
| saturated | maximal | in resolution provers, "saturated" means closed under inferences |
| execution Ex_A | execution on A | |
| orthogonality ⊥ | orthogonality | standard in realizability |
| behaviour | biorthogonally closed set | |
| vehicle | the programme under test | |

The old names stay in the archive and in `Sources/`, which states the sources' definitions in their own words and proves that they agree with these.

## 4. What is rebuilt

### 4.1 The paper's results

The paper (branch `paper/compositionality`) cites 50 declarations, F1–F50 of its appendix on Lean declarations. What must be rebuilt are their statements, not the declarations themselves: one general theorem may replace several of them. Section 6 of the paper, on limits, cites no Lean declaration; its results are proved by hand there and are not part of this list.

| Group | Paper items | New home |
| --- | --- | --- |
| Terms, unification, staged unification | F33, and the certified unifier | `Terms/` |
| Coloured terms, complementarity and its instances, no self-complementary term | F1, F2, F4, F31 | `Interactions/`; F2's closure under op holds automatically when colours are selected by name |
| Execution as classes and as resolvents; maximality as the absence of linkable unlinked terms; covers; stuck clauses; the loop [+b(X), −b(X)] | F7–F9, F13, F32, F34, F35 | `Execution/` |
| Expansion, contraction and their surjection; counts per resolvent; the split by hypothesis; rigidity, rigidity from finiteness and the finite case; instantiation; the ground case; colour staging | F14, F15, F36–F44 | `Composition/` |
| Enriched execution and hiding: the embedding of diagrams, adequacy, congruence, hiding twice, counts | F45–F50 | `Composition/Hiding/` |
| The library's own staging results under maximality | F28–F30 | `Composition/` |
| The audit: statements of ES2022 and Eng's thesis that fail | F3, F5, F6, F10–F12, F16–F27 | `Sources/` |

### 4.2 The closure results

These were found during the simplification series. They are proved by hand [hand] and are to be proved in the new library [to do].

1. **Saturation is closure after a first pass.** Let Φ° erase the colour of every coloured term that has no complementary term in Φ. The maximal interactions over Φ are exactly the closed interactions over Φ°, with the same instances and links. Their resolvents agree once the erased colours are restored: for Φ = [+c(nil)] with c unmatched, both keep the one-instance interaction, with resolvent [+c(nil)]. So instantiation, consumption and drop-out all come from that first pass; competition remains.
2. **Closure composes.** Staging by colours holds with no premise, and staging by parts holds when the colours executed first are private, on sets of resolvents.
3. **Counting under closure.** Assume the colours executed first are private. Then expansion maps staged classes onto direct classes, with finitely many staged classes over each direct one. If either side is finite, every direct class is a tree and expansion is a bijection. So ⊥fin and ⊥1 are invariant under staging. This is the paper's finite case (Theorem 4.7, Lemma 4.11, Proposition 4.12, Corollary 4.13), where closure removes (Sep), (L1) and (L2).
4. **⊥R is not invariant under staging.** Take Φ = [p, +a, +b] + [−a] + [−a, +d], with a private to Φ, against the test [−b]:
   - Executed at once, there is one class, with resolvent [p], which is all the uncoloured terms of the programme, so ⊥R holds.
   - Staged, the first stage gives [p, +b] and [p, +b, +d]. Against [−b] there is still one class, with resolvent [p]. But the uncoloured terms of the staged programme are [p, p], because the class [p, +b, +d] never completes and still carries p. So ⊥R fails.
   - Under maximality the class with +d is kept, and both sides fail ⊥R. The failure is closure's.
5. **Witness symmetry survives closure.** The paper's Example 3.6 refutes the counted forms of Maestracci's staging laws (paper §7.1, from `347cc8c3`).
6. **MLL.** In the vehicles and tests of ES2022's Definition 4.27, every coloured term has a complementary term, so closure and maximality agree there and ES2022's Theorem 4.31 carries over.

### 4.3 Adequacy check

ES2022's correctness criterion for MLL (its Theorem 4.31) can serve as a test of the new definitions rather than as a goal *(choice: in scope or not)*.

### 4.4 Not rebuilt

The following stay at the archive tag:

- the rest of the 946 modules, including the C3 programme's experiments;
- calibrations not listed in §4.1;
- superseded definitions;
- the deferred topics: higher identity, dependence and new type systems.

## 5. How the change happens

- **In `main`, by small pull requests**, next to the old library. There is no long-lived branch.
- **The old library is frozen.** It gets no moves, renames or new results. The migration plan of the architecture document stops. The first implementation pull request retires its checks (the unit map, the DAG check and the declaration-move mode) and keeps the build, the axiom audit and the import check.
- **New modules** live in new directories of `TranscendentalSyntax/` (§7), under names that cannot clash with the old ones. The certified unifier moves there whole.
- **A transitional correspondence** proves that maximal execution here and the old `rayInjectiveExecutionRaw` agree on objective constellations: a bijection of classes that preserves resolvents. Old results can be carried across through it while their native proofs are written. It is deleted with the old library.
- **Deletion.** An old module is deleted once nothing in §4 depends on it, or once its statements have new proofs. The old library is gone when §4.1 and §4.2 are covered. `Calibration`'s role passes to `Sources/`, and `Experiments` stays in the archive.
- **Research pauses** during the reconstruction, except for what the reconstruction itself needs.

The pull requests, in order:

1. this note;
2. terms and the unifier moved to `Terms/`, and the migration checks retired;
3. coloured terms, clauses, interactions, isomorphism, solvability and resolvents;
4. expansion and contraction, for interactions;
5. completion and execution, with §4.2's items 1 and 2;
6. the counting theorem (§4.2, item 3) and the paper's finite case, which share a proof;
7. the transitional correspondence;
8. the paper's remaining results, group by group, deleting old modules as each group completes;
9. `Sources/`: the sources' definitions in their own words, and the audit.

## 6. Choices for review

1. Binary terms with list notation and no grammar restriction (§2.1). Recommended.
2. Decided on 9 December 2026: *term* for ray, *clause* for star, *programme* for constellation. So signs and colours are coloured constants at the head of a term, as in ES2022, and the list encoding is a theorem (§2.2).
3. The rest of §3's vocabulary, in particular "resolvent" (or "residual") and "maximal" (or keeping "saturated").
4. The tests kept under closure. Recommended: ⊥fin and ⊥1, with the failure of ⊥R recorded. ES2022 states that ⊥1, like ⊥R, gives a fully complete model of MLL.
5. Whether ES2022's MLL criterion is in scope as an adequacy check (§4.3).
6. The name of the archive tag.

## 7. The final layout

```
TranscendentalSyntax/
  Terms/          terms, substitution, the certified unifier
  Interactions/   coloured terms, clauses, interactions, isomorphism, resolvents
  Execution/      completion, execution, observations
  Composition/    expansion, contraction, staging, rigidity, hiding
  Testing/        orthogonality and tests
  Sources/        ES2022 and Eng's thesis in their own words, and the audit
  Examples/       counterexamples and the list encoding
```

At the end there is one library.
