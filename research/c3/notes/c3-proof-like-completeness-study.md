# C3 study: completeness for proof-like constellations in the located setting

*2026-11-20. Base: #337's head `f3cc70b` (main `4ea82b1` plus #337). A study: no PR. Evidence labels: **Lean** (a library declaration), **Lean probe** (checked in `$S/f-pl614/Probe/ProofLikeCompletenessProbe.lean` with `lake env lean`; axioms `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`), **by hand**, **open**, **source** (quoted, page given).*

## 1. The question

What would it take to prove ES2022's completeness theorems for proof-like constellations, Thm 6.11 (MLL+MIX) and Thm 6.14 (MLL, strict interpretation), in the located linear semantics? And in what precisely stated form are they true there?

Scope throughout:
- **Formulation:** ES2022 (arXiv 2207.08465), not the thesis.
- **Domain:** the library's ray-injective execution, at the stable sites; #292's linear base (counting classes); #302's located bases; #307's located switching tests.
- **Equality:** vehicles are equal up to `RawConstellation.PresentationEquivalent`, which allows reindexing the occurrences, the rays of each star and the variables. It is not literal equality of indexed families.

## 2. The source statements (ES2022, pages of the arXiv PDF)

- **Def 2.6 (p. 9).** "`IdRays(Φ) = {(i, j) ∣ i ∈ I_Φ, j ∈ I_Φ[i]}` (we keep track of the star from which rays come)". It is a set of *index pairs*.
- **Def 4.5 (p. 32).** "We write `⊢ S : Γ` for a set of formula `Γ := {ℓ_V(v) ∣ v ∈ Concl(S)}`." A proof-net `⊢ S : Γ` is therefore labelled, and `Γ` is a set.
- **Def 4.6 (p. 33).** "An MLL (resp. MLL+MIX) proof-net is a proof-structure `S` such that there exists an MLL (resp. MLL+MIX) sequent calculus proof `π` such that `S = ⟦π⟧`."
- **Def 4.9 (p. 34).** Addresses `addr_S(v, X) := p_c(pAddr_S(v, X))`. These are uncoloured terms.
- **Def 4.17 (p. 36).** `Φ^ax_S := ∑_{e ∈ Ax(S)} [addr_S(←e, X), addr_S(→e, X)]`. This vehicle is uncoloured, and `+c.` is added only in `Φ^comp_S`.
- **Def 6.9 (p. 56).** "The syntax tree `ST(⊢ Γ)` of a sequent induces a set of rays by Definition 4.9 by computing the address of each atom in `ST(⊢ Γ)`. We note this set `♯Γ`. A constellation `Φ` is proof-like w.r.t. an MLL sequent `⊢ Γ` if it is made of binary stars only and `IdRays(Φ) = ♯Γ`, i.e. it is a binary linking of atoms in `Γ`."
- **Example 6.10 (p. 56).** Both the right linking `[+c.p_{X₁⅋X₂}(l·X), +c.p_{X₁⊗X₂}(l·X)] + …` and "even the wrong linking" are proof-like. The rays carry `+c.`.
- **Thm 6.11 (p. 56).** "If a constellation `Φ ∈ ⟦⊢ Γ⟧_Ω` is proof-like w.r.t. `⊢ Γ`, then there exists an MLL+MIX proof-net `⊢ S : Γ` such that `Φ = Φ^ax_S`." The proof uses Lemma 6.8 (p. 55) and Cor 4.32. Lemma 6.8's proof uses Lemma 6.6, which is false as printed (#286).
- **§6.2 (pp. 56–57).** The authors say Lemma 6.8 fails for MLL ("a general sequent `⊢ A₁, …, Aₙ` for `Aᵢ` being atomic formulas is used for the base case"). They add that "induction could be done on the MLL sequent calculus instead by considering provable formulas".
- **Def 6.13 (p. 57).** `⟪⊢ Γ⟫¹_Ω = Tests(⊢ Γ)^{⊥¹}` and `⟪⊢ Γ⟫^R_Ω = Tests(⊢ Γ)^{⊥^R}`. Neither depends on `Ω`.
- **Thm 6.14 (p. 57).** "If a constellation `Φ ∈ ⟪⊢ Γ⟫^R_Ω` (respectively `Φ ∈ ⟪⊢ Γ⟫¹_Ω`) is proof-like w.r.t. a provable sequent `⊢ Γ` of MLL, then there exists an MLL proof-net `⊢ S : Γ` such that `Φ = Φ^ax_S`." The proof goes from Thm 6.11's construction to Cor 4.32 to "the proof-structure we constructed must be correct". Provability is not used in the printed proof.

## 3. Gap analysis

### 3.1 Def 6.9 as printed against #315's `LocatedProofLike`

**What Def 6.9 literally says, and its defects** (*by hand*, from the quotes above):

1. **A type mismatch.** `IdRays(Φ)` is a set of index pairs (Def 2.6), and `♯Γ` is a set of terms. The only sensible reading is the image: `{Φ[i][j]} = ♯Γ`.
2. **A set, not a bijection.** Read as image equality, Def 6.9 admits duplicates. For `♯Γ = {u, v}`, it admits `[u, v] + [u, v]` and `[u, u] + [v, v]`. The gloss "a binary linking" asks for each address exactly once.
3. **Colours.** `♯Γ` and `Φ^ax_S` are uncoloured (Defs 4.9 and 4.17), but Example 6.10's proof-like constellations carry `+c.`. So `Φ = Φ^ax_S` in Thms 6.11 and 6.14 can only hold up to the full colouration (Def 4.16).
4. **Sets of formulas.** `⊢ Γ` is a set (Def 4.5), but `♯Γ` is computed on conclusion vertices `c`, so it is unaffected.

**Can the library state Def 6.9?**
- On source terms, yes (*by hand*). `ProofStructure.vehicle?` already builds Def 4.17's address terms. A predicate "binary stars, ray image = the addresses of `⊢ Γ`'s leaves" is expressible.
- But `⟦⊢ Γ⟧` lives at the stable sites (`+s_u(X)`). Using a source-term Def 6.9 with it needs the address-to-site translation, as #294 does for vehicles.
- A literal Def 6.9 would add a definition with no theorem using it. I do not recommend it.

**#315** (`LocatedProofLike Γ Φ := ∃ L, IsLinking Γ L ∧ Φ ≃ linkingVehicle L`) is the **bijection reading**, transported to the stable sites with positive rays. How it compares on located constellations:
- **Against the bijection reading: equivalent** (*by hand*), up to the address-to-site translation and presentation.
- **Against the set reading: strictly stronger** as a predicate (*by hand*). Example: `ξ + ξ` for `⊢ X₀, X₀^⊥` (two copies of `[+s₀(X), +s₁(X)]`) is set-proof-like, but it is not `LocatedProofLike`, since a linking of two leaves has one pair.
- **On members of `⟦⊢ Γ⟧`, under the atomic test condition, the two coincide** (*by hand*):
  1. The located Lemma 6.8 holds there: *Lean* `switchingTest_mem_of_condition`, which puts every switching test in `⟦⊢ Γ⟧^⊥`.
  2. Each test holds exactly one `−s_u(X)` ray per leaf `u` (#319).
  3. So a leaf ray occurring twice in `Φ` gets two partners, and `Φ ⊎ Test ∉ 𝒰_L`.
  4. Hence a set-proof-like member uses each leaf exactly once, so it is a linking.
  5. Located rays are `±s(x)` with `x` a variable (*Lean* `underlying_of_stableAt`), so payloads add nothing.

  The membership step for `ξ + ξ` itself is not checked in Lean (*open*, cheap).

**Conclusion for 3.1.** #315 is the right located reading. The remaining gap to the printed Def 6.9 is the source's own defects (1)–(3), not a choice in #315.

### 3.2 Thm 6.11 as printed, transcribed to the located model

**Transcription T6.11:**

> Over a located basis with the atomic test condition, if `Φ ∈ ⟦⊢ Γ⟧` and `LocatedProofLike Γ Φ`, then there is a derivation `π` of `⊢ Γ` and a structure `S ≅ ⟦π⟧` with stable vehicle `≃ Φ`.

Here "proof-net `⊢ S : Γ`" is read through Def 4.6, labelled by `Γ`. It is *false*. Counterexample:
- **#318's `Γm = ⊢ X₀, X₁^⊥` with `ξ`:**
  - `ξ` is located-proof-like and lies in `⟦⊢ Γm⟧` over `oneRayBasis` (*Lean* `MismatchedLiteralExamples.mismatched_mem_untyped`).
  - **`⊢ X₀, X₁^⊥` has no derivation at all** in #321's calculus, with or without MIX (*Lean probe* `Γm_not_provable`). The proof: every derivation's linking is a linking of `Γm` joining dual atoms (`Derivation.isLinking`, `Derivation.joinsDual`), and neither linking of `Γm` does (#318's `linking_cases`, `not_joinsDual`).
  - So no proof-net `⊢ S : Γm` exists at all. In the source's calculus (compound axioms, cut, set-sequents), unprovability holds *by hand*: cut elimination, then cut-free proofs of literal sequents are axioms and MIX.
- **Thm 6.11 has no "provable" hypothesis.** So `Γm` is a counterexample to T6.11 as transcribed; it is not excluded.
- It is still not a refutation of the printed theorem, which uses `⊥^fin`, Def 6.1's bases and source terms.

**Candidate C1** (task's candidate): "provable `Γ` + located-proof-like `Φ ∈ ⟦⊢ Γ⟧` ⇒ some linking typed by `Γ` has vehicle `Φ`". It is *false over `oneRayBasis`*. The witness:
- **`Γx = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`**, and its crossed linking `Lx = {X₀–X₁^⊥, X₁–X₀^⊥}`.
- `Γx` is MLL-provable, MIX-free, by the η linking (*Lean probe* `Γx_provable`).
- `Lx`'s structure is `CorrectMLL` (*Lean probe* `Lx_correctMLL`, by `decide`).
- `linkingVehicle Lx ∈ ⟦⊢ Γx⟧` over `oneRayBasis` (*Lean probe* `Lx_mem`). The proof: soundness for `typedSequent Γx Lx = ⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`, then a definitional transfer, since `oneRayBasis.behaviour` ignores the atom index.
- `linkingVehicle Lx` is also in `StrictOne Γx` (*Lean probe* `Lx_strictOne`).
- **No reorientation or reordering of `Lx` joins dual atoms of `Γx`** (*Lean probe* `Lx_untyped`). So **no derivation of `⊢ Γx` has linking `Lx`** (*Lean probe* `Lx_not_derivable`).
- Packaged: *Lean probe* `typed_candidate_false`, with MIX-free provability, `⟦⊢Γ⟧`-membership and `StrictOne` all as hypotheses.
- **Vehicle level.** The step to "no derivation of `⊢ Γx` has a vehicle presentation-equivalent to `linkingVehicle Lx`" needs **vehicle injectivity**: `linkingVehicle L ≃ linkingVehicle L' ⇒ LinkEquiv L L'`.
  - *By hand*: a variant map preserves each ray's site, and `addressSite` is injective, so the multiset of unordered site pairs is invariant.
  - Status: *open in Lean*. The converse is *Lean* `linkingVehicle_presentationEquivalent`.

**Can provability plus membership force atom matching through atom separation?**
- No. #304's `AtomSeparation` is itself a no-go: no located basis of the linear base rejects a mismatched `ξ` while realising the atomic axioms (*Lean* `LocatedBasis.not_separates`).
- `Γx` shows that provability adds nothing over `oneRayBasis`.
- Whether *every* basis realising the atomic axioms with the atomic test condition contains `linkingVehicle Lx` is *open* (*by hand*, likely). It would follow by extending `ConnectorAdequate.mix` pairwise through #321's soundness induction.

**The strongest true located statements** (MLL+MIX):
- **(T1) Certifiable form** (*Lean probe* `located_6_11_certifiable`; a few lines from #315 and #336's `thm4_25`).
  - Hypotheses: `Ω.AtomicTestCondition`, `Γ ≠ []`, `LocatedProofLike Γ Φ`, `Φ ∈ ⟦⊢ Γ⟧`.
  - Conclusion: `∃ L, IsLinking Γ L ∧ Φ ≃ linkingVehicle L ∧ MIXCertifiable (structureOf Γ L)`. So `Φ` is the vehicle of an MLL+MIX proof-net in Def 4.24's sense, *for some sequent*.
  - The sharper `MIXCertifiableWith (structureOf Γ L) (typedSequent Γ L)` (a sequent with `Γ`'s skeleton) is *open*, and cheap: it repeats `thm4_25`'s second half with the label `seqLabel (typedSequent Γ L)`, via `exists_isoVia_of_names`.
- **(T2) Typed form under `JoinsDual Γ L`** (*Lean*, existing).
  - `LocatedBasis.typed_of_proofLike` (#315), then `correctMIX_iff_derivable` (#327).
  - Conclusion: a derivation of `⊢ Γ` with linking `L`. With realised atomic axioms this is an iff, `linkingVehicle_mem_iff_derivable`.
  - `MIXCertifiableWith (structureOf Γ L) Γ` from it: *open*, cheap.
- **(T3) Typed iff `JoinsDual`.**
  - The statement: `MIXCertifiableWith (structureOf Γ L) Γ ↔ ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L'`, for `CorrectMIX` structures.
  - *Open*: "⇐" is cheap; "⇒" needs the certification's labelled isomorphism to carry `JoinsDual`.
  - It makes precise that the semantics certifies the skeleton, and typing is exactly atom matching.

### 3.3 Thm 6.14 with #337's `StrictOne`

**Transcription T6.14:**

> Provable `Γ` (MIX-free), `LocatedProofLike Γ Φ`, `StrictOne Γ Φ` ⇒ some MIX-free derivation `π` of `⊢ Γ` has a structure `≅ ⟦π⟧` with stable vehicle `≃ Φ`.

It is *false*:
- `Γx` with `Lx` (*Lean probe* `typed_candidate_false`, at the linking level).
- `Γp = ⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀` with the same crossed positions: `StrictOne` accepts a linking joining `X₀` to `X₀` and `X₀^⊥` to `X₀^⊥` (*Lean probe* `Γp_provable`, `Lx_strictOne_p`, `Lx_untyped_p`). So `StrictOne` does not certify even polarity: `Formula.skeleton` sends both literals to `X₀`.
- Without "provable", `ξ ∈ StrictOne Γm` (*Lean probe* `Γm_strictOne`). The source's "provable" excludes exactly that case and no other kind.

**What is provable from #315 and #337:**
- **(T4) Certifiable form** (*Lean probe* `located_6_14_certifiable`; three lines from `correctMLL_iff_strictOne_of_linking` and #336's `thm4_26`).
  - Hypotheses: `LocatedProofLike Γ Φ` and `StrictOne Γ Φ`.
  - Conclusion: `∃ L, IsLinking Γ L ∧ Φ ≃ linkingVehicle L ∧ MLLCertifiable (structureOf Γ L)`.
  - It needs no basis and no provability. "Proof-like" is a hypothesis: `StrictOne` alone does not make `Φ` a linking vehicle.
- **(T5) Typed under `JoinsDual`** (*Lean probe* `located_6_14_typed`, a restatement of #337's `strictOne_iff_mixFree_derivable`): a MIX-free derivation of `⊢ Γ` with linking `L`, up to `LinkEquiv`.
- **Typing:** `StrictOne` is skeleton-only (*Lean* `strictOne_skeleton`), so no hypothesis on `Φ` or on `Γ`'s provability can supply typing; only an explicit `JoinsDual` can. This is #304's decision (atom matching belongs to the typing layer) seen from the MLL side.

### 3.4 What separates 6.11 and 6.14 here

- `mixAxioms`: in `⟦⊢ Γ⟧`, not in `StrictOne` (*Lean*, #337 `LocatedStrictMLLExamples`). (T1) applies to it, (T4) does not.
- Both theorems are true in the located model **only in the certifiable (skeleton) form**, and in the typed form **only under `JoinsDual`**. Provability changes neither.

## 4. Calibrations

| Case | proof-like | `∈ ⟦⊢Γ⟧` (`oneRayBasis`) | `StrictOne` | `Γ` provable | typed linking | T6.11 / T6.14 | (T1) / (T4) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `Γm = ⊢X₀,X₁^⊥`, `ξ` | yes (Lean #318) | yes (Lean #318) | yes (probe) | **no** (probe) | none (Lean #318) | T6.11 fails; T6.14 vacuous | hold |
| `Γx`, crossed `Lx` | yes | yes (probe) | yes (probe) | yes, MLL (probe) | none up to `LinkEquiv` (probe) | **both fail** (probe) | hold |
| `Γx`, η `Lη` | yes | yes (by #327) | yes | yes | `Lη` | hold | hold |
| `Γp`, crossed (`X₀–X₀`) | yes | *open* (needs `oneRay` polarity-blind) | yes (probe) | yes, MLL (probe) | none (probe) | T6.14 fails | (T4) holds |
| Ex. 6.10 wrong, `Γ₆` | yes | no (Lean #310/#315) | no (not `CorrectMIX`) | yes | — | vacuous | vacuous |
| `mixAxioms` | yes | yes (Lean #337) | no (Lean #337) | MIX only | yes | T6.11 holds; T6.14 vacuous | (T1) holds |
| `ξ + ξ` on `⊢X₀,X₀^⊥` | set reading only | no (by hand, §3.1) | likely no (by hand, unchecked) | yes | — | vacuous | not proof-like |

## 5. The Lean probes

`$S/f-pl614/Probe/ProofLikeCompletenessProbe.lean` (about 200 lines) compiles against `f3cc70b` with `lake env lean`. `#print axioms` was checked for the main declarations: only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | States |
| --- | --- |
| `Γx_provable`, `Γp_provable` | MIX-free derivations exist (from `correctMLL_iff_mixFree_derivable`) |
| `Lx_correctMLL`, `Lη_correctMLL` | by `decide` |
| `Lx_untyped`, `Lx_not_derivable` | no `LinkEquiv`-variant of `Lx` joins duals; no derivation of `Γx` has `Lx` |
| `Lx_mem`, `Lx_strictOne` | the crossed vehicle is in `⟦⊢ Γx⟧` over `oneRayBasis` and in `StrictOne Γx` |
| `typed_candidate_false` | the typed candidate, with MLL provability, membership and `StrictOne` as hypotheses, is false |
| `Lx_strictOne_p`, `Lx_untyped_p` | the polarity case |
| `Γm_not_provable`, `Γm_strictOne` | #318's sequent has no derivation, yet `ξ ∈ StrictOne` |
| `located_6_11_certifiable`, `located_6_14_certifiable`, `located_6_14_typed` | (T1), (T4), (T5) |

Two observations made while probing:
- `oneRayBasis.sequent Γ` is *definitionally* independent of atom indices: `exact` closed `Lx_mem` across `⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥` versus `Γx`. It is not known to be independent of polarity.
- (T1) and (T4) are corollaries of existing theorems, and short.

## 6. Recommendation: one next PR

**Title:** "State the located Thms 6.11 and 6.14 in certifiable form, and show provability does not give typing."

**Module:** `TranscendentalSyntax/LocatedProofLikeCertification.lean`, importing `LocatedStrictMLL` and `Certifiability`.

**Statements:**
1. `LocatedBasis.mixCertifiableWith_typedSequent_of_proofLike`.
   - Hypotheses: `Ω.AtomicTestCondition`, `Γ ≠ []`, `IsLinking Γ L`, `Φ ≃ linkingVehicle L`, `Φ ∈ ⟦⊢ Γ⟧`.
   - Conclusion: `MIXCertifiableWith (structureOf Γ L) (typedSequent Γ L)`.
   - Corollary: the existential form (T1).
2. `mllCertifiableWith_typedSequent_of_strictOne`.
   - Hypotheses: `IsLinking Γ L`, `Φ ≃ linkingVehicle L`, `StrictOne Γ Φ`.
   - Conclusion: `MLLCertifiableWith (structureOf Γ L) (typedSequent Γ L)`.
   - Corollary: (T4).
   - It needs no basis. The certification label is `seqLabel (typedSequent Γ L)`, as in `thm4_25` and `thm4_26`'s converse halves.
3. The typed forms under `JoinsDual Γ L`: `MIXCertifiableWith (structureOf Γ L) Γ` and `MLLCertifiableWith (structureOf Γ L) Γ`. They need the same proof with `Γ` in place of `typedSequent Γ L` (`wellTyped hL rfl hd`).
4. Optional, if cheap: vehicle injectivity, `linkingVehicle L ≃ linkingVehicle L' → IsLinking Γ L → IsLinking Γ L' → LinkEquiv L L'`. It lifts the calibration's refutation from linkings to vehicles.

**Calibration** (`Calibration/ProofLikeTypingExamples.lean`, role `C`): the probe's `Γx`, `Γp` and `Γm` cases.
- `typed_candidate_false`.
- `Γm_not_provable` with `Γm_strictOne`.
- The polarity case.
- `Γx`'s η linking accepted, typed.

**Docstrings must say:**
- not ES2022 Def 6.9 or Thms 6.11 and 6.14 as printed;
- vehicles are equal up to presentation;
- the reading is linear base, counting classes, stable sites, cut-free, #321's calculus (atomic axioms, list sequents);
- certification is for a sequent with `Γ`'s skeleton, and typing by `Γ` holds exactly under `JoinsDual`;
- the refutation is over `oneRayBasis` only.

**Not claimed:**
- the printed theorems, `⊥^fin`, `⊥^R` and Def 6.1's bases;
- a source-term Def 6.9;
- cut;
- sets of entries;
- the refutation over every basis realising the atomic axioms (open, §3.2);
- polarity blindness of `⟦⊢ Γ⟧` (open);
- (T3)'s "⇒" direction, unless done.

**Cost:** small to moderate. Items 1–3 reuse `exists_isoVia_of_names`, `wellTyped_typedSequent`, `correctMIX_of_proofLike` and `correctMLL_iff_strictOne_of_linking`. The calibration is the probe, tidied.

**Doc:** add one row to `docs/located-linear-semantics.md` ("located completeness, certifiable form; typing exactly under `JoinsDual`; provability does not supply it").

**Key finding:** in the located model, provability of `⊢ Γ` cannot replace `JoinsDual`. An MLL-provable sequent (`⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`) has an atom-crossed linking whose vehicle is in `⟦⊢ Γ⟧` (over `oneRayBasis`) and in `StrictOne`. So both completeness theorems hold here in certifiable (skeleton) form, and in typed form only under an explicit atom-matching hypothesis.
