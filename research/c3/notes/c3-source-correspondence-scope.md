# C3 track (b): the reconstruction's proof theory against ES2022's (scoping note)

Base: origin/main `041b266` (after #329). Source: ES2022 §4 and §6 (rendered pp. 31, 33, 39, 43–44, 56); thesis §§29.5–29.16, 30.3, 30.16–30.19, 68.3–68.21 and 70.17–70.23.

## 1. Inventory

| Item | As printed in the library | What the reconstruction has instead | Missing |
| --- | --- | --- | --- |
| Def 4.1 | `ProofStructure` with `WellFormed`: *Lean (`wellFormed_iff`)*. Def 4.1 up to lists of links, `Fin n` positions and unoriented axioms and cuts | `structureOf Γ L` (#315) is a Def 4.1 structure: *Lean (`ProofLikeStructure.wellFormed`)* | No isomorphism of structures exists anywhere: *open* |
| Def 4.5 | `label : Fin n → Formula`, as printed. `WellTyped` is **not** Def 4.5 but Fig 24's image typing with atomic axioms | `seqLabel`, `typedSequent` | — |
| Fig 24 | Nothing | #321's `Derivation` (atomic axiom, ⅋/⊗ on first formulas, MIX, exchange, no cut) and `structureOf Γ d.linking`. The source (p. 33) has axioms on any `A`, cut, and set-sequents | `⟦·⟧`, and `⟦π⟧ ≅ structureOf`: *open* |
| Def 4.23 | `switching`, `forest`/`tree`, as graphs (⊗ as two edges, parallel edges are cycles). The source's hypergraph "acyclic" is undefined; *by hand* Berge-acyclicity ⇔ `forest` | — | — |
| Def 4.24 | Nothing: `CorrectMIX`/`CorrectMLL` are the criteria (4.25/4.26's right-hand sides), not certification | — | `Certifiable`: *open* |
| Thms 4.25–4.26 | Not stated; false as printed with cuts or empty: *Lean (`CertifiabilityExamples`, #250)* | *Lean*: `correctMIX_iff_derivable` (#327), `correctMLL_iff_mixFree_derivable` (#329) on `structureOf`; #328's transfer, `CorrectMIX` only, up to `LinkEquiv`, via #319 | See (ii) |
| Lemma 4.28 | *Lean* (`correctMIX_iff_dependencyAcyclic`, `linkConnected_iff_connected`): acyclicity and connectivity, not the printed `≃` | — | — |
| Thm 4.31 | *Lean* (`correctMLL_iff_passesTest`, `…Entries`; cuts #243), with `CorrectMLL` on the left, not "MLL-certifiable" | — | The printed left-hand side, which follows from 4.26: *open* |
| Cor 4.32 | *Lean*: `forest_iff_orthogonalFinClasses` per switching, `correctMIX_iff_orthogonalFinClasses` (#240); fails on sets per switching (`cor4_32_first_point_fails_on_sets`) | #319's `correctMIX_iff_orthogonalLinearAt_leafSites`: *Lean* | A theorem relating the two: see (iii) |
| Thm 6.7 | Blocked: Def 6.1 (#302), Lemma 6.6 (#286, #298) | *Lean*: cut-free `vehicle_mem` (#321), `stableVehicle_mem_of_correctMIX` (#328); cut for `Δ = ∅` derivations (#324, #326) | Cut in general; the statement over `⟦π⟧`: *open* |
| Thm 6.11 | Blocked: Lemma 6.8 via 6.6; Def 6.9 ≠ `LocatedProofLike` (unproved) | *Lean* `correctMIX_of_proofLike` (#315), typed by `typedSequent` only | See (iv) |
| Thm 6.12 | Nothing | Nothing: #292's pole has no `⊥^1`/`⊥^R` and accepts `mixAxioms` | *open* |

## 2. Candidate theorems

### (i) Figure 24

**Calculus:** keep #321's `Derivation`. Atomic axioms lose nothing for cut-free certifiability (*by hand*: relabel each axiom with a fresh atom; the unlabelled structure is unchanged). Lists are forced: set-sequents cannot hold MIX's `⊢ X, X⊥, X, X⊥`.

```lean
def ProofStructure.IsoVia (f : Fin n → Fin m) (p : ProofStructure n) (q : ProofStructure m) : Prop :=
  (∀ u ∈ p.live, ∀ v ∈ p.live, f u = f v → u = v) ∧ (p.live.map f).Perm q.live ∧
  UnorientedPerm (p.axioms.map (Prod.map f f)) q.axioms ∧
  (p.tensors.map (·.map f)).Perm q.tensors ∧ (p.pars.map (·.map f)).Perm q.pars ∧
  UnorientedPerm (p.cuts.map (Prod.map f f)) q.cuts
def Derivation.translate : Derivation Γ → Σ n, ProofStructure n × (Fin n → Formula)   -- Fig 24, cut-free
theorem Derivation.translate_iso (d : Derivation Γ) :
  ∃ f, IsoVia f d.translate.2.1 (structureOf Γ d.linking) ∧
       ∀ v ∈ d.translate.2.1.live, d.translate.2.2 v = seqLabel Γ (f v)
```

Also: the translation is well formed, cut-free, `WellTyped`, with `conclusions.map ℓ ~ Γ`; `IsoVia` preserves `WellFormed`, `CorrectMIX`, `CorrectMLL`. All *open*.

### (ii) Thms 4.25–4.26

**Reading of Def 4.24.** Some `ℓ` and `π` with `(S, ℓ) ≅ ⟦π⟧`; Def 4.6's "`S = ⟦π⟧`" needs isomorphism, as Fig 24 names no vertices.

```lean
def MIXCertifiableWith (p : ProofStructure n) (Γ) := ∃ ℓ (d : Derivation Γ), LabelledIso (p, ℓ) d.translate
def MLLCertifiableWith p Γ := ∃ ℓ (d : Derivation Γ), d.MixFree ∧ LabelledIso (p, ℓ) d.translate
theorem thm4_25 (hcut : p.cuts = []) : (∃ Γ, MIXCertifiableWith p Γ) ↔ p.CorrectMIX ∧ p.live ≠ []
theorem thm4_26 (hcut : p.cuts = []) : (∃ Γ, MLLCertifiableWith p Γ) ↔ p.CorrectMLL
```

Without `hcut` they are false (*Lean*, #250).

**What already exists.** #327 and #329 give the equivalences on `structureOf` (*Lean*). #328 transfers `CorrectMIX` at `LinkEquiv` (*Lean*).

**Still needed** (all *open*):
- **R:** eligible `p` is isomorphic to `structureOf Γ (linkingOf p ℓ)`, with `f v := vertexPos Γ (nameOf v)`. The pieces are in Lean: `nameOf_inj`, `exists_name?_of_isVertex`, `nameOf_isVertex`, `isLinking_linkingOf`.
- `LinkEquiv L L' → structureOf Γ L ≅ structureOf Γ L'` (*by hand*, cheap).
- (i).
- **Typability:** a cut-free `CorrectMIX` structure has an atomic `WellTyped` labelling (*by hand*, in `CertifiabilityExamples`' docstring).

Together these give both theorems as corollaries, and Thm 4.31 with its printed left-hand side for cut-free structures.

**With cuts:** the typed form needs a cut rule in `Derivation` and a cut-as-tensor sequentialisation (*open*, heavier).

### (iii) The bridge between #240 and #319

Three strengths, for an eligible `p` with stable vehicle `V`:

**(a) Over all switchings** (*by hand*, a two-line composition through `CorrectMIX`; not stated in Lean):
`(∀ c R Ψ, test? c = R → testVehicle? = Ψ → OrthogonalFinClasses selectCT R Ψ) ↔ ∀ ϕ, OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ)`.
It says nothing beyond `CorrectMIX`.

**(b) Per switching** (*by hand*, cheap):
`OrthogonalFinClasses selectCT (test? (switchingOf ϕ)) Ψ ↔ OrthogonalLinearAt … (switchingTest Γ ϕ)`.
Every step is already inside existing proofs:
`forest_iff_orthogonalFinClasses`; `stable_union` with `RayStable.dual_iff`; `stable_contraction` both ways; `orthogonalLinearAt_iff_dependencyAcyclic`.

**(c) Through execution** (*open*; this is the reviews' "source-to-located test relation"): for `A` the position-site colours, `Ex_A(stableTest? (switchingOf ϕ))` presents `switchingTest Γ ϕ` plus the roots `q_(k,ε)(X)`.
Its anchor is thesis §68.6's "pre-executed compact tests", not ES2022; `LocatedSwitchingBridge` names it as a gate. It needs tree partial execution (`PartialExecutionTrees`) on `A`-acyclic input (`stableUnion_positionAcyclic`).

**The MLL side has no located counterpart.** Located tests erase roots, so Thm 4.31's root star is invisible to them (*open*, by design).

### (iv) Thm 6.11: typed or structural

**Typed (printed shape):** refuted over every atomic-axiom-adequate located basis (*by hand*: `LocatedBasis.not_separates` puts `ξ` in `⟦⊢ Xᵢ, Xⱼ⊥⟧`, and `untyped_of_linking` types no linking); *Lean* only for `oneRayBasis` (`not_typed_of_mem`).

**Structural (the honest form).** It is Def 4.24's certifiability, not typing by `Γ`:
`Ω.AtomicTestCondition → Γ ≠ [] → (Ω.sequent Γ).carrier Φ → LocatedProofLike Γ Φ → ∃ L, Φ ≃ linkingVehicle L ∧ MIXCertifiableWith (structureOf Γ L) (typedSequent Γ L)`,
with `Γ` itself in place of `typedSequent Γ L` when `JoinsDual Γ L` (*by hand*: "only when" too). Status: *open*, cheap after (ii), with #315 as the input.

## 3. Dependencies and order

| Step | Cost | Needs | Blocked on |
| --- | --- | --- | --- |
| **PR 1:** `IsoVia` and its invariance lemmas; R; `LinkEquiv` invariance of `structureOf` | medium | #216 names | nothing |
| PR 2: Fig 24 (`translate`, `translate_iso`), Def 4.24, cut-free 4.25/4.26, typability; corollaries: printed-LHS 4.31 (cut-free), 6.7 over `⟦d⟧` | medium | PR 1 | nothing |
| (iii)(b) | cheap | — | nothing; can go anywhere |
| (iv), generalised refutation and certifiability form | cheap | PR 2 | — |
| (iii)(c) | medium–heavy | tree partial execution | — |
| Cuts: Fig 24's cut case, typed 4.25 with cuts | heavy | a calculus with cut, a choice for risk 3 | a decision |
| Source-faithful 6.7, 6.11 and 6.12; an MLL located test | — | — | Def 6.1 (#302), Lemma 6.6 (#286), the pole |

**Recommended first PR: PR 1.** No new source definitions; it settles #328's P1 (literal representation), #329's (a) (`CorrectMLL` transfer) and #328's P2 (`correctMIX_eq` without #319), and (i)–(ii) are stated through it.

## 4. Risks: readings a correspondence must choose

1. Defs 4.6/4.24's "`S = ⟦π⟧`": labelled isomorphism.
2. Set-sequents (§4.1; Def 4.5's `Γ := {ℓV(v)}`) against lists: multiplicity.
3. Fig 24's compound axioms against atomic `WellTyped`; with cuts they leave Def 4.1 (*Lean*, `compoundAxiom_no_cutFree`).
4. Def 4.23's undefined hypergraph acyclicity.
5. Thms 4.25–4.26 and Prop 4.30 false as printed (#250): cut-free or typed, and nonempty.
6. Atom-blindness (#304, #318): "certifiable" is not "typed by `Γ`".
7. Def 6.9 vs `LocatedProofLike`; Def 6.1 (#302); Lemma 6.6 (#286).
8. Classes vs entries (#240); ES2022 runs tests beside the vehicle, thesis §68.21 pre-executes them ((iii)(c) follows the thesis).
9. Switchings: `List Bool` on `p.pars` vs `SequentVertex → Bool`, onto only for eligible `p` (`exists_switchingOf`).
