import Experiments.CaseTyped.ContextualCutContexts
import Experiments.CaseTyped.ContextualCutsProofs
import Experiments.CaseTyped.ContextualSufficiencyFullTable

/-!
# R_c⁺: B1.5's observations under cut contexts, the proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the generated statements of
`CaseTyped.ContextualCutContexts`, after the review of #572 (6187045648, next items 1 and 2) and
the user's direction to state the preservation theorem as the soundness of a contextual
observational equivalence. Every declaration is in the namespace `ContextualCutContexts`, and no
statement or definition of any module is changed here. **Status: the nine generated statements are
proved as stated, and none was found false: of item 1, `fillingExists` and `fillingClosure`; of
item 2, `contextGuardedLaw`, `contextCongruence`, `contextualSoundness`, `emptyContextContracts`,
`contextualReflexivity`, `contextualFin` and `contextualSymmTrans`.**

**What it proves.**
- *The empty context and one pre-factor* (`filling_nil_iff`, `filling_single_pre_iff`): the empty
  context's one filling of an arrow is the arrow itself; a context of one pre-factor alone has for
  fillings exactly the presentations of the composites of that factor before the arrow, at every
  cut atom, execution and relocation.
- *1. Closure* (`inFragment_of_filling`, `fillingClosure_holds`): by induction on the filling, each
  step's presentation is an arrow of the fragment (#572's `inFragment_of_presents`), between the
  far type of the factor just cut and the other end.
- *1. Existence* (`exists_filling`, `fillingExists_holds`): with principal unifiers, the
  pre-factors, then the post-factors, are cut each by a composite at the atom `1`
  (`exists_composite_arrowTyping`), continuing from a presentation of it (#572's `exists_presents`),
  itself in the fragment.
- *2. The law and the congruence* (`composeGuarded_assoc`, `preGuarded_composeGuarded`,
  `guardedPartition_of_filling`, `contextGuardedLaw_holds`, `contextCongruence_holds`): by
  induction on the filling, #572's `guardedPartitionLaw_holds` at each step. `composeGuarded` is
  associative when its first relation is a function, as every arrow's of the fragment is, so a
  post-factor cut before a pre-factor is put back in order, and every order of the cuts gives the
  guarded partition `contextGuarded` reads off the factors'. The congruence is the law on each side.
- *2. Soundness* (`contextualSoundness_holds`): two fillings of one context by arrows of one
  guarded partition are arrows of the fragment at the far end with one guarded partition, and
  #571's contracts there (`splitOrVarPointMultiplicity_holds`, `splitOrVarPointRoots_holds`,
  `splitOrVarPointFin_holds`) give the agreement, at every test of the class and selection of
  colours.
- *2. The corollaries*: the empty context's fillings are the arrow itself, so soundness there is
  #571's contract (`emptyContextContracts_holds`); soundness at `l = l'` is representative
  invariance (`contextualReflexivity_holds`); `⊥fin` holds at every filling by closure and #571's
  `splitOrVarPointFin`, so it relates every two arrows (`contextualFin_holds`); each agreement is
  symmetric and transitive, and transitivity passes through a filling by the middle arrow, which
  exists under `HMGU` (`contextualSymmTrans_holds`).

**Source contract.** The statements are `CaseTyped.ContextualCutContexts`'; its source contract is
theirs. The facts used, none changed: #572 (`CaseTyped.ContextualCutsProofs`):
`inFragment_of_presents`, `exists_presents` and `guardedPartitionLaw_holds` (ll. 675, 768 and
822); #571 (`CaseTyped.ContextualSufficiencyFullTable`): `splitOrVarPointMultiplicity_holds`,
`splitOrVarPointFin_holds` and `splitOrVarPointRoots_holds` (ll. 812, 831 and 849);
`exists_composite_arrowTyping` and `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`, ll. 453 and
546); `IndexBijection.symm` and `IndexBijection.trans` (`TranscendentalSyntax.Indexing`, ll. 36 and
42).

**What is not claimed.** Nothing beyond the statements: no test beyond `SplitOrVarPointTestClass`,
no context beyond finite sequences of actual cuts with arrows of the fragment, no category or
quotient, no converse or full abstraction. The raw observations stay apart from `P_sh`, and `≃_c`
stays the equality for functional substitution. No closure of B1.5 or of C3; nothing at N; nothing
about HoTT, dependent types or identity types.

**Choices made here.**
- *The fillings are proved by induction on the relation*, every step's execution and presentation
  being a hypothesis, never chosen.
- *Existence cuts the pre-factors first*, at the atom `1`, the fixed typing's; any order would do.
- *The law, not the congruence alone, carries the induction*: with every order of the cuts a
  filling, two fillings of one context may cut in different orders, and only the associativity of
  `composeGuarded` on functions relates them; the brief's route, "by induction, through
  `guardedPartitionCongruence`", is #572's law at each step, which the congruence is on both sides.
- *Soundness reads #571's contracts at the far end*, through closure and the congruence, not a
  second census.
- *Helpers*: `agree_symm` and `agree_trans` are private.

**Choice.** `Classical.choice` is used by every theorem that mentions a filling, through
`CompositeExecution` (`SiteRelocation.relocate`), or a class, through the class carrier;
`exists_filling`, `fillingExists_holds` and `contextualSymmTrans_holds` also through
`exists_presents`, which chooses the cases of a presentation, and `preGuarded_composeGuarded`
through `valueFunction_arrowRel`. Choice-free: `composeGuarded_assoc`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, proved: `fillingExists_holds`
(G1.comp, given S0.*, S1.wire and L.hMGU); `fillingClosure_holds`, `contextGuardedLaw_holds`,
`contextCongruence_holds` and `contextualFin_holds` (G1.comp, given S0.* and S1.wire);
`contextualSoundness_holds`, `emptyContextContracts_holds`, `contextualReflexivity_holds` and
`contextualSymmTrans_holds` (G1.comp, given S0.*, S1.wire and L.hMGU). Support, proved:
`filling_nil_iff`, `filling_single_pre_iff`, `inFragment_of_filling` and `exists_filling`
(S0.exec); `composeGuarded_assoc`, `preGuarded_composeGuarded` and `guardedPartition_of_filling`
(S0.interface). Private helpers have no rows.

**Imports.** `CaseTyped.ContextualCutContexts`, the statements; `CaseTyped.ContextualCutsProofs`,
for #572's lemmas on presentations of composites; `CaseTyped.ContextualSufficiencyFullTable`, for
#571's contracts. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCutContexts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualCuts

/-! ## 1. Cut contexts and their fillings -/

section Fillings

/-- **The empty context's one filling of an arrow is the arrow itself** (support; ledger S0.exec):
neither a pre-factor nor a post-factor is left to cut. Choice: through `Filling`'s
`CompositeExecution`. -/
theorem filling_nil_iff {l r : Cases} : Filling ⟨[], []⟩ l r ↔ r = l := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .hole _

/-- **The fillings of one pre-factor alone** (support; ledger S0.exec): the presentations of the
composites of `u` before `l`, `l ∘ u`, at every cut atom, execution and relocation. Choice: through
`CompositeExecution`. -/
theorem filling_single_pre_iff {D : CaseSort genSignature.Base} {u l r : Cases} :
    Filling ⟨[(D, u)], []⟩ l r ↔ ∃ (b : Nat) (E : RawConstellation signature),
      CompositeExecution b (caseStars u) (caseStars l) E ∧ Presents E r := by
  constructor
  · intro h
    cases h with
    | pre hE hn h' =>
      obtain rfl := filling_nil_iff.mp h'
      exact ⟨_, _, hE, hn⟩
  · rintro ⟨b, E, hE, hr⟩
    exact .pre hE hr (.hole r)

/-- **Every filling is an arrow of the fragment, by induction on the filling** (support; ledger
S0.exec): each step's presentation is an arrow of the fragment (#572's `inFragment_of_presents`),
from the far type of a pre-factor just cut, or to the far type of a post-factor. Choice: through
`inFragment_of_presents`. -/
theorem inFragment_of_filling {K : CutContext} {l r : Cases} (hr : Filling K l r) :
    ∀ {A B A' B' : CaseSort genSignature.Base}, CutContextAt A B A' B' K → InFragment A B l →
      InFragment A' B' r := by
  induction hr with
  | hole l =>
    intro A B A' B' hK hl
    have hA : A' = A := hK.1
    have hB : B' = B := hK.2
    subst hA hB
    exact hl
  | pre hE hn _ ih =>
    intro A B A' B' hK hl
    obtain ⟨⟨hu, hus⟩, hvs⟩ := hK
    exact ih ⟨hus, hvs⟩ (inFragment_of_presents hu hl hE hn)
  | post hE hn _ ih =>
    intro A B A' B' hK hl
    obtain ⟨hus, hv, hvs⟩ := hK
    exact ih ⟨hus, hvs⟩ (inFragment_of_presents hl hv hE hn)

/-- **Every filling is an arrow of the fragment, proved** (generated; ledger G1.comp, given S0.* and
S1.wire; the statement `fillingClosure`): `inFragment_of_filling`. Choice: through
`CompositeExecution`. -/
theorem fillingClosure_holds : fillingClosure :=
  fun _ _ _ _ _ hK _ hl _ hr => inFragment_of_filling hr hK hl

/-- **With principal unifiers, a context of given lists has a filling** (support; ledger S0.exec):
the pre-factors are cut first, then the post-factors, each by a composite at the atom `1`
(`exists_composite_arrowTyping`) and a presentation of it (#572's `exists_presents`), an arrow of
the fragment (`inFragment_of_presents`). Choice: through `exists_presents`. -/
theorem exists_filling (hMGU : HMGU) {us : List (CaseSort genSignature.Base × Cases)}
    {vs : List (Cases × CaseSort genSignature.Base)} :
    ∀ {A B A' B' : CaseSort genSignature.Base} {l : Cases}, CutContextAt A B A' B' ⟨us, vs⟩ →
      InFragment A B l → ∃ r, Filling ⟨us, vs⟩ l r := by
  induction us with
  | nil =>
    induction vs with
    | nil =>
      intro A B A' B' l _ _
      exact ⟨l, .hole l⟩
    | cons q vs ih =>
      intro A B A' B' l hK hl
      obtain ⟨hus, hv, hvs⟩ := hK
      obtain ⟨E, hE⟩ := exists_composite_arrowTyping hMGU hl hv
      obtain ⟨n, hn⟩ := exists_presents hl hv hE
      obtain ⟨r, hr⟩ := ih ⟨hus, hvs⟩ (inFragment_of_presents hl hv hE hn)
      exact ⟨r, .post hE hn hr⟩
  | cons p us ih =>
    intro A B A' B' l hK hl
    obtain ⟨⟨hu, hus⟩, hvs⟩ := hK
    obtain ⟨E, hE⟩ := exists_composite_arrowTyping hMGU hu hl
    obtain ⟨n, hn⟩ := exists_presents hu hl hE
    obtain ⟨r, hr⟩ := ih ⟨hus, hvs⟩ (inFragment_of_presents hu hl hE hn)
    exact ⟨r, .pre hE hn hr⟩

/-- **With principal unifiers, every context has a filling by every arrow, proved** (generated;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement `fillingExists`): `exists_filling`.
Choice: through `exists_presents`. -/
theorem fillingExists_holds : fillingExists := by
  intro hMGU A B A' B' K hK l hl
  cases K
  exact exists_filling hMGU hK hl

end Fillings

/-! ## 2. The guarded partitions under a context -/

section Guarded

/-- **`composeGuarded` is associative when the first relation is a function** (support; ledger
S0.interface): relational composition is associative, and the blocks
`(U ∩ P⁻¹V) ∩ (Q ∘ P)⁻¹W` and `U ∩ P⁻¹(V ∩ Q⁻¹W)` are one set when `P` sends each value to at
most one, so one is nonempty exactly when the other is. Without that, the first block can pass
through two values of `P`, one in `V` and one in `Q⁻¹W`; every arrow of the fragment is a function
(`valueFunction_arrowRel`). No choice. -/
theorem composeGuarded_assoc
    {P Q R : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)}
    (hP : ∀ x y y', P.1 x y → P.1 x y' → y = y') :
    composeGuarded (composeGuarded P Q) R = composeGuarded P (composeGuarded Q R) := by
  refine Prod.ext (funext fun x => funext fun z => propext ⟨?_, ?_⟩)
    (funext fun β => propext ⟨?_, ?_⟩)
  · rintro ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
    exact ⟨w, hxw, y, hwy, hyz⟩
  · rintro ⟨w, hxw, y, hwy, hyz⟩
    exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
  · rintro ⟨U', W, ⟨U, V, hU, hV, -, rfl⟩, hW, ⟨x, ⟨hxU, y, hxy, hyV⟩, z, ⟨y', hxy', hyz⟩, hzW⟩,
      rfl⟩
    obtain rfl := hP x y y' hxy hxy'
    refine ⟨U, fun y => V y ∧ ∃ z, Q.1 y z ∧ W z, hU, ⟨V, W, hV, hW, ⟨y, hyV, z, hyz, hzW⟩, rfl⟩,
      ⟨x, hxU, y, hxy, hyV, z, hyz, hzW⟩, funext fun x' => propext ⟨?_, ?_⟩⟩
    · rintro ⟨⟨hx'U, y₁, hx'y₁, hy₁V⟩, z₁, ⟨y₂, hx'y₂, hy₂z₁⟩, hz₁W⟩
      obtain rfl := hP x' y₁ y₂ hx'y₁ hx'y₂
      exact ⟨hx'U, y₁, hx'y₁, hy₁V, z₁, hy₂z₁, hz₁W⟩
    · rintro ⟨hx'U, y₁, hx'y₁, hy₁V, z₁, hy₁z₁, hz₁W⟩
      exact ⟨⟨hx'U, y₁, hx'y₁, hy₁V⟩, z₁, ⟨y₁, hx'y₁, hy₁z₁⟩, hz₁W⟩
  · rintro ⟨U, V', hU, ⟨V, W, hV, hW, -, rfl⟩, ⟨x, hxU, y, hxy, hyV, z, hyz, hzW⟩, rfl⟩
    refine ⟨fun x => U x ∧ ∃ y, P.1 x y ∧ V y, W, ⟨U, V, hU, hV, ⟨x, hxU, y, hxy, hyV⟩, rfl⟩, hW,
      ⟨x, ⟨hxU, y, hxy, hyV⟩, z, ⟨y, hxy, hyz⟩, hzW⟩, funext fun x' => propext ⟨?_, ?_⟩⟩
    · rintro ⟨hx'U, y₁, hx'y₁, hy₁V, z₁, hy₁z₁, hz₁W⟩
      exact ⟨⟨hx'U, y₁, hx'y₁, hy₁V⟩, z₁, ⟨y₁, hx'y₁, hy₁z₁⟩, hz₁W⟩
    · rintro ⟨⟨hx'U, y₁, hx'y₁, hy₁V⟩, z₁, ⟨y₂, hx'y₂, hy₂z₁⟩, hz₁W⟩
      obtain rfl := hP x' y₁ y₂ hx'y₁ hx'y₂
      exact ⟨hx'U, y₁, hx'y₁, hy₁V, z₁, hy₂z₁, hz₁W⟩

/-- **The pre-factors' composites commute with a post-composite** (support; ledger S0.interface):
along a typed chain of pre-factors, `composeGuarded` with each pre-factor's guarded partition
commutes with `composeGuarded` with `Q` after, each pre-factor's relation being a function
(`composeGuarded_assoc`). It puts a post-factor cut before a pre-factor back in order. Choice:
through `valueFunction_arrowRel`. -/
theorem preGuarded_composeGuarded {A' : CaseSort genSignature.Base}
    (Q : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)) :
    ∀ {us : List (CaseSort genSignature.Base × Cases)} {A : CaseSort genSignature.Base}
      (P : (Term signature → Term signature → Prop) × ((Term signature → Prop) → Prop)),
      PreChain A us A' → preGuarded A us (composeGuarded P Q) = composeGuarded (preGuarded A us P) Q
  | [], _, _, _ => rfl
  | p :: us, A, P, h => by
    have hu : InFragment p.1 A p.2 := h.1
    show preGuarded p.1 us (composeGuarded (guardedPartition p.1 A p.2) (composeGuarded P Q)) =
      composeGuarded (preGuarded p.1 us (composeGuarded (guardedPartition p.1 A p.2) P)) Q
    rw [← composeGuarded_assoc (P := guardedPartition p.1 A p.2) (Q := P) (R := Q)
      (valueFunction_arrowRel hu).2.2]
    exact preGuarded_composeGuarded Q _ h.2

/-- **Every filling's guarded partition is the context's of the arrow's, by induction on the
filling** (support; ledger S0.interface): #572's `guardedPartitionLaw_holds` at each step; a
pre-factor's step is `preGuarded`'s first, and a post-factor's is put after the remaining
pre-factors by `preGuarded_composeGuarded`. Choice: through #572's law. -/
theorem guardedPartition_of_filling {K : CutContext} {l r : Cases} (hr : Filling K l r) :
    ∀ {A B A' B' : CaseSort genSignature.Base}, CutContextAt A B A' B' K → InFragment A B l →
      guardedPartition A' B' r = contextGuarded A B K (guardedPartition A B l) := by
  induction hr with
  | hole l =>
    intro A B A' B' hK _
    have hA : A' = A := hK.1
    have hB : B' = B := hK.2
    subst hA hB
    rfl
  | @pre D u us vs l n r b E hE hn _ ih =>
    intro A B A' B' hK hl
    have hu : InFragment D A u := hK.1.1
    have hus : PreChain D us A' := hK.1.2
    have hvs : PostChain B vs B' := hK.2
    rw [ih ⟨hus, hvs⟩ (inFragment_of_presents hu hl hE hn),
      guardedPartitionLaw_holds D A B u l hu hl b E hE n hn]
    rfl
  | @post v C us vs l n r b E hE hn _ ih =>
    intro A B A' B' hK hl
    have hus : PreChain A us A' := hK.1
    have hv : InFragment B C v := hK.2.1
    have hvs : PostChain C vs B' := hK.2.2
    rw [ih ⟨hus, hvs⟩ (inFragment_of_presents hl hv hE hn),
      guardedPartitionLaw_holds A B C l v hl hv b E hE n hn]
    exact congrArg (postGuarded C vs)
      (preGuarded_composeGuarded (guardedPartition B C v) (guardedPartition A B l) hus)

/-- **The guarded partition's law under a context, proved** (generated; ledger G1.comp, given S0.*
and S1.wire; the statement `contextGuardedLaw`): `guardedPartition_of_filling`. Choice: through
#572's law. -/
theorem contextGuardedLaw_holds : contextGuardedLaw :=
  fun _ _ _ _ _ hK _ hl _ hr => guardedPartition_of_filling hr hK hl

/-- **The guarded partition is a congruence for cut contexts, proved** (generated; ledger G1.comp,
given S0.* and S1.wire; the statement `contextCongruence`): the law on each side reads the
arrows' guarded partitions only. Choice: through #572's law. -/
theorem contextCongruence_holds : contextCongruence := by
  intro A B A' B' K hK l l' hl hl' hg r r' hr hr'
  rw [guardedPartition_of_filling hr hK hl, guardedPartition_of_filling hr' hK hl', hg]

end Guarded

/-! ## 2. The contextual observational equivalence -/

section Equivalence

/-- **Soundness, proved** (generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement
`contextualSoundness`): two fillings of one context by arrows of one guarded partition are arrows
of the fragment at the context's far end (`inFragment_of_filling`) with one guarded partition
(`contextCongruence_holds`), so #571's contracts there give the agreement: class multiplicity and
`⊥1` counting classes by `splitOrVarPointMultiplicity_holds`, `⊥R` in both readings, at every
`hMGU`, by `splitOrVarPointRoots_holds`, and `⊥fin`, which both pass, by
`splitOrVarPointFin_holds`. Choice: through the class carrier and `CompositeExecution`. -/
theorem contextualSoundness_holds : contextualSoundness := by
  intro O A B l l' hl hl' hg
  refine ⟨hl, hl', fun A' B' K hK r r' hr hr' X hX Asel hA => ?_⟩
  have hf := inFragment_of_filling hr hK hl
  have hf' := inFragment_of_filling hr' hK hl'
  have hgr := contextCongruence_holds A B A' B' K hK l l' hl hl' hg r r' hr hr'
  cases O with
  | multiplicity => exact (splitOrVarPointMultiplicity_holds A' B' Asel hA).1 r r' hf hf' hgr X hX
  | oneClasses => exact (splitOrVarPointMultiplicity_holds A' B' Asel hA).2 r r' hf hf' hgr X hX
  | rootsEntries =>
    exact fun hMGU => (splitOrVarPointRoots_holds A' B' Asel hA hMGU).1 r r' hf hf' hgr X hX
  | rootsClasses =>
    exact fun hMGU => (splitOrVarPointRoots_holds A' B' Asel hA hMGU).2 r r' hf hf' hgr X hX
  | fin =>
    exact ⟨fun _ => splitOrVarPointFin_holds A' B' Asel hA r' hf' X hX,
      fun _ => splitOrVarPointFin_holds A' B' Asel hA r hf X hX⟩

/-- **The empty context gives back #571's direct-test contracts, proved** (generated; ledger
G1.comp, given S0.*, S1.wire and L.hMGU; the statement `emptyContextContracts`): its fillings are
the arrow itself (`filling_nil_iff`), and soundness at the empty context, from `A → B` to `A → B`,
with the fillings `l` and `l'` (`Filling.hole`), is the contract. Choice: through soundness. -/
theorem emptyContextContracts_holds : emptyContextContracts :=
  ⟨fun _ _ => filling_nil_iff, fun O A B Asel hA l l' hl hl' hg X hX =>
    (contextualSoundness_holds O A B l l' hl hl' hg).2.2 A B ⟨[], []⟩ ⟨rfl, rfl⟩ l l' (.hole l)
      (.hole l') X hX Asel hA⟩

/-- **Reflexivity on the fragment, proved** (generated; ledger G1.comp, given S0.*, S1.wire and
L.hMGU; the statement `contextualReflexivity`): soundness at `l = l'`. Choice: through
soundness. -/
theorem contextualReflexivity_holds : contextualReflexivity :=
  fun O A B l hl => contextualSoundness_holds O A B l l hl hl rfl

/-- **`⊥fin` holds at every filling, so it relates every two arrows, proved** (generated; ledger
G1.comp, given S0.* and S1.wire; the statement `contextualFin`): a filling is an arrow of the
fragment at the context's far end (`inFragment_of_filling`), and #571's `splitOrVarPointFin_holds`
gives it finitely many classes against every test of the class; two such facts agree. Choice:
through the class carrier. -/
theorem contextualFin_holds : contextualFin := by
  have key : ∀ (A B A' B' : CaseSort genSignature.Base) (K : CutContext),
      CutContextAt A B A' B' K → ∀ l, InFragment A B l → ∀ r, Filling K l r →
        ∀ X, SplitOrVarPointTestClass A' B' X → ∀ Asel : Bool → Nat → Prop, MatchesBoth Asel →
          OrthogonalFinClasses Asel (caseStars r) X :=
    fun _ _ A' B' _ hK _ hl r hr X hX Asel hA =>
      splitOrVarPointFin_holds A' B' Asel hA r (inFragment_of_filling hr hK hl) X hX
  exact ⟨key, fun A B l l' hl hl' => ⟨hl, hl', fun A' B' K hK r r' hr hr' X hX Asel hA =>
    ⟨fun _ => key A B A' B' K hK l' hl' r' hr' X hX Asel hA,
      fun _ => key A B A' B' K hK l hl r hr X hX Asel hA⟩⟩⟩

/-- Each observation's agreement is symmetric (a private helper). -/
private theorem agree_symm {O : PreservedObservation} {Asel : Bool → Nat → Prop}
    {Φ Ψ X : RawConstellation signature} (h : O.Agree Asel Φ Ψ X) : O.Agree Asel Ψ Φ X := by
  cases O with
  | multiplicity =>
    obtain ⟨b⟩ := h
    exact ⟨b.symm⟩
  | oneClasses => exact Iff.symm h
  | rootsEntries => exact fun hMGU => Iff.symm (h hMGU)
  | rootsClasses => exact fun hMGU => Iff.symm (h hMGU)
  | fin => exact Iff.symm h

/-- Each observation's agreement is transitive (a private helper). -/
private theorem agree_trans {O : PreservedObservation} {Asel : Bool → Nat → Prop}
    {Φ Ψ Θ X : RawConstellation signature} (h₁ : O.Agree Asel Φ Ψ X) (h₂ : O.Agree Asel Ψ Θ X) :
    O.Agree Asel Φ Θ X := by
  cases O with
  | multiplicity =>
    obtain ⟨b₁⟩ := h₁
    obtain ⟨b₂⟩ := h₂
    exact ⟨b₁.trans b₂⟩
  | oneClasses => exact Iff.trans h₁ h₂
  | rootsEntries => exact fun hMGU => Iff.trans (h₁ hMGU) (h₂ hMGU)
  | rootsClasses => exact fun hMGU => Iff.trans (h₁ hMGU) (h₂ hMGU)
  | fin => exact Iff.trans h₁ h₂

/-- **Symmetry, and transitivity under `HMGU`, proved** (generated; ledger G1.comp, given S0.*,
S1.wire and L.hMGU; the statement `contextualSymmTrans`): each agreement is symmetric and
transitive; transitivity passes through a filling of each context by the middle arrow, which
`fillingExists_holds` gives under `HMGU`. Choice: through the class carrier and
`exists_presents`. -/
theorem contextualSymmTrans_holds : contextualSymmTrans := by
  refine ⟨fun O A B l l' h => ⟨h.2.1, h.1, fun A' B' K hK r' r hr' hr X hX Asel hA =>
    agree_symm (h.2.2 A' B' K hK r r' hr hr' X hX Asel hA)⟩, fun hMGU O A B l l' l'' h₁ h₂ =>
    ⟨h₁.1, h₂.2.1, fun A' B' K hK r r'' hr hr'' X hX Asel hA => ?_⟩⟩
  obtain ⟨r', hr'⟩ := fillingExists_holds hMGU A B A' B' K hK l' h₁.2.1
  exact agree_trans (h₁.2.2 A' B' K hK r r' hr hr' X hX Asel hA)
    (h₂.2.2 A' B' K hK r' r'' hr' hr'' X hX Asel hA)

end Equivalence

end ContextualCutContexts

end TranscendentalSyntax.MLL.CaseTyped
