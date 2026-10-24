import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.ProofStructureAxiomCut
import TranscendentalSyntax.ProofStructureTensorPar

/-!
# Cut elimination, simulated by execution

ES2022 Thm 4.19: for an MLL+MIX proof-net `R` of normal form `S`, `Ex(Φ^comp_R) = Φ^ax_S`.
Its proof is "a consequence of Lemma 4.18 by induction of the number of cut-elimination
steps from R to S, as well as the fact that Ex(Φ^comp_S) = Ex(Φ^ax_S) = Φ^ax_S" for the
cut-free `S`. This module proves it for the library's ray-injective execution, as sets of
entries (`executionEntries_cutElimination`, `executionEntries_cutElimination_vehicle`).

- **The entries of a constellation** (`RawConstellation.starEntries`): the α-classes of
  its stars, up to reindexing. They depend only on the constellation up to equivalence of
  presentations (`RawConstellation.starEntries_presentationEquiv`). With no link, the
  execution's entries are the constellation's own (`rayInjectiveExecutionEntries_unlinked`,
  by #179's census of the one-vertex classes).
- **Steps keep the content.** The computational content of Def 4.17 is constructed
  exactly when every axiom's ends have addresses
  (`ProofStructure.computationalContent?_isSome_iff`). A cut step keeps that: the ax/cut
  step keeps every other atom's address (#212), and the ⊗/⅋ step moves the addresses
  above the cut to the premises (`ProofStructure.address?_reduceTensorPar`)
  (`ProofStructure.computationalContent?_reduceAxiom`,
  `ProofStructure.computationalContent?_reduceTensorPar`).
- **One step keeps the entries** (`CutStep.executionEntries`): ES2022 Lemma 4.18, its
  ax/cut case as sets of entries (#212, `executionEntries_reduceAxiom`) and its ⊗/⅋ case as
  an equivalence of presentations (`ProofStructure.executionEntries_tensorPar`).
- **Any number of steps** (`CutStep.Reduces`, the reflexive-transitive closure of
  `CutStep`; `CutStep.Reduces.executionEntries`), by induction.
- **A cut-free structure's content has no link** (`no_dependencyEdge_of_cuts_nil`): all
  its rays are axiom rays `+c.p_w(π·X)`, and two rays of one sign are never dual. So its
  execution's entries are its stars (`executionEntries_of_cuts_nil`), and its content is
  its vehicle `+c.Φ^ax_S` beside no cut (`ProofStructure.computationalContent?_of_cuts_nil`).
- **ES2022 Thm 4.19, as sets of entries** (`executionEntries_cutElimination`): if `R`'s
  content is constructed and `R` reduces to a cut-free `S`, then `S`'s content is
  constructed, and the entries of the execution of `R`'s content for `{±c}` are the stars
  of `S`'s content. With `S`'s vehicle (`executionEntries_cutElimination_vehicle`), they are
  the stars of `Φ^ax_S`, coloured `+c` (Def 4.16's full colouration).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. The equality
is of sets of entries, α-classes of stars up to reindexing, because Lemma 4.18's ax/cut
case is proved as sets (#191, #195); its ⊗/⅋ case keeps multiplicities. The hypotheses are
the constructed content of `R` and a reduction to a cut-free `S`. No typing and no
proof-net correctness are assumed: every cut step already requires its source to be well
formed (`CutStep`), so the theorem holds along any supplied reduction sequence to a cut-free
structure. So it is the simulation half of ES2022 Thm 4.19, conditional on that reduction,
not the whole theorem. The rest is not formalised: Figure 24's translation of proofs, and the
existence of a reduction to a cut-free normal form (termination; confluence is not proved
either). When `R` is well typed (`ProofStructure.WellTyped`, whose axioms are atomic), every
step stays within Def 4.1 (`CutStep.wellFormed`). With a compound axiom a step can leave it: a
structure translating a proof with a compound axiom can cut a tensor conclusion against an
axiom conclusion, so no reduction reaches a cut-free structure
(`CompoundAxiomExamples.compoundAxiom_no_cutFree`, `Calibration`, #250). Example 4.20's whole reduction is checked in
`ProofStructureCutEliminationExamples` (`Calibration`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The entries of a constellation -/

section StarEntries

/-- **The entries of a constellation**: the α-classes of its stars, up to reindexing. -/
def RawConstellation.starEntries (Φ : RawConstellation σ) (s : UnorderedAlphaStar σ) : Prop :=
  ∃ o : Φ.Occurrence, (Quotient.mk _ (Φ.starAt o) : UnorderedAlphaStar σ) = s

/-- Equivalent presentations have the entries of one another. -/
theorem RawConstellation.starEntries_of_presentationEquiv {Φ Φ' : RawConstellation σ}
    (e : Φ.PresentationEquiv Φ') {s : UnorderedAlphaStar σ} (h : Φ.starEntries s) :
    Φ'.starEntries s :=
  let ⟨o, ho⟩ := h
  ⟨e.occurrence.forward o, (Quotient.sound (e.star o).variant).symm.trans ho⟩

/-- **Equivalent presentations have the same entries.** -/
theorem RawConstellation.starEntries_presentationEquiv {Φ Φ' : RawConstellation σ}
    (e : Φ.PresentationEquiv Φ') : Φ.starEntries = Φ'.starEntries :=
  funext fun _ => propext
    ⟨RawConstellation.starEntries_of_presentationEquiv e,
      RawConstellation.starEntries_of_presentationEquiv e.symm⟩

/-- The entries of the constellation of a list are those of its members. -/
theorem RawConstellation.starEntries_ofList (L : List (RawStar σ)) (s : UnorderedAlphaStar σ) :
    (RawConstellation.ofList L).starEntries s ↔
      ∃ a ∈ L, (Quotient.mk _ a : UnorderedAlphaStar σ) = s := by
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have hlt : i < L.length := by simpa [RawConstellation.ofList] using hi
    refine ⟨L[i], List.getElem_mem hlt, ?_⟩
    show (Quotient.mk _ L[i] : UnorderedAlphaStar σ) =
      Quotient.mk _ ((RawConstellation.ofList L i).get hi)
    congr 1
    simp [RawConstellation.ofList, List.getElem?_eq_getElem hlt]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hlt, rfl⟩ := List.getElem_of_mem ha
    have hi : (RawConstellation.ofList L i).isSome := by
      simp [RawConstellation.ofList, List.getElem?_eq_getElem hlt]
    refine ⟨⟨i, hi⟩, ?_⟩
    show (Quotient.mk _ ((RawConstellation.ofList L i).get hi) : UnorderedAlphaStar σ) =
      Quotient.mk _ L[i]
    congr 1
    simp [RawConstellation.ofList, List.getElem?_eq_getElem hlt]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **With no link, the execution's entries are the constellation's own**: each class is
the one-vertex diagram on a star, whose entry is that star (#179). -/
theorem rayInjectiveExecutionEntries_unlinked {R : RawConstellation σ} {S : Bool → Nat → Prop}
    (hR : DependencyEdge R S → False) :
    rayInjectiveExecutionEntries hMGU R S = R.starEntries :=
  funext fun _ => propext
    ⟨fun ⟨d, hd⟩ => ⟨(unlinkedCensus hR).forward d,
        (rayInjectiveExecution_unlinked hMGU hR d).symm.trans hd⟩,
      fun ⟨o, ho⟩ => ⟨RayInjectiveCorrectSaturatedDiagram.single hR o,
        (rayInjectiveExecution_single hMGU hR o).trans ho⟩⟩

end StarEntries

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Steps keep the computational content -/

section Content

/-- `mapM` in `Option` succeeds when the function does on every member. -/
theorem List.mapM_isSome_of_forall {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
        (List.mapM_isSome_of_forall fun c hc => h c (List.mem_cons_of_mem _ hc))
      rw [List.mapM_cons, hb, hbs]
      rfl

namespace ProofStructure

variable {p : ProofStructure n}

/-- An axiom's star exists when both its ends have addresses. -/
theorem axiomStar?_isSome {e : Edge n} (h₁ : (p.address? e.1).isSome)
    (h₂ : (p.address? e.2).isSome) : (p.axiomStar? e).isSome := by
  obtain ⟨⟨c₁, π₁⟩, h₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨⟨c₂, π₂⟩, h₂⟩ := Option.isSome_iff_exists.mp h₂
  simp [axiomStar?, h₁, h₂]

/-- **The computational content is constructed exactly when every axiom's ends have
addresses.** -/
theorem computationalContent?_isSome_iff :
    p.computationalContent?.isSome ↔
      ∀ e ∈ p.axioms, (p.address? e.1).isSome ∧ (p.address? e.2).isSome := by
  constructor
  · intro h e he
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨M, hM, -⟩ := exists_vehicle hR
    obtain ⟨s, hs⟩ := List.mapM_some_of_mem hM he
    obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, -⟩ := axiomStar?_eq_some hs
    rw [h₁, h₂]
    exact ⟨rfl, rfl⟩
  · intro h
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp
      (List.mapM_isSome_of_forall fun e he => axiomStar?_isSome (h e he).1 (h e he).2)
    simp [computationalContent?, vehicle?, hM]

/-- **The ax/cut step keeps the computational content**: every axiom end of the reduct is
an atom of the structure with the same address (#212). -/
theorem computationalContent?_reduceAxiom {x u y v : Fin n} (hwf : p.WellFormed = true)
    (hLeft : hasUndirectedEdge p.axioms x u = true) (hRight : hasUndirectedEdge p.axioms y v = true)
    (hCut : hasUndirectedEdge p.cuts x y = true) (hCircle : u ≠ y)
    (h : p.computationalContent?.isSome) :
    (p.reduceAxiom x u y v).computationalContent?.isSome := by
  obtain ⟨r⟩ := AxiomCutRedex.exists hwf hLeft hRight hCut hCircle
  have haddr := computationalContent?_isSome_iff.mp h
  have hsame : ∀ {a : Fin n}, (p.reduceAxiom x u y v).IsAtom a = true → p.IsAtom a = true →
      (p.address? a).isSome → ((p.reduceAxiom x u y v).address? a).isSome := by
    intro a hq hp ha
    rw [address?_reduceAxiom hq hp]
    exact ha
  have hu : (p.address? u).isSome := by
    rcases r.or₁ with h₁ | h₁
    · have := (haddr r.e₁ r.mem₁).2
      rwa [h₁] at this
    · have := (haddr r.e₁ r.mem₁).1
      rwa [h₁] at this
  have hv : (p.address? v).isSome := by
    rcases r.or₂ with h₂ | h₂
    · have := (haddr r.e₂ (List.mem_of_mem_erase r.mem₂)).2
      rwa [h₂] at this
    · have := (haddr r.e₂ (List.mem_of_mem_erase r.mem₂)).1
      rwa [h₂] at this
  refine computationalContent?_isSome_iff.mpr fun e he => ?_
  have he' := he
  rw [r.axioms_eq] at he'
  rcases List.mem_append.mp he' with hrest | hnew
  · have hp := List.mem_of_mem_erase (List.mem_of_mem_erase hrest)
    exact ⟨hsame (AxiomCutRedex.isAtom_of_mem he).1 (AxiomCutRedex.isAtom_of_mem hp).1
        (haddr e hp).1,
      hsame (AxiomCutRedex.isAtom_of_mem he).2 (AxiomCutRedex.isAtom_of_mem hp).2
        (haddr e hp).2⟩
  · rw [List.mem_singleton.mp hnew] at he ⊢
    exact ⟨hsame (AxiomCutRedex.isAtom_of_mem he).1 r.isAtom_u hu,
      hsame (AxiomCutRedex.isAtom_of_mem he).2 r.isAtom_v hv⟩

/-- **The ⊗/⅋ step keeps the computational content**: it keeps the axioms, and moves the
addresses above the cut to the premises (`address?_reduceTensorPar`). -/
theorem computationalContent?_reduceTensorPar {t q : BinaryLink n} (hwf : p.WellFormed = true)
    (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
    (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)
    (h : p.computationalContent?.isSome) :
    (p.reduceTensorPar t q).computationalContent?.isSome := by
  have haddr := computationalContent?_isSome_iff.mp h
  have hmove : ∀ {a : Fin n}, (p.address? a).isSome →
      ((p.reduceTensorPar t q).address? a).isSome := by
    intro a ha
    obtain ⟨⟨w, π⟩, hwπ⟩ := Option.isSome_iff_exists.mp ha
    rcases address?_reduceTensorPar hwf ht hq hcut hwπ with
      ⟨-, b, ρ, -, h'⟩ | ⟨-, b, ρ, -, h'⟩ | ⟨-, -, h'⟩ <;> rw [h'] <;> rfl
  refine computationalContent?_isSome_iff.mpr fun e he => ?_
  exact ⟨hmove (haddr e he).1, hmove (haddr e he).2⟩

end ProofStructure

/-- **A cut step keeps the computational content.** -/
theorem CutStep.computationalContent?_isSome {p q : ProofStructure n} (hs : CutStep p q)
    (h : p.computationalContent?.isSome) : q.computationalContent?.isSome := by
  cases hs with
  | axiomCut x u y v hwf hLeft hRight hCut hCircle =>
      exact ProofStructure.computationalContent?_reduceAxiom hwf hLeft hRight hCut hCircle h
  | tensorPar t q hwf ht hq hcut =>
      exact ProofStructure.computationalContent?_reduceTensorPar hwf ht hq hcut h

end Content

/-! ## Cut-free structures -/

section CutFree

/-- With no cut, the cuts are the empty constellation. -/
theorem ProofStructure.cutConstellation_of_cuts_nil {S : ProofStructure n} (hS : S.cuts = []) :
    S.cutConstellation = emptyConstellation signature := by
  funext i
  simp [ProofStructure.cutConstellation, hS, RawConstellation.ofList, emptyConstellation]

/-- **The computational content of a cut-free structure is its vehicle `+c.Φ^ax_S`**, beside
no cut, up to equivalence of presentations. -/
theorem ProofStructure.computationalContent?_of_cuts_nil {S : ProofStructure n}
    (hS : S.cuts = []) {Φ : RawConstellation signature} (hΦ : S.computationalContent? = some Φ) :
    ∃ V, S.vehicle? = some V ∧ Nonempty (Φ.PresentationEquiv V) := by
  unfold ProofStructure.computationalContent? at hΦ
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.mp hΦ
  refine ⟨V, hV, ⟨?_⟩⟩
  rw [ProofStructure.cutConstellation_of_cuts_nil hS]
  exact RawConstellation.disjointUnion_empty_right V

/-- **Every ray of a cut-free structure's content is an axiom ray** `+c.p_w(π·X)`. -/
theorem ray_of_cuts_nil {S : ProofStructure n} (hS : S.cuts = [])
    {Φ : RawConstellation signature} (hΦ : S.computationalContent? = some Φ) {i : Nat}
    (r : IndexedRay Φ i) : ∃ (w : Fin n) (π : List Branch),
      r.value = coloured true (located w (pathTerm π)) := by
  obtain ⟨M, hM, rfl⟩ := ProofStructure.exists_vehicle hΦ
  have hfound : ((RawConstellation.ofList M).disjointUnion (emptyConstellation signature)) i =
      some ⟨r.count, r.star⟩ := by
    rw [← ProofStructure.cutConstellation_of_cuts_nil hS]
    exact r.found
  unfold RawConstellation.disjointUnion at hfound
  by_cases hi : i % 2 = 0
  · simp only [hi, ite_true] at hfound
    have hmem : (⟨r.count, r.star⟩ : RawStar signature) ∈ M := List.mem_of_getElem? hfound
    obtain ⟨e, -, he⟩ := List.mem_of_mapM_some hM hmem
    obtain ⟨c₁, π₁, c₂, π₂, -, -, hs⟩ := ProofStructure.axiomStar?_eq_some he
    have hval := IndexedRay.value_of_binaryStar r (r.found.trans (congrArg some hs))
    by_cases hk : r.index.val = 0
    · simp only [hk, ite_true] at hval
      exact ⟨c₁, π₁, hval⟩
    · simp only [hk, ite_false] at hval
      exact ⟨c₂, π₂, hval⟩
  · simp only [hi, ite_false] at hfound
    exact absurd hfound (by simp [emptyConstellation])

/-- **A cut-free structure's content has no link for `{±c}`**: its rays are all positive,
and two rays of one sign are never dual. -/
theorem no_dependencyEdge_of_cuts_nil {S : ProofStructure n} (hS : S.cuts = [])
    {Φ : RawConstellation signature} (hΦ : S.computationalContent? = some Φ)
    (e : DependencyEdge Φ selectC) : False := by
  obtain ⟨w, π, hl⟩ := ray_of_cuts_nil hS hΦ e.left
  obtain ⟨w', π', hr⟩ := ray_of_cuts_nil hS hΦ e.right
  have hd := e.dual
  rw [hl, hr] at hd
  have h := (dual_colouredBy_iff (f := Colour.c.symbol) (g := Colour.c.symbol)
    (hf := Colour.colourable .c) (hg := Colour.colourable .c) (b := true) (b' := true)
    (plainTerm_located w (plainTerm_pathTerm π))
    (plainTerm_located w' (plainTerm_pathTerm π'))).mp hd
  exact Bool.noConfusion h.2.2.1

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A cut-free structure's content executes to itself**, as sets of entries: ES2022's
"Ex(Φ^comp_S) = Ex(Φ^ax_S) = Φ^ax_S". -/
theorem executionEntries_of_cuts_nil {S : ProofStructure n} (hS : S.cuts = [])
    {Φ : RawConstellation signature} (hΦ : S.computationalContent? = some Φ) :
    rayInjectiveExecutionEntries hMGU Φ selectC = Φ.starEntries :=
  rayInjectiveExecutionEntries_unlinked hMGU (no_dependencyEdge_of_cuts_nil hS hΦ)

end CutFree

/-! ## Cut elimination -/

section Reduction

/-- **Cut elimination in any number of steps**: the reflexive-transitive closure of
`CutStep`. -/
inductive CutStep.Reduces : ProofStructure n → ProofStructure n → Prop
  | refl (p : ProofStructure n) : CutStep.Reduces p p
  | head {p q r : ProofStructure n} : CutStep p q → CutStep.Reduces q r → CutStep.Reduces p r

/-- One step is a reduction. -/
theorem CutStep.reduces {p q : ProofStructure n} (h : CutStep p q) : CutStep.Reduces p q :=
  .head h (.refl q)

/-- Reductions compose. -/
theorem CutStep.Reduces.trans {p q r : ProofStructure n} (h₁ : CutStep.Reduces p q)
    (h₂ : CutStep.Reduces q r) : CutStep.Reduces p r := by
  induction h₁ with
  | refl => exact h₂
  | head hs _ ih => exact .head hs (ih h₂)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Lemma 4.18, either case**: a cut step keeps the computational content and the
entries of its execution for `{±c}`. -/
theorem CutStep.executionEntries {p q : ProofStructure n} (hs : CutStep p q)
    {R : RawConstellation signature} (hR : p.computationalContent? = some R) :
    ∃ R', q.computationalContent? = some R' ∧
      rayInjectiveExecutionEntries hMGU R selectC = rayInjectiveExecutionEntries hMGU R' selectC := by
  obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp
    (hs.computationalContent?_isSome (by rw [hR]; rfl))
  refine ⟨R', hR', ?_⟩
  cases hs with
  | axiomCut x u y v hwf hLeft hRight hCut hCircle =>
      exact executionEntries_reduceAxiom hMGU hwf hLeft hRight hCut hCircle hR hR'
  | tensorPar t q hwf ht hq hcut =>
      exact ProofStructure.executionEntries_tensorPar hMGU hwf ht hq hcut hR hR'

/-- **Any number of steps keeps the content and the entries.** -/
theorem CutStep.Reduces.executionEntries {p q : ProofStructure n} (h : CutStep.Reduces p q)
    {R : RawConstellation signature} (hR : p.computationalContent? = some R) :
    ∃ R', q.computationalContent? = some R' ∧
      rayInjectiveExecutionEntries hMGU R selectC = rayInjectiveExecutionEntries hMGU R' selectC := by
  induction h generalizing R with
  | refl => exact ⟨R, hR, rfl⟩
  | head hs _ ih =>
      obtain ⟨R₁, h₁, e₁⟩ := hs.executionEntries hMGU hR
      obtain ⟨R', h', e'⟩ := ih h₁
      exact ⟨R', h', e₁.trans e'⟩

/-- **ES2022 Thm 4.19, as sets of entries, along a supplied reduction**: when the computational
content of `R` is constructed and `R` reduces to a cut-free `S`, the content of `S` is
constructed, and the entries of the execution of `R`'s content for `{±c}` are the stars of
`S`'s content. No typing is assumed: every cut step requires its source to be well formed.
The reduction is a hypothesis: that one exists is not proved here. -/
theorem executionEntries_cutElimination {R S : ProofStructure n}
    {ΦR : RawConstellation signature} (hR : R.computationalContent? = some ΦR)
    (hRS : CutStep.Reduces R S) (hS : S.cuts = []) :
    ∃ ΦS, S.computationalContent? = some ΦS ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = ΦS.starEntries := by
  obtain ⟨ΦS, hΦS, e⟩ := hRS.executionEntries hMGU hR
  exact ⟨ΦS, hΦS, e.trans (executionEntries_of_cuts_nil hMGU hS hΦS)⟩

/-- **ES2022 Thm 4.19 with the vehicle, `Ex(Φ^comp_R) = +c.Φ^ax_S`, as sets of entries**:
the entries of the execution of `R`'s content are the stars of the vehicle of the cut-free
`S`, coloured `+c` by Def 4.16's full colouration. The printed `Φ^ax_S` omits that colour. -/
theorem executionEntries_cutElimination_vehicle {R S : ProofStructure n}
    {ΦR : RawConstellation signature} (hR : R.computationalContent? = some ΦR)
    (hRS : CutStep.Reduces R S) (hS : S.cuts = []) :
    ∃ V, S.vehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries := by
  obtain ⟨ΦS, hΦS, e⟩ := executionEntries_cutElimination hMGU hR hRS hS
  obtain ⟨V, hV, ⟨f⟩⟩ := ProofStructure.computationalContent?_of_cuts_nil hS hΦS
  exact ⟨V, hV, e.trans (RawConstellation.starEntries_presentationEquiv f)⟩

end Reduction

end TranscendentalSyntax.MLL
