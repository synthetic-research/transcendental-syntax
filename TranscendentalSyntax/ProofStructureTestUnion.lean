import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.ProofStructureReduction
import TranscendentalSyntax.ProofStructureTestClasses
import TranscendentalSyntax.RootsOrthogonality

/-!
# The union of a test and its vehicle

ES2022 Thm 4.31 tests a proof-structure `S` by executing, for each switching `ϕ`, its test
`Φ = Φ_S^{test(ϕ)}` beside its vehicle `Ψ = +t.Φ^ax_S`, for `{±c} ∪ {±t}`. Its proof reads the
union's dependency graph through Lemma 4.28, `D[+t.Φ^ax_S ⊎ Φ_S^{test(ϕ)}] ≃ S^ϕ`. This module
gives what the union's classes are read from: its links, its free rays and the free ports of a
component's diagram. `ProofStructureTestUnionCuts` reads the classes, with or without cuts.
#225 computed one instance by hand, for `⊢ X⊥ ⅋ X`.

- **The links, without cuts** (`ProofStructure.union_dual`). A link joins `±c.p_w(g·X)` to
  `∓c.p_w(g·X)`, or an atom's address ray `−t.p_c(π·X)` in the test to `+t.p_c(π·X)` in the
  vehicle.
  - The address rays of two atoms have a common instance only if their routes are comparable
    (`prefix_of_subst_pathTerm`, `dual_t_cases`).
  - Comparable addresses with one conclusion are one atom's
    (`ProofStructure.address?_comparable`), because no tensor or par link concludes at an atom
    (`ProofStructure.introducer?_eq_none_of_isAtom`). So a `t`-link instantiates nothing.
- **The local facts, without cuts**, which #225 checked case by case for `⊢ X⊥ ⅋ X`: equal links
  and one variable (`ProofStructure.test_vehicle_equalLinked`,
  `ProofStructure.test_vehicle_oneVariable`); and bounded support, cuts allowed
  (`ProofStructure.test_vehicle_supportBelow`). Equal links fail with cuts: a cut star's ray is
  linked by instantiating its own variable (#236).
- **The free rays**, cuts allowed. The only rays with no colour in `{±c} ∪ {±t}` are the
  conclusions' roots `p_v(X)`, at position `1` of each conclusion's star
  (`ProofStructure.union_unselected_withCuts`): the cut stars' rays are coloured
  (`ProofStructure.cutStar_selected`). They are also the uncoloured rays, so `Roots(Φ ⊎ Ψ)` is the
  star of the conclusions' roots `[p_{v₁}(X), …, p_{vₙ}(X)]` (`ProofStructure.rootsStar`,
  `ProofStructure.union_roots_withCuts`).
- **The free ports of a component's diagram**, cuts allowed, are the roots of the conclusions
  whose stars the component contains (`ProofStructure.rootPort_free_withCuts`,
  `ProofStructure.freePort_root_withCuts`), one for each conclusion when it contains them all
  (`ProofStructure.rootPortsWithCuts`).
- **Classes of tree components** (`RawConstellation.singleClass_of_reach_of_diagramsCorrect`,
  `RawConstellation.not_singleClass_of_not_reach_of_diagramsCorrect`, and their forms under
  renaming links): when every component is a tree, one star reaching all gives one class, and
  two stars that do not reach each other give two.

The cut-free statements whose names carry no `withCuts` are the case `p.cuts = []` of those that
do. A component may contain no conclusion's star at all: switching a par detaches its other
premise's side. In `⊢ (X ⅋ X⊥) ⅋ (Y ⅋ Y⊥)` with every par switched left, the side of `Y ⅋ Y⊥` is a
component with no conclusion (`ProofStructureTestUnionExamples.nestedPars_detached`,
`Calibration`).

Scope: the union of a test and its vehicle for `{±c} ∪ {±t}`, for well-formed structures whose
test and vehicle are constructed; the links and the local facts without cuts, the free rays and
ports with or without. `Roots` is #204's, as printed, for the presentation `Φ ⊎ Ψ`. New
implementation mathematics. Not here: the classes and entries of the union, ES2022 Thm 4.31 (⇒)
and Cor 4.32's implications, which are in `ProofStructureTestUnionCuts` (#237's cut-free forms
among them); the converses (a cycle gives infinitely many classes, #135's T3), which are in
`DependencyCycles`; and Thm 4.31 itself, stated for `S^ϕ`, which `StellarCorrectness` assembles.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Tree components: how many classes -/

section TreeClasses

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **When every component is a tree and one star reaches all, there is one class**, its
component's, when every diagram is correct. -/
theorem RawConstellation.singleClass_of_reach_of_diagramsCorrect (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) (o : Φ.Occurrence)
    (hconn : ∀ o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val) : Φ.SingleClass B :=
  ⟨Φ.componentClassOf hN hup hcorr o, fun d => by
    obtain ⟨o', rfl⟩ := Φ.exists_eq_componentClassOf hN hup hcorr htree d
    exact ((Φ.componentClassOf_eq_iff hN hup hcorr htree o o').mpr (hconn o')).symm⟩

/-- **When every component is a tree and one star reaches all, there is one class**, its
component's. -/
theorem RawConstellation.singleClass_of_reach (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) (o : Φ.Occurrence)
    (hconn : ∀ o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val) : Φ.SingleClass B :=
  Φ.singleClass_of_reach_of_diagramsCorrect hN hup hlink.diagramsCorrect htree o hconn

/-- **When every component is a tree, two stars that do not reach each other have two
classes.** -/
theorem RawConstellation.componentClass_ne_of_not_reach (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {o o' : Φ.Occurrence}
    (hsep : ¬ Φ.LinkReach B o.val o'.val) :
    Φ.componentClass hN hup hlink o ≠ Φ.componentClass hN hup hlink o' :=
  fun h => hsep ((Φ.componentClass_eq_iff hN hup hlink htree o o').mp h)

/-- **When every component is a tree, two stars that do not reach each other have two
classes**, when every diagram is correct. -/
theorem RawConstellation.not_singleClass_of_not_reach_of_diagramsCorrect (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {o o' : Φ.Occurrence}
    (hsep : ¬ Φ.LinkReach B o.val o'.val) : ¬ Φ.SingleClass B := by
  rintro ⟨d, hd⟩
  exact hsep ((Φ.componentClassOf_eq_iff hN hup hcorr htree o o').mp
    ((hd _).trans (hd _).symm))

/-- **So not one class.** -/
theorem RawConstellation.not_singleClass_of_not_reach (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {o o' : Φ.Occurrence}
    (hsep : ¬ Φ.LinkReach B o.val o'.val) : ¬ Φ.SingleClass B :=
  Φ.not_singleClass_of_not_reach_of_diagramsCorrect hN hup hlink.diagramsCorrect htree hsep

end TreeClasses

/-! ## Uncoloured rays -/

/-- **A plain term has no colour.** -/
theorem PlainTerm.hasColour_eq_false {σ : Signature} {t : Term σ} (h : PlainTerm t) :
    t.hasColour = false := by
  induction h with
  | var x => rfl
  | app f args h ih =>
      show ((List.finRange _).any fun i => (args i).hasColour) = false
      rw [List.any_eq_false]
      intro i _
      rw [ih i]
      decide

/-- A ray of `starRays` is a ray of the star. -/
theorem mem_starRays {σ : Signature} :
    ∀ {m : Nat} {f : Fin m → Term σ} {t : Term σ}, t ∈ starRays m f → ∃ k, t = f k
  | 0, _, _, h => by cases h
  | m + 1, f, t, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, rfl⟩
      · obtain ⟨k, rfl⟩ := mem_starRays h
        exact ⟨k.succ, rfl⟩

/-- **A star all of whose rays are coloured has no uncoloured ray.** -/
theorem filter_starRays_eq_nil {σ : Signature} {s : RawStar σ}
    (h : ∀ k, (s.2 k).hasColour = true) :
    (starRays s.1 s.2).filter (fun t => !t.hasColour) = [] := by
  rw [List.filter_eq_nil_iff]
  intro t ht
  obtain ⟨k, rfl⟩ := mem_starRays ht
  simp [h k]

/-- **The uncoloured rays of a list's constellation, below a bound, are those of the list's
first stars.** -/
theorem rootRays_ofList {σ : Signature} (L : List (RawStar σ)) :
    ∀ K, (RawConstellation.ofList L).rootRays K =
      (L.take K).flatMap fun s => (starRays s.1 s.2).filter (fun t => !t.hasColour)
  | 0 => rfl
  | K + 1 => by
      rw [RawConstellation.rootRays_succ_eq, rootRays_ofList L K, List.take_add_one,
        List.flatMap_append]
      congr 1
      unfold RawConstellation.uncolouredRaysAt
      change (match L[K]? with
        | none => []
        | some s => (starRays s.1 s.2).filter fun t : Term σ => !t.hasColour) = _
      cases L[K]? <;> simp

/-- **The uncoloured rays of `Φ ⊎ Ψ` below `2K` are those of `Φ` below `K`**, when `Ψ` has no
uncoloured ray. -/
theorem rootRays_disjointUnion_of_coloured {σ : Signature} {Φ Ψ : RawConstellation σ}
    (h : ∀ i, Ψ.uncolouredRaysAt i = []) :
    ∀ K, (Φ.disjointUnion Ψ).rootRays (2 * K) = Φ.rootRays K
  | 0 => rfl
  | K + 1 => by
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, RawConstellation.rootRays_succ_eq,
        RawConstellation.rootRays_succ_eq, RawConstellation.uncolouredRaysAt_disjointUnion_even,
        RawConstellation.uncolouredRaysAt_disjointUnion_odd, h, List.append_nil,
        rootRays_disjointUnion_of_coloured h K, RawConstellation.rootRays_succ_eq]

/-- A ray at a star given by `Φ i = some st` is one of `st`'s rays, at its position. -/
theorem IndexedRay.value_of_found {σ : Signature} {Φ : RawConstellation σ} {i : Nat}
    (r : IndexedRay Φ i) {st : RawStar σ} (h : Φ i = some st) :
    ∃ k : Fin st.1, r.value = st.2 k ∧ k.val = r.index.val := by
  cases r with
  | mk cnt star found idx =>
      obtain ⟨c, f⟩ := st
      have h' := found.symm.trans h
      injection h' with h1
      cases h1
      exact ⟨idx, rfl, rfl⟩

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Telling rays apart -/

/-- The polarity of a term's head, when it is a colour. -/
private def headPol : Term signature → Bool
  | .app (.colour p _ _) _ => p
  | _ => false

/-- The symbol of a term's head. -/
private def headSym : Term signature → Nat
  | .app h _ => h.underlying
  | .var _ => 0

/-- The first argument of a term, when its head has one. -/
private def arg0 : Term signature → Term signature
  | .var x => .var x
  | .app h args => if hpos : 0 < h.arity then args ⟨0, hpos⟩ else .var 0

/-- The second argument of a term, when its head has two. -/
private def arg1 : Term signature → Term signature
  | .var x => .var x
  | .app h args => if hpos : 1 < h.arity then args ⟨1, hpos⟩ else .var 0

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
theorem colouredWith_dual {A : Bool → Nat → Prop} {k k' : Colour} {b b' : Bool}
    {u u' : Term signature} (h : Dual A (colouredWith k b u) (colouredWith k' b' u')) :
    b' = !b ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hb := congrArg headPol hθ
  have hk := congrArg headSym hθ
  change b = !b' at hb
  change k.symbol = k'.symbol at hk
  refine ⟨by rw [hb, Bool.not_not], ?_⟩
  cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)

/-- `±k.u` has its colour selected for `{±c} ∪ {±t}`. -/
theorem hasSelectedColour_colouredWith (k : Colour) (b : Bool) (u : Term signature) :
    HasSelectedColour selectCT (colouredWith k b u) := by
  cases k
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)

/-- **`l` and `r` differ.** -/
theorem branchTerm_injective {b b' : Branch} (h : branchTerm b = branchTerm b') : b = b' := by
  have hs := congrArg headSym h
  cases b <;> cases b' <;> first | rfl | exact absurd hs (by decide)

/-- **A route is determined by its term.** -/
theorem pathTerm_injective : ∀ {π π' : List Branch}, pathTerm π = pathTerm π' → π = π'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b :: π, b' :: π', h => by
      have h0 := congrArg arg0 h
      have h1 := congrArg arg1 h
      change branchTerm b = branchTerm b' at h0
      change pathTerm π = pathTerm π' at h1
      rw [branchTerm_injective h0, pathTerm_injective h1]

/-- **Two routes whose terms have a common instance are comparable**: one is a prefix of the
other, the shorter one's `X` matching the rest of the longer one. -/
theorem prefix_of_subst_pathTerm (θ θ' : Nat → Term signature) :
    ∀ {π π' : List Branch}, Term.subst θ (pathTerm π) = Term.subst θ' (pathTerm π') →
      π <+: π' ∨ π' <+: π
  | [], _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _ => Or.inr List.nil_prefix
  | b :: π, b' :: π', h => by
      have h0 := congrArg (fun t => headSym (arg0 t)) h
      have h1 := congrArg arg1 h
      change headSym (Term.subst θ (branchTerm b)) = headSym (Term.subst θ' (branchTerm b')) at h0
      change Term.subst θ (pathTerm π) = Term.subst θ' (pathTerm π') at h1
      have hb : b = b' := by
        cases b <;> cases b'
        · rfl
        · change 2 = 3 at h0
          exact absurd h0 (by decide)
        · change 3 = 2 at h0
          exact absurd h0 (by decide)
        · rfl
      subst hb
      rcases prefix_of_subst_pathTerm θ θ' h1 with h' | h'
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)

/-- The symbol `p_c` is unary. -/
private theorem arity_p (c : Fin n) : signature.arity (6 + 2 * c.val) = 1 := by
  show (if 6 + 2 * c.val = 1 then 2 else if 6 + 2 * c.val = 2 ∨ 6 + 2 * c.val = 3 ∨
    6 + 2 * c.val = 5 then 0 else 1) = 1
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- **`p_c(u)` determines `c` and `u`.** -/
theorem located_injective {c c' : Fin n} {u u' : Term signature}
    (h : located c u = located c' u') : c = c' ∧ u = u' := by
  have hc : c = c' := by
    have := Head.plain.inj (Term.app.inj h).1
    exact Fin.ext (by omega)
  subst hc
  exact ⟨rfl, congrFun (eq_of_heq (Term.app.inj h).2)
    ⟨0, by show 0 < signature.arity (6 + 2 * c.val); rw [arity_p]; decide⟩⟩

/-- **`±k.u` determines its colour, its sign and `u`.** -/
theorem colouredWith_injective {k k' : Colour} {b b' : Bool} {u u' : Term signature}
    (h : colouredWith k b u = colouredWith k' b' u') : k = k' ∧ b = b' ∧ u = u' := by
  obtain ⟨hb, hk⟩ := Head.colour.inj (Term.app.inj h).1
  have hkk : k = k' := by cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)
  subst hkk hb
  exact ⟨rfl, rfl, congrFun (eq_of_heq (Term.app.inj h).2) ⟨0, by cases k <;> exact Nat.one_pos⟩⟩

private theorem colouredWith_subst (θ : Nat → Term signature) (k : Colour) (b : Bool)
    (t : Term signature) : Term.subst θ (colouredWith k b t) = colouredWith k b (Term.subst θ t) :=
  rfl

private theorem colouredWith_rename (ρ : Nat → Nat) (k : Colour) (b : Bool) (t : Term signature) :
    Term.rename ρ (colouredWith k b t) = colouredWith k b (Term.rename ρ t) :=
  rfl

private theorem colouredWith_opposite (k : Colour) (b : Bool) (t : Term signature) :
    Term.opposite (colouredWith k b t) = colouredWith k (!b) (Term.opposite t) :=
  rfl

private theorem located_subst (θ : Nat → Term signature) (c : Fin n) (t : Term signature) :
    Term.subst θ (located c t) = located c (Term.subst θ t) :=
  rfl

private theorem located_rename (ρ : Nat → Nat) (c : Fin n) (t : Term signature) :
    Term.rename ρ (located c t) = located c (Term.rename ρ t) :=
  rfl

private theorem located_opposite (c : Fin n) (t : Term signature) :
    Term.opposite (located c t) = located c (Term.opposite t) :=
  rfl

/-- **Two `t`-rays linked for any selection have opposite signs, one conclusion and comparable
routes.** -/
theorem dual_t_cases {A : Bool → Nat → Prop} {b b' : Bool} {c c' : Fin n} {π π' : List Branch}
    (h : Dual A (colouredWith .t b (located c (pathTerm π)))
      (colouredWith .t b' (located c' (pathTerm π')))) :
    b' = !b ∧ c = c' ∧ (π <+: π' ∨ π' <+: π) := by
  refine ⟨(colouredWith_dual h).1, ?_⟩
  obtain ⟨-, -, θ, hθ⟩ := h
  simp only [colouredWith_rename, located_rename, colouredWith_opposite, located_opposite,
    colouredWith_subst, located_subst] at hθ
  obtain ⟨-, -, hl⟩ := colouredWith_injective hθ
  obtain ⟨hc, hπ⟩ := located_injective hl
  rw [PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_pathTerm π')), Term.subst_rename,
    Term.subst_rename] at hπ
  exact ⟨hc, prefix_of_subst_pathTerm _ _ hπ⟩

/-- **Two `c`-rays linked for `{±c} ∪ {±t}` are linked for `{±c}`**: both have the colour `c`. -/
theorem dual_selectC_of_selectCT {b b' : Bool} {v v' : Fin n}
    (h : Dual selectCT (coloured b (located v gX)) (coloured b' (located v' gX))) :
    Dual selectC (coloured b (located v gX)) (coloured b' (located v' gX)) :=
  ⟨Or.inl rfl, Or.inl rfl, h.2.2⟩

/-! ## Addresses -/

namespace ProofStructure

variable {p : ProofStructure n}

/-- The ends of the axioms, in order: the atoms. -/
def axiomEnds (p : ProofStructure n) : List (Fin n) := p.axioms.flatMap fun e => [e.1, e.2]

theorem mem_axiomEnds_of_isAtom {v : Fin n} (h : p.IsAtom v = true) : v ∈ p.axiomEnds := by
  obtain ⟨e, he, hv⟩ := (isAtom_iff p v).mp h
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  rcases hv with rfl | rfl <;> simp

theorem isAtom_of_mem_axiomEnds {v : Fin n} (h : v ∈ p.axiomEnds) : p.IsAtom v = true := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp h
  refine (isAtom_iff p v).mpr ⟨e, he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem live_of_mem_axiomEnds (hwf : p.WellFormed = true) {v : Fin n} (h : v ∈ p.axiomEnds) :
    v ∈ p.live := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨-, hax, -⟩ := (wellFormed_iff p).mp hwf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact (hax e he).1
  · exact (hax e he).2

/-- How many times `v` is the target of a link, split into the axioms' share and the tensor
and par links'. -/
theorem introCount_eq_count (v : Fin n) :
    p.introCount v = p.axiomEnds.count v + (p.tensors.filter (fun l => l.principal == v)).length +
      (p.pars.filter (fun l => l.principal == v)).length := by
  unfold introCount axiomEnds
  rw [foldl_ends]
  omega

/-- **No tensor or par link concludes at an atom**, in a well-formed structure. -/
theorem introducer?_eq_none_of_isAtom (hwf : p.WellFormed = true) {v : Fin n}
    (h : p.IsAtom v = true) : p.introducer? v = none := by
  cases hi : p.introducer? v with
  | none => rfl
  | some l =>
      exfalso
      obtain ⟨hl, hlv⟩ := introducer?_spec hi
      have hmem := mem_axiomEnds_of_isAtom h
      have hc := (((wellFormed_iff p).mp hwf).2.2.2.2 v (live_of_mem_axiomEnds hwf hmem)).1
      rw [introCount_eq_count] at hc
      have h1 := List.count_pos_iff.mpr hmem
      rcases List.mem_append.mp hl with hl | hl
      · have : 0 < (p.tensors.filter (fun l => l.principal == v)).length :=
          List.length_filter_pos_iff.mpr ⟨l, hl, by simp [hlv]⟩
        omega
      · have : 0 < (p.pars.filter (fun l => l.principal == v)).length :=
          List.length_filter_pos_iff.mpr ⟨l, hl, by simp [hlv]⟩
        omega

/-- **An atom's address leads back to it**: its conclusion is a root, and descending from the
conclusion along its route reaches the atom. -/
theorem descend_of_address (hwf : p.WellFormed = true) {v c : Fin n} {π : List Branch}
    (h : p.address? v = some (c, π)) : p.IsAtom v = true ∧ p.descend c π = some v := by
  unfold address? at h
  split at h
  case isFalse => cases h
  case isTrue hv =>
    obtain ⟨π₀, hπ, -, hd⟩ := climb_descend hwf n v [] h
    rw [List.append_nil] at hπ
    subst hπ
    exact ⟨hv, hd⟩

/-- **Comparable addresses are one atom's**: if the route of one atom's address extends that of
another with the same conclusion, they are the same atom with the same route. The vertex at
the shorter route is an atom, and no tensor or par link concludes at an atom, so nothing lies
beyond it. -/
theorem address?_prefix (hwf : p.WellFormed = true) {v w c : Fin n} {π ρ : List Branch}
    (hv : p.address? v = some (c, π)) (hw : p.address? w = some (c, π ++ ρ)) :
    ρ = [] ∧ v = w := by
  obtain ⟨hva, hdv⟩ := descend_of_address hwf hv
  obtain ⟨-, hdw⟩ := descend_of_address hwf hw
  rw [descend_append, hdv, Option.bind_some] at hdw
  cases ρ with
  | nil =>
      simp only [descend, Option.some.injEq] at hdw
      exact ⟨rfl, hdw⟩
  | cons b ρ =>
      simp only [descend, introducer?_eq_none_of_isAtom hwf hva] at hdw
      cases hdw

/-- **Comparable addresses with one conclusion are equal**, and the atoms too. -/
theorem address?_comparable (hwf : p.WellFormed = true) {v w c : Fin n} {π π' : List Branch}
    (hv : p.address? v = some (c, π)) (hw : p.address? w = some (c, π'))
    (h : π <+: π' ∨ π' <+: π) : π = π' ∧ v = w := by
  rcases h with ⟨ρ, rfl⟩ | ⟨ρ, rfl⟩
  · obtain ⟨rfl, rfl⟩ := address?_prefix hwf hv hw
    exact ⟨(List.append_nil _).symm, rfl⟩
  · obtain ⟨rfl, rfl⟩ := address?_prefix hwf hw hv
    exact ⟨List.append_nil _, rfl⟩


/-! ## The rays of a test and of its vehicle -/

/-- What holds of both rays of `[t, u]` holds of every ray of it. -/
private theorem binaryStar_forall {P : Term signature → Prop} {t u : Term signature} (ht : P t)
    (hu : P u) :
    ∀ k, P ((binaryStar t u).2 k) := by
  intro k
  change P (if k.val = 0 then t else u)
  by_cases h : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    exact hu

private theorem unaryStar_forall {P : Term signature → Prop} {t : Term signature} (ht : P t) :
    ∀ k, P ((unaryStar t).2 k) :=
  fun _ => ht

private theorem ternaryStar_forall {P : Term signature → Prop} {t u w : Term signature} (ht : P t)
    (hu : P u) (hw : P w) : ∀ k, P ((ternaryStar t u w).2 k) := by
  intro k
  change P (if k.val = 0 then t else if k.val = 1 then u else w)
  by_cases h0 : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0]
    by_cases h1 : k.val = 1
    · rw [ite_eq_left_iff.mpr fun h' => absurd h1 h']
      exact hu
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1]
      exact hw

/-- **A ray of the test of a cut-free structure, with its source**: an atom's address ray
`−t.p_c(π·X)`, for the address `(c, π)` of an atom; a `c`-ray `±c.p_w(g·X)`; or a conclusion's
root `p_w(X)`. -/
def TestUnionRay (p : ProofStructure n) (r : Term signature) : Prop :=
  (∃ v c π, p.address? v = some (c, π) ∧ r = colouredWith .t false (located c (pathTerm π))) ∨
    (∃ (b : Bool) (w : Fin n), r = coloured b (located w gX)) ∨ ∃ w : Fin n, r = located w X

/-- **Every ray of the test of a cut-free structure is one of these.** -/
theorem test?_unionRay (hcut : p.cuts = []) {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : ∀ {i : Nat} (r : IndexedRay Φ i), TestUnionRay p r.value := by
  have hc : ∀ (b : Bool) (w : Fin n), TestUnionRay p (coloured b (located w gX)) :=
    fun b w => Or.inr (Or.inl ⟨b, w, rfl⟩)
  obtain ⟨L, rfl, hL⟩ := test?_forall (P := fun s => ∀ k, TestUnionRay p (s.2 k))
    (fun v s hv => by
      unfold atomTestStar? at hv
      cases ha : p.address? v with
      | none => simp [ha] at hv
      | some cπ =>
          obtain ⟨c, π⟩ := cπ
          have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
              (colouredWith .c true (located v gX)) = s := by simpa [ha] using hv
          subst h'
          exact binaryStar_forall (Or.inl ⟨v, c, π, ha, rfl⟩) (hc true v))
    (fun l => ternaryStar_forall (hc false _) (hc false _) (hc true _))
    (fun l b s hs => by
      unfold parTestStars at hs
      cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with rfl | rfl
        · exact binaryStar_forall (hc false _) (hc true _)
        · exact unaryStar_forall (hc false _)
      · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact unaryStar_forall (hc false _)
        · exact binaryStar_forall (hc false _) (hc true _))
    (fun w => binaryStar_forall (hc false w) (Or.inr (Or.inr ⟨w, rfl⟩)))
    (fun e he => by simp [hcut] at he)
    h
  intro i r
  obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray r
  rw [hk]
  exact hL s hs k

/-- The star of an axiom with the colour `t`, by its ends' addresses. -/
theorem axiomStarWith?_eq {e : Edge n} {s : RawStar signature}
    (h : p.axiomStarWith? .t e = some s) :
    ∃ c₁ π₁ c₂ π₂, p.address? e.1 = some (c₁, π₁) ∧ p.address? e.2 = some (c₂, π₂) ∧
      s = binaryStar (colouredWith .t true (located c₁ (pathTerm π₁)))
        (colouredWith .t true (located c₂ (pathTerm π₂))) := by
  unfold axiomStarWith? at h
  cases h₁ : p.address? e.1 with
  | none => simp [h₁] at h
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none => simp [h₁, h₂] at h
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          have h' : binaryStar (colouredWith .t true (located c₁ (pathTerm π₁)))
              (colouredWith .t true (located c₂ (pathTerm π₂))) = s := by simpa [h₁, h₂] using h
          exact ⟨c₁, π₁, c₂, π₂, rfl, rfl, h'.symm⟩

/-- **Every ray of the vehicle is an atom's address ray** `+t.p_c(π·X)`. -/
theorem testVehicle?_ray {Ψ : RawConstellation signature} (h : p.testVehicle? = some Ψ) :
    ∀ {i : Nat} (r : IndexedRay Ψ i),
      ∃ v c π, p.address? v = some (c, π) ∧
        r.value = colouredWith .t true (located c (pathTerm π)) := by
  obtain ⟨M, hM, rfl⟩ := testVehicle?_stars h
  intro i r
  obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray r
  obtain ⟨e, -, he⟩ := List.exists_of_mapM_eq_some hM s hs
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := axiomStarWith?_eq he
  rw [hk]
  exact binaryStar_forall (P := fun r => ∃ v c π, p.address? v = some (c, π) ∧
      r = colouredWith .t true (located c (pathTerm π)))
    ⟨e.1, c₁, π₁, h₁, rfl⟩ ⟨e.2, c₂, π₂, h₂, rfl⟩ k

/-! ### The union -/

/-- A ray of the union at an even index, as a ray of the left constellation. -/
def rayLeft {Φ Ψ : RawConstellation signature} {k : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) k)
    (hk : k % 2 = 0) : IndexedRay Φ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_even Φ Ψ hk).symm

/-- A ray of the union at an odd index, as a ray of the right constellation. -/
def rayRight {Φ Ψ : RawConstellation signature} {k : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) k)
    (hk : k % 2 = 1) : IndexedRay Ψ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_odd Φ Ψ hk).symm

/-- **A ray of a test beside its vehicle, with its source**: a ray of the test, at an even index,
or the vehicle's address ray `+t.p_c(π·X)` of an atom, at an odd index. -/
theorem union_ray (hcut : p.cuts = []) {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) {k : Nat}
    (r : IndexedRay (Φ.disjointUnion Ψ) k) :
    (k % 2 = 0 ∧ TestUnionRay p r.value) ∨ (k % 2 = 1 ∧
      ∃ v c π, p.address? v = some (c, π) ∧
        r.value = colouredWith .t true (located c (pathTerm π))) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact Or.inl ⟨hk, test?_unionRay hcut hΦ (rayLeft r hk)⟩
  · exact Or.inr ⟨hk, testVehicle?_ray hΨ (rayRight r hk)⟩

/-- **The union has bounded support.** -/
theorem test_vehicle_supportBelow {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) :
    ∃ N, (Φ.disjointUnion Ψ).SupportBelow N :=
  let ⟨_, hN⟩ := test?_supportBelow hΦ
  let ⟨_, hM⟩ := vehicleWith?_supportBelow hΨ
  ⟨_, hN.disjointUnion hM⟩

/-- **The links of a test beside its vehicle**: two rays linked for `{±c} ∪ {±t}` are opposite
`c`-rays `±c.p_w(g·X)` and `∓c.p_w(g·X)`, or opposite address rays `±t.p_c(π·X)` and
`∓t.p_c(π·X)` of one atom. Distinct atoms have incomparable addresses, so a `t`-link does not
instantiate the route. -/
theorem union_dual (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) {i j : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) i)
    (s : IndexedRay (Φ.disjointUnion Ψ) j) (h : Dual selectCT r.value s.value) :
    (∃ (b : Bool) (w : Fin n), r.value = coloured b (located w gX) ∧
        s.value = coloured (!b) (located w gX) ∧ i % 2 = 0 ∧ j % 2 = 0) ∨
      ∃ (b : Bool) (v : Fin n) (c : Fin n) (π : List Branch), p.address? v = some (c, π) ∧
        r.value = colouredWith .t b (located c (pathTerm π)) ∧
        s.value = colouredWith .t (!b) (located c (pathTerm π)) ∧
        (i % 2 = 0 ↔ b = false) ∧ (j % 2 = 0 ↔ b = true) := by
  have hs1 := h.1
  have hs2 := h.2.1
  rcases union_ray hcut hΦ hΨ r with ⟨hi, hr⟩ | ⟨hi, v, c, π, hv, hr⟩ <;>
    rcases union_ray hcut hΦ hΨ s with ⟨hj, hs⟩ | ⟨hj, v', c', π', hv', hs⟩
  · rcases hr with ⟨v, c, π, hv, hr⟩ | ⟨b, w, hr⟩ | ⟨w, hr⟩ <;>
      rcases hs with ⟨v', c', π', hv', hs⟩ | ⟨b', w', hs⟩ | ⟨w', hs⟩ <;>
      rw [hr, hs] at h <;> rw [hr] at hs1 <;> rw [hs] at hs2
    · exact absurd (colouredWith_dual h).1 (by decide)
    · exact absurd (colouredWith_dual h).2 (by decide)
    · exact absurd hs2 (PlainTerm.not_hasSelectedColour (plainTerm_located w' plainTerm_X))
    · exact absurd (colouredWith_dual h).2 (by decide)
    · obtain ⟨hb, hw⟩ := eq_not_of_dual_c (dual_selectC_of_selectCT h)
      rw [hb, hw] at hs
      exact Or.inl ⟨b, w, hr, hs, hi, hj⟩
    · exact absurd hs2 (PlainTerm.not_hasSelectedColour (plainTerm_located w' plainTerm_X))
    · exact absurd hs1 (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
    · exact absurd hs1 (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
    · exact absurd hs1 (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
  · rcases hr with ⟨v, c, π, hv, hr⟩ | ⟨b, w, hr⟩ | ⟨w, hr⟩ <;> rw [hr, hs] at h <;> rw [hr] at hs1
    · obtain ⟨-, rfl, hcmp⟩ := dual_t_cases h
      obtain ⟨rfl, rfl⟩ := address?_comparable hwf hv hv' hcmp
      exact Or.inr ⟨false, v, c, π, hv, hr, hs, by simp [hi], by simp [hj]⟩
    · exact absurd (colouredWith_dual h).2 (by decide)
    · exact absurd hs1 (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
  · rcases hs with ⟨v', c', π', hv', hs⟩ | ⟨b', w', hs⟩ | ⟨w', hs⟩ <;> rw [hr, hs] at h <;>
      rw [hs] at hs2
    · obtain ⟨-, rfl, hcmp⟩ := dual_t_cases h
      obtain ⟨rfl, rfl⟩ := address?_comparable hwf hv hv' hcmp
      exact Or.inr ⟨true, v, c, π, hv, hr, hs, by simp [hi], by simp [hj]⟩
    · exact absurd (colouredWith_dual h).2 (by decide)
    · exact absurd hs2 (PlainTerm.not_hasSelectedColour (plainTerm_located w' plainTerm_X))
  · rw [hr, hs] at h
    exact absurd (colouredWith_dual h).1 (by decide)


/-- **Linked rays of a test beside its vehicle have one colour-erased term**: a link joins
`±c.p_w(g·X)` to `∓c.p_w(g·X)`, or `±t.p_c(π·X)` to `∓t.p_c(π·X)`. -/
theorem test_vehicle_equalLinked (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) : (Φ.disjointUnion Ψ).EqualLinked selectCT := by
  intro i j s s' hd
  rcases union_dual hwf hcut hΦ hΨ s s' hd with ⟨b, w, hs, hs', -, -⟩ |
      ⟨b, v, c, π, -, hs, hs', -, -⟩
  · rw [hs, hs']
    rfl
  · rw [hs, hs']
    rfl

/-- A route's term has the variable `X`. -/
theorem hasVar_zero_pathTerm : ∀ π : List Branch, (pathTerm π).HasVar 0
  | [] => rfl
  | _ :: π => ⟨⟨1, by decide⟩, hasVar_zero_pathTerm π⟩

/-- `g·X` has the variable `X`. -/
theorem hasVar_zero_gX : gX.HasVar 0 := ⟨⟨1, by decide⟩, rfl⟩

/-- `p_c(t)` has the variables of `t`. -/
theorem hasVar_of_located {x : Nat} (c : Fin n) {t : Term signature} (h : t.HasVar x) :
    (located c t).HasVar x :=
  ⟨⟨0, by show 0 < signature.arity (6 + 2 * c.val); rw [arity_p]; decide⟩, h⟩

/-- `±k.t` has the variables of `t`. -/
theorem hasVar_of_colouredWith {x : Nat} (k : Colour) (b : Bool) {t : Term signature}
    (h : t.HasVar x) : (colouredWith k b t).HasVar x :=
  ⟨⟨0, by cases k <;> exact Nat.one_pos⟩, h⟩

/-- **Every ray of a test beside its vehicle has the one variable `X`.** -/
theorem test_vehicle_oneVariable (hcut : p.cuts = []) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) : (Φ.disjointUnion Ψ).OneVariable := by
  intro k r
  rcases union_ray hcut hΦ hΨ r with ⟨-, hr⟩ | ⟨-, v, c, π, -, hr⟩
  · rcases hr with ⟨v, c, π, -, hr⟩ | ⟨b, w, hr⟩ | ⟨w, hr⟩ <;> rw [hr]
    · exact ⟨hasVar_of_colouredWith _ _ (hasVar_of_located c (hasVar_zero_pathTerm π)),
        onlyX_colouredWith _ _ (onlyX_located c (onlyX_pathTerm π))⟩
    · exact ⟨hasVar_of_colouredWith _ _ (hasVar_of_located w hasVar_zero_gX),
        onlyX_colouredWith _ _ (onlyX_located w onlyX_gX)⟩
    · exact ⟨hasVar_of_located w rfl, onlyX_located w onlyX_X⟩
  · rw [hr]
    exact ⟨hasVar_of_colouredWith _ _ (hasVar_of_located c (hasVar_zero_pathTerm π)),
      onlyX_colouredWith _ _ (onlyX_located c (onlyX_pathTerm π))⟩


/-! ## The free rays: the conclusions' roots -/

/-- **The stars of a test before its conclusions'**: the atoms', the tensor links' and the par
links'. -/
def testPrefix (p : ProofStructure n) (choices : List Bool) (atoms : List (RawStar signature)) :
    List (RawStar signature) :=
  atoms ++ p.tensors.map tensorTestStar ++
    (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2)

theorem testStars_eq (hcut : p.cuts = []) (choices : List Bool)
    (atoms : List (RawStar signature)) :
    testStars p choices atoms =
      testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar := by
  unfold testStars testPrefix
  rw [hcut, List.map_nil, List.append_nil]

/-- A ray **coloured** at its head, `±c` or `±t`. -/
def ColouredRay (r : Term signature) : Prop :=
  ∃ (k : Colour) (b : Bool) (u : Term signature), r = colouredWith k b u

/-- **Every ray of the stars before the conclusions' is coloured**, `−t` or `±c`. -/
theorem testPrefix_coloured {choices : List Bool} {atoms : List (RawStar signature)}
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) :
    ∀ st ∈ testPrefix p choices atoms, ∀ k, ColouredRay (st.2 k) := by
  have hc : ∀ (b : Bool) (w : Fin n), ColouredRay (coloured b (located w gX)) :=
    fun b w => ⟨.c, b, _, rfl⟩
  intro st hst
  unfold testPrefix at hst
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hst
  rcases hst with (hst | ⟨l, -, rfl⟩) | ⟨⟨l, c⟩, -, hst⟩
  · obtain ⟨v, -, hv⟩ := List.exists_of_mapM_eq_some hatoms st hst
    unfold atomTestStar? at hv
    cases ha : p.address? v with
    | none => simp [ha] at hv
    | some cπ =>
        obtain ⟨c, π⟩ := cπ
        have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
            (colouredWith .c true (located v gX)) = st := by simpa [ha] using hv
        subst h'
        exact binaryStar_forall (P := ColouredRay) ⟨.t, false, _, rfl⟩ ⟨.c, true, _, rfl⟩
  · exact ternaryStar_forall (P := ColouredRay) (hc false _) (hc false _) (hc true _)
  · unfold parTestStars at hst
    cases c
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
        or_false] at hst
      rcases hst with rfl | rfl
      · exact binaryStar_forall (P := ColouredRay) (hc false _) (hc true _)
      · exact unaryStar_forall (P := ColouredRay) (hc false _)
    · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact unaryStar_forall (P := ColouredRay) (hc false _)
      · exact binaryStar_forall (P := ColouredRay) (hc false _) (hc true _)

/-- **The union's index of the `i`-th conclusion's star.** -/
def conclusionIndex (p : ProofStructure n) (choices : List Bool)
    (atoms : List (RawStar signature)) (i : Nat) : Nat :=
  2 * ((testPrefix p choices atoms).length + i)

/-- The vehicle's stars are those of its axioms, with only `+t`-rays. -/
theorem testVehicle?_star {Ψ : RawConstellation signature} (hΨ : p.testVehicle? = some Ψ) {i : Nat}
    {st : RawStar signature} (h : Ψ i = some st) :
    ∀ k, ∃ (c : Fin n) (π : List Branch),
      st.2 k = colouredWith .t true (located c (pathTerm π)) := by
  obtain ⟨M, hM, rfl⟩ := testVehicle?_stars hΨ
  obtain ⟨e, -, he⟩ := List.exists_of_mapM_eq_some hM st (List.mem_of_getElem? h)
  obtain ⟨c₁, π₁, c₂, π₂, -, -, rfl⟩ := axiomStarWith?_eq he
  exact binaryStar_forall (P := fun r => ∃ (c : Fin n) (π : List Branch),
    r = colouredWith .t true (located c (pathTerm π))) ⟨c₁, π₁, rfl⟩ ⟨c₂, π₂, rfl⟩

/-- **The roots of the conclusions**, `p_{v₁}(X), …, p_{vₙ}(X)`, in the order of the
conclusions. -/
def conclusionRoots (p : ProofStructure n) : List (Term signature) :=
  p.conclusions.map fun w => located w X

/-- **The star of the conclusions' roots**, `[p_{v₁}(X), …, p_{vₙ}(X)]`: the right-hand side of
ES2022 Thm 4.31. -/
def rootsStar (p : ProofStructure n) : UnorderedAlphaStar signature :=
  Quotient.mk _ ⟨(conclusionRoots p).length, fun k => (conclusionRoots p).get k⟩

/-- **The union of the stars of two lists has its support below twice their lengths.** -/
theorem union_supportBelow {L M : List (RawStar signature)} :
    ((RawConstellation.ofList L).disjointUnion (RawConstellation.ofList M)).SupportBelow
      (2 * (L.length + M.length + 1)) := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with hj | hj
  · rw [RawConstellation.disjointUnion_of_even _ _ hj] at hk
    have : k / 2 < L.length := Nat.lt_of_not_le fun hle => by
      change (L[k / 2]?).isSome = true at hk
      rw [List.getElem?_eq_none hle] at hk
      cases hk
    omega
  · rw [RawConstellation.disjointUnion_of_odd _ _ hj] at hk
    have : k / 2 < M.length := Nat.lt_of_not_le fun hle => by
      change (M[k / 2]?).isSome = true at hk
      rw [List.getElem?_eq_none hle] at hk
      cases hk
    omega


/-! ## The free ports of a component: the conclusions' roots -/

/-- **The test beside its vehicle**, `Φ ⊎ Ψ`, with the test given by its list of stars. -/
abbrev testUnion (p : ProofStructure n) (choices : List Bool) (atoms : List (RawStar signature))
    (Ψ : RawConstellation signature) : RawConstellation signature :=
  (RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ

section Ports

variable {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
  {N o : Nat}

/-- **The `i`-th conclusion's star** is the test's star at `|prefix| + i`, cuts allowed: the cut
stars come after the conclusions'. -/
theorem testStars_getElem?_conclusion_withCuts {i : Nat} (hi : i < p.conclusions.length) :
    (testStars p choices atoms)[(testPrefix p choices atoms).length + i]? =
      some (conclusionTestStar p.conclusions[i]) := by
  change ((testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar) ++
    p.cuts.map cutStar)[(testPrefix p choices atoms).length + i]? = _
  rw [List.getElem?_append_left (by rw [List.length_append, List.length_map]; omega),
    List.getElem?_append_right (by omega),
    show (testPrefix p choices atoms).length + i - (testPrefix p choices atoms).length = i by omega,
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The `i`-th conclusion's star, in the union, cuts allowed. -/
theorem union_conclusion_withCuts {i : Nat} (hi : i < p.conclusions.length) :
    testUnion p choices atoms Ψ (conclusionIndex p choices atoms i) =
      some (conclusionTestStar p.conclusions[i]) := by
  unfold conclusionIndex testUnion
  rw [RawConstellation.disjointUnion_even]
  exact testStars_getElem?_conclusion_withCuts hi

/-- The `i`-th conclusion's star, in the union. -/
theorem union_conclusion (_hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length) :
    testUnion p choices atoms Ψ (conclusionIndex p choices atoms i) =
      some (conclusionTestStar p.conclusions[i]) :=
  union_conclusion_withCuts hi

/-- The `i`-th conclusion's star, as an occurrence of the union, cuts allowed. -/
def conclusionOccWithCuts {i : Nat} (hi : i < p.conclusions.length) :
    (testUnion p choices atoms Ψ).Occurrence :=
  ⟨conclusionIndex p choices atoms i, by rw [union_conclusion_withCuts hi]; rfl⟩

/-- **The `i`-th conclusion's root** `p_{vᵢ}(X)`, a ray of the union, cuts allowed. -/
def rootRayWithCuts {i : Nat} (hi : i < p.conclusions.length) :
    IndexedRay (testUnion p choices atoms Ψ) (conclusionIndex p choices atoms i) :=
  ⟨2, (conclusionTestStar p.conclusions[i]).2, union_conclusion_withCuts hi, ⟨1, by decide⟩⟩

theorem rootRayWithCuts_value {i : Nat} (hi : i < p.conclusions.length) :
    (rootRayWithCuts (choices := choices) (atoms := atoms) (Ψ := Ψ) hi).value =
      located p.conclusions[i] X :=
  rfl

/-- **The `i`-th conclusion's root** `p_{vᵢ}(X)`, a ray of the union. -/
def rootRay (_hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length) :
    IndexedRay (testUnion p choices atoms Ψ) (conclusionIndex p choices atoms i) :=
  rootRayWithCuts hi

theorem rootRay_value (hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length) :
    (rootRay (choices := choices) (atoms := atoms) (Ψ := Ψ) hcut hi).value =
      located p.conclusions[i] X :=
  rfl

/-- **Every ray of a cut star is selected.** -/
theorem cutStar_selected (e : Edge n) (k : Fin (cutStar e).1) :
    HasSelectedColour selectCT ((cutStar e).2 k) := by
  change HasSelectedColour selectCT
    (if k.val = 0 then coloured false (located e.1 X) else coloured false (located e.2 X))
  split <;> exact hasSelectedColour_colouredWith .c false _

/-- **Every ray of a cut star is coloured.** -/
theorem cutStar_hasColour (e : Edge n) (k : Fin (cutStar e).1) :
    ((cutStar e).2 k).hasColour = true := by
  change (if k.val = 0 then coloured false (located e.1 X)
    else coloured false (located e.2 X)).hasColour = true
  split <;> rfl

/-- **The rays of a test with cuts beside its vehicle with no colour in `{±c} ∪ {±t}` are the
conclusions' roots**: the ray `p_{vᵢ}(X)` at position `1` of the `i`-th conclusion's star. The
cut stars' rays are coloured. -/
theorem union_unselected_withCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ) {j : Nat} (r : IndexedRay (testUnion p choices atoms Ψ) j)
    (h : ¬ HasSelectedColour selectCT r.value) :
    ∃ (i : Nat) (hi : i < p.conclusions.length), j = conclusionIndex p choices atoms i ∧
      r.index.val = 1 ∧ r.value = located p.conclusions[i] X := by
  have hsplit : testStars p choices atoms =
      (testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar) ++
        p.cuts.map cutStar := rfl
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hf : testUnion p choices atoms Ψ j = (testStars p choices atoms)[j / 2]? :=
      RawConstellation.disjointUnion_of_even _ _ hj
    by_cases h1 : j / 2 < (testPrefix p choices atoms).length
    · exfalso
      obtain ⟨st, hst⟩ : ∃ st, (testPrefix p choices atoms)[j / 2]? = some st :=
        ⟨_, List.getElem?_eq_getElem h1⟩
      have hL : (testStars p choices atoms)[j / 2]? = some st := by
        rw [hsplit, List.getElem?_append_left (by rw [List.length_append]; omega),
          List.getElem?_append_left h1]
        exact hst
      obtain ⟨k, hk, -⟩ := r.value_of_found (hf.trans hL)
      obtain ⟨k', b, u, hu⟩ := testPrefix_coloured hatoms st (List.mem_of_getElem? hst) k
      rw [hk, hu] at h
      exact h (hasSelectedColour_colouredWith k' b u)
    · by_cases h2 : j / 2 < (testPrefix p choices atoms).length + p.conclusions.length
      · have hi : j / 2 - (testPrefix p choices atoms).length < p.conclusions.length := by omega
        have hq : (testPrefix p choices atoms).length +
            (j / 2 - (testPrefix p choices atoms).length) = j / 2 := by omega
        have hL := testStars_getElem?_conclusion_withCuts (choices := choices) (atoms := atoms) hi
        rw [hq] at hL
        obtain ⟨k, hk, hkr⟩ := r.value_of_found (hf.trans hL)
        refine ⟨_, hi, by unfold conclusionIndex; omega, ?_⟩
        change r.value = (if k.val = 0 then coloured false (located _ gX) else located _ X) at hk
        by_cases hk0 : k.val = 0
        · rw [hk, ite_eq_left_iff.mpr (fun h' => absurd hk0 h')] at h
          exact absurd (hasSelectedColour_colouredWith .c false _) h
        · rw [hk, ite_eq_right_iff.mpr (fun h' => absurd h' hk0)]
          refine ⟨?_, rfl⟩
          have := k.isLt
          change k.val < 2 at this
          omega
      · exfalso
        by_cases h3 : j / 2 < (testPrefix p choices atoms).length + p.conclusions.length +
            p.cuts.length
        · have hm : j / 2 - ((testPrefix p choices atoms).length + p.conclusions.length) <
              p.cuts.length := by omega
          have hL : (testStars p choices atoms)[j / 2]? = some (cutStar
              p.cuts[j / 2 - ((testPrefix p choices atoms).length + p.conclusions.length)]) := by
            rw [hsplit, List.getElem?_append_right
              (by rw [List.length_append, List.length_map]; omega),
              List.length_append, List.length_map, List.getElem?_map, List.getElem?_eq_getElem hm]
            rfl
          obtain ⟨k, hk, -⟩ := r.value_of_found (hf.trans hL)
          rw [hk] at h
          exact h (cutStar_selected _ k)
        · have hlen : (testStars p choices atoms).length ≤ j / 2 := by
            rw [hsplit, List.length_append, List.length_append, List.length_map, List.length_map]
            omega
          rw [List.getElem?_eq_none hlen] at hf
          have := r.found
          rw [hf] at this
          cases this
  · exfalso
    obtain ⟨k, hk, -⟩ := r.value_of_found (st := ⟨r.count, r.star⟩) r.found
    have hΨj : Ψ (j / 2) = some ⟨r.count, r.star⟩ :=
      (RawConstellation.disjointUnion_of_odd _ _ hj).symm.trans r.found
    obtain ⟨c, π, hc⟩ := testVehicle?_star hΨ hΨj k
    rw [hk, hc] at h
    exact h (hasSelectedColour_colouredWith .t true _)

/-- **The uncoloured rays of a test with cuts beside its vehicle are the conclusions' roots**,
in order, below any even bound past the test's stars: the cut stars' rays are coloured. -/
theorem union_rootRays_withCuts {choices : List Bool} {atoms : List (RawStar signature)}
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) {Ψ : RawConstellation signature}
    (hΨ : p.testVehicle? = some Ψ) {K : Nat} (hK : (testStars p choices atoms).length ≤ K) :
    ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ).rootRays (2 * K) =
      conclusionRoots p := by
  have hΨc : ∀ i, Ψ.uncolouredRaysAt i = [] := by
    intro i
    unfold RawConstellation.uncolouredRaysAt
    cases hi : Ψ i with
    | none => rfl
    | some st =>
        apply filter_starRays_eq_nil
        intro k
        obtain ⟨c, π, hc⟩ := testVehicle?_star hΨ hi k
        rw [hc]
        rfl
  have hsplit : testStars p choices atoms =
      (testPrefix p choices atoms ++ p.conclusions.map conclusionTestStar) ++
        p.cuts.map cutStar := rfl
  rw [rootRays_disjointUnion_of_coloured hΨc, rootRays_ofList, List.take_of_length_le hK,
    hsplit, List.flatMap_append, List.flatMap_append]
  have hpre : (testPrefix p choices atoms).flatMap
      (fun s => (starRays s.1 s.2).filter fun t => !t.hasColour) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro st hst
    apply filter_starRays_eq_nil
    intro k
    obtain ⟨k', b, u, hu⟩ := testPrefix_coloured hatoms st hst k
    rw [hu]
    rfl
  have hcuts : (p.cuts.map cutStar).flatMap
      (fun s => (starRays s.1 s.2).filter fun t => !t.hasColour) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro st hst
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hst
    exact filter_starRays_eq_nil (cutStar_hasColour e)
  rw [hpre, hcuts, List.nil_append, List.append_nil, List.flatMap_map]
  unfold conclusionRoots
  induction p.conclusions with
  | nil => rfl
  | cons w ws ih =>
      rw [List.flatMap_cons, ih, List.map_cons]
      have hw : (starRays (conclusionTestStar w).1 (conclusionTestStar w).2).filter
          (fun t => !t.hasColour) = [located w X] := by
        change [coloured false (located w gX), located w X].filter (fun t => !t.hasColour) = _
        rw [List.filter_cons, List.filter_cons, List.filter_nil,
          PlainTerm.hasColour_eq_false (plainTerm_located w plainTerm_X)]
        rfl
      rw [hw]
      rfl

/-- **`Roots` of a test with cuts beside its vehicle is the star of the conclusions' roots**,
below any bound of its support. -/
theorem union_roots_withCuts {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) {N : Nat}
    (hN : (Φ.disjointUnion Ψ).SupportBelow N) : (Φ.disjointUnion Ψ).roots N = rootsStar p := by
  obtain ⟨-, atoms, hatoms, hΦL⟩ := test?_stars hΦ
  obtain ⟨M, -, hΨM⟩ := testVehicle?_stars hΨ
  have hΦL' : Φ = RawConstellation.ofList (testStars p choices atoms) := hΦL
  subst hΦL'
  have hK := union_supportBelow (L := testStars p choices atoms) (M := M)
  rw [← hΨM] at hK
  rw [RawConstellation.roots_eq_of_supportBelow hN hK]
  unfold RawConstellation.roots
  rw [union_rootRays_withCuts hatoms hΨ (by omega)]
  rfl

/-- **`Roots` of a test beside its vehicle is the star of the conclusions' roots**, below any
bound of its support. -/
theorem union_roots (_hcut : p.cuts = []) {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) {N : Nat}
    (hN : (Φ.disjointUnion Ψ).SupportBelow N) : (Φ.disjointUnion Ψ).roots N = rootsStar p :=
  union_roots_withCuts hΦ hΨ hN

variable (hN : (testUnion p choices atoms Ψ).SupportBelow N)
  (hup : (testUnion p choices atoms Ψ).UniquePartners selectCT)
  (ho : (testUnion p choices atoms Ψ o).isSome)

/-- **The `i`-th conclusion's root is a free port** of the diagram of a component that contains
its star, cuts allowed. -/
theorem rootPort_free_withCuts {i : Nat} (hi : i < p.conclusions.length)
    (hm : conclusionIndex p choices atoms i ∈
      (testUnion p choices atoms Ψ).component selectCT N o) :
    FreePort (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho))
      ⟨(testUnion p choices atoms Ψ).componentVertex N o hm, 1⟩ :=
  ((testUnion p choices atoms Ψ).componentDiagram_freePort_iff hN hup ho
    ⟨(testUnion p choices atoms Ψ).componentVertex N o hm, 1⟩
    ((rootRayWithCuts hi).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm))) rfl).mpr
    fun h => PlainTerm.not_hasSelectedColour (plainTerm_located p.conclusions[i] plainTerm_X) h

/-- **Every free port of a component's diagram is a conclusion's root**, cuts allowed. -/
theorem freePort_root_withCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ)
    (q : {q : RayPort
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.graph //
      FreePort (presentedDiagramOver
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)) q}) :
    ∃ (i : Nat) (hi : i < p.conclusions.length),
      ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.map.vertex
        q.val.vertex = conclusionIndex p choices atoms i ∧
      q.val.position = 1 ∧
      (presentedDiagramOver
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue q =
        located p.conclusions[i] X := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver
    ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).rawRayAtAvailablePort
      q.val q.property.1
  have hsel := ((testUnion p choices atoms Ψ).componentDiagram_freePort_iff hN hup ho q.val r hr).mp
    q.property
  obtain ⟨i, hi, hj, hidx, hval⟩ := union_unselected_withCuts hatoms hΨ r hsel
  exact ⟨i, hi, hj, hr ▸ hidx,
    ((presentedDiagramOver
      ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue_eq
        q r hr).trans hval⟩

theorem lt_of_conclusionRoots {i : Fin (conclusionRoots p).length} :
    i.val < p.conclusions.length := by
  have h : (conclusionRoots p).length = p.conclusions.length := List.length_map _
  have := i.isLt
  omega

/-- **When a component contains every conclusion's star, its free ports are the conclusions'
roots, one for each conclusion**, cuts allowed. -/
noncomputable def rootPortsWithCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o) :
    IndexBijection (Fin (conclusionRoots p).length)
      {q : RayPort
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.graph //
        FreePort (presentedDiagramOver
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)) q} where
  forward i := ⟨⟨(testUnion p choices atoms Ψ).componentVertex N o
    (hall i.val lt_of_conclusionRoots), 1⟩,
      rootPort_free_withCuts hN hup ho lt_of_conclusionRoots _⟩
  backward q := ⟨((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex q.val.vertex / 2 - (testPrefix p choices atoms).length, by
    obtain ⟨i, hi, hj, -, -⟩ := freePort_root_withCuts hN hup ho hatoms hΨ q
    rw [hj]
    have h : (conclusionRoots p).length = p.conclusions.length := List.length_map _
    unfold conclusionIndex
    omega⟩
  leftInv i := by
    apply Fin.ext
    have hl : ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.map.vertex
        ((testUnion p choices atoms Ψ).componentVertex N o (hall i.val lt_of_conclusionRoots)) =
          conclusionIndex p choices atoms i.val :=
      (testUnion p choices atoms Ψ).componentVertex_label (hall i.val lt_of_conclusionRoots)
    show ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.map.vertex
        ((testUnion p choices atoms Ψ).componentVertex N o (hall i.val lt_of_conclusionRoots)) / 2 -
      (testPrefix p choices atoms).length = i.val
    rw [hl]
    unfold conclusionIndex
    omega
  rightInv q := by
    obtain ⟨i, hi, hj, hpos, -⟩ := freePort_root_withCuts hN hup ho hatoms hΨ q
    obtain ⟨⟨w, k⟩, hq⟩ := q
    change ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex w = conclusionIndex p choices atoms i at hj
    change k = 1 at hpos
    subst hpos
    apply Subtype.ext
    show (⟨(testUnion p choices atoms Ψ).componentVertex N o _, 1⟩ : RayPort _) = ⟨w, 1⟩
    congr 1
    apply (testUnion p choices atoms Ψ).component_vertex_inj
    have hl := (testUnion p choices atoms Ψ).componentVertex_label
      (hall (((testUnion p choices atoms Ψ).componentDiagram N o hN hup
        ho).presentation.map.vertex w / 2 - (testPrefix p choices atoms).length) (by
          rw [hj]
          unfold conclusionIndex
          omega))
    refine hl.trans ?_
    show _ = ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex w
    rw [hj]
    unfold conclusionIndex
    omega

/-- **The free ray of `rootPortsWithCuts` at `i` is the `i`-th conclusion's root.** -/
theorem freeRayValue_rootPorts_withCuts (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms)
    (hΨ : p.testVehicle? = some Ψ)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o)
    (i : Fin (conclusionRoots p).length) :
    (presentedDiagramOver
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue
          ((rootPortsWithCuts hN hup ho hatoms hΨ hall).forward i) =
      (conclusionRoots p).get i := by
  refine ((presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
    ho)).freeRayValue_eq ((rootPortsWithCuts hN hup ho hatoms hΨ hall).forward i)
      ((rootRayWithCuts lt_of_conclusionRoots).relabel (congrArg (testUnion p choices atoms Ψ)
        ((testUnion p choices atoms Ψ).componentVertex_label (hall i.val lt_of_conclusionRoots))))
      rfl).trans ?_
  show located (p.conclusions[i.val]'lt_of_conclusionRoots) X = (conclusionRoots p).get i
  rw [List.get_eq_getElem]
  simp only [conclusionRoots, List.getElem_map]

end Ports

/-! ## Occurrences and tree components -/

section Occurrences

variable {choices : List Bool} {Φ Ψ : RawConstellation signature}

/-- The `i`-th conclusion's star, as an occurrence of the union. -/
def conclusionOcc (_hcut : p.cuts = []) {choices : List Bool} {atoms : List (RawStar signature)}
    {Ψ : RawConstellation signature} {i : Nat} (hi : i < p.conclusions.length) :
    (testUnion p choices atoms Ψ).Occurrence :=
  conclusionOccWithCuts hi

/-- **When the union's dependency graph is acyclic, every component is a tree.** -/
theorem test_vehicle_treeComponent (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT)
    (N : Nat) (o : (Φ.disjointUnion Ψ).Occurrence) :
    (Φ.disjointUnion Ψ).TreeComponent selectCT N o.val :=
  hacyc.treeComponent N o.val

end Occurrences

end ProofStructure

end TranscendentalSyntax.MLL
