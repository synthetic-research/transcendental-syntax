import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.ExecutionMatching
import TranscendentalSyntax.LinearAssociativity

/-!
# Classes along paths of links: joint solvability decides them

`ExecutionMatching` takes an assignment of terms solving the links (`LinksSolvedBy`) as data. This
module relates such assignments to the correct saturated classes of the library's ray-injective
execution, for constellations whose rays have the one variable `0` (`OneVariable`) and whose rays
have at most one partner each (`AtMostOnePartner`). The links need not be renamings: a link is a
pair of dual rays, so its two terms unify on their own (*pairwise unifiable*), but the links of a
path may still have no joint solution (*jointly inconsistent*).

- **Paths of links** (`LinkPath`, `LinkPath.Solvable`): a sequence of stars `j₀ … j_n` whose
  `k`-th link joins a ray of `j_k` to a dual ray of `j_{k+1}`. `Solvable` asks for one term at each
  position of the path solving all its links at once, the path-local form of
  `RawConstellation.LinksSolvedBy`. An assignment on the stars solving the links solves every path
  (`LinkPath.solvable_of_linksSolvedBy`).
- **Negative lemma** (`LinkPath.solvable_of_class`, `LinkPath.no_class`,
  `LinkPath.not_singleClass`). With one variable per ray, at most one partner per ray, and the
  path's first star reached from every star, every correct saturated diagram solves the path. So a
  jointly inconsistent path leaves no correct saturated class at all. **No tree hypothesis**: the
  only connectivity asked is that the first star of the path is reached from every star, and the
  dependency graph may have cycles. The proof follows links through saturation
  (`PresentedDiagram.step_of_link`, `PresentedDiagram.exists_vertex_of_reach`) and reads the
  diagram's solution at the variable `0`.
- **Positive lemma** (`singleClass_of_solvedTree`). An acyclic, connected constellation with at
  most one partner per ray and one variable, **and** an assignment solving its links, has exactly
  one correct saturated class. The assignment is a hypothesis: **a tree does not give one class**.
  `MatchingExamples.mismatch_no_class` is a tree, with one variable, one partner per linked ray
  and every link a matching, that has no correct saturated class, because its links are jointly
  inconsistent. It rests on classes being components
  (`RawConstellation.AtMostOnePartner.classes_components_of_diagramsCorrect`), the argument of
  `RawConstellation.AtMostOnePartner.classes_components` with any hypothesis making the diagrams
  of the colour-erased constellation correct in place of renaming links; here that hypothesis is
  one variable and a solving assignment (`RawConstellation.LinksSolvedBy.diagramsCorrect`).
- **One substitution per star** (`RawConstellation.LinksSolvedBySubstitutions`). In place of one
  variable per ray and one term per star, each star gets its own substitution, which keeps the
  sharing of variables between the rays of a star and allows several variables. A family solving
  every link makes every diagram correct with no condition on the variables
  (`RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect`); a solving assignment is a
  constant family (`RawConstellation.LinksSolvedBy.linksSolvedBySubstitutions`). With it, classes
  are components and one class is one component
  (`RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions`,
  `RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`), a solved tree
  is one class (`singleClass_of_solvedTreeBySubstitutions`), one class has no cycle
  (`RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions`),
  and with no cycle the classes are finitely many
  (`RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions`). All go through
  the `…_of_diagramsCorrect` forms. The negative lemma still asks for one variable per ray: it
  reads a diagram's solution at the variable `0`.
- **No link at all** (`RawConstellation.linearConstellations_of_noLink`,
  `RawConstellation.singleClass_iff_of_noLink`): when no two rays are dual, a constellation of
  bounded support is linear, and its classes are its stars, so it has exactly one class exactly
  when it has exactly one star.
- **Acyclicity from a rank** (`DependencyAcyclic.of_rank`): with at most one partner, a rank of
  the stars that every link changes by one, with the links of each star towards lower ranks
  leaving from one position (one parent position), rules out cycles. Stars may branch towards
  higher ranks, so the links of a rooted tree ranked by depth qualify. The grading criterion
  (`DependencyAcyclic.of_grading`), which also asks one position towards higher grades, is the
  case of paths and follows from it. With one substitution per star solving the links and a root
  reaching every star, a ranked tree is exactly one class (`singleClass_of_solvedRankedTree`, a
  corollary of `singleClass_of_solvedTreeBySubstitutions`).
- **Reach and local solutions.** A set of stars closed under links contains every star its members
  reach (`RawConstellation.LinkReach.of_linkClosed`). Conversely to `diagramsCorrect`, a correct
  saturated diagram gives, at **one of its vertices** over a star reached from every star, one
  substitution solving each link of that star against some substitution of the partner
  (`RayInjectiveCorrectSaturatedDiagram.exists_vertexSubstitution_solving_links`). It is local to
  that vertex: a diagram may have several vertices over one star, instantiated differently, and
  the lemma does not give a family solving the links, one substitution per star.
- **One class and a tree give the family**
  (`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`), the
  converse of `singleClass_of_solvedTreeBySubstitutions`: with bounded support, at most one partner
  per ray, no cycle and every star reaching every star, exactly one correct saturated class gives
  one substitution per star solving every link. The class's diagram has exactly one vertex over
  each star, and its solution, scopes forgotten, is the family. With such a family given, exactly
  one class makes every star reach every star
  (`RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions`).
- **Reach and bridges.** Reach is monotone in the links (`RawConstellation.LinkReach.mono_linked`)
  and follows a map of stars that keeps links (`RawConstellation.LinkReach.lift`). A link of an
  acyclic constellation is a bridge (`DependencyAcyclic.not_linkReach_of_omitted_link`): if the
  links of `Φ` are links of an acyclic `Ψ` at the same references, and none is a given link of `Ψ`
  between two different stars, the first star does not reach the second in `Φ`, since a
  non-backtracking walk avoiding the link (`DependencyWalkWithin`), closed by it, would be a cycle
  of `Ψ`.
- **Solving the links along an orientation**
  (`RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`): a sufficient condition for
  the family that the solved-tree lemmas take as a hypothesis. Mark some ray references as inputs,
  so that every link joins an input to an output, a reference that is not an input, and say which
  values are admissible at each reference. If an admissible value at an output is admissible at the
  input it is linked to, and every star is free at its inputs (`RawConstellation.FreeAtInputs`:
  whatever admissible values its linked inputs receive, one substitution of the star sends each of
  them to its value and gives its linked outputs admissible values), then on an acyclic
  constellation with bounded support and at most one partner per ray, one substitution per star
  solves every link. The orientation has no directed cycle (`RawConstellation.not_feeds_upstream`),
  so the substitutions are chosen star by star, by well-founded recursion on the number of stars
  upstream of each star (`RawConstellation.Upstream`), each against the values its inputs receive
  from substitutions chosen before.

Scope: general facts about the correct saturated diagrams of the library's ray-injective execution,
counting classes, for any signature and selection; no MGU hypothesis. They are not tied to any MLL
semantics or universe of behaviours. They arose in the C3 (V0) experiment of #58, where they are
the class interface for links that unify without being renamings; the star-scoped forms and the
grading criterion arose in its objective-universe experiment, the rank criterion, the closure
under reach, the local solutions and connectivity from one class in its tree experiment, the
solving along an orientation in its sequent-soundness experiment, and the family from one class,
the reach lemmas and the bridges in its experiment on one generic connective step. New
implementation mathematics: the sources do not state them.
Not here: the solving along an orientation does not find the inputs or the admissible values, and,
for given ones, freedom is sufficient, not necessary (`MatchingExamples`, `Calibration`: the links
of the cut-star path are solved, and every star is free when the values pass from left to right,
but the middle star is not free when both links go into it).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {B : Bool → Nat → Prop}

/-! ## Classes are components, given correct diagrams -/

section Components

variable {Φ : RawConstellation σ} {N : Nat}

/-- **Classes are components, with at most one partner and correct diagrams**: under bounded
support, at most one partner, no cycle, and every diagram of the colour-erased constellation
(`RawConstellation.eraseUnlinked`) correct, a map from the star occurrences onto the correct
saturated classes identifies exactly the stars that reach each other. -/
theorem RawConstellation.AtMostOnePartner.classes_components_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hcorr : (Φ.eraseUnlinked B).DiagramsCorrect B) (hacyc : DependencyAcyclic Φ B) :
    ∃ f : Φ.Occurrence → RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      (∀ d, ∃ o, f o = d) ∧ ∀ o o', f o = f o' ↔ Φ.LinkReach B o.val o'.val := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  have hp := hc.linkPattern
  let E := Φ.eraseUnlinked B
  have hNE : E.SupportBelow N := hN.eraseUnlinked
  have hup : E.UniquePartners B := hone.uniquePartners_eraseUnlinked
  have hacE : DependencyAcyclic E B := DependencyAcyclic.of_linkPattern hp.symm hacyc
  have htree : ∀ o : E.Occurrence, E.TreeComponent B N o.val := fun o => hacE.treeComponent N o.val
  let bij := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
  let toE : Φ.Occurrence → E.Occurrence := fun o =>
    ⟨o.val, RawConstellation.occurs_of_shape hc.shape o.property⟩
  refine ⟨fun o => bij.backward (E.componentClassOf hNE hup hcorr (toE o)), fun d => ?_,
    fun o o' => ?_⟩
  · obtain ⟨o, ho⟩ := E.exists_eq_componentClassOf hNE hup hcorr htree (bij.forward d)
    refine ⟨⟨o.val, RawConstellation.occurs_of_shape hc.symm.shape o.property⟩, ?_⟩
    show bij.backward _ = d
    have : toE ⟨o.val, RawConstellation.occurs_of_shape hc.symm.shape o.property⟩ = o := rfl
    rw [this, ← ho, bij.leftInv]
  · constructor
    · intro h
      have h' := congrArg bij.forward h
      rw [bij.rightInv, bij.rightInv, E.componentClassOf_eq_iff hNE hup hcorr htree] at h'
      exact h'.of_linkPattern hp.symm
    · intro h
      show bij.backward _ = bij.backward _
      rw [(E.componentClassOf_eq_iff hNE hup hcorr htree (toE o) (toE o')).mpr
        (h.of_linkPattern hp)]

/-- **One class exactly when one component**, with at most one partner, no cycle, and every
diagram of the colour-erased constellation correct: a star, and every two stars reach each
other. -/
theorem RawConstellation.AtMostOnePartner.singleClass_iff_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hcorr : (Φ.eraseUnlinked B).DiagramsCorrect B) (hacyc : DependencyAcyclic Φ B) :
    Φ.SingleClass B ↔
      Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val := by
  obtain ⟨f, hsurj, hiff⟩ := hone.classes_components_of_diagramsCorrect hN hcorr hacyc
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨o, -⟩ := hsurj d
    exact ⟨⟨o⟩, fun o o' => (hiff o o').mp ((hd _).trans (hd _).symm)⟩
  · rintro ⟨⟨o⟩, h⟩
    exact ⟨f o, fun d => by
      obtain ⟨o', rfl⟩ := hsurj d
      exact (hiff o' o).mpr (h o' o)⟩

/-- **Colour erasure keeps one variable per ray.** -/
theorem RawConstellation.OneVariable.eraseUnlinked (hU : Φ.OneVariable) :
    (Φ.eraseUnlinked B).OneVariable := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i r
  rw [RawConstellation.eraseUnlinked_value (r.across hc.symm.shape) r rfl]
  obtain ⟨h0, hx⟩ := hU (r.across hc.symm.shape)
  unfold RawConstellation.eraseIfUnlinked
  split
  · exact ⟨h0, hx⟩
  · exact ⟨h0.underlying, fun x h => hx x h.of_underlying⟩

/-- **Colour erasure keeps an assignment solving the links.** -/
theorem RawConstellation.LinksSolvedBy.eraseUnlinked {κ : Nat → Term σ}
    (h : Φ.LinksSolvedBy B κ) : (Φ.eraseUnlinked B).LinksSolvedBy B κ := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i j s s' hd
  have h' := h (s.across hc.symm.shape) (s'.across hc.symm.shape)
    ((hc.dual_iff _ _ s s' rfl rfl).mpr hd)
  rw [RawConstellation.eraseUnlinked_value (s.across hc.symm.shape) s rfl,
    RawConstellation.eraseUnlinked_value (s'.across hc.symm.shape) s' rfl,
    RawConstellation.underlying_eraseIfUnlinked, RawConstellation.underlying_eraseIfUnlinked]
  exact h'

/-- **One variable and an assignment solving the links make every diagram correct**
(`DiagramOver.correct2022_of_linksSolvedBy`, for every diagram of the constellation). -/
theorem RawConstellation.LinksSolvedBy.diagramsCorrect {κ : Nat → Term σ}
    (h : Φ.LinksSolvedBy B κ) (hU : Φ.OneVariable) : Φ.DiagramsCorrect B :=
  fun δ => DiagramOver.correct2022_of_linksSolvedBy _ hU
    (RawConstellation.LinksSolvedBy.diagram (δ := presentedDiagramOver δ) h)

/-- **Positive lemma: a solved tree is exactly one class.** If the dependency graph is acyclic,
every ray has at most one partner, there is a star and every two stars reach each other (a tree),
every ray has the one variable `0`, and an assignment `κ` on the stars solves every link
(`RawConstellation.LinksSolvedBy`), then `Φ` has exactly one correct saturated class.

The solving assignment is a hypothesis, not a consequence of the tree: a tree with one variable
and one partner per ray can have no class at all (`MatchingExamples.mismatch_no_class`). -/
theorem singleClass_of_solvedTree (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (hacyc : DependencyAcyclic Φ B)
    (hne : Nonempty Φ.Occurrence) (hconn : ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val)
    (hU : Φ.OneVariable) {κ : Nat → Term σ} (hκ : Φ.LinksSolvedBy B κ) : Φ.SingleClass B :=
  (hone.singleClass_iff_of_diagramsCorrect hN
    (RawConstellation.LinksSolvedBy.diagramsCorrect hκ.eraseUnlinked hU.eraseUnlinked)
    hacyc).mpr ⟨hne, hconn⟩

/-! ## One substitution per star

`RawConstellation.LinksSolvedBy` puts one term `κ i` for every variable of the star `i`, which
asks for one variable per ray (`OneVariable`) before it makes diagrams correct. Here each star gets
its own substitution `κ i : Nat → Term σ`, so the rays of a star may have several variables and
share them. The class results above then hold with that substitution family in place of one
variable and an assignment. General facts about the correct saturated diagrams of the library's
ray-injective execution, counting classes, for any signature and selection; no MGU hypothesis. They
arose in the C3 (V0) experiment of #58 and are not tied to any MLL semantics. -/

/-- **The links of `Φ` for `B` are solved by one substitution per star**: substituting `κ i` in
the rays of each star `i` gives any two rays dual for `B` one colour-erased term. Unlike
`RawConstellation.LinksSolvedBy`, a star's substitution may treat its variables differently, and it
keeps the sharing of variables between the rays of the star. -/
def RawConstellation.LinksSolvedBySubstitutions (Φ : RawConstellation σ)
    (B : Bool → Nat → Prop) (κ : Nat → Nat → Term σ) : Prop :=
  ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j), Dual B s.value s'.value →
    Term.subst (κ i) (Term.underlying s.value) = Term.subst (κ j) (Term.underlying s'.value)

/-- **An assignment of one term per star is a family of substitutions**, each constant. -/
theorem RawConstellation.LinksSolvedBy.linksSolvedBySubstitutions {κ : Nat → Term σ}
    (h : Φ.LinksSolvedBy B κ) : Φ.LinksSolvedBySubstitutions B fun i _ => κ i :=
  fun s s' hd => h s s' hd

/-- **A substitution of a term, read at one scope**: substituting, at the scope `v`, the scoped
form at `o` of `θ v` gives the scoped form at `o` of `t` with `θ v` substituted. -/
theorem ScopedTerm.subst_fromTerm_fromTerm {V : Type} (θ : V → Nat → Term σ) (o v : V)
    (t : Term σ) :
    ScopedTerm.subst (fun w x => ScopedTerm.fromTerm o (θ w x)) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm o (Term.subst (θ v) t) := by
  induction t with
  | var y => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst _ (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm o (Term.subst (θ v) (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **Colour erasure keeps a family of substitutions solving the links.** -/
theorem RawConstellation.LinksSolvedBySubstitutions.eraseUnlinked {κ : Nat → Nat → Term σ}
    (h : Φ.LinksSolvedBySubstitutions B κ) :
    (Φ.eraseUnlinked B).LinksSolvedBySubstitutions B κ := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i j s s' hd
  have h' := h (s.across hc.symm.shape) (s'.across hc.symm.shape)
    ((hc.dual_iff _ _ s s' rfl rfl).mpr hd)
  rw [RawConstellation.eraseUnlinked_value (s.across hc.symm.shape) s rfl,
    RawConstellation.eraseUnlinked_value (s'.across hc.symm.shape) s' rfl,
    RawConstellation.underlying_eraseIfUnlinked, RawConstellation.underlying_eraseIfUnlinked]
  exact h'

/-- **One substitution per star solving the links makes every diagram correct**, with no
condition on the variables of the rays: each vertex takes its star's substitution, all read at one
scope. -/
theorem RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect {κ : Nat → Nat → Term σ}
    (h : Φ.LinksSolvedBySubstitutions B κ) : Φ.DiagramsCorrect B := fun δ => by
  let δ' := presentedDiagramOver δ
  refine ⟨fun w x => ScopedTerm.fromTerm ⟨0, δ'.diagram.connected.1⟩
    (κ (δ'.diagram.presentation.map.vertex w) x), fun e => ?_⟩
  change ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.source e) _) =
    ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.target e) _)
  rw [ScopedTerm.subst_fromTerm_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w)),
    ScopedTerm.subst_fromTerm_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w))]
  congr 1
  rw [← δ'.diagram.presentation.map.preservesSource e,
    ← δ'.diagram.presentation.map.preservesTarget e]
  exact h _ _ (δ'.diagram.presentation.map.edge e).dual

/-- **Classes are components, with one substitution per star**: under bounded support, at most one
partner, no cycle, and a family of star substitutions solving the links, a map from the star
occurrences onto the correct saturated classes identifies exactly the stars that reach each other
(`RawConstellation.AtMostOnePartner.classes_components_of_diagramsCorrect`). -/
theorem RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) {κ : Nat → Nat → Term σ}
    (hκ : Φ.LinksSolvedBySubstitutions B κ) (hacyc : DependencyAcyclic Φ B) :
    ∃ f : Φ.Occurrence → RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      (∀ d, ∃ o, f o = d) ∧ ∀ o o', f o = f o' ↔ Φ.LinkReach B o.val o'.val :=
  hone.classes_components_of_diagramsCorrect hN
    (RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect hκ.eraseUnlinked) hacyc

/-- **One class exactly when one component, with one substitution per star**: under bounded
support, at most one partner, no cycle, and a family of star substitutions solving the links, `Φ`
has exactly one correct saturated class when it has a star and every two stars reach each other
(`RawConstellation.AtMostOnePartner.singleClass_iff_of_diagramsCorrect`). -/
theorem RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) {κ : Nat → Nat → Term σ}
    (hκ : Φ.LinksSolvedBySubstitutions B κ) (hacyc : DependencyAcyclic Φ B) :
    Φ.SingleClass B ↔
      Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val :=
  hone.singleClass_iff_of_diagramsCorrect hN
    (RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect hκ.eraseUnlinked) hacyc

/-- **Positive lemma, with one substitution per star: a solved tree is exactly one class.** If
the dependency graph is acyclic, every ray has at most one partner, there is a star and every two
stars reach each other (a tree), and a family `κ` of star substitutions solves every link
(`RawConstellation.LinksSolvedBySubstitutions`), then `Φ` has exactly one correct saturated class.
No condition on the variables of the rays: this extends `singleClass_of_solvedTree`, whose one
variable and one term per star give a constant family
(`RawConstellation.LinksSolvedBy.linksSolvedBySubstitutions`). The family is a hypothesis, not a
consequence of the tree (`MatchingExamples.mismatch_no_class`). -/
theorem singleClass_of_solvedTreeBySubstitutions (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (hacyc : DependencyAcyclic Φ B)
    (hne : Nonempty Φ.Occurrence) (hconn : ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val)
    {κ : Nat → Nat → Term σ} (hκ : Φ.LinksSolvedBySubstitutions B κ) : Φ.SingleClass B :=
  (hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hacyc).mpr ⟨hne, hconn⟩

/-- **One class gives no cycle, with at most one partner and correct diagrams**: under bounded
support, at most one partner and every diagram of the colour-erased constellation correct, a
constellation with exactly one correct saturated class has an acyclic dependency graph
(`RawConstellation.dependencyAcyclic_of_singleClass_of_diagramsCorrect`, transported along colour
erasure). -/
theorem RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hcorr : (Φ.eraseUnlinked B).DiagramsCorrect B) (h : Φ.SingleClass B) :
    DependencyAcyclic Φ B := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  let bij := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
  obtain ⟨d, hd⟩ := h
  have hE : (Φ.eraseUnlinked B).SingleClass B :=
    ⟨bij.forward d, fun d' => by rw [← bij.rightInv d', hd (bij.backward d')]⟩
  exact DependencyAcyclic.of_linkPattern hc.linkPattern
    ((Φ.eraseUnlinked B).dependencyAcyclic_of_singleClass_of_diagramsCorrect hN.eraseUnlinked
      hone.uniquePartners_eraseUnlinked hcorr hE)

/-- **One class gives no cycle, with one substitution per star**: under bounded support, at most
one partner and a family of star substitutions solving the links, exactly one correct saturated
class makes the dependency graph acyclic. -/
theorem RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) {κ : Nat → Nat → Term σ}
    (hκ : Φ.LinksSolvedBySubstitutions B κ) (h : Φ.SingleClass B) : DependencyAcyclic Φ B :=
  hone.dependencyAcyclic_of_singleClass_of_diagramsCorrect hN
    (RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect hκ.eraseUnlinked) h

/-- **Finitely many classes, with one substitution per star**: under bounded support, at most one
partner, no cycle, and a family of star substitutions solving the links, `Φ` has finitely many
correct saturated classes, each the class of a star below the bound
(`RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions`). -/
theorem RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) {κ : Nat → Nat → Term σ}
    (hκ : Φ.LinksSolvedBySubstitutions B κ) (hacyc : DependencyAcyclic Φ B) :
    Φ.FiniteClasses B := by
  obtain ⟨f, hsurj, -⟩ := hone.classes_components_of_linksSolvedBySubstitutions hN hκ hacyc
  classical
  refine ⟨(List.range N).filterMap fun i => if hi : (Φ i).isSome then some (f ⟨i, hi⟩) else none,
    fun d => ?_⟩
  obtain ⟨o, rfl⟩ := hsurj d
  rw [List.mem_filterMap]
  exact ⟨o.val, List.mem_range.mpr (hN o.val o.property), by simp [o.property]⟩

section NoLink

variable (hnd : ∀ (a b : Nat × Nat) (x y : Term σ), Φ.rayRef a.1 a.2 = some x →
  Φ.rayRef b.1 b.2 = some y → ¬ Dual B x y)
include hnd

private theorem not_dual_of_noLink {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j) :
    ¬ Dual B r.value s.value :=
  hnd (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq

private theorem dependencyAcyclic_of_noLink : DependencyAcyclic Φ B := fun d _ _ _ => by
  obtain ⟨x, y, hx, hy, hd⟩ := d.linkedRefs
  exact hnd _ _ _ _ hx hy hd

/-- **With no link, a constellation of bounded support is linear**: no ray has a partner, and the
substitution of each variable by itself solves the absent links, so its classes are finitely many
(`RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions`). -/
theorem RawConstellation.linearConstellations_of_noLink (hN : Φ.SupportBelow N) :
    LinearConstellations B Φ := by
  have hone : Φ.AtMostOnePartner B := fun r s _ hd _ => absurd hd (not_dual_of_noLink hnd r s)
  have hκ : Φ.LinksSolvedBySubstitutions B fun _ => Term.var :=
    fun r s hd => absurd hd (not_dual_of_noLink hnd r s)
  exact ⟨⟨N, hN⟩, hone,
    hone.finiteClasses_of_linksSolvedBySubstitutions hN hκ (dependencyAcyclic_of_noLink hnd)⟩

/-- **With no link, the classes are the stars**: a constellation of bounded support with no two
rays dual has exactly one correct saturated class exactly when it has exactly one star
(`RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`, where no star
reaches another). -/
theorem RawConstellation.singleClass_iff_of_noLink (hN : Φ.SupportBelow N) :
    Φ.SingleClass B ↔ Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, o.val = o'.val := by
  have hone : Φ.AtMostOnePartner B := fun r s _ hd _ => absurd hd (not_dual_of_noLink hnd r s)
  have hκ : Φ.LinksSolvedBySubstitutions B fun _ => Term.var :=
    fun r s hd => absurd hd (not_dual_of_noLink hnd r s)
  rw [hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ (dependencyAcyclic_of_noLink hnd)]
  have hr : ∀ {o o' : Nat}, Φ.LinkReach B o o' → o = o' := fun h => by
    induction h with
    | refl => rfl
    | tail _ hl _ => obtain ⟨r, s, hd⟩ := hl; exact absurd hd (not_dual_of_noLink hnd r s)
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, fun o o' => hr (h o o')⟩,
    fun ⟨hne, h⟩ => ⟨hne, fun o o' => by rw [h o o']; exact .refl⟩⟩

end NoLink

end Components

/-! ## Acyclicity from a grading

A grading `ρ` of the stars such that every link changes the grade by one, and each star has at
most one linked position towards lower grades and at most one towards higher grades. With at most
one partner, a non-backtracking walk is then monotone in the grade, so it never closes. General,
for any constellation and selection; it arose in #58's C3 (V0) experiment for paths of stars with
any number of rays. -/

section Grading

variable {Φ : RawConstellation σ}

theorem RawConstellation.LinkedRefs.symm {a b : Nat × Nat} (h : Φ.LinkedRefs B a b) :
    Φ.LinkedRefs B b a :=
  let ⟨v, w, hv, hw, hd⟩ := h; ⟨w, v, hw, hv, hd.symm⟩

/-- A link from the star `i` to a star of lower rank `ρ`. -/
private def RankDownStep (ρ : Nat → Nat) (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (i j : Nat) : Prop :=
  ∃ p q, Φ.LinkedRefs B (i, p) (j, q) ∧ ρ j < ρ i

/-- Reaching a star by links towards lower ranks: an ancestor of the star, or the star itself. -/
private inductive RankDescent (ρ : Nat → Nat) (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    Nat → Nat → Prop
  | refl (i : Nat) : RankDescent ρ Φ B i i
  | step {i j k : Nat} : RankDownStep ρ Φ B i j → RankDescent ρ Φ B j k → RankDescent ρ Φ B i k

private theorem RankDescent.le {ρ : Nat → Nat} {i j : Nat} (h : RankDescent ρ Φ B i j) :
    ρ j ≤ ρ i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih => obtain ⟨-, -, -, hl⟩ := hs; omega

private theorem RankDescent.snoc {ρ : Nat → Nat} {i j k : Nat} (h : RankDescent ρ Φ B i j)
    (hs : RankDownStep ρ Φ B j k) : RankDescent ρ Φ B i k := by
  induction h with
  | refl => exact .step hs (.refl _)
  | step h1 _ ih => exact .step h1 (ih hs)

/-- **Acyclicity from a rank: a tree criterion that allows branching.** Let every ray have at most
one partner, and `ρ` rank the stars so that every link joins stars whose ranks differ by one
(`hstep`), and the links of a star towards lower ranks leave from one position (`hdown`): each star
has at most one *parent* position. Then the dependency graph is acyclic. Nothing bounds the links
towards higher ranks, so a star may have any number of children: the links of a rooted tree, ranked
by depth, satisfy both hypotheses. `DependencyAcyclic.of_grading`, which also asks the upward links
of a star to leave from one position, is the case of paths, and follows from this one.

The proof: parents are unique, so a star has at most one ancestor at each rank. A non-backtracking
walk that goes up keeps going up, since turning down would retrace the parent link. A walk that
starts by going down never returns to an ancestor of its start, or to its start: re-entering one
would again retrace a parent link.

A general fact about the dependency graph, for any signature and selection; with
`singleClass_of_solvedRankedTree` it gives one correct saturated class of the library's
ray-injective execution. It arose in #58's C3 (V0) experiment, and is not tied to any MLL
semantics. -/
theorem DependencyAcyclic.of_rank (hone : Φ.AtMostOnePartner B) (ρ : Nat → Nat)
    (hstep : ∀ i p j q, Φ.LinkedRefs B (i, p) (j, q) → ρ j = ρ i + 1 ∨ ρ i = ρ j + 1)
    (hdown : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') →
      Φ.LinkedRefs B (i, q) (k, q') → ρ j < ρ i → ρ k < ρ i → p = q) :
    DependencyAcyclic Φ B := by
  have huniq := RawConstellation.atMostOnePartner_iff_linked.mp hone
  have dart : ∀ t : DependencyDart Φ B,
      Φ.LinkedRefs B (t.tail, t.tailPosition) (t.head, t.headPosition) := fun t => t.linkedRefs
  -- the parent is unique
  have dfun : ∀ {i j j'}, RankDownStep ρ Φ B i j → RankDownStep ρ Φ B i j' → j = j' := by
    rintro i j j' ⟨p, q, h, hl⟩ ⟨p', q', h', hl'⟩
    have e := hdown _ _ _ _ _ _ _ h h' hl hl'
    subst e
    exact congrArg Prod.fst (huniq _ _ _ h h')
  -- the ancestor at a given rank is unique
  have anc : ∀ {i j j'}, RankDescent ρ Φ B i j → RankDescent ρ Φ B i j' → ρ j = ρ j' →
      j = j' := by
    intro i j j' h
    induction h generalizing j' with
    | refl i =>
        intro h' hr
        cases h' with
        | refl => rfl
        | step hs rest => obtain ⟨-, -, -, hl⟩ := hs; have := rest.le; omega
    | step hs rest ih =>
        intro h' hr
        cases h' with
        | refl => obtain ⟨-, -, -, hl⟩ := hs; have := rest.le; omega
        | step hs' rest' =>
            obtain rfl := dfun hs hs'
            exact ih rest' hr
  have dir : ∀ t : DependencyDart Φ B, ρ t.tail < ρ t.head ∨ ρ t.head < ρ t.tail := fun t => by
    rcases hstep _ _ _ _ (dart t) with h | h <;> omega
  have upStep : ∀ t : DependencyDart Φ B, ρ t.tail < ρ t.head →
      RankDownStep ρ Φ B t.head t.tail :=
    fun t h => ⟨_, _, (dart t).symm, h⟩
  have downStep : ∀ t : DependencyDart Φ B, ρ t.head < ρ t.tail →
      RankDownStep ρ Φ B t.tail t.head :=
    fun t h => ⟨_, _, dart t, h⟩
  -- after going up, the next traversal goes up
  have noturn : ∀ t u : DependencyDart Φ B, u.tail = t.head → ¬ t.Reverses u →
      ρ t.tail < ρ t.head → ρ u.tail < ρ u.head := by
    intro t u chain fwd hup
    rcases dir u with h | h
    · exact h
    exfalso
    have lt := dart t
    have lu := dart u
    rw [chain] at lu h
    have hp := hdown _ _ _ _ _ _ _ lu lt.symm h hup
    rw [hp] at lu
    have e := huniq _ _ _ lu lt.symm
    simp only [Prod.mk.injEq] at e
    exact fwd ⟨chain, hp, e.1, e.2⟩
  have upwalk : ∀ t l : DependencyDart Φ B, DependencyWalk t l → ρ t.tail < ρ t.head →
      RankDescent ρ Φ B l.head t.head ∧ ρ l.tail < ρ l.head := by
    intro t l w
    induction w with
    | single t => exact fun h => ⟨.refl _, h⟩
    | @cons t u l chain forward rest ih =>
        intro h
        have hu := noturn t u chain forward h
        obtain ⟨hr, hl⟩ := ih hu
        refine ⟨hr.snoc ?_, hl⟩
        rw [← chain]
        exact upStep u hu
  have main : ∀ t l : DependencyDart Φ B, DependencyWalk t l → ρ t.head < ρ t.tail →
      ¬ RankDescent ρ Φ B l.head t.tail := by
    intro t l w
    induction w with
    | single t => intro h hr; have := hr.le; omega
    | @cons t u l chain forward rest ih =>
        intro h hr
        rcases dir u with hu | hu
        · obtain ⟨hr', -⟩ := upwalk u l rest hu
          have e1 := hstep _ _ _ _ (dart u)
          have e2 := hstep _ _ _ _ (dart t)
          rw [chain] at e1 hu
          have hs : u.head = t.tail := anc hr' hr (by omega)
          have lt := dart t
          have lu := dart u
          rw [chain, hs] at lu
          have hp := hdown _ _ _ _ _ _ _ lu.symm lt (by rw [hs] at hu; omega) h
          rw [hp] at lu
          have e := huniq _ _ _ lt lu.symm
          simp only [Prod.mk.injEq] at e
          exact forward ⟨chain, e.2.symm, hs, hp⟩
        · exact ih hu (by rw [chain]; exact hr.snoc (downStep t h))
  intro t l w hcl
  rcases dir t with h | h
  · obtain ⟨hr, -⟩ := upwalk t l w h
    have := hr.le
    rw [hcl] at this
    omega
  · exact main t l w h (hcl ▸ .refl _)

/-- **Acyclicity from a grading.** Let every ray have at most one partner, and `ρ` grade the stars
so that every link joins stars whose grades differ by one (`hstep`), and the links of a star
towards higher grades leave from one position (`_hup`), as do those towards lower grades
(`hdown`). Then the dependency graph is acyclic: a non-backtracking walk keeps going up, or keeps
going down. Stars may have any number of rays, and unlinked ones are unconstrained.

This is the case of paths of `DependencyAcyclic.of_rank`, which does not need `_hup`: one parent
position per star already rules out cycles, and stars may branch towards higher grades. The
statement is kept as it was in #360. -/
theorem DependencyAcyclic.of_grading (hone : Φ.AtMostOnePartner B) (ρ : Nat → Nat)
    (hstep : ∀ i p j q, Φ.LinkedRefs B (i, p) (j, q) → ρ j = ρ i + 1 ∨ ρ i = ρ j + 1)
    (_hup : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') →
      Φ.LinkedRefs B (i, q) (k, q') → ρ i < ρ j → ρ i < ρ k → p = q)
    (hdown : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') →
      Φ.LinkedRefs B (i, q) (k, q') → ρ j < ρ i → ρ k < ρ i → p = q) :
    DependencyAcyclic Φ B :=
  DependencyAcyclic.of_rank hone ρ hstep hdown

/-- **A solved ranked tree is exactly one class**: `singleClass_of_solvedTreeBySubstitutions` with
its acyclicity from a rank (`DependencyAcyclic.of_rank`) and its connectivity from one root star
`o` that reaches every star. Under bounded support, at most one partner per ray, a rank that every
link changes by one with at most one linked position per star towards lower ranks (stars may
branch towards higher ranks), and a family `κ` of star substitutions solving every link, `Φ` has
exactly one correct saturated class of the library's ray-injective execution, counting classes.

A corollary, with no proof of its own: the family `κ` is still a hypothesis, the compatibility
across branches that one substitution per star serves all of that star's links; a tree with links
that are each unifiable need not have one (`MatchingExamples.mismatch_no_diagram`). It arose in
#58's C3 (V0) experiment, and is not tied to any MLL semantics. -/
theorem singleClass_of_solvedRankedTree {N : Nat} (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (ρ : Nat → Nat)
    (hstep : ∀ i p j q, Φ.LinkedRefs B (i, p) (j, q) → ρ j = ρ i + 1 ∨ ρ i = ρ j + 1)
    (hdown : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') →
      Φ.LinkedRefs B (i, q) (k, q') → ρ j < ρ i → ρ k < ρ i → p = q)
    {o : Nat} (ho : (Φ o).isSome) (hroot : ∀ o' : Φ.Occurrence, Φ.LinkReach B o o'.val)
    {κ : Nat → Nat → Term σ} (hκ : Φ.LinksSolvedBySubstitutions B κ) : Φ.SingleClass B :=
  singleClass_of_solvedTreeBySubstitutions hN hone (DependencyAcyclic.of_rank hone ρ hstep hdown)
    ⟨⟨o, ho⟩⟩ (fun a b => (hroot a).symm.trans (hroot b)) hκ

end Grading

/-! ## Solving the links along an orientation

Some ray references are marked as **inputs** (`In`), so that every link joins an input to an
**output**, a reference that is not an input. Values pass along each link from its output to its
input, and `Adm` says which values are admissible at each reference. A star is **free at its
inputs** (`RawConstellation.FreeAtInputs`) when, whatever admissible values its linked inputs
receive, one substitution of the star sends each of them to its value and gives each of its linked
outputs an admissible value (`RawConstellation.SolvesStar`). On an acyclic constellation with
bounded support and at most one partner per ray, if admissible values pass from output to input and
every star is free at its inputs, one substitution per star solves every link
(`RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`). General, for any signature and
selection; it arose in #58's C3 (V0) experiment, and is not tied to any MLL semantics. -/

section Orientation

variable {Φ : RawConstellation σ}

/-- **A reference with a partner**: the ray of `Φ` at `a` is dual for `B` to a ray of `Φ`. -/
def RawConstellation.HasPartner (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (a : Nat × Nat) : Prop :=
  ∃ b, Φ.LinkedRefs B a b

/-- **The star `j` feeds the star `k`**: a link joins an output ray of `j`, one whose reference is
not in `In`, to a ray of `k`. -/
def RawConstellation.Feeds (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (In : Nat × Nat → Prop) (j k : Nat) : Prop :=
  ∃ p q, Φ.LinkedRefs B (j, p) (k, q) ∧ ¬ In (j, p)

/-- **The star `j` is upstream of the star `k`**: a chain of stars from `j` to `k`, possibly
empty, each feeding the next (`RawConstellation.Feeds`). -/
inductive RawConstellation.Upstream (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (In : Nat × Nat → Prop) : Nat → Nat → Prop
  | refl (k : Nat) : RawConstellation.Upstream Φ B In k k
  | step {j k m : Nat} : Φ.Feeds B In j k → RawConstellation.Upstream Φ B In k m →
      RawConstellation.Upstream Φ B In j m

/-- **What freedom asks of a substitution `θ` of the star `k`**, against the values `f` that its
linked inputs receive: `θ` sends the colour-erased term of each linked input ray `(k, q)` to `f q`,
and that of each linked output ray to an admissible value. -/
def RawConstellation.SolvesStar (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (In : Nat × Nat → Prop) (Adm : Nat × Nat → Term σ → Prop) (k : Nat) (f θ : Nat → Term σ) :
    Prop :=
  (∀ q x, Φ.rayRef k q = some x → In (k, q) → Φ.HasPartner B (k, q) →
      Term.subst θ (Term.underlying x) = f q) ∧
    (∀ p x, Φ.rayRef k p = some x → ¬ In (k, p) → Φ.HasPartner B (k, p) →
      Adm (k, p) (Term.subst θ (Term.underlying x)))

/-- **The star `k` is free at its inputs**: whatever admissible values its linked inputs receive,
one substitution of the star solves it against them (`RawConstellation.SolvesStar`). The values at
different inputs are independent of each other, so a star whose linked inputs share a variable is
not free once two admissible values disagree on it
(`MatchingExamples.cut_middle_not_freeAtInputs`). -/
def RawConstellation.FreeAtInputs (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (In : Nat × Nat → Prop) (Adm : Nat × Nat → Term σ → Prop) (k : Nat) : Prop :=
  ∀ f : Nat → Term σ, (∀ q, In (k, q) → Φ.HasPartner B (k, q) → Adm (k, q) (f q)) →
    ∃ θ, Φ.SolvesStar B In Adm k f θ

section Chains

variable {In : Nat × Nat → Prop}

/-- **A chain of feeds extended at its end.** -/
theorem RawConstellation.Upstream.snoc {j k m : Nat} (h : Φ.Upstream B In j k)
    (hf : Φ.Feeds B In k m) : Φ.Upstream B In j m := by
  induction h with
  | refl => exact .step hf (.refl _)
  | step h₁ _ ih => exact .step h₁ (ih hf)

/-- A traversal leaving by an output arrives by an input. -/
private theorem in_headRef (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b))
    (t : DependencyDart Φ B) (ht : ¬ In t.tailRef) : In t.headRef := by
  obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
  exact Classical.byContradiction fun h => ht ((horient _ _ ⟨v, w, hv, hw, hd⟩).mpr h)

/-- A chain of feeds is a non-backtracking walk: prefixed by a traversal that leaves by an output
and arrives at the chain's first star, it reaches the chain's last star. -/
private theorem upstream_walk (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b))
    {k m : Nat} (h : Φ.Upstream B In k m) :
    ∀ t : DependencyDart Φ B, ¬ In t.tailRef → t.head = k →
      ∃ l : DependencyDart Φ B, DependencyWalk t l ∧ l.head = m := by
  induction h with
  | refl k => exact fun t _ ht => ⟨t, .single t, ht⟩
  | @step j k m hf _ ih =>
      intro t ht hh
      obtain ⟨p, q, ⟨v, w, hv, hw, hd⟩, hp⟩ := hf
      obtain ⟨u, hu₁, hu₂⟩ := DependencyDart.exists_of_linked hv hw hd
      obtain ⟨l, hl, hlm⟩ := ih u (by rw [hu₁]; exact hp) (congrArg Prod.fst hu₂)
      refine ⟨l, .cons ?_ ?_ hl, hlm⟩
      · exact (congrArg Prod.fst hu₁).trans hh.symm
      · intro hrev
        have e := ((DependencyDart.reverses_iff).mp hrev).1
        have hi := in_headRef horient t ht
        rw [← e, hu₁] at hi
        exact hp hi

/-- **The orientation has no directed cycle**: on an acyclic dependency graph, if every link joins
an input to an output, no star is upstream of a star it feeds. A chain of feeds is a
non-backtracking walk, since a traversal arriving by an input and the next one leaving by an output
use different rays; a star upstream of a star it feeds would close it. -/
theorem RawConstellation.not_feeds_upstream (hac : DependencyAcyclic Φ B)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b)) {j k : Nat}
    (hf : Φ.Feeds B In j k) (hu : Φ.Upstream B In k j) : False := by
  obtain ⟨p, q, ⟨v, w, hv, hw, hd⟩, hp⟩ := hf
  obtain ⟨t, ht₁, ht₂⟩ := DependencyDart.exists_of_linked hv hw hd
  obtain ⟨l, hl, hlj⟩ := upstream_walk horient hu t (by rw [ht₁]; exact hp)
    (congrArg Prod.fst ht₂)
  exact hac t l hl (hlj.trans (congrArg Prod.fst ht₁).symm)

/-- A strict count: if `p` implies `q` on `l`, and some member of `l` has `q` but not `p`, fewer
members of `l` have `p`. -/
private theorem countP_lt_of_mem {l : List Nat} {p q : Nat → Bool}
    (hpq : ∀ x ∈ l, p x = true → q x = true) {y : Nat} (hy : y ∈ l) (hq : q y = true)
    (hp : p y = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hy
  | cons a l ih =>
      have hle : l.countP p ≤ l.countP q :=
        List.countP_mono_left fun x hx => hpq x (List.mem_cons_of_mem _ hx)
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hp, hq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hlt := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx)) hy
        have ha := hpq a List.mem_cons_self
        cases hpa : p a <;> cases hqa : q a
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · exact absurd (ha hpa) (by simp [hqa])
        · simp only [↓reduceIte]; omega

open Classical in
/-- The number of stars below `N` upstream of the star `k`. -/
private noncomputable def upstreamCount (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (In : Nat × Nat → Prop) (N k : Nat) : Nat :=
  (List.range N).countP fun j => decide (Φ.Upstream B In j k)

/-- The count increases along every feed, from the output's star to the input's. -/
private theorem upstreamCount_lt {N : Nat} (hN : Φ.SupportBelow N) (hac : DependencyAcyclic Φ B)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b)) {j k : Nat}
    (hf : Φ.Feeds B In j k) : upstreamCount Φ B In N j < upstreamCount Φ B In N k := by
  classical
  have hk : k < N := by
    obtain ⟨-, q, ⟨-, w, -, hw, -⟩, -⟩ := hf
    exact hN k (RawConstellation.isSome_of_rayRef hw)
  unfold upstreamCount
  refine countP_lt_of_mem (fun i _ hi => ?_) (List.mem_range.mpr hk) (decide_eq_true (.refl k)) ?_
  · exact decide_eq_true ((of_decide_eq_true hi).snoc hf)
  · exact decide_eq_false fun h => RawConstellation.not_feeds_upstream hac horient hf h

end Chains

/-- A partner of the reference `a`, if it has one. -/
private noncomputable def partnerRef (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (a : Nat × Nat) : Nat × Nat :=
  Classical.epsilon fun b => Φ.LinkedRefs B a b

private theorem partnerRef_spec {a : Nat × Nat} (h : Φ.HasPartner B a) :
    Φ.LinkedRefs B a (partnerRef Φ B a) :=
  Classical.epsilon_spec h

/-- The ray at the reference `a`, or a variable if there is none. -/
private def rayOrVar (Φ : RawConstellation σ) (a : Nat × Nat) : Term σ :=
  (Φ.rayRef a.1 a.2).getD (.var 0)

private theorem rayOrVar_eq {a : Nat × Nat} {x : Term σ} (h : Φ.rayRef a.1 a.2 = some x) :
    rayOrVar Φ a = x := by
  unfold rayOrVar
  rw [h]
  rfl

/-- **Solving the links along an orientation.** Let `Φ` have bounded support, at most one partner
per ray and an acyclic dependency graph, and let `In` mark inputs so that every link joins an input
to an output, a reference not in `In` (`horient`). If an admissible value at an output is
admissible at the input it is linked to (`htrans`), and every star is free at its inputs (`hfree`,
`RawConstellation.FreeAtInputs`), then one substitution per star solves every link
(`RawConstellation.LinksSolvedBySubstitutions`).

The orientation has no directed cycle (`RawConstellation.not_feeds_upstream`), so the number of
stars upstream of a star increases strictly along every link, from its output's star to its
input's. By well-founded recursion on that number, the substitution of each star is chosen to solve
the star against the values its inputs receive from their partners, whose substitutions are chosen
first; freedom makes the choice succeed, `htrans` making the received values admissible, and each
link is then solved at its input, where at most one partner identifies the partner.

For given inputs and admissible values, freedom is sufficient, not necessary: the cut-star path of
`MatchingExamples` has its links solved (`MatchingExamples.cutStar_linksSolvedBySubstitutions`),
but its middle star is not free when its two rays are the inputs and the admissible values are the
instances of the rays (`MatchingExamples.cut_middle_not_freeAtInputs`). Nor can freedom be
dropped: with two different symbols, and those inputs and admissible values, that path meets every
other hypothesis, and no family solves its links (`MatchingExamples.mismatch_not_free_of_oriented`,
`MatchingExamples.mismatch_not_linksSolvedBySubstitutions`). With a root reaching every
star, the family gives exactly one correct saturated class
(`singleClass_of_solvedTreeBySubstitutions`). A general fact about the links of a constellation,
for any signature and selection, with no MGU hypothesis. It arose in #58's C3 (V0) experiment, and
is not tied to any MLL semantics. -/
theorem RawConstellation.exists_linksSolvedBySubstitutions_of_oriented {N : Nat}
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) (hac : DependencyAcyclic Φ B)
    (In : Nat × Nat → Prop) (Adm : Nat × Nat → Term σ → Prop)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b))
    (htrans : ∀ a b, Φ.LinkedRefs B a b → ¬ In a → ∀ t, Adm a t → Adm b t)
    (hfree : ∀ k, (Φ k).isSome → Φ.FreeAtInputs B In Adm k) :
    ∃ κ : Nat → Nat → Term σ, Φ.LinksSolvedBySubstitutions B κ := by
  have : Nonempty (Nat → Term σ) := ⟨fun _ => .var 0⟩
  let P : Nat → Nat := upstreamCount Φ B In N
  have hwf : WellFounded (InvImage (· < ·) P) := InvImage.wf P Nat.lt_wfRel.wf
  -- the values the inputs of `k` receive, under the substitutions of stars with a lower count
  let recv : ∀ k : Nat, (∀ j : Nat, P j < P k → Nat → Term σ) → Nat → Term σ := fun k rec q =>
    if h : P (partnerRef Φ B (k, q)).1 < P k then
      Term.subst (rec _ h) (Term.underlying (rayOrVar Φ (partnerRef Φ B (k, q))))
    else .var 0
  let F : ∀ k : Nat, (∀ j : Nat, InvImage (· < ·) P j k → Nat → Term σ) → Nat → Term σ :=
    fun k rec => Classical.epsilon fun θ => Φ.SolvesStar B In Adm k (recv k rec) θ
  let κ : Nat → Nat → Term σ := hwf.fix F
  have hκ : ∀ k, κ k = Classical.epsilon fun θ =>
      Φ.SolvesStar B In Adm k (recv k fun j _ => κ j) θ := fun k => hwf.fix_eq F k
  -- the value received at an input with a partner, whose count is lower
  have hrecv : ∀ {k q : Nat}, In (k, q) → Φ.HasPartner B (k, q) →
      P (partnerRef Φ B (k, q)).1 < P k ∧
        recv k (fun j _ => κ j) q = Term.subst (κ (partnerRef Φ B (k, q)).1)
          (Term.underlying (rayOrVar Φ (partnerRef Φ B (k, q)))) := by
    intro k q hi hp
    have hl := partnerRef_spec hp
    have ho : ¬ In (partnerRef Φ B (k, q)) := (horient _ _ hl).mp hi
    have hlt : P (partnerRef Φ B (k, q)).1 < P k :=
      upstreamCount_lt hN hac horient ⟨_, q, hl.symm, ho⟩
    exact ⟨hlt, dite_eq_left hlt⟩
  -- every star is solved against the values it receives, by induction on the count
  have main : ∀ k, (Φ k).isSome → Φ.SolvesStar B In Adm k (recv k fun j _ => κ j) (κ k) := by
    intro k
    refine hwf.induction (C := fun k => (Φ k).isSome → Φ.SolvesStar B In Adm k
      (recv k fun j _ => κ j) (κ k)) k ?_
    intro k ih hk
    have pre : ∀ q, In (k, q) → Φ.HasPartner B (k, q) →
        Adm (k, q) (recv k (fun j _ => κ j) q) := by
      intro q hi hp
      obtain ⟨hlt, e⟩ := hrecv hi hp
      rw [e]
      obtain ⟨v, w, hv, hw, hd⟩ := partnerRef_spec hp
      have ho : ¬ In (partnerRef Φ B (k, q)) := (horient _ _ ⟨v, w, hv, hw, hd⟩).mp hi
      have hs := ih _ hlt (RawConstellation.isSome_of_rayRef hw)
      rw [rayOrVar_eq hw]
      exact htrans _ _ (RawConstellation.LinkedRefs.symm ⟨v, w, hv, hw, hd⟩) ho _
        (hs.2 _ w hw ho ⟨(k, q), w, v, hw, hv, hd.symm⟩)
    rw [hκ k]
    exact Classical.epsilon_spec (hfree k hk _ pre)
  -- every link is solved at its input
  refine ⟨κ, ?_⟩
  intro i j s s' hd
  have hl : Φ.LinkedRefs B (i, s.index.val) (j, s'.index.val) :=
    ⟨_, _, s.rayRef_eq, s'.rayRef_eq, hd⟩
  have uniq := RawConstellation.atMostOnePartner_iff_linked.mp hone
  -- the value at an input is its partner's
  have atIn : ∀ {a b : Nat × Nat} {x y : Term σ}, Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → Φ.LinkedRefs B a b → In b →
        Term.subst (κ a.1) (Term.underlying x) = Term.subst (κ b.1) (Term.underlying y) := by
    intro a b x y hx hy hab hb
    have hp : Φ.HasPartner B b := ⟨a, hab.symm⟩
    have e : partnerRef Φ B b = a := uniq _ _ _ (partnerRef_spec hp) hab.symm
    have hs := (main b.1 (RawConstellation.isSome_of_rayRef hy)).1 b.2 y hy hb hp
    obtain ⟨-, er⟩ := hrecv hb hp
    rw [hs, er, e, rayOrVar_eq hx]
  by_cases hin : In (j, s'.index.val)
  · exact atIn s.rayRef_eq s'.rayRef_eq hl hin
  · have hia : In (i, s.index.val) := (horient _ _ hl).mpr hin
    exact (atIn s'.rayRef_eq s.rayRef_eq hl.symm hia).symm

end Orientation

/-! ## Saturated diagrams follow links -/

section Diagrams

variable {Ψ : RawConstellation σ} (δ : PresentedDiagram Ψ B)

/-- **An incident port has an edge to a dual ray**, whose term the solution `θ` makes equal to the
port's. -/
theorem PresentedDiagram.exists_edge_of_portIncident
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    (hinc : PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩) :
    ∃ (w : Fin δ.presentation.graph.vertexCount) (s : IndexedRay Ψ (δ.presentation.map.vertex w)),
      (Dual B r.value s.value ∨ Dual B s.value r.value) ∧
      ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying r.value)) =
        ScopedTerm.subst θ (ScopedTerm.fromTerm w (Term.underlying s.value)) := by
  obtain ⟨e, he | he⟩ := hinc
  · have hv : δ.presentation.graph.source e = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge e).left.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge e).left.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge e).left.castOcc (δ.presentation.map.preservesSource e)) hk.symm
    refine ⟨δ.presentation.graph.target e,
      (δ.presentation.map.edge e).right.castOcc (δ.presentation.map.preservesTarget e), ?_, ?_⟩
    · rw [hval]
      exact .inl (δ.presentation.map.edge e).dual
    · rw [hval]
      exact hθ e
  · have hv : δ.presentation.graph.target e = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge e).right.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge e).right.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge e).right.castOcc (δ.presentation.map.preservesTarget e)) hk.symm
    refine ⟨δ.presentation.graph.source e,
      (δ.presentation.map.edge e).left.castOcc (δ.presentation.map.preservesSource e), ?_, ?_⟩
    · rw [hval]
      exact .inr (δ.presentation.map.edge e).dual
    · rw [hval]
      exact (hθ e).symm

/-- **In a saturated diagram, a ray with a dual ray in the constellation is incident.** -/
theorem PresentedDiagram.portIncident_of_dual
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    {j : Nat} (s : IndexedRay Ψ j) (hd : Dual B r.value s.value) :
    PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩ :=
  Classical.byContradiction fun h => hsat _ h ⟨true, ⟨_, j, r, s, hd⟩, rfl, rfl⟩

end Diagrams

/-- **Forgetting scopes**: a scoped term's variables, with their vertices dropped. -/
def ScopedTerm.forget {V : Type} : ScopedTerm σ V → Term σ
  | .var _ x => .var x
  | .app h args => .app h (fun i => ScopedTerm.forget (args i))

theorem ScopedTerm.forget_subst_fromTerm {V : Type} (θ : V → Nat → ScopedTerm σ V) (w : V)
    (t : Term σ) :
    ScopedTerm.forget (ScopedTerm.subst θ (ScopedTerm.fromTerm w t)) =
      Term.subst (fun x => ScopedTerm.forget (θ w x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget
          (ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i)))) =
        Term.app head (fun i => Term.subst _ (args i))
      exact congrArg (Term.app head) (funext ih)

section Steps

variable {Φ : RawConstellation σ}

/-- **One step along a link in a correct saturated diagram.** If `r` at the star of a vertex `w`
is dual to `s` at the star `j`, and every ray has at most one partner, then an edge leaves `w` at
`r` and reaches a vertex `w'` at `j`, and the solution `θ` gives `r` at `w` and `s` at `w'` one
term (variables read with their vertex's values, scopes forgotten). -/
theorem PresentedDiagram.step_of_link (hone : Φ.AtMostOnePartner B) (δ : PresentedDiagram Φ B)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {w : Fin δ.presentation.graph.vertexCount} {p p' j : Nat} {x y : Term σ}
    (hx : Φ.rayRef (δ.presentation.map.vertex w) p = some x) (hy : Φ.rayRef j p' = some y)
    (hd : Dual B x y) :
    ∃ w' : Fin δ.presentation.graph.vertexCount, δ.presentation.map.vertex w' = j ∧
      Term.subst (fun z => ScopedTerm.forget (θ w z)) (Term.underlying x) =
        Term.subst (fun z => ScopedTerm.forget (θ w' z)) (Term.underlying y) := by
  obtain ⟨r, hri, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hsi, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  obtain ⟨w', q, hdq, he⟩ :=
    δ.exists_edge_of_portIncident hθ r (δ.portIncident_of_dual hsat r s hd)
  have hdq' : Dual B r.value q.value := hdq.elim id Dual.symm
  obtain ⟨hj, hidx⟩ := hone r s q hd hdq'
  refine ⟨w', hj.symm, ?_⟩
  subst hj
  have hqs : q.value = s.value := by
    have h1 := q.rayRef_eq
    have h2 := s.rayRef_eq
    rw [hidx] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have f := (ScopedTerm.forget_subst_fromTerm θ w _).symm.trans
    ((congrArg ScopedTerm.forget he).trans (ScopedTerm.forget_subst_fromTerm θ w' _))
  rw [hqs] at f
  exact f

/-- **A saturated diagram with a vertex at `o` has a vertex at every star that `o` reaches**, with
at most one partner per ray (`RawConstellation.UniquePartners.exists_vertex` asks for a partner to
exist). -/
theorem PresentedDiagram.exists_vertex_of_reach (hone : Φ.AtMostOnePartner B)
    (δ : PresentedDiagram Φ B)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {o : Nat} {v₀ : Fin δ.presentation.graph.vertexCount} (hv₀ : δ.presentation.map.vertex v₀ = o)
    {j : Nat} (hj : Φ.LinkReach B o j) : ∃ v, δ.presentation.map.vertex v = j := by
  induction hj with
  | refl => exact ⟨v₀, hv₀⟩
  | tail _ hl ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨r, s, hd⟩ := hl
      have hx : Φ.rayRef (δ.presentation.map.vertex v) r.index.val = some r.value := by
        rw [hv]; exact r.rayRef_eq
      obtain ⟨w', hw', -⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx s.rayRef_eq hd
      exact ⟨w', hw'⟩

/-- **A set of stars closed under links contains every star its members reach**: if `S` passes
along every pair of linked references, from the star of the first to the star of the second, and
holds at `o`, it holds at every star that `o` reaches. General, for any signature and selection;
it arose in #58's C3 (V0) experiment, and is not tied to any MLL semantics. -/
theorem RawConstellation.LinkReach.of_linkClosed (S : Nat → Prop)
    (hS : ∀ a b, Φ.LinkedRefs B a b → S a.1 → S b.1) {o o' : Nat} (h : Φ.LinkReach B o o')
    (ho : S o) : S o' := by
  induction h with
  | refl => exact ho
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact hS (_, r.index.val) (_, s.index.val) ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ ih

/-- **A correct saturated diagram solves the links of a star at one of its vertices.** Let every
ray have at most one partner and every star reach `o`. Then a correct saturated ray-injective
diagram `D` has a vertex `w` over `o` (`PresentedDiagram.exists_vertex_of_reach`); its solution at
`w`, scopes forgotten, is a substitution `α` such that, for every link of `o`, from a ray `x` of
`o` to a ray `y` of a star `j`, some substitution `β` gives `x` under `α` and `y` under `β` one
term (`PresentedDiagram.step_of_link`: `β` is the solution at the vertex over `j` that the edge
at `x` reaches). Several variables per ray are allowed, and `α` keeps the sharing of variables
between the rays of `o`: it is one substitution for all of them. This is the converse direction
of `RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect`, at one star.

**Scope: local to one vertex of one diagram.** A correct saturated diagram may contain several
vertices over the same star, with different instantiations, and `α` is read at one of them. The
`β` of different links are read at the partners' vertices, chosen link by link: the statement does
not say that they agree with each other, with the `α` the lemma gives at the star `j`, or with
the solution at another vertex over `o`. So putting this lemma's `α` at each star does **not**
give a family solving the links (`RawConstellation.LinksSolvedBySubstitutions`), one substitution
per star occurrence; that would need a further argument, for instance one vertex per star, which
cycles and other non-tree structures need not allow.

A general fact about the correct saturated diagrams of the library's ray-injective execution, for
any signature and selection, with no MGU hypothesis. It arose in #58's C3 (V0) experiment, and is
not tied to any MLL semantics. -/
theorem RayInjectiveCorrectSaturatedDiagram.exists_vertexSubstitution_solving_links
    (hone : Φ.AtMostOnePartner B) (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B)
    {o : Nat} (hreach : ∀ o' : Φ.Occurrence, Φ.LinkReach B o'.val o) :
    ∃ α : Nat → Term σ, ∀ p x j q y, Φ.rayRef o p = some x → Φ.rayRef j q = some y →
      Dual B x y → ∃ β : Nat → Term σ,
        Term.subst α (Term.underlying x) = Term.subst β (Term.underlying y) := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  obtain ⟨w, hw⟩ := PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩)
  refine ⟨fun z => ScopedTerm.forget (θ w z), fun p x j q y hx hy hd => ?_⟩
  rw [← hw] at hx
  obtain ⟨w', -, e⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx hy hd
  exact ⟨_, e⟩

end Steps

/-! ## Paths of links -/

section Paths

variable {Φ : RawConstellation σ}

/-- **A path of links** in `Φ` for `B`, of `len` links: the `k`-th link joins the ray `outVal k`
at position `out k` of the star `star k` to the ray `inVal (k+1)` at position `inn (k+1)` of the
star `star (k+1)`. Each link is a pair of dual rays, so its two terms unify on their own
(*pairwise unifiable*). Nothing asks the stars to be distinct or the in- and out-rays of a star to
differ. `LinkPath.Solvable` assigns one term per *path position*, not per star, so it can miss an
inconsistency that only a repeated star or a cycle produces: it serves the necessary condition
of the negative lemma, and is not a decision procedure for arbitrary constellations. -/
structure LinkPath (Φ : RawConstellation σ) (B : Bool → Nat → Prop) where
  /-- The number of links. -/
  len : Nat
  /-- The star at each position. -/
  star : Nat → Nat
  /-- The position, in its star, of the ray leaving each position. -/
  out : Nat → Nat
  /-- The position, in its star, of the ray entering each position. -/
  inn : Nat → Nat
  /-- The ray leaving each position. -/
  outVal : Nat → Term σ
  /-- The ray entering each position. -/
  inVal : Nat → Term σ
  out_ref : ∀ k, k < len → Φ.rayRef (star k) (out k) = some (outVal k)
  in_ref : ∀ k, k < len → Φ.rayRef (star (k + 1)) (inn (k + 1)) = some (inVal (k + 1))
  dual : ∀ k, k < len → Dual B (outVal k) (inVal (k + 1))

/-- **The links of a path are jointly solvable**: one term `x k` for the variable of each
position `k` of the path solves all its links at once, the path-local form of
`RawConstellation.LinksSolvedBy`. Its negation is *joint inconsistency*. -/
def LinkPath.Solvable (P : LinkPath Φ B) : Prop :=
  ∃ x : Nat → Term σ, ∀ k, k < P.len →
    Term.subst (fun _ => x k) (Term.underlying (P.outVal k)) =
      Term.subst (fun _ => x (k + 1)) (Term.underlying (P.inVal (k + 1)))

/-- **An assignment on the stars solving the links solves every path**: `LinksSolvedBy` gives
`Solvable`, with `x k = κ (star k)`. So a jointly inconsistent path rules out every solving
assignment. -/
theorem LinkPath.solvable_of_linksSolvedBy (P : LinkPath Φ B) {κ : Nat → Term σ}
    (h : Φ.LinksSolvedBy B κ) : P.Solvable := by
  refine ⟨fun k => κ (P.star k), fun k hk => ?_⟩
  obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef (P.out_ref k hk)
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (P.in_ref k hk)
  have := h r s (by rw [hr, hs]; exact P.dual k hk)
  rw [hr, hs] at this
  exact this

/-- **Every correct saturated class solves every path jointly.** With one variable per ray
(`OneVariable`), at most one partner per ray, and the path's first star reached from every star
(the only connectivity asked; no tree, no acyclicity), a correct saturated ray-injective diagram
has a vertex at the first star (saturation follows links), and then a vertex at each next star
along the path; the solution of the diagram's equations at those vertices, scopes forgotten and
read at the variable `0`, solves every link of the path. -/
theorem LinkPath.solvable_of_class (P : LinkPath Φ B) (hU : Φ.OneVariable)
    (hone : Φ.AtMostOnePartner B)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B o.val (P.star 0))
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) : P.Solvable := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  obtain ⟨w₀, hw₀⟩ :=
    PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩)
  -- vertices along the path, one link at a time
  have walk : ∀ n, n ≤ P.len → ∃ ws : Nat → Fin δ.presentation.graph.vertexCount,
      (∀ m, m ≤ n → δ.presentation.map.vertex (ws m) = P.star m) ∧
      ∀ m, m < n →
        Term.subst (fun z => ScopedTerm.forget (θ (ws m) z)) (Term.underlying (P.outVal m)) =
          Term.subst (fun z => ScopedTerm.forget (θ (ws (m + 1)) z))
            (Term.underlying (P.inVal (m + 1))) := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨fun _ => w₀, fun m hm => by obtain rfl : m = 0 := by omega
                                           exact hw₀, fun m hm => absurd hm (by omega)⟩
    | succ n ih =>
        intro hn
        obtain ⟨ws, hv, he⟩ := ih (by omega)
        have hx := P.out_ref n (by omega)
        rw [← hv n (Nat.le_refl _)] at hx
        obtain ⟨w', hw', heq⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx
          (P.in_ref n (by omega)) (P.dual n (by omega))
        refine ⟨fun m => if m ≤ n then ws m else w', fun m hm => ?_, fun m hm => ?_⟩
        · by_cases h : m ≤ n
          · simp only [h, ↓reduceIte]; exact hv m h
          · simp only [h, ↓reduceIte]
            obtain rfl : m = n + 1 := by omega
            exact hw'
        · by_cases h : m + 1 ≤ n
          · simp only [h, show m ≤ n by omega, ↓reduceIte]; exact he m (by omega)
          · simp only [show m ≤ n by omega, show ¬ m + 1 ≤ n by omega, ↓reduceIte]
            rw [show m = n by omega]
            exact heq
  obtain ⟨ws, -, he⟩ := walk P.len (Nat.le_refl _)
  refine ⟨fun m => ScopedTerm.forget (θ (ws m) 0), fun k hk => ?_⟩
  have e := he k hk
  obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef (P.out_ref k hk)
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (P.in_ref k hk)
  have h1 := (hU.underlying r).2
  have h2 := (hU.underlying s).2
  rw [hr] at h1
  rw [hs] at h2
  rw [Term.subst_congr_hasVar (fun _ => ScopedTerm.forget (θ (ws k) 0))
      (fun z => ScopedTerm.forget (θ (ws k) z)) (fun z hz => by rw [h1 z hz]),
    Term.subst_congr_hasVar (fun _ => ScopedTerm.forget (θ (ws (k + 1)) 0))
      (fun z => ScopedTerm.forget (θ (ws (k + 1)) z)) (fun z hz => by rw [h2 z hz])]
  exact e

/-- **Negative lemma: links pairwise unifiable but jointly inconsistent give no class.** Under
one variable per ray and at most one partner per ray, a path of links (each pairwise unifiable,
being a link) whose links have no joint solution, starting at a star reached from every star,
leaves `Φ` with **no** correct saturated class. No tree hypothesis: the dependency graph may have
cycles. -/
theorem LinkPath.no_class (P : LinkPath Φ B) (hU : Φ.OneVariable) (hone : Φ.AtMostOnePartner B)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B o.val (P.star 0)) (hns : ¬ P.Solvable) :
    ∀ _D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B, False :=
  fun D => hns (P.solvable_of_class hU hone hreach D)

/-- **Negative lemma, counting classes**: under `LinkPath.no_class`'s hypotheses, not
`SingleClass`, and finitely many (zero) classes. -/
theorem LinkPath.not_singleClass (P : LinkPath Φ B) (hU : Φ.OneVariable)
    (hone : Φ.AtMostOnePartner B)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B o.val (P.star 0)) (hns : ¬ P.Solvable) :
    ¬ Φ.SingleClass B ∧ Φ.FiniteClasses B :=
  have h := P.no_class hU hone hreach hns
  ⟨fun ⟨D, _⟩ => h D, ⟨[], fun D => (h D).elim⟩⟩

end Paths

/-! ## Reach along included links, and along maps of stars -/

section Reach

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **Reachability along included links**: if every link of `Φ` between two stars is one of `Ψ`,
a star that reaches another in `Φ` reaches it in `Ψ`. -/
theorem RawConstellation.LinkReach.mono_linked {Ψ : RawConstellation σ}
    (h : ∀ i j, Φ.Linked B i j → Ψ.Linked B i j) {o j : Nat} (hr : Φ.LinkReach B o j) :
    Ψ.LinkReach B o j := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih => exact ih.tail (h _ _ hl)

end Reach

section Lift

variable {σ' : Signature} {R R' : RawConstellation σ'} {B : Bool → Nat → Prop}

/-- **Reachability along a map of stars that keeps links.** -/
theorem RawConstellation.LinkReach.lift (g : Nat → Nat)
    (h : ∀ i j, R.Linked B i j → R'.Linked B (g i) (g j)) {o j : Nat} (hr : R.LinkReach B o j) :
    R'.LinkReach B (g o) (g j) := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih => exact ih.tail (h _ _ hl)

end Lift

/-! ## A link of an acyclic constellation is a bridge -/

section Bridge

variable {σ : Signature} {Ψ Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **Non-backtracking walks whose traversals all have `P`.** -/
inductive DependencyWalkWithin (P : DependencyDart Ψ B → Prop) :
    DependencyDart Ψ B → DependencyDart Ψ B → Prop
  | single {t : DependencyDart Ψ B} : P t → DependencyWalkWithin P t t
  | cons {t u l : DependencyDart Ψ B} : P t → u.tail = t.head → ¬ t.Reverses u →
      DependencyWalkWithin P u l → DependencyWalkWithin P t l

variable {P : DependencyDart Ψ B → Prop}

/-- **Such a walk is a non-backtracking walk.** -/
theorem DependencyWalkWithin.toDependencyWalk {t l : DependencyDart Ψ B}
    (w : DependencyWalkWithin P t l) : DependencyWalk t l := by
  induction w with
  | single => exact .single _
  | cons _ c f _ ih => exact .cons c f ih

/-- **Its last traversal has `P`.** -/
theorem DependencyWalkWithin.prop_last {t l : DependencyDart Ψ B}
    (w : DependencyWalkWithin P t l) : P l := by
  induction w with
  | single h => exact h
  | cons _ _ _ _ ih => exact ih

/-- **Extended at its end** by a traversal with `P` that does not go back. -/
theorem DependencyWalkWithin.snoc {t l k : DependencyDart Ψ B} (w : DependencyWalkWithin P t l)
    (hk : P k) (chain : k.tail = l.head) (forward : ¬ l.Reverses k) :
    DependencyWalkWithin P t k := by
  induction w with
  | single h => exact .cons h chain forward (.single hk)
  | cons h c f _ ih => exact .cons h c f (ih chain forward)

/-- **The last traversal leaves from the walk's start, or from the end of a shorter walk** from
the same first traversal. -/
theorem DependencyWalkWithin.tail_eq_or_exists_prefix {t l : DependencyDart Ψ B}
    (w : DependencyWalkWithin P t l) :
    l.tail = t.tail ∨ ∃ k, DependencyWalkWithin P t k ∧ k.head = l.tail := by
  induction w with
  | single => exact .inl rfl
  | @cons t u l h c f rest ih =>
      rcases ih with e | ⟨k, wk, hk⟩
      · exact .inr ⟨t, .single h, by rw [e, c]⟩
      · exact .inr ⟨k, .cons h c f wk, hk⟩

/-- **A link of an acyclic constellation is a bridge.** Let the links of `Φ` be links of `Ψ` at
the same references, never the link `ea`–`eb` of `Ψ` (in either direction), with `ea`, `eb` at
different stars. Then `ea`'s star does not reach `eb`'s in `Φ`: a path avoiding the link, closed
by it, would be a cycle of `Ψ`. -/
theorem DependencyAcyclic.not_linkReach_of_omitted_link (hacyc : DependencyAcyclic Ψ B)
    (hsub : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual B v w →
        ∃ v' w', Ψ.rayRef a.1 a.2 = some v' ∧ Ψ.rayRef b.1 b.2 = some w' ∧ Dual B v' w')
    {ea eb : Nat × Nat} {x y : Term σ} (hx : Ψ.rayRef ea.1 ea.2 = some x)
    (hy : Ψ.rayRef eb.1 eb.2 = some y) (hxy : Dual B x y) (hne : ea.1 ≠ eb.1)
    (hnot : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual B v w → ¬ (a = ea ∧ b = eb) ∧ ¬ (a = eb ∧ b = ea))
    (hr : Φ.LinkReach B ea.1 eb.1) : False := by
  let P : DependencyDart Ψ B → Prop := fun d =>
    ¬ (d.tailRef = ea ∧ d.headRef = eb) ∧ ¬ (d.tailRef = eb ∧ d.headRef = ea)
  let Q : Nat → Prop := fun c =>
    c = ea.1 ∨ ∃ t l, DependencyWalkWithin P t l ∧ t.tail = ea.1 ∧ l.head = c
  have step : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual B v w → Q a.1 → Q b.1 := by
    intro a b v w ha hb hd hq
    obtain ⟨v', w', ha', hb', hd'⟩ := hsub a b v w ha hb hd
    obtain ⟨f, hf1, hf2⟩ := DependencyDart.exists_of_linked ha' hb' hd'
    have hPf : P f := by
      obtain ⟨n1, n2⟩ := hnot a b v w ha hb hd
      exact ⟨fun ⟨e1, e2⟩ => n1 ⟨hf1 ▸ e1, hf2 ▸ e2⟩, fun ⟨e1, e2⟩ => n2 ⟨hf1 ▸ e1, hf2 ▸ e2⟩⟩
    have hft : f.tail = a.1 := congrArg Prod.fst hf1
    have hfh : f.head = b.1 := congrArg Prod.fst hf2
    rcases hq with hq | ⟨t, l, w, ht, hl⟩
    · exact .inr ⟨f, f, .single hPf, hft.trans hq, hfh⟩
    · by_cases hrev : l.Reverses f
      · have hb : b.1 = l.tail := hfh.symm.trans hrev.2.2.1
        rcases w.tail_eq_or_exists_prefix with e | ⟨k, wk, hk⟩
        · exact .inl (hb.trans (e.trans ht))
        · exact .inr ⟨t, k, wk, ht, hk.trans hb.symm⟩
      · exact .inr ⟨t, f, w.snoc hPf (hft.trans hl.symm) hrev, ht, hfh⟩
  have hQ : ∀ {j}, Φ.LinkReach B ea.1 j → Q j := by
    intro j h
    induction h with
    | refl => exact .inl rfl
    | tail _ hl ih =>
        obtain ⟨r, s, hd⟩ := hl
        exact step (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd ih
  rcases hQ hr with h | ⟨t, l, w, ht, hl⟩
  · exact hne h.symm
  · obtain ⟨g, hg1, hg2⟩ := DependencyDart.exists_of_linked hy hx hxy.symm
    have hlP := w.prop_last
    have fwd : ¬ l.Reverses g := fun hrev => by
      rw [DependencyDart.reverses_iff] at hrev
      exact hlP.1 ⟨hrev.2.symm.trans hg2, hrev.1.symm.trans hg1⟩
    have wg := w.toDependencyWalk.snoc (k := g) ((congrArg Prod.fst hg1).trans hl.symm) fwd
    exact hacyc t g wg ((congrArg Prod.fst hg2).trans ht.symm)

end Bridge

/-! ## A one-class tree is solved by one substitution per star -/

section Extraction

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **One class and a tree give one substitution per star solving the links**, the converse of
`singleClass_of_solvedTreeBySubstitutions`. With bounded support, at most one partner per ray, an
acyclic dependency graph and every star reaching every star, one correct saturated class gives
one substitution per star solving every link (`RawConstellation.LinksSolvedBySubstitutions`).
The class's diagram has a vertex at every star (`PresentedDiagram.exists_vertex_of_reach`), only
one (`RawConstellation.TreeComponent.vertex_injective`, #151's forest lemma), and its solution,
scopes forgotten, is the family. Variables shared inside a star are respected: each star has one
substitution for all of its rays. -/
theorem RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hac : DependencyAcyclic Φ B) (hsc : Φ.SingleClass B)
    (hreach : ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val) :
    ∃ κ : Nat → Nat → Term σ, Φ.LinksSolvedBySubstitutions B κ := by
  obtain ⟨D, -⟩ := hsc
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  have hv : ∀ j, (Φ j).isSome → ∃ v, δ.presentation.map.vertex v = j := fun j hj =>
    PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩ ⟨j, hj⟩)
  have hinj := RawConstellation.TreeComponent.vertex_injective
    (hac.treeComponent N (δ.presentation.map.vertex v₀)) δ
    D.onRaw_rayInjective (fun v => RawConstellation.mem_component_of_vertex hN δ (v₀ := v₀) rfl v)
  classical
  refine ⟨fun j => if h : (Φ j).isSome then
    (fun z => ScopedTerm.forget (θ (hv j h).choose z)) else Term.var, ?_⟩
  intro i j s s' hd
  have hi : (Φ i).isSome := by rw [s.found]; rfl
  have hj : (Φ j).isSome := by rw [s'.found]; rfl
  have hx : Φ.rayRef (δ.presentation.map.vertex (hv i hi).choose) s.index.val = some s.value := by
    rw [(hv i hi).choose_spec]; exact s.rayRef_eq
  obtain ⟨w', hw', e⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx s'.rayRef_eq hd
  have : w' = (hv j hj).choose := hinj (hw'.trans (hv j hj).choose_spec.symm)
  subst this
  simp only [hi, hj, ↓reduceDIte]
  exact e

end Extraction

section Tree

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **One class and a family of star substitutions solving the links give connectivity**: under
bounded support and at most one partner, every star reaches every star. The dependency graph has
no cycle, by
`RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions`,
and one class is then one component
(`RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`). -/
theorem RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions
    {N : Nat} (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : Φ.LinksSolvedBySubstitutions B κ) (hsc : Φ.SingleClass B) :
    ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val :=
  ((hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ
    (hone.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions hN hκ hsc)).mp hsc).2

end Tree

end TranscendentalSyntax.SourceStellar
