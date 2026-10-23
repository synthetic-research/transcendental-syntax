import TranscendentalSyntax.ExecutionSplitting
import TranscendentalSyntax.ProofStructureCoverage
import TranscendentalSyntax.ProofStructurePerCut

/-!
# The tensor/par step, by splitting the cut star and relocating the atoms

ES2022 Lemma 4.18's ⊗/⅋ case. A cut between the conclusion `x` of a tensor `t` and the
conclusion `y` of a par `q` becomes the cuts `(x_l, y_l)` and `(x_r, y_r)` between their
premises (`ProofStructure.reduceTensorPar`). The printed proof duplicates "the cut star for
each pair" of rays it links and relocates the atoms: the address `p_x(b·π·X)` of an atom
above `x_b` becomes `p_{x_b}(π·X)`. This module shows that the computational contents of
Def 4.17 before and after the step execute alike for `{±c}`, through three equivalences of
presentations (the design on #135, comment 6357691897).

- **The redex's cut star moves to the end** (`ProofStructure.content_moved`,
  `ProofStructure.cutsMoved`). The cut stars are reordered with the redex's last
  (`ofList_moveToEnd`), and its rays are put in the order `[−c.p_x(X), −c.p_y(X)]`
  (`ProofStructure.redexStar`), swapped when the cut is stored as `(y, x)`
  (`ProofStructure.redexCutVariant`, `binaryStar_swap`).
- **The cut star splits** (`ProofStructure.movedContent_splitting`, a #210
  `RawConstellation.Splitting`) into `[−c.p_x(l·X), −c.p_y(l·X)]` and
  `[−c.p_x(r·X), −c.p_y(r·X)]`, along the shapes `l·Y` and `r·Y` of the signature
  (`shapes`).
  - A ray linked to one of the cut star's rays is an atom's ray at the conclusion
    (`ProofStructure.movedContent_ray`). Its route starts with a branch, since the
    conclusion is not an atom (`ProofStructure.route_cons_of_tensor`).
  - So the link forces that branch (`forces_cut_atom`), and the split ray keeps it
    (`dual_axiom_cutPrefix`).
  - The split stars' rays are linkable, by #208's coverage
    (`exists_address_above_premise`).
- **Relocating the atoms is a recolouring** (`ProofStructure.recolouring_splitContent`, a
  #205 `RawConstellation.Recolouring`) of the split content into the reduct's content
  (`ProofStructure.reductContent`). Ray by ray (`ProofStructure.Relocated`), a ray is
  unchanged at a root other than the two conclusions, or relocated from a conclusion to the
  premise on which its route starts.
  - **Addresses** (`ProofStructure.address?_reduceTensorPar`). An atom above the premise
    `b` of the tensor has the address `(x, b :: ρ)` in `p` and `(x_b, ρ)` in the reduct,
    since the tensor is gone and `x_b` had only it as a parent
    (`ProofStructure.climb_reduceTensorPar`). Every other address is unchanged.
  - **Links** (`ProofStructure.Relocated.dual_iff`). A link forces one position and one
    branch (`dual_axiom_cutPrefix_iff`, `dual_axiom_cut_iff`). Under Def 4.1, the premises
    `x_l` and `x_r` differ, no premise of the tensor is one of the par, and no other cut
    has a premise of the redex (`ProofStructure.tensor_premise_inj`,
    `ProofStructure.tensor_premise_ne_par_premise`,
    `ProofStructure.not_mem_erase_redexCut`).
  - **Solutions** (`ProofStructure.Relocated.solutions`). Both equations of a relocated
    link say that the routes agree after the branch: #210's context lemma
    (`sameLinkSolutions_relocate`, `SameLinkSolutions.replace_context`), with the contexts
    `c(p_x(b·□))` and `c(p_{x_b}(□))` (`locatedContext`, `branchContext`).
  - Every relocated ray is linkable, by the split stars and by coverage.
- **So the executions agree** (`ProofStructure.executionRaw_tensorPar`,
  `ProofStructure.executionEntries_tensorPar`): equivalent presentations, multiplicities
  included, with the same set of entries.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. The hypotheses
are Def 4.1's `WellFormed`, which `CutStep` carries, and the two computational contents
being constructed, so every atom has an address. No typing, proof-net correctness or atomic
axioms are assumed. When the routes above `x_b` and `y_b` differ in shape, both executions
unify them in the same way, by prefix: the printed proof's "only α-unifiable when one is a
subpath of the other". The reduct need not be well formed: `ProofStructureTensorParExamples`
(`Calibration`) checks `untypable`, whose reduct cuts two tensor conclusions. New
implementation mathematics for ES2022 Lemma 4.18's ⊗/⅋ case. The ax/cut case and Theorem
4.19 are not here.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Shapes and links of the translation -/

section Terms

open ProofStructure

/-- **The two shapes of the translation's signature**, `l·Y` and `r·Y`: the binary `·`
(`1`) and the constants `l` (`2`) and `r` (`3`). -/
def shapes : Shapes signature where
  dot := 1
  left := 2
  right := 3
  dot_arity := rfl
  left_arity := rfl
  right_arity := rfl
  left_ne_right := by decide

/-- The branch of a shape: `l` for `true`, `r` for `false`. -/
def branchOf : Bool → Branch
  | true => .left
  | false => .right

/-- The shape of a branch. -/
def boolOf : Branch → Bool
  | .left => true
  | .right => false

theorem branchOf_boolOf : ∀ b : Branch, branchOf (boolOf b) = b
  | .left => rfl
  | .right => rfl

theorem shapes_constTerm : ∀ b : Bool, shapes.constTerm b = branchTerm (branchOf b)
  | true => congrArg (Term.app (.plain 2)) (shapes.constant_args_eq true _ _)
  | false => congrArg (Term.app (.plain 3)) (shapes.constant_args_eq false _ _)

/-- **A shape is a step of a route**: `b·u` is `branchTerm b · u`. -/
theorem shapes_term (b : Bool) (u : Term signature) :
    shapes.term b u = dot (branchTerm (branchOf b)) u := by
  show Term.app (.plain 1) (fun k => if k.val = 0 then shapes.constTerm b else u) =
    Term.app (.plain 1) (fun i => if i.val = 0 then branchTerm (branchOf b) else u)
  rw [shapes_constTerm]

theorem pathTerm_cons (b : Branch) (π : List Branch) :
    pathTerm (b :: π) = dot (branchTerm b) (pathTerm π) := rfl

/-- **The instance of a cut ray along `b`**: `−c.p_w(X)` becomes `−c.p_w(b·X)`. -/
theorem instantiate_cutRay (b : Bool) (w : Fin n) :
    shapes.instantiate b (coloured false (located w X)) =
      coloured false (located w (pathTerm [branchOf b])) := by
  show coloured false (located w (shapes.term b (.var 0))) = _
  rw [shapes_term]
  rfl

/-- **The instances of a cut star**: `[−c.p_{e⃖}(b·X), −c.p_{e⃗}(b·X)]`. -/
theorem instantiateStar_cutStar (b : Bool) (e : Edge n) :
    shapes.instantiateStar b (cutStar e) =
      binaryStar (coloured false (located e.1 (pathTerm [branchOf b])))
        (coloured false (located e.2 (pathTerm [branchOf b]))) := by
  refine congrArg (Sigma.mk 2) (funext fun m => ?_)
  show shapes.instantiate b (if m.val = 0 then coloured false (located e.1 X)
      else coloured false (located e.2 X)) =
    if m.val = 0 then coloured false (located e.1 (pathTerm [branchOf b]))
      else coloured false (located e.2 (pathTerm [branchOf b]))
  by_cases hm : m.val = 0
  · rw [ite_eq_left hm, ite_eq_left hm, instantiate_cutRay]
  · rw [ite_eq_right hm, ite_eq_right hm, instantiate_cutRay]

theorem subst_branchTerm (θ : Nat → Term signature) : ∀ b : Branch,
    Term.subst θ (branchTerm b) = branchTerm b
  | .left => congrArg (Term.app (.plain 2)) (funext fun j => Fin.elim0 j)
  | .right => congrArg (Term.app (.plain 3)) (funext fun j => Fin.elim0 j)

theorem subst_dot (θ : Nat → Term signature) (u v : Term signature) :
    Term.subst θ (dot u v) = dot (Term.subst θ u) (Term.subst θ v) := by
  show Term.app (.plain 1) (fun i => Term.subst θ (if i.val = 0 then u else v)) =
    Term.app (.plain 1) (fun i => if i.val = 0 then Term.subst θ u else Term.subst θ v)
  refine congrArg (Term.app (.plain 1)) (funext fun i => ?_)
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem subst_located (θ : Nat → Term signature) (w : Fin n) (u : Term signature) :
    Term.subst θ (located w u) = located w (Term.subst θ u) := rfl

/-- **Linked rays have opposite signs.** -/
theorem signs_of_dual {A : Bool → Nat → Prop} {β β' : Bool} {u u' : Term signature}
    (hu : PlainTerm u) (hu' : PlainTerm u') (h : Dual A (coloured β u) (coloured β' u')) :
    β = !β' :=
  ((dual_colouredBy_iff hu hu').mp h).2.2.1

/-- **Linked rays are at one position.** -/
theorem eq_of_dual_located {A : Bool → Nat → Prop} {β β' : Bool} {w w' : Fin n}
    {u u' : Term signature} (hu : PlainTerm u) (hu' : PlainTerm u')
    (h : Dual A (coloured β (located w u)) (coloured β' (located w' u'))) : w = w' := by
  obtain ⟨-, -, -, -, θ, hθ⟩ :=
    (dual_colouredBy_iff (plainTerm_located w hu) (plainTerm_located w' hu')).mp h
  exact eq_of_located_unify hθ

/-- **Two negative rays are not linked.** -/
theorem not_dual_negative {A : Bool → Nat → Prop} {u u' : Term signature} (hu : PlainTerm u)
    (hu' : PlainTerm u') : ¬ Dual A (coloured false u) (coloured false u') := fun h =>
  absurd (signs_of_dual hu hu' h) (by decide)

/-- **Two positive rays are not linked.** -/
theorem not_dual_positive {A : Bool → Nat → Prop} {u u' : Term signature} (hu : PlainTerm u)
    (hu' : PlainTerm u') : ¬ Dual A (coloured true u) (coloured true u') := fun h =>
  absurd (signs_of_dual hu hu' h) (by decide)

/-- **An atom's ray and a split cut ray are linked**: `+c.p_w(b·π·X)` and `−c.p_w(b·X)`. -/
theorem dual_axiom_cutPrefix (w : Fin n) (b : Branch) (π : List Branch) :
    Dual selectC (coloured true (located w (pathTerm (b :: π))))
      (coloured false (located w (pathTerm [b]))) := by
  refine (dual_colouredBy_iff (plainTerm_located w (plainTerm_pathTerm _))
    (plainTerm_located w (plainTerm_pathTerm _))).mpr
    ⟨rfl, rfl, rfl, rfl, fun x => if x = 1 then pathTerm π else .var x, ?_⟩
  rw [((plainTerm_located w (plainTerm_pathTerm [b])).rename _).opposite_eq,
    Term.subst_rename, Term.subst_rename, subst_located, subst_located,
    subst_pathTerm (θ := fun x => if 2 * x = 1 then pathTerm π else .var (2 * x)) rfl]
  refine congrArg (located w) ?_
  show pathTerm (b :: π) =
    Term.subst (fun x => if 2 * x + 1 = 1 then pathTerm π else .var (2 * x + 1))
      (dot (branchTerm b) X)
  rw [subst_dot, subst_branchTerm]
  rfl

/-- The arity of `p_w`. -/
theorem arity_located (w : Fin n) : signature.arity (6 + 2 * w.val) = 1 := by
  show (if 6 + 2 * w.val = 1 then 2 else if 6 + 2 * w.val = 2 ∨ 6 + 2 * w.val = 3 ∨
    6 + 2 * w.val = 5 then 0 else 1) = 1
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- **Peeling a link's colour and position**: the equation between `±c.p_z(u)` and
`∓c.p_z(u′)` holds exactly when that between `u` and `u′` does. -/
theorem satisfied_coloured_located {V : Type} {θ : V → Nat → ScopedTerm signature V} {v w : V}
    {β β' : Bool} {z : Fin n} {u u' : Term signature}
    (h : ScopedEquation.Satisfied θ
      ⟨ScopedTerm.fromTerm v (Term.underlying (coloured β (located z u))),
        ScopedTerm.fromTerm w (Term.underlying (coloured β' (located z u')))⟩) :
    ScopedEquation.Satisfied θ
      ⟨ScopedTerm.fromTerm v (Term.underlying u), ScopedTerm.fromTerm w (Term.underlying u')⟩ := by
  change ScopedEquation.Satisfied θ
    ⟨.app (.plain 0) fun _ => .app (.plain (6 + 2 * z.val)) fun _ =>
        ScopedTerm.fromTerm v (Term.underlying u),
      .app (.plain 0) fun _ => .app (.plain (6 + 2 * z.val)) fun _ =>
        ScopedTerm.fromTerm w (Term.underlying u')⟩ at h
  have h₁ := ScopedEquation.satisfied_app_iff.mp h ⟨0, by decide⟩
  exact ScopedEquation.satisfied_app_iff.mp h₁
    ⟨0, by show 0 < signature.arity (6 + 2 * z.val); rw [arity_located]; decide⟩

/-- **The link of a cut ray with an atom's ray forces the atom's branch**: their equation
`p_z(X) = p_z(b·π·X)` gives `X` the value `b·…`. -/
theorem forces_cut_atom (z : Fin n) (b : Bool) (π : List Branch) :
    shapes.Forces b (coloured false (located z X))
      (coloured true (located z (pathTerm (branchOf b :: π)))) := by
  intro V v w θ hθ
  refine ⟨ScopedTerm.subst θ (ScopedTerm.fromTerm w (pathTerm π)), ?_⟩
  have h := satisfied_coloured_located hθ
  rw [(plainTerm_pathTerm _).underlying_eq, pathTerm_cons, ← shapes_term,
    shapes.fromTerm_term] at h
  have h' : ScopedTerm.subst θ (ScopedTerm.fromTerm v (Term.underlying X)) =
      ScopedTerm.subst θ (shapes.shape b (ScopedTerm.fromTerm w (pathTerm π))) := h
  rw [shapes.subst_shape] at h'
  exact h'

/-! ### Links between atoms and split cut rays -/

theorem located_inj {w : Fin n} {u u' : Term signature} (h : located w u = located w u') :
    u = u' :=
  congrFun (eq_of_heq (Term.app.inj h).2)
    ⟨0, by show 0 < signature.arity (6 + 2 * w.val); rw [arity_located]; decide⟩

theorem branch_eq_of_dot {b b' : Branch} {u u' : Term signature}
    (h : dot (branchTerm b) u = dot (branchTerm b') u') : b = b' := by
  have h' := eq_of_heq (Term.app.inj h).2
  have h0 := congrFun h' ⟨0, by decide⟩
  simp only [ite_true] at h0
  cases b <;> cases b'
  · rfl
  · exact absurd (Head.plain.inj (Term.app.inj h0).1) (by decide)
  · exact absurd (Head.plain.inj (Term.app.inj h0).1) (by decide)
  · rfl

theorem dual_comm {A : Bool → Nat → Prop} {r s : Term signature} : Dual A r s ↔ Dual A s r :=
  ⟨Dual.symm, Dual.symm⟩

/-- **An atom's ray and a cut ray are linked exactly at one position.** -/
theorem dual_axiom_cut_iff {w w' : Fin n} {π : List Branch} :
    Dual selectC (coloured true (located w (pathTerm π))) (coloured false (located w' X)) ↔
      w = w' :=
  ⟨eq_of_dual_located (plainTerm_pathTerm π) plainTerm_X, fun h => h ▸ dual_axiom_cut w π⟩

/-- **An atom's ray and a split cut ray are linked exactly at one position and branch.** -/
theorem dual_axiom_cutPrefix_iff {w w' : Fin n} {b b' : Branch} {π : List Branch} :
    Dual selectC (coloured true (located w (pathTerm (b :: π))))
      (coloured false (located w' (pathTerm [b']))) ↔ w = w' ∧ b = b' := by
  constructor
  · intro h
    have hw := eq_of_dual_located (plainTerm_pathTerm _) (plainTerm_pathTerm _) h
    subst hw
    obtain ⟨-, -, -, -, θ, hθ⟩ :=
      (dual_colouredBy_iff (plainTerm_located w (plainTerm_pathTerm (b :: π)))
        (plainTerm_located w (plainTerm_pathTerm [b']))).mp h
    rw [((plainTerm_located w (plainTerm_pathTerm [b'])).rename _).opposite_eq, Term.subst_rename,
      Term.subst_rename, subst_located, subst_located] at hθ
    have h₁ := located_inj hθ
    rw [pathTerm_cons, pathTerm_cons, subst_dot, subst_dot, subst_branchTerm,
      subst_branchTerm] at h₁
    exact ⟨rfl, branch_eq_of_dot h₁⟩
  · rintro ⟨rfl, rfl⟩
    exact dual_axiom_cutPrefix w b π

/-! ### Contexts of relocated links -/

/-- `c(p_w(□))`. -/
def locatedContext (w : Fin n) (inner : TermContext signature) : TermContext signature :=
  .app 0 ⟨0, by decide⟩ (fun _ => X)
    (.app (6 + 2 * w.val) ⟨0, by rw [arity_located]; decide⟩ (fun _ => X) inner)

/-- `b·□`. -/
def branchContext (b : Branch) (inner : TermContext signature) : TermContext signature :=
  .app 1 ⟨1, by decide⟩ (fun _ => branchTerm b) inner

private theorem fill_unary {f : Nat} (hf : signature.arity f = 1) (k : Fin (signature.arity f))
    (args : Fin (signature.arity f) → Term signature) (inner : TermContext signature)
    (u : Term signature) :
    (TermContext.app f k args inner).fill u = .app (.plain f) (fun _ => inner.fill u) := by
  show Term.app (.plain f) (fun m => if m.val = k.val then inner.fill u else args m) = _
  refine congrArg (Term.app (.plain f)) (funext fun m => ?_)
  have hm : m.val = k.val := by
    have h₁ : m.val < signature.arity f := m.isLt
    have h₂ : k.val < signature.arity f := k.isLt
    omega
  rw [ite_eq_left hm]

theorem locatedContext_fill (w : Fin n) (inner : TermContext signature) (u : Term signature) :
    (locatedContext w inner).fill u =
      .app (.plain 0) (fun _ => .app (.plain (6 + 2 * w.val)) (fun _ => inner.fill u)) := by
  unfold locatedContext
  rw [fill_unary rfl, fill_unary (arity_located w)]

theorem branchContext_fill (b : Branch) (inner : TermContext signature) (u : Term signature) :
    (branchContext b inner).fill u = dot (branchTerm b) (inner.fill u) := by
  show Term.app (.plain 1) (fun m => if m.val = 1 then inner.fill u else branchTerm b) =
    Term.app (.plain 1) (fun i => if i.val = 0 then branchTerm b else inner.fill u)
  refine congrArg (Term.app (.plain 1)) (funext fun m => ?_)
  have h₁ : m.val < 2 := m.isLt
  by_cases hm : m.val = 0
  · rw [ite_eq_right (by omega), ite_eq_left hm]
  · rw [ite_eq_left (by omega), ite_eq_right hm]

private theorem ground_unary {f : Nat} (hf : signature.arity f = 1) (k : Fin (signature.arity f))
    (args : Fin (signature.arity f) → Term signature) {inner : TermContext signature}
    (h : inner.Ground) : (TermContext.app f k args inner).Ground := by
  refine ⟨fun m hm => absurd (Fin.ext ?_) hm, h⟩
  have h₁ : m.val < signature.arity f := m.isLt
  have h₂ : k.val < signature.arity f := k.isLt
  omega

theorem noVar_branchTerm (b : Branch) (x : Nat) : ¬ (branchTerm b).HasVar x := by
  cases b
  · rintro ⟨i, -⟩
    exact Fin.elim0 i
  · rintro ⟨i, -⟩
    exact Fin.elim0 i

theorem locatedContext_ground (w : Fin n) {inner : TermContext signature} (h : inner.Ground) :
    (locatedContext w inner).Ground :=
  ground_unary rfl _ _ (ground_unary (arity_located w) _ _ h)

theorem branchContext_ground (b : Branch) {inner : TermContext signature} (h : inner.Ground) :
    (branchContext b inner).Ground :=
  ⟨fun _ _ x => noVar_branchTerm b x, h⟩

theorem underlying_coloured_located (β : Bool) (w : Fin n) {u : Term signature}
    (hu : PlainTerm u) :
    Term.underlying (coloured β (located w u)) = (locatedContext w .hole).fill u := by
  rw [locatedContext_fill]
  show Term.app (.plain 0)
    (fun _ => Term.app (.plain (6 + 2 * w.val)) (fun _ => Term.underlying u)) = _
  rw [hu.underlying_eq]
  rfl

theorem underlying_coloured_located_cons (β : Bool) (w : Fin n) (b : Branch) {u : Term signature}
    (hu : PlainTerm u) :
    Term.underlying (coloured β (located w (dot (branchTerm b) u))) =
      (locatedContext w (branchContext b .hole)).fill u := by
  rw [underlying_coloured_located β w (plainTerm_dot (plainTerm_branchTerm b) hu),
    locatedContext_fill, locatedContext_fill, branchContext_fill]
  rfl

/-- **A relocated link keeps its solutions**: both equations say that the routes agree
after the branch (`SameLinkSolutions.replace_context`). -/
theorem sameLinkSolutions_relocate (x x' : Fin n) (b : Branch) {u v : Term signature}
    (hu : PlainTerm u) (hv : PlainTerm v) (β β' : Bool) :
    SameLinkSolutions (coloured β (located x (dot (branchTerm b) u)))
      (coloured β' (located x (dot (branchTerm b) v)))
      (coloured β (located x' u)) (coloured β' (located x' v)) :=
  SameLinkSolutions.replace_context
    (locatedContext_ground x (branchContext_ground b (inner := .hole) trivial))
    (locatedContext_ground x' (inner := .hole) trivial) (underlying_coloured_located_cons β x b hu)
    (underlying_coloured_located_cons β' x b hv) (underlying_coloured_located β x' hu)
    (underlying_coloured_located β' x' hv)

/-! ### Lists of stars -/

theorem ofList_isSome_iff {σ : Signature} (L : List (RawStar σ)) (i : Nat) :
    ((RawConstellation.ofList L) i).isSome = true ↔ i < L.length := by
  show (L[i]?).isSome = true ↔ _
  cases h : L[i]? with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Nat.not_lt]
      exact List.getElem?_eq_none_iff.mp h
  | some s =>
      simp only [Option.isSome_some, true_iff]
      exact Nat.lt_of_not_le fun hle => by
        rw [List.getElem?_eq_none hle] at h
        cases h

/-- Stars found at two occurrences of the same entry are equal. -/
theorem starAt_eq_of_eq {σ : Signature} {Φ Ψ : RawConstellation σ} {o : Φ.Occurrence}
    {o' : Ψ.Occurrence} (h : Φ o.val = Ψ o'.val) : Φ.starAt o = Ψ.starAt o' :=
  Option.get_of_eq_some _ (h.trans (Option.some_get o'.property).symm)

/-- The star at an occurrence of a constellation is the one found there. -/
theorem starAt_of_eq_some {σ : Signature} {Φ : RawConstellation σ} {o : Φ.Occurrence}
    {s : RawStar σ} (h : Φ o.val = some s) : Φ.starAt o = s :=
  Option.get_of_eq_some _ h

/-- Where a move to the end sends a position: before `m` it stays, `m` goes to `len`, and
after `m` it moves back by one. -/
private def moveFwd (m len i : Nat) : Nat := if i < m then i else if i = m then len else i - 1

/-- And back. -/
private def moveBwd (m len j : Nat) : Nat := if j < m then j else if j = len then m else j + 1

/-- **Moving a star of a list to the end**, as a variant of it, is an equivalence of
presentations. -/
noncomputable def ofList_moveToEnd {σ : Signature} (A B : List (RawStar σ)) {a b : RawStar σ}
    (h : a.VariantMap b) :
    (RawConstellation.ofList (A ++ a :: B)).PresentationEquiv
      (RawConstellation.ofList (A ++ B ++ [b])) where
  occurrence :=
    { forward := fun o => ⟨moveFwd A.length (A.length + B.length) o.val, by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_cons] at ho
        refine (ofList_isSome_iff _ _).mpr ?_
        simp only [List.length_append, List.length_singleton, moveFwd]
        split
        · omega
        · split <;> omega⟩
      backward := fun o => ⟨moveBwd A.length (A.length + B.length) o.val, by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_singleton] at ho
        refine (ofList_isSome_iff _ _).mpr ?_
        simp only [List.length_append, List.length_cons, moveBwd]
        split
        · omega
        · split <;> omega⟩
      leftInv := fun o => Subtype.ext (by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_cons] at ho
        show moveBwd A.length (A.length + B.length) (moveFwd A.length (A.length + B.length) o.val) =
          o.val
        unfold moveFwd moveBwd
        by_cases h₁ : o.val < A.length
        · simp [h₁]
        · by_cases h₂ : o.val = A.length
          · have h₃ : ¬ A.length + B.length < A.length := by omega
            simp only [h₂, h₃, Nat.lt_irrefl, ↓reduceIte]
          · have h₃ : ¬ o.val - 1 < A.length := by omega
            have h₄ : ¬ o.val - 1 = A.length + B.length := by omega
            simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
            omega)
      rightInv := fun o => Subtype.ext (by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_singleton] at ho
        show moveFwd A.length (A.length + B.length) (moveBwd A.length (A.length + B.length) o.val) =
          o.val
        unfold moveFwd moveBwd
        by_cases h₁ : o.val < A.length
        · simp [h₁]
        · by_cases h₂ : o.val = A.length + B.length
          · have h₄ : ¬ A.length + B.length < A.length := by omega
            simp only [h₂, h₄, Nat.lt_irrefl, ↓reduceIte]
          · have h₃ : ¬ o.val + 1 < A.length := by omega
            have h₄ : ¬ o.val + 1 = A.length := by omega
            simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
            omega) }
  star o :=
    if h₁ : o.val < A.length then
      RawStar.VariantMap.ofEq (starAt_eq_of_eq (by
        show (A ++ a :: B)[o.val]? = (A ++ B ++ [b])[moveFwd A.length (A.length + B.length) o.val]?
        rw [show moveFwd A.length (A.length + B.length) o.val = o.val by simp [moveFwd, h₁],
          List.getElem?_append_left h₁, List.append_assoc, List.getElem?_append_left h₁]))
    else if h₂ : o.val = A.length then
      (RawStar.VariantMap.ofEq (starAt_of_eq_some (by
          show (A ++ a :: B)[o.val]? = some a
          rw [h₂, List.getElem?_append_right (Nat.le_refl _)]
          simp))).trans
        (h.trans (RawStar.VariantMap.ofEq (starAt_of_eq_some (by
          show (A ++ B ++ [b])[moveFwd A.length (A.length + B.length) o.val]? = some b
          rw [show moveFwd A.length (A.length + B.length) o.val = A.length + B.length by
              simp [moveFwd, h₂],
            List.getElem?_append_right (by simp)]
          simp)).symm))
    else
      RawStar.VariantMap.ofEq (starAt_eq_of_eq (by
        have ho := (ofList_isSome_iff _ _).mp o.property
        simp only [List.length_append, List.length_cons] at ho
        show (A ++ a :: B)[o.val]? = (A ++ B ++ [b])[moveFwd A.length (A.length + B.length) o.val]?
        rw [show moveFwd A.length (A.length + B.length) o.val = o.val - 1 by
            simp [moveFwd, h₁, h₂],
          List.getElem?_append_right (by omega), List.append_assoc,
          List.getElem?_append_right (by omega),
          show o.val - A.length = (o.val - 1 - A.length) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega)]))

/-- **A binary star with its rays swapped** is a variant of it. -/
def binaryStar_swap (a b : Term signature) : (binaryStar a b).VariantMap (binaryStar b a) where
  rays :=
    { forward := fun i => ⟨1 - i.val, by have := i.isLt; show 1 - i.val < 2; omega⟩
      backward := fun i => ⟨1 - i.val, by have := i.isLt; show 1 - i.val < 2; omega⟩
      leftInv := fun i => Fin.ext (by
        have : i.val < 2 := i.isLt
        show 1 - (1 - i.val) = i.val
        omega)
      rightInv := fun i => Fin.ext (by
        have : i.val < 2 := i.isLt
        show 1 - (1 - i.val) = i.val
        omega) }
  permutation := VariablePermutation.identity
  maps i := by
    refine (Term.rename_id _).trans ?_
    show (if i.val = 0 then a else b) = if 1 - i.val = 0 then b else a
    have : i.val < 2 := i.isLt
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, ite_eq_right (by omega)]
    · rw [ite_eq_right hi, ite_eq_left (by omega)]

end Terms

namespace ProofStructure

/-! ## Counting -/

section Counting

/-- The sum of `w` over a list, as a left fold. -/
private def total {α : Type} (w : α → Nat) (L : List α) : Nat :=
  L.foldl (fun k a => k + w a) 0

private theorem foldl_add {α : Type} (w : α → Nat) :
    ∀ (L : List α) (a : Nat), L.foldl (fun k e => k + w e) a = a + total w L
  | [], a => by simp [total]
  | e :: L, a => by
      simp only [List.foldl_cons, total]
      rw [foldl_add w L, foldl_add w L (0 + w e)]
      omega

private theorem total_append {α : Type} (w : α → Nat) (L₁ L₂ : List α) :
    total w (L₁ ++ L₂) = total w L₁ + total w L₂ := by
  unfold total
  rw [List.foldl_append, foldl_add]
  rfl

private theorem total_cons {α : Type} (w : α → Nat) (e : α) (L : List α) :
    total w (e :: L) = w e + total w L := by
  unfold total
  rw [List.foldl_cons, foldl_add]
  simp only [total]
  omega

private theorem le_total {α : Type} (w : α → Nat) {L : List α} {e : α} (he : e ∈ L) :
    w e ≤ total w L := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem he
  rw [total_append, total_cons]
  omega

/-- Two entries of a list, the second one in the list with the first erased, count twice. -/
private theorem add_le_total {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat) {L : List α}
    {e e' : α} (he : e ∈ L) (he' : e' ∈ L.erase e) : w e + w e' ≤ total w L := by
  obtain ⟨L₁, L₂, -, rfl, hE⟩ := List.exists_erase_eq he
  rw [hE] at he'
  have h := le_total w he'
  rw [total_append] at h
  rw [total_append, total_cons]
  omega

private theorem length_filter_eq_total {α : Type} (P : α → Bool) :
    ∀ L : List α, (L.filter P).length = total (fun a => if P a then 1 else 0) L
  | [] => rfl
  | a :: L => by
      rw [total_cons, ← length_filter_eq_total P L]
      by_cases h : P a = true
      · simp [h]
        omega
      · simp [h]

private theorem foldl_assoc3 {α : Type} (f g : α → Nat) :
    ∀ (L : List α) (a : Nat),
      L.foldl (fun k e => k + f e + g e) a = L.foldl (fun k e => k + (f e + g e)) a
  | [], _ => rfl
  | e :: L, a => by
      simp only [List.foldl_cons]
      rw [Nat.add_assoc]
      exact foldl_assoc3 f g L _

/-- How many of a link's premises are `v`. -/
private def premCount (v : Fin n) (l : BinaryLink n) : Nat :=
  (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)

/-- How many of an edge's ends are `v`. -/
private def endCount (v : Fin n) (e : Edge n) : Nat :=
  (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

/-- How many links have the conclusion `v`. -/
private def principalCount (v : Fin n) (l : BinaryLink n) : Nat :=
  if (l.principal == v) = true then 1 else 0

private theorem useCount_eq' (p : ProofStructure n) (v : Fin n) :
    p.useCount v = total (premCount v) (p.tensors ++ p.pars) + total (endCount v) p.cuts := by
  unfold useCount total premCount endCount
  rw [foldl_assoc3 (fun l : BinaryLink n => if l.left = v then 1 else 0)
      (fun l => if l.right = v then 1 else 0),
    foldl_assoc3 (fun e : Edge n => if e.1 = v then 1 else 0) (fun e => if e.2 = v then 1 else 0)]

private theorem introCount_eq' (p : ProofStructure n) (v : Fin n) :
    p.introCount v = total (endCount v) p.axioms + total (principalCount v) p.tensors +
      total (principalCount v) p.pars := by
  unfold introCount
  rw [length_filter_eq_total, length_filter_eq_total]
  unfold total endCount principalCount
  rw [foldl_assoc3 (fun e : Edge n => if e.1 = v then 1 else 0) (fun e => if e.2 = v then 1 else 0)]

private theorem counts_live {p : ProofStructure n} (hwf : p.WellFormed = true) {v : Fin n}
    (hv : v ∈ p.live) : p.introCount v = 1 ∧ p.useCount v ≤ 1 :=
  ((wellFormed_iff p).mp hwf).2.2.2.2 v hv

end Counting

/-! ## A tensor/par redex -/

section Redex

variable {p : ProofStructure n} {t q : BinaryLink n}

/-- **The cut of a tensor/par redex**, as the list stores it: `(x, y)` or `(y, x)`, for the
conclusions `x` of `t` and `y` of `q`. -/
def redexCut (p : ProofStructure n) (t q : BinaryLink n) : Edge n :=
  if p.cuts.contains (t.principal, q.principal) then (t.principal, q.principal)
  else (q.principal, t.principal)

theorem redexCut_mem (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true) :
    p.redexCut t q ∈ p.cuts := by
  unfold redexCut
  unfold hasUndirectedEdge at hcut
  by_cases h : p.cuts.contains (t.principal, q.principal) = true
  · simp only [h, ↓reduceIte]
    exact List.contains_iff_mem.mp h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true] at hcut
    exact List.contains_iff_mem.mp (hcut.resolve_left h)

theorem redexCut_cases (p : ProofStructure n) (t q : BinaryLink n) :
    p.redexCut t q = (t.principal, q.principal) ∨ p.redexCut t q = (q.principal, t.principal) := by
  unfold redexCut
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The cuts the step keeps are the list with the redex's cut erased. -/
theorem eraseUndirectedEdge_eq_erase (p : ProofStructure n) (t q : BinaryLink n) :
    eraseUndirectedEdge p.cuts t.principal q.principal = p.cuts.erase (p.redexCut t q) := by
  unfold eraseUndirectedEdge redexCut
  split <;> rfl

theorem mem_redexCut_left (p : ProofStructure n) (t q : BinaryLink n) :
    (p.redexCut t q).1 = t.principal ∨ (p.redexCut t q).2 = t.principal := by
  rcases redexCut_cases p t q with h | h <;> rw [h] <;> simp

theorem mem_redexCut_right (p : ProofStructure n) (t q : BinaryLink n) :
    (p.redexCut t q).1 = q.principal ∨ (p.redexCut t q).2 = q.principal := by
  rcases redexCut_cases p t q with h | h <;> rw [h] <;> simp

variable (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)

include hwf hcut in
/-- **The tensor's conclusion is a root**: it is a premise of the cut. -/
theorem parent?_tensor_principal : p.parent? t.principal = none :=
  parent?_eq_none_of_mem_cuts hwf (redexCut_mem hcut) (mem_redexCut_left p t q)

include hwf hcut in
/-- **The par's conclusion is a root.** -/
theorem parent?_par_principal : p.parent? q.principal = none :=
  parent?_eq_none_of_mem_cuts hwf (redexCut_mem hcut) (mem_redexCut_right p t q)

include ht in
theorem tensor_mem_links : t ∈ p.tensors ++ p.pars := List.mem_append_left _ ht

include hq in
theorem par_mem_links : q ∈ p.tensors ++ p.pars := List.mem_append_right _ hq

include hwf in
theorem principal_live {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) : l.principal ∈ p.live :=
  (((wellFormed_iff p).mp hwf).2.2.1 l hl).1

include hwf ht in
/-- **A position has one introducer**: a tensor or par link with the tensor's conclusion is
the tensor, and is not a par. -/
theorem eq_tensor_of_principal {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars)
    (h : l.principal = t.principal) : l = t := by
  have hc := (counts_live hwf (principal_live hwf (tensor_mem_links ht))).1
  rw [introCount_eq'] at hc
  have h1 : principalCount t.principal t ≤ total (principalCount t.principal) p.tensors :=
    le_total _ ht
  have ht1 : principalCount t.principal t = 1 := by simp [principalCount]
  rcases List.mem_append.mp hl with hl | hl
  · refine Classical.byContradiction fun hne => ?_
    have h2 := add_le_total (principalCount t.principal) ht
      ((List.mem_erase_of_ne hne).mpr hl)
    have hl1 : principalCount t.principal l = 1 := by simp [principalCount, h]
    omega
  · have h2 := le_total (principalCount t.principal) hl
    have hl1 : principalCount t.principal l = 1 := by simp [principalCount, h]
    omega

include hwf hq in
/-- **The par is the only link with its conclusion.** -/
theorem eq_par_of_principal {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars)
    (h : l.principal = q.principal) : l = q := by
  have hc := (counts_live hwf (principal_live hwf (par_mem_links hq))).1
  rw [introCount_eq'] at hc
  have h1 : principalCount q.principal q ≤ total (principalCount q.principal) p.pars :=
    le_total _ hq
  have hq1 : principalCount q.principal q = 1 := by simp [principalCount]
  rcases List.mem_append.mp hl with hl | hl
  · have h2 := le_total (principalCount q.principal) hl
    have hl1 : principalCount q.principal l = 1 := by simp [principalCount, h]
    omega
  · refine Classical.byContradiction fun hne => ?_
    have h2 := add_le_total (principalCount q.principal) hq
      ((List.mem_erase_of_ne hne).mpr hl)
    have hl1 : principalCount q.principal l = 1 := by simp [principalCount, h]
    omega

include hwf ht in
/-- The tensor is not a par. -/
theorem tensor_not_mem_pars : t ∉ p.pars := by
  intro htp
  have hc := (counts_live hwf (principal_live hwf (tensor_mem_links ht))).1
  rw [introCount_eq'] at hc
  have h1 := le_total (principalCount t.principal) ht
  have h2 := le_total (principalCount t.principal) htp
  have ht1 : principalCount t.principal t = 1 := by simp [principalCount]
  omega

include hwf hq in
/-- The par is not a tensor. -/
theorem par_not_mem_tensors : q ∉ p.tensors := by
  intro hqt
  have hc := (counts_live hwf (principal_live hwf (par_mem_links hq))).1
  rw [introCount_eq'] at hc
  have h1 := le_total (principalCount q.principal) hq
  have h2 := le_total (principalCount q.principal) hqt
  have hq1 : principalCount q.principal q = 1 := by simp [principalCount]
  omega

include hwf ht in
/-- The tensor occurs once among the tensors. -/
theorem tensor_not_mem_erase : t ∉ p.tensors.erase t := by
  intro h
  have hc := (counts_live hwf (principal_live hwf (tensor_mem_links ht))).1
  rw [introCount_eq'] at hc
  have h2 := add_le_total (principalCount t.principal) ht h
  have ht1 : principalCount t.principal t = 1 := by simp [principalCount]
  omega

include hwf hq in
/-- The par occurs once among the pars. -/
theorem par_not_mem_erase : q ∉ p.pars.erase q := by
  intro h
  have hc := (counts_live hwf (principal_live hwf (par_mem_links hq))).1
  rw [introCount_eq'] at hc
  have h2 := add_le_total (principalCount q.principal) hq h
  have hq1 : principalCount q.principal q = 1 := by simp [principalCount]
  omega

include hwf ht hq in
/-- **The two conclusions differ.** -/
theorem tensor_principal_ne_par_principal : t.principal ≠ q.principal := by
  intro h
  exact tensor_not_mem_pars hwf ht (eq_par_of_principal hwf hq (tensor_mem_links ht) h ▸ hq)

include hwf ht in
/-- **The tensor's conclusion is not an atom**: it is introduced by the tensor alone. -/
theorem isAtom_tensor_principal : p.IsAtom t.principal = false := by
  cases h : p.IsAtom t.principal
  · rfl
  · exfalso
    obtain ⟨e, he, hend⟩ := List.any_eq_true.mp h
    have hc := (counts_live hwf (principal_live hwf (tensor_mem_links ht))).1
    rw [introCount_eq'] at hc
    have h1 := le_total (endCount t.principal) he
    have h2 := le_total (principalCount t.principal) ht
    have ht1 : principalCount t.principal t = 1 := by simp [principalCount]
    have he1 : 1 ≤ endCount t.principal e := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hend
      rcases hend with h' | h' <;> simp [endCount, h']
    omega

include hwf hq in
/-- **The par's conclusion is not an atom.** -/
theorem isAtom_par_principal : p.IsAtom q.principal = false := by
  cases h : p.IsAtom q.principal
  · rfl
  · exfalso
    obtain ⟨e, he, hend⟩ := List.any_eq_true.mp h
    have hc := (counts_live hwf (principal_live hwf (par_mem_links hq))).1
    rw [introCount_eq'] at hc
    have h1 := le_total (endCount q.principal) he
    have h2 := le_total (principalCount q.principal) hq
    have hq1 : principalCount q.principal q = 1 := by simp [principalCount]
    have he1 : 1 ≤ endCount q.principal e := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hend
      rcases hend with h' | h' <;> simp [endCount, h']
    omega

/-- **What `parent?` returns**: a link of which the position is a premise, on that side. -/
theorem parent?_spec {c w : Fin n} {b : Branch} (h : p.parent? c = some (w, b)) :
    ∃ l ∈ p.tensors ++ p.pars, l.principal = w ∧ l.premise b = c := by
  unfold parent? at h
  cases hf : (p.tensors ++ p.pars).find? (fun l => l.left == c || l.right == c) with
  | none => simp [hf] at h
  | some l =>
      rw [hf] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨l, List.mem_of_find?_eq_some hf, rfl, ?_⟩
      have hp := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      by_cases hl : l.left = c
      · simp [hl, BinaryLink.premise]
      · simp only [beq_iff_eq, hl, ↓reduceIte, BinaryLink.premise]
        exact hp.resolve_left hl

include hwf ht in
/-- **A position whose parent is the tensor's conclusion is a premise of the tensor.** -/
theorem eq_premise_of_parent?_tensor {c : Fin n} {b : Branch}
    (h : p.parent? c = some (t.principal, b)) : c = t.premise b := by
  obtain ⟨l, hl, hlp, hlb⟩ := parent?_spec h
  rw [← hlb, eq_tensor_of_principal hwf ht hl hlp]

include hwf hq in
/-- **A position whose parent is the par's conclusion is a premise of the par.** -/
theorem eq_premise_of_parent?_par {c : Fin n} {b : Branch}
    (h : p.parent? c = some (q.principal, b)) : c = q.premise b := by
  obtain ⟨l, hl, hlp, hlb⟩ := parent?_spec h
  rw [← hlb, eq_par_of_principal hwf hq hl hlp]

include hwf ht in
/-- The tensor's premises differ. -/
theorem tensor_premise_inj {b b' : Branch} (h : t.premise b = t.premise b') : b = b' := by
  have h₁ := parent?_premise hwf (tensor_mem_links ht) b
  have h₂ := parent?_premise hwf (tensor_mem_links ht) b'
  rw [h] at h₁
  rw [h₁] at h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h₂
  exact h₂.2

include hwf hq in
/-- The par's premises differ. -/
theorem par_premise_inj {b b' : Branch} (h : q.premise b = q.premise b') : b = b' := by
  have h₁ := parent?_premise hwf (par_mem_links hq) b
  have h₂ := parent?_premise hwf (par_mem_links hq) b'
  rw [h] at h₁
  rw [h₁] at h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h₂
  exact h₂.2

include hwf ht hq in
/-- A premise of the tensor is not a premise of the par. -/
theorem tensor_premise_ne_par_premise (b b' : Branch) : t.premise b ≠ q.premise b' := by
  intro h
  have h₁ := parent?_premise hwf (tensor_mem_links ht) b
  have h₂ := parent?_premise hwf (par_mem_links hq) b'
  rw [h, h₂] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  exact tensor_principal_ne_par_principal hwf ht hq h₁.1.symm

include hwf ht in
/-- **A root is not a premise of the tensor.** -/
theorem ne_tensor_premise_of_root {w : Fin n} (hw : p.parent? w = none) (b : Branch) :
    w ≠ t.premise b := by
  rintro rfl
  rw [parent?_premise hwf (tensor_mem_links ht) b] at hw
  cases hw

include hwf hq in
/-- **A root is not a premise of the par.** -/
theorem ne_par_premise_of_root {w : Fin n} (hw : p.parent? w = none) (b : Branch) :
    w ≠ q.premise b := by
  rintro rfl
  rw [parent?_premise hwf (par_mem_links hq) b] at hw
  cases hw

private theorem endCount_pos {e : Edge n} {w : Fin n} (hw : e.1 = w ∨ e.2 = w) :
    1 ≤ endCount w e := by
  rcases hw with h | h <;> simp [endCount, h]

include hwf hcut in
/-- **No other cut has a premise of the redex's cut**: each position is the source of at
most one link. -/
theorem not_mem_erase_redexCut {e : Edge n} (he : e ∈ p.cuts.erase (p.redexCut t q)) {w : Fin n}
    (hw₀ : (p.redexCut t q).1 = w ∨ (p.redexCut t q).2 = w) (hw : e.1 = w ∨ e.2 = w) : False := by
  have hlive : w ∈ p.live := by
    have h := ((wellFormed_iff p).mp hwf).2.2.2.1 _ (redexCut_mem hcut)
    rcases hw₀ with rfl | rfl
    · exact h.1
    · exact h.2.1
  have hu := (counts_live hwf hlive).2
  rw [useCount_eq'] at hu
  have h2 := add_le_total (endCount w) (redexCut_mem hcut) he
  have h₀ := endCount_pos hw₀
  have h₁ := endCount_pos hw
  omega

end Redex


/-! ## Parents and addresses in the reduct -/

section Reduct

variable {p : ProofStructure n} {t q : BinaryLink n}

/-- `find?` ignores an erased element that fails the predicate. -/
private theorem find?_erase_of_false {α : Type} [BEq α] [LawfulBEq α] {P : α → Bool} {a : α}
    (ha : P a = false) : ∀ L : List α, (L.erase a).find? P = L.find? P
  | [] => rfl
  | b :: L => by
      by_cases hb : b = a
      · subst hb
        rw [List.erase_cons_head]
        simp [ha]
      · rw [List.erase_cons_tail (by simpa using hb)]
        simp only [List.find?_cons]
        rw [find?_erase_of_false ha L]

/-- **A position that is a premise of neither the tensor nor the par keeps its parent.** -/
theorem parent?_reduceTensorPar_of_ne {c : Fin n} (hct : ∀ b, c ≠ t.premise b)
    (hcq : ∀ b, c ≠ q.premise b) : (p.reduceTensorPar t q).parent? c = p.parent? c := by
  have hPt : (t.left == c || t.right == c) = false := by
    have h₁ := hct .left
    have h₂ := hct .right
    simp only [BinaryLink.premise] at h₁ h₂
    simp [Ne.symm h₁, Ne.symm h₂]
  have hPq : (q.left == c || q.right == c) = false := by
    have h₁ := hcq .left
    have h₂ := hcq .right
    simp only [BinaryLink.premise] at h₁ h₂
    simp [Ne.symm h₁, Ne.symm h₂]
  have hfind : (p.tensors.erase t ++ p.pars.erase q).find? (fun l => l.left == c || l.right == c) =
      (p.tensors ++ p.pars).find? (fun l => l.left == c || l.right == c) := by
    rw [List.find?_append, List.find?_append,
      find?_erase_of_false (P := fun l : BinaryLink n => l.left == c || l.right == c) hPt,
      find?_erase_of_false (P := fun l : BinaryLink n => l.left == c || l.right == c) hPq]
  unfold parent?
  exact congrArg (fun o => match o with
    | none => none
    | some l => some (l.principal, if l.left == c then Branch.left else Branch.right)) hfind

variable (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)

include hwf ht in
/-- **The tensor's premises are roots of the reduct.** -/
theorem parent?_reduceTensorPar_tensor_premise (b : Branch) :
    (p.reduceTensorPar t q).parent? (t.premise b) = none := by
  have hnone : (p.tensors.erase t ++ p.pars.erase q).find?
      (fun l => l.left == t.premise b || l.right == t.premise b) = none := by
    rw [List.find?_eq_none]
    intro l hl hP
    have hl' : l ∈ p.tensors ++ p.pars := by
      rcases List.mem_append.mp hl with h | h
      · exact List.mem_append_left _ (List.mem_of_mem_erase h)
      · exact List.mem_append_right _ (List.mem_of_mem_erase h)
    obtain ⟨b', hb'⟩ : ∃ b', l.premise b' = t.premise b := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hP
      rcases hP with h | h
      · exact ⟨.left, h⟩
      · exact ⟨.right, h⟩
    have h₁ := parent?_premise hwf hl' b'
    rw [hb', parent?_premise hwf (tensor_mem_links ht) b] at h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁
    have hlt := eq_tensor_of_principal hwf ht hl' h₁.1.symm
    subst hlt
    rcases List.mem_append.mp hl with h | h
    · exact tensor_not_mem_erase hwf ht h
    · exact tensor_not_mem_pars hwf ht (List.mem_of_mem_erase h)
  unfold parent?
  exact (congrArg (fun o => match o with
    | none => none
    | some l => some (l.principal,
        if l.left == t.premise b then Branch.left else Branch.right)) hnone).trans rfl

include hwf hq in
/-- **The par's premises are roots of the reduct.** -/
theorem parent?_reduceTensorPar_par_premise (b : Branch) :
    (p.reduceTensorPar t q).parent? (q.premise b) = none := by
  have hnone : (p.tensors.erase t ++ p.pars.erase q).find?
      (fun l => l.left == q.premise b || l.right == q.premise b) = none := by
    rw [List.find?_eq_none]
    intro l hl hP
    have hl' : l ∈ p.tensors ++ p.pars := by
      rcases List.mem_append.mp hl with h | h
      · exact List.mem_append_left _ (List.mem_of_mem_erase h)
      · exact List.mem_append_right _ (List.mem_of_mem_erase h)
    obtain ⟨b', hb'⟩ : ∃ b', l.premise b' = q.premise b := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hP
      rcases hP with h | h
      · exact ⟨.left, h⟩
      · exact ⟨.right, h⟩
    have h₁ := parent?_premise hwf hl' b'
    rw [hb', parent?_premise hwf (par_mem_links hq) b] at h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁
    have hlq := eq_par_of_principal hwf hq hl' h₁.1.symm
    subst hlq
    rcases List.mem_append.mp hl with h | h
    · exact par_not_mem_tensors hwf hq (List.mem_of_mem_erase h)
    · exact par_not_mem_erase hwf hq h
  unfold parent?
  exact (congrArg (fun o => match o with
    | none => none
    | some l => some (l.principal,
        if l.left == q.premise b then Branch.left else Branch.right)) hnone).trans rfl

include hwf ht hq in
/-- A root of `p` is a root of the reduct. -/
theorem parent?_reduceTensorPar_of_root {v : Fin n} (h : p.parent? v = none) :
    (p.reduceTensorPar t q).parent? v = none := by
  rw [parent?_reduceTensorPar_of_ne (fun b => ne_tensor_premise_of_root hwf ht h b)
    (fun b => ne_par_premise_of_root hwf hq h b), h]

/-- **A climb ends at a root.** -/
theorem parent?_of_climb : ∀ (fuel : Nat) (v : Fin n) (path : List Branch) (w : Fin n)
    (π : List Branch), p.climb fuel v path = some (w, π) → p.parent? w = none
  | 0, v, path, w, π, h => by
      cases hv : p.parent? v with
      | none =>
          simp only [climb, hv, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact hv
      | some _ => simp [climb, hv] at h
  | fuel + 1, v, path, w, π, h => by
      cases hv : p.parent? v with
      | none =>
          simp only [climb, hv, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact hv
      | some wb =>
          obtain ⟨w', b⟩ := wb
          simp only [climb, hv] at h
          exact parent?_of_climb fuel w' (b :: path) w π h

/-- **An address is at a root.** -/
theorem parent?_of_address {a w : Fin n} {π : List Branch} (h : p.address? a = some (w, π)) :
    p.parent? w = none := by
  unfold address? at h
  split at h
  · exact parent?_of_climb n a [] w π h
  · cases h

/-- From a root, a climb stops at once. -/
theorem climb_of_root {v : Fin n} (h : p.parent? v = none) :
    ∀ (fuel : Nat) (path : List Branch), p.climb fuel v path = some (v, path)
  | 0, _ => by simp [climb, h]
  | _ + 1, _ => by simp [climb, h]

include hwf ht hq hcut in
/-- **Climbing in the reduct.** A climb of `p` that ends at the tensor's conclusion, through
its premise `b`, ends at that premise in the reduct; likewise for the par; any other climb
is unchanged. -/
theorem climb_reduceTensorPar :
    ∀ (fuel : Nat) (v : Fin n) (path : List Branch) (w : Fin n) (π : List Branch),
      v ≠ t.principal → v ≠ q.principal → p.climb fuel v path = some (w, π) →
      (w = t.principal ∧ ∃ b ρ, π = b :: ρ ∧
          (p.reduceTensorPar t q).climb fuel v path = some (t.premise b, ρ)) ∨
        (w = q.principal ∧ ∃ b ρ, π = b :: ρ ∧
          (p.reduceTensorPar t q).climb fuel v path = some (q.premise b, ρ)) ∨
        (w ≠ t.principal ∧ w ≠ q.principal ∧
          (p.reduceTensorPar t q).climb fuel v path = some (w, π)) := by
  have hroot : ∀ {v : Fin n} (fuel : Nat) (path : List Branch) {w : Fin n} {π : List Branch},
      v ≠ t.principal → v ≠ q.principal → p.parent? v = none →
      p.climb fuel v path = some (w, π) →
      (w ≠ t.principal ∧ w ≠ q.principal ∧
        (p.reduceTensorPar t q).climb fuel v path = some (w, π)) := by
    intro v fuel path w π hvx hvy hv h
    rw [climb_of_root hv] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hvx, hvy, climb_of_root (parent?_reduceTensorPar_of_root hwf ht hq hv) fuel path⟩
  intro fuel
  induction fuel with
  | zero =>
      intro v path w π hvx hvy h
      cases hv : p.parent? v with
      | none => exact Or.inr (Or.inr (hroot 0 path hvx hvy hv h))
      | some _ => simp [climb, hv] at h
  | succ fuel ih =>
      intro v path w π hvx hvy h
      cases hv : p.parent? v with
      | none => exact Or.inr (Or.inr (hroot (fuel + 1) path hvx hvy hv h))
      | some wb =>
          obtain ⟨w', b⟩ := wb
          have h' : p.climb fuel w' (b :: path) = some (w, π) := by
            simpa only [climb, hv] using h
          by_cases hwx : w' = t.principal
          · subst hwx
            have hvt := eq_premise_of_parent?_tensor hwf ht hv
            rw [climb_of_root (parent?_tensor_principal hwf hcut)] at h'
            simp only [Option.some.injEq, Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl⟩ := h'
            refine Or.inl ⟨rfl, b, path, rfl, ?_⟩
            rw [hvt]
            exact climb_of_root (parent?_reduceTensorPar_tensor_premise hwf ht b) _ _
          by_cases hwy : w' = q.principal
          · subst hwy
            have hvq := eq_premise_of_parent?_par hwf hq hv
            rw [climb_of_root (parent?_par_principal hwf hcut)] at h'
            simp only [Option.some.injEq, Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl⟩ := h'
            refine Or.inr (Or.inl ⟨rfl, b, path, rfl, ?_⟩)
            rw [hvq]
            exact climb_of_root (parent?_reduceTensorPar_par_premise hwf hq b) _ _
          have hv' : (p.reduceTensorPar t q).parent? v = some (w', b) := by
            rw [parent?_reduceTensorPar_of_ne, hv]
            · intro b' hb'
              rw [hb', parent?_premise hwf (tensor_mem_links ht) b'] at hv
              simp only [Option.some.injEq, Prod.mk.injEq] at hv
              exact hwx hv.1.symm
            · intro b' hb'
              rw [hb', parent?_premise hwf (par_mem_links hq) b'] at hv
              simp only [Option.some.injEq, Prod.mk.injEq] at hv
              exact hwy hv.1.symm
          have hstep : (p.reduceTensorPar t q).climb (fuel + 1) v path =
              (p.reduceTensorPar t q).climb fuel w' (b :: path) := by
            simp only [climb, hv']
          rw [hstep]
          exact ih w' (b :: path) w π hwx hwy h'

include hwf ht hq hcut in
/-- **Addresses in the reduct** (ES2022 Def 4.9). An atom above a premise `b` of the tensor
has the address `(x, b :: ρ)` in `p` and `(x_b, ρ)` in the reduct; likewise for the par;
every other address is unchanged. -/
theorem address?_reduceTensorPar {a w : Fin n} {π : List Branch}
    (h : p.address? a = some (w, π)) :
    (w = t.principal ∧ ∃ b ρ, π = b :: ρ ∧
        (p.reduceTensorPar t q).address? a = some (t.premise b, ρ)) ∨
      (w = q.principal ∧ ∃ b ρ, π = b :: ρ ∧
        (p.reduceTensorPar t q).address? a = some (q.premise b, ρ)) ∨
      (w ≠ t.principal ∧ w ≠ q.principal ∧
        (p.reduceTensorPar t q).address? a = some (w, π)) := by
  have hatom : p.IsAtom a = true := by
    cases ha : p.IsAtom a
    · simp [address?, ha] at h
    · rfl
  have hax : a ≠ t.principal := by
    rintro rfl
    rw [isAtom_tensor_principal hwf ht] at hatom
    cases hatom
  have hay : a ≠ q.principal := by
    rintro rfl
    rw [isAtom_par_principal hwf hq] at hatom
    cases hatom
  have hclimb : p.climb n a [] = some (w, π) := by simpa [address?, hatom] using h
  have hatom' : (p.reduceTensorPar t q).IsAtom a = true := hatom
  have key : (p.reduceTensorPar t q).address? a = (p.reduceTensorPar t q).climb n a [] := by
    simp [address?, hatom']
  rw [key]
  exact climb_reduceTensorPar hwf ht hq hcut n a [] w π hax hay hclimb

end Reduct

/-! ## Rays of the translation -/

section Rays

variable {p : ProofStructure n}

/-- **A ray of a union of two lists of stars** is a ray of a star of one of them. -/
theorem ray_disjointUnion_ofList {M L : List (RawStar signature)} {k : Nat}
    (r : IndexedRay ((RawConstellation.ofList M).disjointUnion (RawConstellation.ofList L)) k) :
    (k % 2 = 0 ∧ ∃ s ∈ M, ∃ j, r.value = s.2 j) ∨ (k % 2 = 1 ∧ ∃ s ∈ L, ∃ j, r.value = s.2 j) := by
  have hf := r.found
  unfold RawConstellation.disjointUnion RawConstellation.ofList at hf
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at hf
    exact Or.inl ⟨hk, ⟨r.count, r.star⟩, List.mem_of_getElem? hf, r.index, rfl⟩
  · simp only [hk, ↓reduceIte] at hf
    exact Or.inr ⟨by omega, ⟨r.count, r.star⟩, List.mem_of_getElem? hf, r.index, rfl⟩

/-- **A ray of the vehicle is an atom's ray**, `+c.p_w(π·X)` for its address `(w, π)`. -/
theorem vehicle_ray {M : List (RawStar signature)} (hM : p.axioms.mapM p.axiomStar? = some M)
    {s : RawStar signature} (hs : s ∈ M) (j : Fin s.1) :
    ∃ a w π, p.address? a = some (w, π) ∧ s.2 j = coloured true (located w (pathTerm π)) := by
  obtain ⟨e, -, he⟩ := List.exists_of_mapM_eq_some hM s hs
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := axiomStar?_eq_some he
  change ∃ a w π, _ ∧ (if j.val = 0 then coloured true (located c₁ (pathTerm π₁))
    else coloured true (located c₂ (pathTerm π₂))) = _
  by_cases hj : j.val = 0
  · exact ⟨e.1, c₁, π₁, h₁, by rw [ite_eq_left hj]⟩
  · exact ⟨e.2, c₂, π₂, h₂, by rw [ite_eq_right hj]⟩

/-- **A ray of a cut star** is `−c.p_w(X)` at one of its ends. -/
theorem cutStar_ray (e : Edge n) (j : Fin (cutStar e).1) :
    ∃ w, (e.1 = w ∨ e.2 = w) ∧ (cutStar e).2 j = coloured false (located w X) := by
  change ∃ w, _ ∧ (if j.val = 0 then coloured false (located e.1 X)
    else coloured false (located e.2 X)) = _
  by_cases hj : j.val = 0
  · exact ⟨e.1, Or.inl rfl, by rw [ite_eq_left hj]⟩
  · exact ⟨e.2, Or.inr rfl, by rw [ite_eq_right hj]⟩

/-- **An atom's ray at each address**, in any union with the vehicle on the left. -/
theorem exists_vehicleRay {M : List (RawStar signature)} (hM : p.axioms.mapM p.axiomStar? = some M)
    (C : RawConstellation signature) {a w : Fin n} {π : List Branch}
    (ha : p.address? a = some (w, π)) :
    ∃ (j : Nat) (s : IndexedRay ((RawConstellation.ofList M).disjointUnion C) j),
      s.value = coloured true (located w (pathTerm π)) := by
  have hatom : p.IsAtom a = true := by
    cases h : p.IsAtom a
    · simp [address?, h] at ha
    · rfl
  obtain ⟨ax, hax, hend⟩ := List.any_eq_true.mp hatom
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hax
  obtain ⟨s, hs, hax'⟩ := List.mapM_getElem? hM hm
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := axiomStar?_eq_some hax'
  have hj : (RawConstellation.ofList M).disjointUnion C (2 * m) =
      some (binaryStar (coloured true (located c₁ (pathTerm π₁)))
        (coloured true (located c₂ (pathTerm π₂)))) := by
    rw [RawConstellation.disjointUnion_even]
    exact hs
  simp only [Bool.or_eq_true, beq_iff_eq] at hend
  rcases hend with rfl | rfl
  · rw [ha] at h₁
    cases h₁
    exact ⟨2 * m, ⟨2, _, hj, ⟨0, by decide⟩⟩, rfl⟩
  · rw [ha] at h₂
    cases h₂
    exact ⟨2 * m, ⟨2, _, hj, ⟨1, by decide⟩⟩, rfl⟩

/-- **A climb that takes no step stays where it started.** -/
theorem climb_path : ∀ (fuel : Nat) (v : Fin n) (path : List Branch) (w : Fin n)
    (π : List Branch), p.climb fuel v path = some (w, π) →
      (w = v ∧ π = path) ∨ path.length < π.length
  | 0, v, path, w, π, h => by
      cases hv : p.parent? v with
      | none =>
          simp only [climb, hv, Option.some.injEq, Prod.mk.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.symm⟩
      | some _ => simp [climb, hv] at h
  | fuel + 1, v, path, w, π, h => by
      cases hv : p.parent? v with
      | none =>
          simp only [climb, hv, Option.some.injEq, Prod.mk.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.symm⟩
      | some wb =>
          obtain ⟨w', b⟩ := wb
          simp only [climb, hv] at h
          rcases climb_path fuel w' (b :: path) w π h with ⟨-, rfl⟩ | hlt
          · exact Or.inr (by simp)
          · exact Or.inr (by simp at hlt; omega)

/-- **An address with an empty route is at the atom itself.** -/
theorem eq_of_address_nil {a w : Fin n} (h : p.address? a = some (w, [])) : w = a := by
  unfold address? at h
  split at h
  · rcases climb_path n a [] w [] h with ⟨hw, -⟩ | hlt
    · exact hw
    · simp at hlt
  · cases h

/-- An address belongs to an atom. -/
theorem isAtom_of_address {a w : Fin n} {π : List Branch} (h : p.address? a = some (w, π)) :
    p.IsAtom a = true := by
  cases ha : p.IsAtom a
  · simp [address?, ha] at h
  · rfl

end Rays

/-! ## Splitting the redex's cut star -/

section Split

variable {p : ProofStructure n} {t q : BinaryLink n} {M : List (RawStar signature)}

/-- **The cuts the step keeps.** -/
abbrev keptCuts (p : ProofStructure n) (t q : BinaryLink n) : List (Edge n) :=
  eraseUndirectedEdge p.cuts t.principal q.principal

/-- **The redex's cut star**, with the tensor's conclusion first: `[−c.p_x(X), −c.p_y(X)]`. -/
def redexStar (t q : BinaryLink n) : RawStar signature := cutStar (t.principal, q.principal)

/-- **The computational content with the redex's cut star last**, the tensor's
conclusion first, over the vehicle `M`. -/
def movedContent (p : ProofStructure n) (t q : BinaryLink n) (M : List (RawStar signature)) :
    RawConstellation signature :=
  (RawConstellation.ofList M).disjointUnion
    (RawConstellation.ofList ((keptCuts p t q).map cutStar ++ [redexStar t q]))

/-- **The content with the redex's cut star split** into its instances `[−c.p_x(l·X),
−c.p_y(l·X)]` and `[−c.p_x(r·X), −c.p_y(r·X)]`. -/
def splitContent (p : ProofStructure n) (t q : BinaryLink n) (M : List (RawStar signature)) :
    RawConstellation signature :=
  (RawConstellation.ofList M).disjointUnion
    (RawConstellation.ofList ((keptCuts p t q).map cutStar ++
      [shapes.instantiateStar true (redexStar t q), shapes.instantiateStar false (redexStar t q)]))

theorem movedContent_redex :
    movedContent p t q M (2 * (keptCuts p t q).length + 1) = some (redexStar t q) := by
  unfold movedContent
  rw [RawConstellation.disjointUnion_odd]
  show ((keptCuts p t q).map cutStar ++ [redexStar t q])[(keptCuts p t q).length]? = _
  rw [List.getElem?_append_right (by simp)]
  simp

theorem movedContent_fresh :
    movedContent p t q M (2 * (keptCuts p t q).length + 3) = none := by
  unfold movedContent
  rw [show 2 * (keptCuts p t q).length + 3 = 2 * ((keptCuts p t q).length + 1) + 1 by omega,
    RawConstellation.disjointUnion_odd]
  show ((keptCuts p t q).map cutStar ++ [redexStar t q])[(keptCuts p t q).length + 1]? = _
  rw [List.getElem?_eq_none (by simp)]

theorem splitContent_left :
    splitContent p t q M (2 * (keptCuts p t q).length + 1) =
      some (shapes.instantiateStar true (redexStar t q)) := by
  unfold splitContent
  rw [RawConstellation.disjointUnion_odd]
  show ((keptCuts p t q).map cutStar ++ [shapes.instantiateStar true (redexStar t q),
    shapes.instantiateStar false (redexStar t q)])[(keptCuts p t q).length]? = _
  rw [List.getElem?_append_right (by simp)]
  simp

theorem splitContent_right :
    splitContent p t q M (2 * (keptCuts p t q).length + 3) =
      some (shapes.instantiateStar false (redexStar t q)) := by
  unfold splitContent
  rw [show 2 * (keptCuts p t q).length + 3 = 2 * ((keptCuts p t q).length + 1) + 1 by omega,
    RawConstellation.disjointUnion_odd]
  show ((keptCuts p t q).map cutStar ++ [shapes.instantiateStar true (redexStar t q),
    shapes.instantiateStar false (redexStar t q)])[(keptCuts p t q).length + 1]? = _
  rw [List.getElem?_append_right (by simp)]
  simp

theorem splitContent_other {k : Nat} (hi : k ≠ 2 * (keptCuts p t q).length + 1)
    (hj : k ≠ 2 * (keptCuts p t q).length + 3) :
    splitContent p t q M k = movedContent p t q M k := by
  unfold splitContent movedContent RawConstellation.disjointUnion RawConstellation.ofList
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    have hne₁ : k / 2 ≠ (keptCuts p t q).length := fun h => hi (by omega)
    have hne₂ : k / 2 ≠ (keptCuts p t q).length + 1 := fun h => hj (by omega)
    by_cases hlt : k / 2 < (keptCuts p t q).length
    · rw [List.getElem?_append_left (by simpa using hlt),
        List.getElem?_append_left (by simpa using hlt)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The rays of the redex's cut star: `−c.p_x(X)` and `−c.p_y(X)`. -/
theorem redexStar_ray {k : Nat} {R : RawConstellation signature} (r : IndexedRay R k)
    (h : R k = some (redexStar t q)) :
    r.value = coloured false (located t.principal X) ∨
      r.value = coloured false (located q.principal X) := by
  rw [IndexedRay.value_of_binaryStar r h]
  by_cases hr : r.index.val = 0
  · exact Or.inl (by rw [ite_eq_left hr])
  · exact Or.inr (by rw [ite_eq_right hr])

/-- **A ray of the moved content** is an atom's ray or a negative ray. -/
theorem movedContent_ray (hM : p.axioms.mapM p.axiomStar? = some M) {k : Nat}
    (s : IndexedRay (movedContent p t q M) k) :
    (∃ (a w : Fin n) (π : List Branch), p.address? a = some (w, π) ∧
        s.value = coloured true (located w (pathTerm π))) ∨
      ∃ w : Fin n, s.value = coloured false (located w X) := by
  rcases ray_disjointUnion_ofList s with ⟨-, st, hst, j, hj⟩ | ⟨-, st, hst, j, hj⟩
  · obtain ⟨a, w, π, ha, hv⟩ := vehicle_ray hM hst j
    exact Or.inl ⟨a, w, π, ha, hj.trans hv⟩
  · rcases List.mem_append.mp hst with hst | hst
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hst
      obtain ⟨w, -, hw⟩ := cutStar_ray e j
      exact Or.inr ⟨w, hj.trans hw⟩
    · rw [List.mem_singleton] at hst
      subst hst
      obtain ⟨w, -, hw⟩ := cutStar_ray _ j
      exact Or.inr ⟨w, hj.trans hw⟩

variable (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)
  (hM : p.axioms.mapM p.axiomStar? = some M)

include hwf ht in
/-- **An atom above the tensor's conclusion is above one of its premises**: its route is not
empty. -/
theorem route_cons_of_tensor {a : Fin n} {π : List Branch}
    (h : p.address? a = some (t.principal, π)) : ∃ b ρ, π = b :: ρ := by
  cases π with
  | nil =>
      have hwa := eq_of_address_nil h
      have hatom := isAtom_of_address h
      rw [← hwa, isAtom_tensor_principal hwf ht] at hatom
      cases hatom
  | cons b ρ => exact ⟨b, ρ, rfl⟩

include hwf hq in
/-- **An atom above the par's conclusion is above one of its premises.** -/
theorem route_cons_of_par {a : Fin n} {π : List Branch}
    (h : p.address? a = some (q.principal, π)) : ∃ b ρ, π = b :: ρ := by
  cases π with
  | nil =>
      have hwa := eq_of_address_nil h
      have hatom := isAtom_of_address h
      rw [← hwa, isAtom_par_principal hwf hq] at hatom
      cases hatom
  | cons b ρ => exact ⟨b, ρ, rfl⟩

include hwf ht hq hM in
/-- **A link of a ray of the redex's cut star forces a branch**: the ray is linked only to
atoms above the conclusion, whose routes start with a branch. -/
theorem link_redexStar {z : Fin n} (hz : z = t.principal ∨ z = q.principal) {k : Nat}
    (s : IndexedRay (movedContent p t q M) k)
    (hd : Dual selectC (coloured false (located z X)) s.value) :
    ∃ b, Dual selectC (shapes.instantiate b (coloured false (located z X))) s.value ∧
      shapes.Forces b (coloured false (located z X)) s.value := by
  rcases movedContent_ray hM s with ⟨a, w, π, ha, hs⟩ | ⟨w, hs⟩
  · rw [hs] at hd ⊢
    have hzw := eq_of_dual_located plainTerm_X (plainTerm_pathTerm π) hd
    subst hzw
    obtain ⟨b, ρ, rfl⟩ : ∃ b ρ, π = b :: ρ := by
      rcases hz with rfl | rfl
      · exact route_cons_of_tensor hwf ht ha
      · exact route_cons_of_par hwf hq ha
    refine ⟨boolOf b, ?_, ?_⟩
    · rw [instantiate_cutRay, branchOf_boolOf]
      exact Dual.symm (dual_axiom_cutPrefix z b ρ)
    · have h := forces_cut_atom z (boolOf b) ρ
      rwa [branchOf_boolOf] at h
  · rw [hs] at hd
    exact absurd hd (not_dual_negative (plainTerm_located z plainTerm_X)
      (plainTerm_located w plainTerm_X))

include hwf ht hq hcut hM in
/-- **The moved content splits at the redex's cut star.** -/
theorem movedContent_splitting :
    (movedContent p t q M).Splitting (splitContent p t q M) selectC shapes
      (2 * (keptCuts p t q).length + 1) (2 * (keptCuts p t q).length + 3) (redexStar t q) where
  ne := by omega
  at_i := movedContent_redex
  at_j := movedContent_fresh
  split_left := splitContent_left
  split_right := splitContent_right
  other _ hi hj := splitContent_other hi hj
  nonempty := by show 0 < 2; decide
  no_self r s hd := by
    rcases redexStar_ray r movedContent_redex with hr | hr <;>
      rcases redexStar_ray s movedContent_redex with hs | hs <;>
      rw [hr, hs] at hd <;>
      exact not_dual_negative (plainTerm_located _ plainTerm_X) (plainTerm_located _ plainTerm_X) hd
  link r s hd := by
    rcases redexStar_ray r movedContent_redex with hr | hr
    · rw [hr] at hd ⊢
      exact link_redexStar hwf ht hq hM (Or.inl rfl) s hd
    · rw [hr] at hd ⊢
      exact link_redexStar hwf ht hq hM (Or.inr rfl) s hd
  linkable b r := by
    rcases redexStar_ray r movedContent_redex with hr | hr
    · rw [hr, instantiate_cutRay]
      obtain ⟨a, π, ha⟩ := exists_address_above_premise hwf (tensor_mem_links ht)
        (parent?_tensor_principal hwf hcut) (branchOf b)
      obtain ⟨j, s, hs⟩ := exists_vehicleRay hM _ ha
      exact ⟨j, s, hs ▸ Dual.symm (dual_axiom_cutPrefix _ _ _)⟩
    · rw [hr, instantiate_cutRay]
      obtain ⟨a, π, ha⟩ := exists_address_above_premise hwf (par_mem_links hq)
        (parent?_par_principal hwf hcut) (branchOf b)
      obtain ⟨j, s, hs⟩ := exists_vehicleRay hM _ ha
      exact ⟨j, s, hs ▸ Dual.symm (dual_axiom_cutPrefix _ _ _)⟩

end Split

/-! ## Relocating the atoms -/

section Relocation

variable {p : ProofStructure n} {t q : BinaryLink n}

/-- **A ray of the split content and the ray at its position in the reduct's content**:
unchanged at a root other than the two conclusions, or relocated from a conclusion to the
premise on which its route starts: `+c.p_x(b·π·X)` to `+c.p_{x_b}(π·X)`, and the split
cut ray `−c.p_x(b·X)` to `−c.p_{x_b}(X)`, likewise for the par. -/
inductive Relocated (p : ProofStructure n) (t q : BinaryLink n) :
    Term signature → Term signature → Prop
  | same (β : Bool) (w : Fin n) (u : Term signature) (hu : PlainTerm u)
      (hroot : p.parent? w = none) (hx : w ≠ t.principal) (hy : w ≠ q.principal) :
      Relocated p t q (coloured β (located w u)) (coloured β (located w u))
  | axiomT (b : Branch) (π : List Branch) :
      Relocated p t q (coloured true (located t.principal (pathTerm (b :: π))))
        (coloured true (located (t.premise b) (pathTerm π)))
  | axiomQ (b : Branch) (π : List Branch) :
      Relocated p t q (coloured true (located q.principal (pathTerm (b :: π))))
        (coloured true (located (q.premise b) (pathTerm π)))
  | cutT (b : Branch) :
      Relocated p t q (coloured false (located t.principal (pathTerm [b])))
        (coloured false (located (t.premise b) X))
  | cutQ (b : Branch) :
      Relocated p t q (coloured false (located q.principal (pathTerm [b])))
        (coloured false (located (q.premise b) X))

variable (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)

include hwf ht in
private theorem moved_tensor_iff (b b' : Branch) (π : List Branch) :
    Dual selectC (coloured true (located t.principal (pathTerm (b :: π))))
        (coloured false (located t.principal (pathTerm [b']))) ↔
      Dual selectC (coloured true (located (t.premise b) (pathTerm π)))
        (coloured false (located (t.premise b') X)) := by
  rw [dual_axiom_cutPrefix_iff, dual_axiom_cut_iff]
  exact ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨rfl, tensor_premise_inj hwf ht h⟩⟩

include hwf hq in
private theorem moved_par_iff (b b' : Branch) (π : List Branch) :
    Dual selectC (coloured true (located q.principal (pathTerm (b :: π))))
        (coloured false (located q.principal (pathTerm [b']))) ↔
      Dual selectC (coloured true (located (q.premise b) (pathTerm π)))
        (coloured false (located (q.premise b') X)) := by
  rw [dual_axiom_cutPrefix_iff, dual_axiom_cut_iff]
  exact ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨rfl, par_premise_inj hwf hq h⟩⟩

include hwf ht hq in
private theorem moved_cross_iff (b b' : Branch) (π : List Branch) :
    Dual selectC (coloured true (located t.principal (pathTerm (b :: π))))
        (coloured false (located q.principal (pathTerm [b']))) ↔
      Dual selectC (coloured true (located (t.premise b) (pathTerm π)))
        (coloured false (located (q.premise b') X)) := by
  rw [dual_axiom_cutPrefix_iff, dual_axiom_cut_iff]
  exact ⟨fun h => absurd h.1 (tensor_principal_ne_par_principal hwf ht hq),
    fun h => absurd h (tensor_premise_ne_par_premise hwf ht hq b b')⟩

include hwf ht hq in
private theorem moved_cross_iff' (b b' : Branch) (π : List Branch) :
    Dual selectC (coloured true (located q.principal (pathTerm (b :: π))))
        (coloured false (located t.principal (pathTerm [b']))) ↔
      Dual selectC (coloured true (located (q.premise b) (pathTerm π)))
        (coloured false (located (t.premise b') X)) := by
  rw [dual_axiom_cutPrefix_iff, dual_axiom_cut_iff]
  exact ⟨fun h => absurd h.1.symm (tensor_principal_ne_par_principal hwf ht hq),
    fun h => absurd h.symm (tensor_premise_ne_par_premise hwf ht hq b' b)⟩

include hwf ht hq in
/-- **Relocated rays are linked exactly when the originals are.** -/
theorem Relocated.dual_iff {r r' s s' : Term signature} (hr : Relocated p t q r r')
    (hs : Relocated p t q s s') : Dual selectC r s ↔ Dual selectC r' s' := by
  have pP := plainTerm_pathTerm
  have pX := plainTerm_X
  cases hr with
  | same β w u hu hroot hx hy =>
      cases hs with
      | same => exact Iff.rfl
      | axiomT b π =>
          exact ⟨fun h => absurd (eq_of_dual_located hu (pP _) h) hx,
            fun h => absurd (eq_of_dual_located hu (pP _) h)
              (ne_tensor_premise_of_root hwf ht hroot b)⟩
      | axiomQ b π =>
          exact ⟨fun h => absurd (eq_of_dual_located hu (pP _) h) hy,
            fun h => absurd (eq_of_dual_located hu (pP _) h)
              (ne_par_premise_of_root hwf hq hroot b)⟩
      | cutT b =>
          exact ⟨fun h => absurd (eq_of_dual_located hu (pP _) h) hx,
            fun h => absurd (eq_of_dual_located hu pX h) (ne_tensor_premise_of_root hwf ht hroot b)⟩
      | cutQ b =>
          exact ⟨fun h => absurd (eq_of_dual_located hu (pP _) h) hy,
            fun h => absurd (eq_of_dual_located hu pX h) (ne_par_premise_of_root hwf hq hroot b)⟩
  | axiomT b π =>
      cases hs with
      | same β w u hu hroot hx hy =>
          exact ⟨fun h => absurd (eq_of_dual_located (pP _) hu h).symm hx,
            fun h => absurd (eq_of_dual_located (pP _) hu h).symm
              (ne_tensor_premise_of_root hwf ht hroot b)⟩
      | axiomT b' π' =>
          exact ⟨fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _)))⟩
      | axiomQ b' π' =>
          exact ⟨fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _)))⟩
      | cutT b' => exact moved_tensor_iff hwf ht b b' π
      | cutQ b' => exact moved_cross_iff hwf ht hq b b' π
  | axiomQ b π =>
      cases hs with
      | same β w u hu hroot hx hy =>
          exact ⟨fun h => absurd (eq_of_dual_located (pP _) hu h).symm hy,
            fun h => absurd (eq_of_dual_located (pP _) hu h).symm
              (ne_par_premise_of_root hwf hq hroot b)⟩
      | axiomT b' π' =>
          exact ⟨fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _)))⟩
      | axiomQ b' π' =>
          exact ⟨fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_positive (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _)))⟩
      | cutT b' => exact moved_cross_iff' hwf ht hq b b' π
      | cutQ b' => exact moved_par_iff hwf hq b b' π
  | cutT b =>
      cases hs with
      | same β w u hu hroot hx hy =>
          exact ⟨fun h => absurd (eq_of_dual_located (pP _) hu h).symm hx,
            fun h => absurd (eq_of_dual_located pX hu h).symm
              (ne_tensor_premise_of_root hwf ht hroot b)⟩
      | axiomT b' π' => exact dual_comm.trans ((moved_tensor_iff hwf ht b' b π').trans dual_comm)
      | axiomQ b' π' => exact dual_comm.trans ((moved_cross_iff' hwf ht hq b' b π').trans dual_comm)
      | cutT b' =>
          exact ⟨fun h => absurd h (not_dual_negative (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_negative (plainTerm_located _ pX)
              (plainTerm_located _ pX))⟩
      | cutQ b' =>
          exact ⟨fun h => absurd h (not_dual_negative (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_negative (plainTerm_located _ pX)
              (plainTerm_located _ pX))⟩
  | cutQ b =>
      cases hs with
      | same β w u hu hroot hx hy =>
          exact ⟨fun h => absurd (eq_of_dual_located (pP _) hu h).symm hy,
            fun h => absurd (eq_of_dual_located pX hu h).symm
              (ne_par_premise_of_root hwf hq hroot b)⟩
      | axiomT b' π' => exact dual_comm.trans ((moved_cross_iff hwf ht hq b' b π').trans dual_comm)
      | axiomQ b' π' => exact dual_comm.trans ((moved_par_iff hwf hq b' b π').trans dual_comm)
      | cutT b' =>
          exact ⟨fun h => absurd h (not_dual_negative (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_negative (plainTerm_located _ pX)
              (plainTerm_located _ pX))⟩
      | cutQ b' =>
          exact ⟨fun h => absurd h (not_dual_negative (plainTerm_located _ (pP _))
              (plainTerm_located _ (pP _))),
            fun h => absurd h (not_dual_negative (plainTerm_located _ pX)
              (plainTerm_located _ pX))⟩

include hwf ht hq in
/-- **Relocated links keep their solutions.** -/
theorem Relocated.solutions {r r' s s' : Term signature} (hr : Relocated p t q r r')
    (hs : Relocated p t q s s') (hd : Dual selectC r s) : SameLinkSolutions r s r' s' := by
  have pP := plainTerm_pathTerm
  have pX := plainTerm_X
  cases hr with
  | same β w u hu hroot hx hy =>
      cases hs with
      | same => exact SameLinkSolutions.of_underlying rfl rfl
      | axiomT b π => exact absurd (eq_of_dual_located hu (pP _) hd) hx
      | axiomQ b π => exact absurd (eq_of_dual_located hu (pP _) hd) hy
      | cutT b => exact absurd (eq_of_dual_located hu (pP _) hd) hx
      | cutQ b => exact absurd (eq_of_dual_located hu (pP _) hd) hy
  | axiomT b π =>
      cases hs with
      | same β w u hu hroot hx hy => exact absurd (eq_of_dual_located (pP _) hu hd).symm hx
      | axiomT b' π' => exact absurd hd (not_dual_positive (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
      | axiomQ b' π' => exact absurd hd (not_dual_positive (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
      | cutT b' =>
          obtain ⟨-, rfl⟩ := dual_axiom_cutPrefix_iff.mp hd
          exact sameLinkSolutions_relocate _ _ b (pP π) pX true false
      | cutQ b' =>
          exact absurd (dual_axiom_cutPrefix_iff.mp hd).1
            (tensor_principal_ne_par_principal hwf ht hq)
  | axiomQ b π =>
      cases hs with
      | same β w u hu hroot hx hy => exact absurd (eq_of_dual_located (pP _) hu hd).symm hy
      | axiomT b' π' => exact absurd hd (not_dual_positive (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
      | axiomQ b' π' => exact absurd hd (not_dual_positive (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
      | cutT b' =>
          exact absurd (dual_axiom_cutPrefix_iff.mp hd).1.symm
            (tensor_principal_ne_par_principal hwf ht hq)
      | cutQ b' =>
          obtain ⟨-, rfl⟩ := dual_axiom_cutPrefix_iff.mp hd
          exact sameLinkSolutions_relocate _ _ b (pP π) pX true false
  | cutT b =>
      cases hs with
      | same β w u hu hroot hx hy => exact absurd (eq_of_dual_located (pP _) hu hd).symm hx
      | axiomT b' π' =>
          obtain ⟨-, rfl⟩ := dual_axiom_cutPrefix_iff.mp hd.symm
          exact sameLinkSolutions_relocate _ _ _ pX (pP π') false true
      | axiomQ b' π' =>
          exact absurd (dual_axiom_cutPrefix_iff.mp hd.symm).1
            (tensor_principal_ne_par_principal hwf ht hq).symm
      | cutT b' => exact absurd hd (not_dual_negative (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
      | cutQ b' => exact absurd hd (not_dual_negative (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
  | cutQ b =>
      cases hs with
      | same β w u hu hroot hx hy => exact absurd (eq_of_dual_located (pP _) hu hd).symm hy
      | axiomT b' π' =>
          exact absurd (dual_axiom_cutPrefix_iff.mp hd.symm).1
            (tensor_principal_ne_par_principal hwf ht hq)
      | axiomQ b' π' =>
          obtain ⟨-, rfl⟩ := dual_axiom_cutPrefix_iff.mp hd.symm
          exact sameLinkSolutions_relocate _ _ _ pX (pP π') false true
      | cutT b' => exact absurd hd (not_dual_negative (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))
      | cutQ b' => exact absurd hd (not_dual_negative (plainTerm_located _ (pP _))
          (plainTerm_located _ (pP _)))

end Relocation

/-! ## The reduct's content -/

section ReductContent

variable {p : ProofStructure n} {t q : BinaryLink n} {M M' : List (RawStar signature)}

/-- Two binary stars, relocated ray by ray. -/
def StarRelocated (p : ProofStructure n) (t q : BinaryLink n) (s s' : RawStar signature) : Prop :=
  ∃ a b a' b', s = binaryStar a b ∧ s' = binaryStar a' b' ∧ Relocated p t q a a' ∧
    Relocated p t q b b'

/-- Two constellations, relocated star by star: absent at the same indices, and relocated
stars where present. -/
def ContentRelocated (p : ProofStructure n) (t q : BinaryLink n)
    (R R' : RawConstellation signature) : Prop :=
  ∀ i, (R i = none ∧ R' i = none) ∨
    ∃ s s', R i = some s ∧ R' i = some s' ∧ StarRelocated p t q s s'

/-- **In relocated constellations, the rays at the same position are relocated.** -/
theorem ContentRelocated.relocated {R R' : RawConstellation signature}
    (h : ContentRelocated p t q R R') {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i)
    (hpos : r.index.val = r'.index.val) : Relocated p t q r.value r'.value := by
  rcases h i with ⟨hR, -⟩ | ⟨s, s', hR, hR', a, b, a', b', rfl, rfl, ha, hb⟩
  · exact absurd (hR.symm.trans r.found) (by simp)
  · rw [IndexedRay.value_of_binaryStar r hR, IndexedRay.value_of_binaryStar r' hR', ← hpos]
    by_cases hk : r.index.val = 0
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact ha
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact hb

/-- `mapM` in `Option` keeps the length. -/
private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {N : List β}, L.mapM f = some N → N.length = L.length
  | [], N, h => by
      simp only [List.mapM_nil] at h
      cases h
      rfl
  | a :: as, N, h => by
      rw [List.mapM_cons] at h
      cases hfa : f a with
      | none => simp [hfa] at h
      | some b₀ =>
          cases hrest : as.mapM f with
          | none => simp [hfa, hrest] at h
          | some bs =>
              have h' : b₀ :: bs = N := by simpa [hfa, hrest] using h
              subst h'
              simp [mapM_length hrest]

/-- The reduct's cut stars: those kept, then the two new cuts. -/
theorem reduceTensorPar_cuts_map :
    (p.reduceTensorPar t q).cuts.map cutStar =
      (keptCuts p t q).map cutStar ++
        [cutStar (t.premise .left, q.premise .left),
          cutStar (t.premise .right, q.premise .right)] := by
  simp [reduceTensorPar, keptCuts, BinaryLink.premise]

/-- **A split star of the redex and the reduct's new cut on that side are relocated.** -/
theorem splitStar_relocated (b : Bool) :
    StarRelocated p t q (shapes.instantiateStar b (redexStar t q))
      (cutStar (t.premise (branchOf b), q.premise (branchOf b))) :=
  ⟨_, _, _, _, instantiateStar_cutStar b _, rfl, .cutT (branchOf b), .cutQ (branchOf b)⟩

variable (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)

include hwf ht hq hcut in
/-- **An atom's ray and its ray in the reduct are relocated.** -/
theorem relocated_of_address {a w w' : Fin n} {π π' : List Branch}
    (h : p.address? a = some (w, π)) (h' : (p.reduceTensorPar t q).address? a = some (w', π')) :
    Relocated p t q (coloured true (located w (pathTerm π)))
      (coloured true (located w' (pathTerm π'))) := by
  rcases address?_reduceTensorPar hwf ht hq hcut h with
    ⟨rfl, b, ρ, rfl, h₂⟩ | ⟨rfl, b, ρ, rfl, h₂⟩ | ⟨hx, hy, h₂⟩
  · rw [h₂] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact .axiomT b ρ
  · rw [h₂] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact .axiomQ b ρ
  · rw [h₂] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact .same true w (pathTerm π) (plainTerm_pathTerm π) (parent?_of_address h) hx hy

include hwf ht hq hcut in
/-- **An axiom's star and its star in the reduct are relocated.** -/
theorem axiomStar?_relocated {e : Edge n} {s s' : RawStar signature}
    (hs : p.axiomStar? e = some s) (hs' : (p.reduceTensorPar t q).axiomStar? e = some s') :
    StarRelocated p t q s s' := by
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := axiomStar?_eq_some hs
  obtain ⟨c₁', π₁', c₂', π₂', h₁', h₂', rfl⟩ := axiomStar?_eq_some hs'
  exact ⟨_, _, _, _, rfl, rfl, relocated_of_address hwf ht hq hcut h₁ h₁',
    relocated_of_address hwf ht hq hcut h₂ h₂'⟩

include hwf hcut in
/-- **A kept cut's star is unchanged**: its premises are roots other than the redex's. -/
theorem keptCut_relocated {e : Edge n} (he : e ∈ keptCuts p t q) :
    StarRelocated p t q (cutStar e) (cutStar e) := by
  have he' : e ∈ p.cuts.erase (p.redexCut t q) := by
    rw [← eraseUndirectedEdge_eq_erase]
    exact he
  have hmem : e ∈ p.cuts := List.mem_of_mem_erase he'
  have ray : ∀ w, (e.1 = w ∨ e.2 = w) →
      Relocated p t q (coloured false (located w X)) (coloured false (located w X)) := fun w hw =>
    .same false w X plainTerm_X (parent?_eq_none_of_mem_cuts hwf hmem hw)
      (fun h => not_mem_erase_redexCut hwf hcut he' (h ▸ mem_redexCut_left p t q) hw)
      (fun h => not_mem_erase_redexCut hwf hcut he' (h ▸ mem_redexCut_right p t q) hw)
  exact ⟨_, _, _, _, rfl, rfl, ray e.1 (Or.inl rfl), ray e.2 (Or.inr rfl)⟩

/-- The reduct's computational content, over its vehicle `M'`. -/
abbrev reductContent (p : ProofStructure n) (t q : BinaryLink n) (M' : List (RawStar signature)) :
    RawConstellation signature :=
  (RawConstellation.ofList M').disjointUnion
    (RawConstellation.ofList ((p.reduceTensorPar t q).cuts.map cutStar))

include hwf ht hq hcut in
/-- **The split content and the reduct's content are relocated, star by star.** -/
theorem splitContent_relocated (hM : p.axioms.mapM p.axiomStar? = some M)
    (hM' : p.axioms.mapM (p.reduceTensorPar t q).axiomStar? = some M') :
    ContentRelocated p t q (splitContent p t q M) (reductContent p t q M') := by
  intro k
  unfold splitContent reductContent RawConstellation.disjointUnion RawConstellation.ofList
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    cases he : p.axioms[k / 2]? with
    | none =>
        have hlen := List.getElem?_eq_none_iff.mp he
        refine Or.inl ⟨List.getElem?_eq_none ?_, List.getElem?_eq_none ?_⟩
        · rw [mapM_length hM]
          exact hlen
        · rw [mapM_length hM']
          exact hlen
    | some e =>
        obtain ⟨s, hs, hse⟩ := List.mapM_getElem? hM he
        obtain ⟨s', hs', hse'⟩ := List.mapM_getElem? hM' he
        exact Or.inr ⟨s, s', hs, hs', axiomStar?_relocated hwf ht hq hcut hse hse'⟩
  · simp only [hk, ↓reduceIte]
    rw [reduceTensorPar_cuts_map]
    by_cases hlt : k / 2 < (keptCuts p t q).length
    · rw [List.getElem?_append_left (by simpa using hlt),
        List.getElem?_append_left (by simpa using hlt), List.getElem?_map]
      cases he : (keptCuts p t q)[k / 2]? with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some e =>
          exact Or.inr ⟨_, _, rfl, rfl, keptCut_relocated hwf hcut (List.mem_of_getElem? he)⟩
    · rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega), List.length_map]
      obtain h0 | h1 | h2 : k / 2 - (keptCuts p t q).length = 0 ∨
          k / 2 - (keptCuts p t q).length = 1 ∨ 2 ≤ k / 2 - (keptCuts p t q).length := by omega
      · rw [h0]
        exact Or.inr ⟨_, _, rfl, rfl, splitStar_relocated true⟩
      · rw [h1]
        exact Or.inr ⟨_, _, rfl, rfl, splitStar_relocated false⟩
      · exact Or.inl ⟨List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by simp; omega)⟩

/-- **The split cut rays are rays of the split content**: `−c.p_x(b·X)` and `−c.p_y(b·X)`. -/
theorem exists_splitRay (b : Branch) :
    (∃ (j : Nat) (s : IndexedRay (splitContent p t q M) j),
        s.value = coloured false (located t.principal (pathTerm [b]))) ∧
      ∃ (j : Nat) (s : IndexedRay (splitContent p t q M) j),
        s.value = coloured false (located q.principal (pathTerm [b])) := by
  have key : ∀ (j : Nat) (c : Bool), splitContent p t q M j =
      some (shapes.instantiateStar c (redexStar t q)) → branchOf c = b →
      (∃ (j : Nat) (s : IndexedRay (splitContent p t q M) j),
          s.value = coloured false (located t.principal (pathTerm [b]))) ∧
        ∃ (j : Nat) (s : IndexedRay (splitContent p t q M) j),
          s.value = coloured false (located q.principal (pathTerm [b])) := by
    intro j c hj hc
    rw [redexStar, instantiateStar_cutStar, hc] at hj
    exact ⟨⟨j, ⟨2, _, hj, ⟨0, by decide⟩⟩, rfl⟩, ⟨j, ⟨2, _, hj, ⟨1, by decide⟩⟩, rfl⟩⟩
  cases b
  · exact key _ true splitContent_left rfl
  · exact key _ false splitContent_right rfl

include hwf ht hq hcut in
/-- **Relocating the atoms is a recolouring** (#205) of the split content into the reduct's
content, for `{±c}` on both. -/
theorem recolouring_splitContent (hM : p.axioms.mapM p.axiomStar? = some M)
    (hM' : p.axioms.mapM (p.reduceTensorPar t q).axiomStar? = some M') :
    (splitContent p t q M).Recolouring (reductContent p t q M') selectC selectC := by
  have hrel := splitContent_relocated hwf ht hq hcut hM hM'
  exact {
    shape := fun i => by
      rcases hrel i with ⟨h₁, h₂⟩ | ⟨s, s', h₁, h₂, a, b, a', b', rfl, rfl, -, -⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂]
        rfl
    dual_iff := fun r s r' s' hr hs =>
      (hrel.relocated r r' hr).dual_iff hwf ht hq (hrel.relocated s s' hs)
    solutions := fun r s r' s' hr hs hd =>
      (hrel.relocated r r' hr).solutions hwf ht hq (hrel.relocated s s' hs) hd
    linkable_of_ne := fun r r' hpos hne => by
      have hr := hrel.relocated r r' hpos
      generalize r.value = a at hr hne ⊢
      generalize r'.value = a' at hr hne
      cases hr with
      | same => exact absurd rfl hne
      | axiomT b π =>
          obtain ⟨j, s, hs⟩ := (exists_splitRay (p := p) (t := t) (q := q) (M := M) b).1
          exact ⟨j, s, hs ▸ dual_axiom_cutPrefix _ b π⟩
      | axiomQ b π =>
          obtain ⟨j, s, hs⟩ := (exists_splitRay (p := p) (t := t) (q := q) (M := M) b).2
          exact ⟨j, s, hs ▸ dual_axiom_cutPrefix _ b π⟩
      | cutT b =>
          obtain ⟨a, π, ha⟩ := exists_address_above_premise hwf (tensor_mem_links ht)
            (parent?_tensor_principal hwf hcut) b
          obtain ⟨j, s, hs⟩ := exists_vehicleRay hM _ ha
          exact ⟨j, s, hs ▸ Dual.symm (dual_axiom_cutPrefix _ b π)⟩
      | cutQ b =>
          obtain ⟨a, π, ha⟩ := exists_address_above_premise hwf (par_mem_links hq)
            (parent?_par_principal hwf hcut) b
          obtain ⟨j, s, hs⟩ := exists_vehicleRay hM _ ha
          exact ⟨j, s, hs ▸ Dual.symm (dual_axiom_cutPrefix _ b π)⟩ }

end ReductContent

/-! ## Moving the redex's cut star to the end -/

section Move

variable {p : ProofStructure n} {t q : BinaryLink n}

/-- **The redex's stored cut star is a variant of the redex star**, `[−c.p_x(X), −c.p_y(X)]`:
equal, or with its rays swapped. -/
def redexCutVariant (p : ProofStructure n) (t q : BinaryLink n) :
    (cutStar (p.redexCut t q)).VariantMap (redexStar t q) :=
  if h : p.cuts.contains (t.principal, q.principal) = true then
    RawStar.VariantMap.ofEq (by simp only [redexCut, redexStar, h, ↓reduceIte])
  else
    (RawStar.VariantMap.ofEq (by
      simp only [redexCut, h, Bool.false_eq_true, ↓reduceIte, cutStar])).trans
      (binaryStar_swap (coloured false (located q.principal X))
        (coloured false (located t.principal X)))

variable (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)

include hcut in
/-- **The cut stars, with the redex's moved to the end** and the tensor's conclusion first,
are an equivalent presentation. -/
theorem cutsMoved :
    (RawConstellation.ofList (p.cuts.map cutStar)).PresentationEquivalent
      (RawConstellation.ofList ((keptCuts p t q).map cutStar ++ [redexStar t q])) := by
  obtain ⟨L₁, L₂, -, h₁, h₂⟩ := List.exists_erase_eq (redexCut_mem hcut)
  have hk : keptCuts p t q = L₁ ++ L₂ := (eraseUndirectedEdge_eq_erase p t q).trans h₂
  rw [hk, h₁, List.map_append, List.map_cons, List.map_append]
  exact ⟨ofList_moveToEnd _ _ (redexCutVariant p t q)⟩

include hcut in
/-- **The computational content and the moved content are equivalent presentations.** -/
theorem content_moved {M : List (RawStar signature)} :
    ((RawConstellation.ofList M).disjointUnion p.cutConstellation).PresentationEquivalent
      (movedContent p t q M) :=
  let ⟨e⟩ := cutsMoved (p := p) hcut
  ⟨(RawConstellation.PresentationEquiv.refl _).disjointUnion e⟩

end Move

/-! ## ES2022 Lemma 4.18, the tensor/par case -/

section Lemma

variable {p : ProofStructure n} {t q : BinaryLink n}
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hwf : p.WellFormed = true) (ht : t ∈ p.tensors) (hq : q ∈ p.pars)
  (hcut : hasUndirectedEdge p.cuts t.principal q.principal = true)

/-- The vehicle of a constructed computational content. -/
theorem exists_vehicle {R : RawConstellation signature} (hR : p.computationalContent? = some R) :
    ∃ M, p.axioms.mapM p.axiomStar? = some M ∧
      R = (RawConstellation.ofList M).disjointUnion p.cutConstellation := by
  unfold computationalContent? vehicle? at hR
  obtain ⟨Φ, hΦ, rfl⟩ := Option.map_eq_some_iff.mp hR
  obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp hΦ
  exact ⟨M, hM, rfl⟩

include hwf ht hq hcut in
/-- **ES2022 Lemma 4.18, the ⊗/⅋ case**: when a cut between the conclusions of a tensor and a
par is replaced by cuts between their premises, the executions of the computational contents
(Def 4.17) for `{±c}` are equivalent presentations, multiplicities included. -/
theorem executionRaw_tensorPar {R R' : RawConstellation signature}
    (hR : p.computationalContent? = some R)
    (hR' : (p.reduceTensorPar t q).computationalContent? = some R') :
    (rayInjectiveExecutionRaw hMGU R selectC).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU R' selectC) := by
  obtain ⟨M, hM, rfl⟩ := exists_vehicle hR
  obtain ⟨M', hM', rfl⟩ := exists_vehicle hR'
  obtain ⟨e⟩ := content_moved (p := p) (t := t) (q := q) (M := M) hcut
  obtain ⟨f⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectC) e
  exact ⟨f.trans ((rayInjectiveExecutionRaw_splitStar hMGU
    (movedContent_splitting hwf ht hq hcut hM)).trans
    (rayInjectiveExecutionRaw_recolour hMGU (recolouring_splitContent hwf ht hq hcut hM hM')))⟩

include hwf ht hq hcut in
/-- **And the same sets of entries.** -/
theorem executionEntries_tensorPar {R R' : RawConstellation signature}
    (hR : p.computationalContent? = some R)
    (hR' : (p.reduceTensorPar t q).computationalContent? = some R') :
    rayInjectiveExecutionEntries hMGU R selectC = rayInjectiveExecutionEntries hMGU R' selectC := by
  obtain ⟨M, hM, rfl⟩ := exists_vehicle hR
  obtain ⟨M', hM', rfl⟩ := exists_vehicle hR'
  obtain ⟨e⟩ := content_moved (p := p) (t := t) (q := q) (M := M) hcut
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU e,
    rayInjectiveExecutionEntries_splitStar hMGU (movedContent_splitting hwf ht hq hcut hM),
    rayInjectiveExecutionEntries_recolour hMGU (recolouring_splitContent hwf ht hq hcut hM hM')]
  rfl

end Lemma

end ProofStructure

end TranscendentalSyntax.MLL
