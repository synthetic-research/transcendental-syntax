import Probe.V0Experiment
import Calibration.MatchingExamples
import TranscendentalSyntax.LocatedOneClassCompleteness

/-!
# Probe (experiment only, #58 C3): (V0) on a compound sequent

Gate 2 (a paired class interface for links that unify without being renamings) and gate 3 (the
compound test `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`, typed against crossed linking), over the previous probe's
instance universe `𝒰ⁱ`, `IOneAt`, `ineg` and basis `Ω'_i = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`
(`Probe/V0Experiment.lean`, imported, unchanged).

Counting classes, the library's ray-injective execution, stable sites with instance payloads.
Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. A reconstruction (#58's label 6).
-/

namespace TranscendentalSyntax.MLL.ProbeV0C

open SourceStellar

/-! ## Gate 2, generic: saturated diagrams follow links

`ProbeV0.edge_at_port` and `ProbeV0.incident_of_dual` (copied there from
`Calibration.LocatedBehavioursExamples`) are stated for the MLL signature and `selectStable`;
here they are restated for any signature and selection, with the same proofs. -/

section Generic

variable {σ : Signature} {B : Bool → Nat → Prop}

section Diagrams

variable {Ψ : RawConstellation σ} (δ : PresentedDiagram Ψ B)

theorem edge_at_port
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

theorem incident_of_dual
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    {j : Nat} (s : IndexedRay Ψ j) (hd : Dual B r.value s.value) :
    PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩ :=
  Classical.byContradiction fun h => hsat _ h ⟨true, ⟨_, j, r, s, hd⟩, rfl, rfl⟩

end Diagrams

/-- **Forgetting scopes**, for any signature (`ProbeV0.forget`). -/
def forget {V : Type} : ScopedTerm σ V → Term σ
  | .var _ x => .var x
  | .app h args => .app h (fun i => forget (args i))

theorem forget_subst_fromTerm {V : Type} (θ : V → Nat → ScopedTerm σ V) (w : V) (t : Term σ) :
    forget (ScopedTerm.subst θ (ScopedTerm.fromTerm w t)) =
      Term.subst (fun x => forget (θ w x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => forget (ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i)))) =
        Term.app head (fun i => Term.subst _ (args i))
      exact congrArg (Term.app head) (funext ih)

variable {Φ : RawConstellation σ}

/-- **One step along a link in a correct saturated diagram.** If `r` at the star of a vertex `w`
is dual to `s` at the star `j`, and every ray has at most one partner, then an edge leaves `w` at
`r` and reaches a vertex `w'` at `j`, and the solution `θ` gives `r` at `w` and `s` at `w'` one
term (variables read with their vertex's values, scopes forgotten). -/
theorem step_of_link (hone : Φ.AtMostOnePartner B) (δ : PresentedDiagram Φ B)
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {w : Fin δ.presentation.graph.vertexCount} {p p' j : Nat} {x y : Term σ}
    (hx : Φ.rayRef (δ.presentation.map.vertex w) p = some x) (hy : Φ.rayRef j p' = some y)
    (hd : Dual B x y) :
    ∃ w' : Fin δ.presentation.graph.vertexCount, δ.presentation.map.vertex w' = j ∧
      Term.subst (fun z => forget (θ w z)) (Term.underlying x) =
        Term.subst (fun z => forget (θ w' z)) (Term.underlying y) := by
  obtain ⟨r, hri, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hsi, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  obtain ⟨w', q, hdq, he⟩ := edge_at_port δ hθ r (incident_of_dual δ hsat r s hd)
  have hdq' : Dual B r.value q.value := hdq.elim id Dual.symm
  obtain ⟨hj, hidx⟩ := hone r s q hd hdq'
  refine ⟨w', hj.symm, ?_⟩
  subst hj
  have hqs : q.value = s.value := by
    have h1 := q.rayRef_eq
    have h2 := s.rayRef_eq
    rw [hidx] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have f := (forget_subst_fromTerm θ w _).symm.trans
    ((congrArg forget he).trans (forget_subst_fromTerm θ w' _))
  rw [hqs] at f
  exact f

/-- **A saturated diagram with a vertex at `o` has a vertex at every star that `o` reaches**, with
at most one partner per ray (#202's `UniquePartners.exists_vertex` asks for a partner to exist). -/
theorem exists_vertex_of_reach (hone : Φ.AtMostOnePartner B) (δ : PresentedDiagram Φ B)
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
      obtain ⟨w', hw', -⟩ := step_of_link hone δ hθ hsat hx s.rayRef_eq hd
      exact ⟨w', hw'⟩

/-! ## Gate 2: the paired class interface -/

/-- **A path of links** in `Φ` for `B`, of `len` links: the `k`-th link joins the ray `outVal k`
at position `out k` of the star `star k` to the ray `inVal (k+1)` at position `inn (k+1)` of the
star `star (k+1)`. Each link is a pair of dual rays, so its two terms unify on their own
(*pairwise unifiable*). Nothing asks the stars to be distinct or the in- and out-rays of a star to
differ. -/
structure LinkPath (Φ : RawConstellation σ) (B : Bool → Nat → Prop) where
  len : Nat
  star : Nat → Nat
  out : Nat → Nat
  inn : Nat → Nat
  outVal : Nat → Term σ
  inVal : Nat → Term σ
  out_ref : ∀ k, k < len → Φ.rayRef (star k) (out k) = some (outVal k)
  in_ref : ∀ k, k < len → Φ.rayRef (star (k + 1)) (inn (k + 1)) = some (inVal (k + 1))
  dual : ∀ k, k < len → Dual B (outVal k) (inVal (k + 1))

/-- **The links of a path are jointly solvable**: one term `x k` for the variable of each
position `k` of the path solves all its links at once, the path-local form of `ExecutionMatching`'s
`RawConstellation.LinksSolvedBy`. Its negation is *joint inconsistency*. -/
def LinkPath.Solvable (P : LinkPath Φ B) : Prop :=
  ∃ x : Nat → Term σ, ∀ k, k < P.len →
    Term.subst (fun _ => x k) (Term.underlying (P.outVal k)) =
      Term.subst (fun _ => x (k + 1)) (Term.underlying (P.inVal (k + 1)))

/-- **An assignment on the stars solving the links solves every path**: `LinksSolvedBy` gives
`Solvable`, with `x k = κ (star k)`. So a jointly inconsistent path rules out every solving
assignment; conversely, on a path whose stars are distinct, a solution of the path is an
assignment on its stars (by hand). -/
theorem LinkPath.solvable_of_linksSolvedBy (P : LinkPath Φ B) {κ : Nat → Term σ}
    (h : Φ.LinksSolvedBy B κ) : P.Solvable := by
  refine ⟨fun k => κ (P.star k), fun k hk => ?_⟩
  obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef (P.out_ref k hk)
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (P.in_ref k hk)
  have := h r s (by rw [hr, hs]; exact P.dual k hk)
  rw [hr, hs] at this
  exact this

/-- **Gate 2, negative half: every correct saturated class solves every path jointly.** With one
variable per ray (`OneVariable`), at most one partner per ray, and the path's first star reached
from every star (the only connectivity asked; no tree, no acyclicity), a correct saturated
ray-injective diagram has a vertex at the first star (saturation follows links), and then a vertex
at each next star along the path; the solution of the diagram's equations at those vertices,
scopes forgotten and read at the variable `0`, solves every link of the path. -/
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
  obtain ⟨w₀, hw₀⟩ := exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩)
  -- vertices along the path, one link at a time
  have walk : ∀ n, n ≤ P.len → ∃ ws : Nat → Fin δ.presentation.graph.vertexCount,
      (∀ m, m ≤ n → δ.presentation.map.vertex (ws m) = P.star m) ∧
      ∀ m, m < n → Term.subst (fun z => forget (θ (ws m) z)) (Term.underlying (P.outVal m)) =
        Term.subst (fun z => forget (θ (ws (m + 1)) z)) (Term.underlying (P.inVal (m + 1))) := by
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
        obtain ⟨w', hw', heq⟩ := step_of_link hone δ hθ hsat hx (P.in_ref n (by omega))
          (P.dual n (by omega))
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
  refine ⟨fun m => forget (θ (ws m) 0), fun k hk => ?_⟩
  have e := he k hk
  obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef (P.out_ref k hk)
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (P.in_ref k hk)
  have h1 := (hU.underlying r).2
  have h2 := (hU.underlying s).2
  rw [hr] at h1
  rw [hs] at h2
  rw [Term.subst_congr_hasVar (fun _ => forget (θ (ws k) 0)) (fun z => forget (θ (ws k) z))
      (fun z hz => by rw [h1 z hz]),
    Term.subst_congr_hasVar (fun _ => forget (θ (ws (k + 1)) 0))
      (fun z => forget (θ (ws (k + 1)) z)) (fun z hz => by rw [h2 z hz])]
  exact e

/-- **Gate 2, negative lemma: links pairwise unifiable but jointly inconsistent give no class.**
Under one variable per ray and at most one partner per ray, a path of links (each pairwise
unifiable, being a link) whose links have no joint solution, starting at a star reached from every
star, leaves `Φ` with **no** correct saturated class: so not `SingleClass`, and finitely many
(zero) classes. No tree hypothesis. -/
theorem LinkPath.no_class (P : LinkPath Φ B) (hU : Φ.OneVariable) (hone : Φ.AtMostOnePartner B)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B o.val (P.star 0)) (hns : ¬ P.Solvable) :
    ∀ _D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B, False :=
  fun D => hns (P.solvable_of_class hU hone hreach D)

theorem LinkPath.not_singleClass (P : LinkPath Φ B) (hU : Φ.OneVariable)
    (hone : Φ.AtMostOnePartner B)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B o.val (P.star 0)) (hns : ¬ P.Solvable) :
    ¬ Φ.SingleClass B ∧ Φ.FiniteClasses B :=
  have h := P.no_class hU hone hreach hns
  ⟨fun ⟨D, _⟩ => h D, ⟨[], fun D => (h D).elim⟩⟩

/-- **Gate 2, positive lemma: a solved tree is exactly one class.** If the dependency graph is
acyclic, every ray has at most one partner, the stars are nonempty and reach each other (a tree),
every ray has the one variable `0`, and an assignment `κ` on the stars solves every link jointly
(`ExecutionMatching`'s `LinksSolvedBy`; a hypothesis, not a consequence of the tree), then `Φ` has
exactly one correct saturated class. This is `ProbeV0.singleClass_iff`, right to left; the
solvability hypothesis cannot be dropped (`mismatch_no_class` below). -/
theorem singleClass_of_solvedTree {N : Nat} (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (hacyc : DependencyAcyclic Φ B)
    (hne : Nonempty Φ.Occurrence) (hconn : ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val)
    (hU : Φ.OneVariable) {κ : Nat → Term σ} (hκ : Φ.LinksSolvedBy B κ) : Φ.SingleClass B :=
  (ProbeV0.singleClass_iff hN hone hU hκ hacyc).mpr ⟨hne, hconn⟩

end Generic

/-! ## The tree alone does not suffice: `MatchingExamples`' mismatch has no class

`MatchingExamples.ΦK g₁ g₂ = [a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(X))] + [+c(q(g₂(X))), b(X)]`:
a tree (`cut_dependencyAcyclic`), one partner per linked ray (`cut_uniquePartners`), one
variable (`cut_oneVariable`), connected; for `g₁ ≠ g₂` no assignment solves its links
(`mismatch_not_linksSolvedBy`). The negative lemma upgrades that to: it has no correct saturated
class. -/

section Mismatch

open MatchingExamples

variable {g₁ g₂ : Nat}

/-- The path `[a(X), +c(p(g₁(X)))] → [−c(p(X)), −c(q(X))] → [+c(q(g₂(X))), b(X)]`. -/
def mismatchPath (g₁ g₂ : Nat) : LinkPath (ΦK g₁ g₂) Sel where
  len := 2
  star := fun k => k
  out := fun _ => 1
  inn := fun _ => 0
  outVal := fun k => rayK g₁ g₂ k 1
  inVal := fun k => rayK g₁ g₂ k 0
  out_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (canon 3 (rayK g₁ g₂) 0 1 (by decide) (by decide)).rayRef_eq
    · exact (canon 3 (rayK g₁ g₂) 1 1 (by decide) (by decide)).rayRef_eq
  in_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (canon 3 (rayK g₁ g₂) 1 0 (by decide) (by decide)).rayRef_eq
    · exact (canon 3 (rayK g₁ g₂) 2 0 (by decide) (by decide)).rayRef_eq
  dual := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact dualKp
    · exact dualKq

/-- **The path is jointly inconsistent for `g₁ ≠ g₂`**: the middle variable would be `g₁(x₀)` and
`g₂(x₂)` (the proof of `mismatch_not_linksSolvedBy`, at path positions). -/
theorem mismatchPath_not_solvable (hg : g₁ ≠ g₂) : ¬ (mismatchPath g₁ g₂).Solvable := by
  rintro ⟨x, h⟩
  have h1 := h 0 (show 0 < 2 by decide)
  have h2 := h 1 (show 1 < 2 by decide)
  have e1 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have e2 := congrFun (eq_of_heq (Term.app.inj
    (congrFun (eq_of_heq (Term.app.inj h2).2) ⟨0, Nat.zero_lt_one⟩)).2) ⟨0, Nat.zero_lt_one⟩
  have hh := (Term.app.inj (e1.trans e2)).1
  change Head.plain g₁ = Head.plain g₂ at hh
  injection hh with hh
  exact hg hh

theorem mismatch_reach (o : (ΦK g₁ g₂).Occurrence) : (ΦK g₁ g₂).LinkReach Sel o.val 0 := by
  obtain ⟨o, ho⟩ := o
  have hlt : o < 3 := pairs_supportBelow o ho
  have l10 : (ΦK g₁ g₂).Linked Sel 1 0 :=
    ⟨canon 3 (rayK g₁ g₂) 1 0 (by decide) (by decide),
      canon 3 (rayK g₁ g₂) 0 1 (by decide) (by decide), (dualKp_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  have l21 : (ΦK g₁ g₂).Linked Sel 2 1 :=
    ⟨canon 3 (rayK g₁ g₂) 2 0 (by decide) (by decide),
      canon 3 (rayK g₁ g₂) 1 1 (by decide) (by decide), (dualKq_canon (g₁ := g₁) (g₂ := g₂)).symm⟩
  obtain rfl | rfl | rfl : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  · exact .refl
  · exact .tail .refl l10
  · exact .tail (.tail .refl l21) l10

/-- **`MatchingExamples`' mismatch has no correct saturated class**, for `g₁ ≠ g₂`, although it is
a tree with one variable, one partner per linked ray and every link pairwise unifiable: the
positive lemma's solvability hypothesis cannot be dropped. -/
theorem mismatch_no_class (hg : g₁ ≠ g₂) :
    ¬ (ΦK g₁ g₂).SingleClass Sel ∧ (ΦK g₁ g₂).FiniteClasses Sel ∧
      DependencyAcyclic (ΦK g₁ g₂) Sel :=
  ⟨((mismatchPath g₁ g₂).not_singleClass cut_oneVariable
      cut_uniquePartners.atMostOnePartner mismatch_reach (mismatchPath_not_solvable hg)).1,
    ((mismatchPath g₁ g₂).not_singleClass cut_oneVariable
      cut_uniquePartners.atMostOnePartner mismatch_reach (mismatchPath_not_solvable hg)).2,
    cut_dependencyAcyclic⟩

end Mismatch

/-! ## Gate 3: two wires through one two-ray star

`U = (W_{u₀,v_A} ⊎ [+v_A(s_A)]) ⊎ (W_{u₁,v_B} ⊎ [+v_B(s_B)]) ⊎ [−u₀(t₀), −u₁(t₁)]`, #307's `joined`
layout: the stars are `0` (`W_{u₀,v_A}`), `4` (`[+v_A(s_A)]`), `2` (`W_{u₁,v_B}`), `6`
(`[+v_B(s_B)]`) and `1` (the two-ray star). With `(v_A, v_B) = (v₀, v₁)` it is the typed linking's
union with a sequent test, with `(v₁, v₀)` the crossed one's. -/

section TwoWires

open ProbeB2 ProbeV0 AtomSeparationExamples LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples

/-- `unaryStar t` is the one-ray `listStar [t]`. -/
theorem unaryStar_eq_listStar (t : Term signature) : unaryStar t = listStar [t] := by
  unfold unaryStar listStar
  congr
  funext i
  match i with
  | ⟨0, _⟩ => rfl

/-- **Four distinct addresses.** -/
structure Distinct4 (u₀ u₁ vA vB : SequentVertex) : Prop where
  u₀u₁ : u₀ ≠ u₁
  u₀vA : u₀ ≠ vA
  u₀vB : u₀ ≠ vB
  u₁vA : u₁ ≠ vA
  u₁vB : u₁ ≠ vB
  vAvB : vA ≠ vB

variable {u₀ u₁ vA vB : SequentVertex}

/-- The union `U`, for payloads `t₀`, `t₁` (the two-ray star) and `sA`, `sB` (the ends). -/
abbrev twoWires (u₀ u₁ vA vB : SequentVertex) (t₀ t₁ sA sB : Term signature) :
    RawConstellation signature :=
  joined ((wire u₀ vA).disjointUnion (posS (.address vA) sA))
    ((wire u₁ vB).disjointUnion (posS (.address vB) sB))
    [ray false (.address u₀) t₀, ray false (.address u₁) t₁]

theorem twoWires_rayRef {t₀ t₁ sA sB : Term signature} {k p : Nat} {x : Term signature}
    (h : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true (.address u₀) X) ∨
    (k = 0 ∧ p = 1 ∧ x = ray false (.address vA) X) ∨
    (k = 4 ∧ p = 0 ∧ x = ray true (.address vA) sA) ∨
    (k = 2 ∧ p = 0 ∧ x = ray true (.address u₁) X) ∨
    (k = 2 ∧ p = 1 ∧ x = ray false (.address vB) X) ∨
    (k = 6 ∧ p = 0 ∧ x = ray true (.address vB) sB) ∨
    (k = 1 ∧ p = 0 ∧ x = ray false (.address u₀) t₀) ∨
    (k = 1 ∧ p = 1 ∧ x = ray false (.address u₁) t₁) := by
  rw [rayRef_joined] at h
  by_cases h0 : k % 4 = 0
  · simp only [h0, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hk : k / 4 % 2 = 0
    · simp only [hk, ↓reduceIte] at h
      obtain ⟨h1, hp, rfl⟩ := rayRef_single (s := oneLinkStar u₀ vA) h
      have hp2 : p < 2 := hp
      have hk0 : k = 0 := by omega
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact .inl ⟨hk0, rfl, rfl⟩
      · exact .inr (.inl ⟨hk0, rfl, rfl⟩)
    · simp only [hk, ↓reduceIte] at h
      obtain ⟨h1, rfl, rfl⟩ := unary_rayRef h
      exact .inr (.inr (.inl ⟨by omega, rfl, rfl⟩))
  · by_cases h2 : k % 4 = 2
    · simp (config := { decide := true }) only [h2, ↓reduceIte] at h
      rw [RawConstellation.rayRef_disjointUnion] at h
      by_cases hk : k / 4 % 2 = 0
      · simp only [hk, ↓reduceIte] at h
        obtain ⟨h1, hp, rfl⟩ := rayRef_single (s := oneLinkStar u₁ vB) h
        have hp2 : p < 2 := hp
        have hk0 : k = 2 := by omega
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · exact .inr (.inr (.inr (.inl ⟨hk0, rfl, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨hk0, rfl, rfl⟩))))
      · simp only [hk, ↓reduceIte] at h
        obtain ⟨h1, rfl, rfl⟩ := unary_rayRef h
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, rfl, rfl⟩)))))
    · by_cases h1 : k = 1
      · subst h1
        simp (config := { decide := true }) only [↓reduceIte] at h
        match p, h with
        | 0, h => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))))))
        | 1, h => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))))))
        | _ + 2, h => simp at h
      · simp [h0, h2, h1] at h

/-- The links of `U`, by star and position: `+u₀(X)`–`−u₀(t₀)`, `−v_A(X)`–`+v_A(s_A)`,
`+u₁(X)`–`−u₁(t₁)` and `−v_B(X)`–`+v_B(s_B)`, in either order. -/
def twoLinks (a b : Nat × Nat) : Prop :=
  (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
  (a = (0, 1) ∧ b = (4, 0)) ∨ (a = (4, 0) ∧ b = (0, 1)) ∨
  (a = (2, 0) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (2, 0)) ∨
  (a = (2, 1) ∧ b = (6, 0)) ∨ (a = (6, 0) ∧ b = (2, 1))

/-- **The links of `U` do not depend on the payloads**, at four distinct addresses. -/
theorem twoWires_dual_iff (hd : Distinct4 u₀ u₁ vA vB) {t₀ t₁ sA sB : Term signature}
    (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁) (hsA : PlainTerm sA) (hsB : PlainTerm sB)
    {a b : Nat × Nat} {x y : Term signature}
    (ha : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).rayRef a.1 a.2 = some x)
    (hb : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).rayRef b.1 b.2 = some y) :
    Dual selectStable x y ↔ twoLinks a b := by
  have hX := plainTerm_X
  have n1 : StableSite.address u₀ ≠ .address u₁ := fun e => hd.u₀u₁ (StableSite.address.inj e)
  have n2 : StableSite.address u₀ ≠ .address vA := fun e => hd.u₀vA (StableSite.address.inj e)
  have n3 : StableSite.address u₀ ≠ .address vB := fun e => hd.u₀vB (StableSite.address.inj e)
  have n4 : StableSite.address u₁ ≠ .address vA := fun e => hd.u₁vA (StableSite.address.inj e)
  have n5 : StableSite.address u₁ ≠ .address vB := fun e => hd.u₁vB (StableSite.address.inj e)
  have n6 : StableSite.address vA ≠ .address vB := fun e => hd.vAvB (StableSite.address.inj e)
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases twoWires_rayRef ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases twoWires_rayRef hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp (disch := first | assumption | exact plainTerm_X) only [dual_ray_iff] <;>
    simp [twoLinks, n1, n2, n3, n4, n5, n6, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm,
      unif_X, unif_X_right]

/-- **The stable proxy** `U` with every payload `X`, by `LocatedOneClassCompleteness`'s star fusion (`singleClass_fuse`) of
two copies of #350's `[−s_u(X)] ⊎ (W ⊎ [+s_v(X)])` (`oneAt_linkGen`): one class in the library's
`𝒰`, so a tree with one partner per ray, and connected. -/
theorem twoWires_proxy (hd : Distinct4 u₀ u₁ vA vB) :
    ∃ N, (twoWires u₀ u₁ vA vB X X X X).SupportBelow N ∧
      (twoWires u₀ u₁ vA vB X X X X).AtMostOnePartner selectStable ∧
      DependencyAcyclic (twoWires u₀ u₁ vA vB X X X X) selectStable ∧
      ∀ o o' : (twoWires u₀ u₁ vA vB X X X X).Occurrence,
        (twoWires u₀ u₁ vA vB X X X X).LinkReach selectStable o.val o'.val := by
  have side : ∀ u v : SequentVertex, u ≠ v →
      OneAt (sitesUnion (addressSite u) (addressSite v)) (linkGen u v)
        (RawConstellation.ofList [listStar [stableRay false (.address u)]]) := fun u v huv => by
    have h := oneAt_atom (StableSite.address u) (L := addressSite u) rfl
    rw [show negAtom (StableSite.address u) =
      RawConstellation.ofList [listStar [stableRay false (.address u)]] by
        unfold negAtom atomStar; rw [unaryStar_eq_listStar]] at h
    exact oneAt_symm (oneAt_linkGen huv h)
  have hL : MLL.Apart (sitesUnion (addressSite u₀) (addressSite vA))
      (sitesUnion (addressSite u₁) (addressSite vB)) := by
    rintro ℓ (rfl | rfl) (h | h) <;> have := StableSite.address.inj h
    · exact hd.u₀u₁ this
    · exact hd.u₀vB this
    · exact hd.u₁vA this.symm
    · exact hd.vAvB this
  have h := singleClass_fuse hL (side _ _ hd.u₀vA) (side _ _ hd.u₁vB)
  obtain ⟨N, hN⟩ := h.1.1.1
  have hone : (twoWires u₀ u₁ vA vB X X X X).AtMostOnePartner selectStable := h.1.1.2.1
  have hlink : (twoWires u₀ u₁ vA vB X X X X).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked h.1.2
  have hac := hone.dependencyAcyclic_of_singleClass hN hlink h.2
  exact ⟨N, hN, hone, hac, ((hone.singleClass_iff hN hlink hac).mp h.2).2⟩

theorem list_shape (a b c d : Term signature) :
    ∀ k, (RawConstellation.ofList [listStar [a, b]] k).map Sigma.fst =
      (RawConstellation.ofList [listStar [c, d]] k).map Sigma.fst
  | 0 => rfl
  | _ + 1 => by simp [RawConstellation.ofList]

theorem twoWires_shape (t₀ t₁ sA sB t₀' t₁' sA' sB' : Term signature) :
    ∀ k, ((twoWires u₀ u₁ vA vB t₀ t₁ sA sB) k).map Sigma.fst =
      ((twoWires u₀ u₁ vA vB t₀' t₁' sA' sB') k).map Sigma.fst :=
  shape_disjointUnion
    (shape_disjointUnion (shape_disjointUnion (fun _ => rfl) (unary_shape _ _))
      (shape_disjointUnion (fun _ => rfl) (unary_shape _ _)))
    (list_shape _ _ _ _)

theorem twoWires_linkPattern (hd : Distinct4 u₀ u₁ vA vB) {t₀ t₁ sA sB : Term signature}
    (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁) (hsA : PlainTerm sA) (hsB : PlainTerm sB) :
    (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).LinkPattern (twoWires u₀ u₁ vA vB X X X X)
      selectStable selectStable :=
  linkPattern_of (twoWires_shape _ _ _ _ _ _ _ _) (twoWires_dual_iff hd ht₀ ht₁ hsA hsB)
    (twoWires_dual_iff hd plainTerm_X plainTerm_X plainTerm_X plainTerm_X)

/-- **The joint equations of `U`**: one value `x` of the two-ray star's variable such that `t₀[x]`
is an instance of `s_A` and `t₁[x]` one of `s_B`, each end with its own variable. -/
def JointSol (t₀ t₁ sA sB : Term signature) : Prop :=
  ∃ x a b : Term signature, Term.subst (fun _ => x) t₀ = Term.subst (fun _ => a) sA ∧
    Term.subst (fun _ => x) t₁ = Term.subst (fun _ => b) sB

/-- The path `[+v_A(s_A)] → W_{u₀,v_A} → [−u₀(t₀), −u₁(t₁)] → W_{u₁,v_B} → [+v_B(s_B)]`. -/
def twoWiresPath (u₀ u₁ vA vB : SequentVertex) {t₀ t₁ sA sB : Term signature}
    (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁) (hsA : PlainTerm sA) (hsB : PlainTerm sB) :
    LinkPath (twoWires u₀ u₁ vA vB t₀ t₁ sA sB) selectStable where
  len := 4
  star := fun k => match k with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 6
  out := fun k => match k with | 0 => 0 | 1 => 0 | _ => 1
  inn := fun k => match k with | 1 => 1 | _ => 0
  outVal := fun k => match k with
    | 0 => ray true (.address vA) sA | 1 => ray true (.address u₀) X
    | 2 => ray false (.address u₁) t₁ | _ => ray false (.address vB) X
  inVal := fun k => match k with
    | 1 => ray false (.address vA) X | 2 => ray false (.address u₀) t₀
    | 3 => ray true (.address u₁) X | _ => ray true (.address vB) sB
  out_ref := fun k hk => by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals rfl
  in_ref := fun k hk => by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals rfl
  dual := fun k hk => by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact (dual_ray_iff hsA plainTerm_X).mpr ⟨rfl, rfl, unif_X_right _⟩
    · exact (dual_ray_iff plainTerm_X ht₀).mpr ⟨rfl, rfl, unif_X _⟩
    · exact (dual_ray_iff ht₁ plainTerm_X).mpr ⟨rfl, rfl, unif_X_right _⟩
    · exact (dual_ray_iff plainTerm_X hsB).mpr ⟨rfl, rfl, unif_X _⟩

variable {t₀ t₁ sA sB : Term signature}

theorem twoWires_oneVariable (ht₀ : OneVar t₀) (ht₁ : OneVar t₁) (hsA : OneVar sA)
    (hsB : OneVar sB) : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).OneVariable := fun r => by
  rcases twoWires_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · exact ray_oneVar oneVar_X
  · exact ray_oneVar oneVar_X
  · exact ray_oneVar hsA
  · exact ray_oneVar oneVar_X
  · exact ray_oneVar oneVar_X
  · exact ray_oneVar hsB
  · exact ray_oneVar ht₀
  · exact ray_oneVar ht₁

/-- **`U` is a tree**, whatever its payloads: bounded, one partner per ray, acyclic, connected
(transferred from the proxy along the pattern of links). -/
theorem twoWires_tree (hd : Distinct4 u₀ u₁ vA vB) (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁)
    (hsA : PlainTerm sA) (hsB : PlainTerm sB) :
    ∃ N, (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).SupportBelow N ∧
      (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).AtMostOnePartner selectStable ∧
      DependencyAcyclic (twoWires u₀ u₁ vA vB t₀ t₁ sA sB) selectStable ∧
      ∀ o o' : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).Occurrence,
        (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).LinkReach selectStable o.val o'.val := by
  obtain ⟨N, hN, hone, hac, hreach⟩ := twoWires_proxy hd
  have hp := twoWires_linkPattern hd ht₀ ht₁ hsA hsB
  exact ⟨N, supportBelow_of_shape hp.shape hN, atMostOnePartner_of_linkPattern hp hone,
    DependencyAcyclic.of_linkPattern hp hac, fun o o' =>
      (hreach ⟨o.val, RawConstellation.occurs_of_shape hp.shape o.property⟩
        ⟨o'.val, RawConstellation.occurs_of_shape hp.shape o'.property⟩).of_linkPattern hp.symm⟩

/-- **A solution of the joint equations solves every link of `U`**, with the value `x` at the
two-ray star, `t₀[x]` and `t₁[x]` at the wires, and the ends' own values. -/
theorem twoWires_linksSolvedBy (hd : Distinct4 u₀ u₁ vA vB) (ht₀ : PlainTerm t₀)
    (ht₁ : PlainTerm t₁) (hsA : PlainTerm sA) (hsB : PlainTerm sB) {x a b : Term signature}
    (e₁ : Term.subst (fun _ => x) t₀ = Term.subst (fun _ => a) sA)
    (e₂ : Term.subst (fun _ => x) t₁ = Term.subst (fun _ => b) sB) :
    (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).LinksSolvedBy selectStable (fun k => match k with
      | 1 => x | 0 => Term.subst (fun _ => x) t₀ | 4 => a | 2 => Term.subst (fun _ => x) t₁
      | _ => b) := by
  intro i j r q hdual
  have hl := (twoWires_dual_iff hd ht₀ ht₁ hsA hsB (a := (i, r.index.val)) (b := (j, q.index.val))
    r.rayRef_eq q.rayRef_eq).mp hdual
  rcases twoWires_rayRef r.rayRef_eq with ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ |
      ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ <;>
    rcases twoWires_rayRef q.rayRef_eq with ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ |
      ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ <;>
    subst hi hj <;> rw [hri, hqi] at hl <;> (try simp [twoLinks] at hl) <;> rw [hrv, hqv] <;>
    simp (disch := first | assumption | exact plainTerm_X) only [subst_underlying_ray] <;>
    first
      | rfl
      | exact congrArg (Term.app _) (funext fun _ => e₁)
      | exact congrArg (Term.app _) (funext fun _ => e₁.symm)
      | exact congrArg (Term.app _) (funext fun _ => e₂)
      | exact congrArg (Term.app _) (funext fun _ => e₂.symm)

/-- **A path solution of `U` solves its joint equations.** -/
theorem jointSol_of_solvable (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁) (hsA : PlainTerm sA)
    (hsB : PlainTerm sB) (h : (twoWiresPath u₀ u₁ vA vB ht₀ ht₁ hsA hsB).Solvable) :
    JointSol t₀ t₁ sA sB := by
  obtain ⟨x, hx⟩ := h
  have h0 : Term.subst (fun _ => x 0) (Term.underlying (ray true (.address vA) sA)) =
      Term.subst (fun _ => x 1) (Term.underlying (ray false (.address vA) X)) := hx 0 (show 0 < 4 by decide)
  have h1 : Term.subst (fun _ => x 1) (Term.underlying (ray true (.address u₀) X)) =
      Term.subst (fun _ => x 2) (Term.underlying (ray false (.address u₀) t₀)) := hx 1 (show 1 < 4 by decide)
  have h2 : Term.subst (fun _ => x 2) (Term.underlying (ray false (.address u₁) t₁)) =
      Term.subst (fun _ => x 3) (Term.underlying (ray true (.address u₁) X)) := hx 2 (show 2 < 4 by decide)
  have h3 : Term.subst (fun _ => x 3) (Term.underlying (ray false (.address vB) X)) =
      Term.subst (fun _ => x 4) (Term.underlying (ray true (.address vB) sB)) := hx 3 (show 3 < 4 by decide)
  rw [subst_underlying_ray _ _ _ hsA, subst_underlying_ray _ _ _ plainTerm_X] at h0
  rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht₀] at h1
  rw [subst_underlying_ray _ _ _ ht₁, subst_underlying_ray _ _ _ plainTerm_X] at h2
  rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hsB] at h3
  have e0 := unary_arg_inj (arity_site _) h0
  have e1 := unary_arg_inj (arity_site _) h1
  have e2 := unary_arg_inj (arity_site _) h2
  have e3 := unary_arg_inj (arity_site _) h3
  exact ⟨x 2, x 0, x 4, e1.symm.trans e0.symm, e2.trans e3⟩

/-- **Gate 3's class theorem: `U` is one class exactly when its joint equations are solvable.**
Right to left: the positive lemma (`singleClass_of_solvedTree`) on the tree `U`. Left to right:
the negative lemma (`LinkPath.not_singleClass`) on the path through all five stars. Payloads with
the one variable `0`, four distinct addresses. -/
theorem twoWires_singleClass_iff (hd : Distinct4 u₀ u₁ vA vB) (ht₀ : OneVar t₀)
    (ht₁ : OneVar t₁) (hsA : OneVar sA) (hsB : OneVar sB) :
    (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).SingleClass selectStable ↔ JointSol t₀ t₁ sA sB := by
  obtain ⟨N, hN, hone, hac, hreach⟩ := twoWires_tree hd ht₀.1 ht₁.1 hsA.1 hsB.1
  have hU : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).OneVariable :=
    twoWires_oneVariable ht₀ ht₁ hsA hsB
  constructor
  · intro hsc
    refine Classical.byContradiction fun hn => ?_
    exact ((twoWiresPath u₀ u₁ vA vB ht₀.1 ht₁.1 hsA.1 hsB.1).not_singleClass hU hone
      (fun o => hreach o ⟨4, rfl⟩) fun hs => hn (jointSol_of_solvable _ _ _ _ hs)).1 hsc
  · rintro ⟨x, a, b, e₁, e₂⟩
    exact singleClass_of_solvedTree hN hone hac ⟨⟨0, rfl⟩⟩ hreach hU
      (twoWires_linksSolvedBy hd ht₀.1 ht₁.1 hsA.1 hsB.1 e₁ e₂)

/-- The four leaf sites of `U`. -/
def fourSites (u₀ u₁ vA vB : SequentVertex) : StableSite → Prop :=
  sitesUnion (sitesUnion (addressSite u₀) (addressSite vA))
    (sitesUnion (addressSite u₁) (addressSite vB))

/-- **`U` is in `𝒰ⁱ` at its four sites**, whatever its number of classes (zero or one). -/
theorem twoWires_iu (hd : Distinct4 u₀ u₁ vA vB) (ht₀ : OneVar t₀) (ht₁ : OneVar t₁)
    (hsA : OneVar sA) (hsB : OneVar sB) :
    IU (fourSites u₀ u₁ vA vB) (twoWires u₀ u₁ vA vB t₀ t₁ sA sB) := by
  obtain ⟨N, hN, hone, hac, hreach⟩ := twoWires_tree hd ht₀.1 ht₁.1 hsA.1 hsB.1
  have hU : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).OneVariable :=
    twoWires_oneVariable ht₀ ht₁ hsA hsB
  have hfin : (twoWires u₀ u₁ vA vB t₀ t₁ sA sB).FiniteClasses selectStable := by
    by_cases hj : JointSol t₀ t₁ sA sB
    · obtain ⟨x, a, b, e₁, e₂⟩ := hj
      exact finiteClasses_of_acyclic hN hone hU
        (twoWires_linksSolvedBy hd ht₀.1 ht₁.1 hsA.1 hsB.1 e₁ e₂) hac
    · exact ((twoWiresPath u₀ u₁ vA vB ht₀.1 ht₁.1 hsA.1 hsB.1).not_singleClass hU hone
        (fun o => hreach o ⟨4, rfl⟩) fun hs => hj (jointSol_of_solvable _ _ _ _ hs)).2
  refine ⟨⟨⟨N, hN⟩, hone, hfin⟩, instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩
  rcases twoWires_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨_, .inl (.inl rfl), ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inl (.inr rfl), ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inl (.inr rfl), ray_instanceAt _ _ hsA.1⟩
  · exact ⟨_, .inr (.inl rfl), ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inr (.inr rfl), ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inr (.inr rfl), ray_instanceAt _ _ hsB.1⟩
  · exact ⟨_, .inl (.inl rfl), ray_instanceAt _ _ ht₀.1⟩
  · exact ⟨_, .inr (.inl rfl), ray_instanceAt _ _ ht₁.1⟩

end TwoWires

/-! ## Gate 3: the sequent `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` over `Ω'`

The previous probe has no compound interpretation (only `axiomPar'` for one axiom). The minimal
one is built here: #350's `OneClassBasis.interp`, `tests`, `placedTests`, `placed` and `sequent`,
verbatim in shape, with `IU`, `IOneAt` and `ineg` in place of `𝒰`, `O¹` and `negOneAt`, and
`Ω'_i` at each address. -/

section Sequent

open ProbeB2 ProbeV0 AtomSeparationExamples LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples OneClassBasis

/-- `(A ⊙ B)^⊥⊥` in `𝒰ⁱ_{L₁ ∪ L₂}` (#345's `tensorOneAt`). -/
def itensor (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  ineg (sitesUnion L₁ L₂) (ineg (sitesUnion L₁ L₂) (A.pretensor B))

/-- **The interpretation over `Ω'`** (#350's `OneClassBasis.interp`, in `𝒰ⁱ`). -/
def iinterp : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => Ω' i (.address w)
  | .negAtom i, w => ineg (addressSite w) (Ω' i (.address w))
  | .tensor a b, w => itensor (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (iinterp a (child w .left)) (iinterp b (child w .right))
  | .par a b, w => ineg (sitesUnion (formulaSites a (child w .left))
        (formulaSites b (child w .right)))
      (itensor (formulaSites a (child w .left)) (formulaSites b (child w .right))
        (ineg (formulaSites a (child w .left)) (iinterp a (child w .left)))
        (ineg (formulaSites b (child w .right)) (iinterp b (child w .right))))

/-- **The tests of `⟦C⟧ⁱ_w`**: its `ineg` at its leaf sites (#350's `OneClassBasis.tests`). -/
def itests (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  ineg (formulaSites C w) (iinterp C w)

/-- **The tests of a placement** (#350's `placedTests`): the pre-tensor of its formulas' tests. -/
def iplacedTests : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (itests C w).pretensor (iplacedTests Θ)

/-- **`⟦⊢ Γ⟧ⁱ`** (#350's `OneClassBasis.sequent`): `ineg` of the tests at the roots. -/
def isequent (Γ : List Formula) : PreBehaviour signature :=
  ineg (placedSites (rootPlacement Γ 0)) (iplacedTests (rootPlacement Γ 0))

/-- A member of `A` in the universe is in `A^⊥⊥` (pointwise `subset_biorthogonalIn`). -/
theorem mem_biorth {L : StableSite → Prop} {A : PreBehaviour signature}
    {Φ : RawConstellation signature} (hU : IU L Φ) (hA : A Φ) : ineg L (ineg L A) Φ :=
  ⟨hU, fun _ hy => iOneAt_symm (hy.2 Φ hA)⟩

/-- **A constellation with no link is in `𝒰ⁱ`**, its rays having one variable. -/
theorem iu_of_noDual {L : StableSite → Prop} {Φ : RawConstellation signature} {N : Nat}
    (hN : Φ.SupportBelow N) (hU : Φ.OneVariable)
    (hnd : ∀ {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value)
    (hloc : InstanceLocatedAt L Φ) : IU L Φ := by
  have hone : Φ.AtMostOnePartner selectStable := fun r s _ hd _ => absurd hd (hnd r s)
  have hκ : Φ.LinksSolvedBy selectStable (fun _ => X) := fun r s hd => absurd hd (hnd r s)
  have hac : DependencyAcyclic Φ selectStable := fun d _ _ _ => by
    obtain ⟨x, y, hx, hy, hd⟩ := d.linkedRefs
    obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
    obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
    exact hnd r s hd
  exact ⟨⟨⟨N, hN⟩, hone, finiteClasses_of_acyclic hN hone hU hκ hac⟩, hloc⟩

/-- `[+ℓ(s)] ⊎ [+ℓ'(s')]`. -/
abbrev posPair (ℓ ℓ' : StableSite) (s s' : Term signature) : RawConstellation signature :=
  (posS ℓ s).disjointUnion (posS ℓ' s')

theorem posPair_rayRef {ℓ ℓ' : StableSite} {s s' : Term signature} {k p : Nat} {x : Term signature}
    (h : (posPair ℓ ℓ' s s').rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true ℓ s) ∨ (k = 1 ∧ p = 0 ∧ x = ray true ℓ' s') := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **Two positive one-ray stars are in `𝒰ⁱ`** at any sites holding theirs. -/
theorem posPair_iu {L : StableSite → Prop} {ℓ ℓ' : StableSite} {s s' : Term signature}
    (hs : OneVar s) (hs' : OneVar s') (hℓ : L ℓ) (hℓ' : L ℓ') : IU L (posPair ℓ ℓ' s s') := by
  refine iu_of_noDual (N := 2) (fun i hi => ?_) (fun r => ?_) (fun r q hd => ?_)
    (instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_)
  · change ((posS ℓ s).disjointUnion (posS ℓ' s') i).isSome = true at hi
    unfold RawConstellation.disjointUnion at hi
    by_cases hk : i % 2 = 0
    · simp only [hk, ↓reduceIte] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      try simp at this
      omega
    · simp only [hk, ↓reduceIte] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      try simp at this
      omega
  · rcases posPair_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact ray_oneVar hs
    · exact ray_oneVar hs'
  · rcases posPair_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;>
      rcases posPair_rayRef q.rayRef_eq with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> rw [h, h'] at hd <;>
      exact not_dual_same_sign (by first | exact hs.1 | exact hs'.1)
        (by first | exact hs.1 | exact hs'.1) hd
  · rcases posPair_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨_, hℓ, ray_instanceAt _ _ hs.1⟩
    · exact ⟨_, hℓ', ray_instanceAt _ _ hs'.1⟩

/-! ### The sequent, the two linkings, the test -/

/-- The roots `(0, ε)` and `(1, ε)`, and the leaves `u₀ = (0, l)`, `u₁ = (0, r)` of `X₀ ⊗ X₁` and
`v₀ = (1, l)`, `v₁ = (1, r)` of `X₀^⊥ ⅋ X₁^⊥`. -/
abbrev r₀ : SequentVertex := (0, [])
abbrev r₁ : SequentVertex := (1, [])
abbrev lu₀ : SequentVertex := child r₀ .left
abbrev lu₁ : SequentVertex := child r₀ .right
abbrev lv₀ : SequentVertex := child r₁ .left
abbrev lv₁ : SequentVertex := child r₁ .right

/-- `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`. -/
abbrev Γc : List Formula := [.tensor (.atom 0) (.atom 1), .par (.negAtom 0) (.negAtom 1)]

/-- **The typed linking's vehicle**: `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)]`. -/
abbrev typedV : RawConstellation signature := oneLinkingVehicle [(lu₀, lv₀), (lu₁, lv₁)]

/-- **The crossed linking's vehicle**: `[+u₀(X), −v₁(X)] ⊎ [+u₁(X), −v₀(X)]`. -/
abbrev crossedV : RawConstellation signature := oneLinkingVehicle [(lu₀, lv₁), (lu₁, lv₀)]

/-- **A test of `X₀ ⊗ X₁` at `r₀`, the candidate**: one star `[−u₀(t₀), −u₁(t₁)]`, the two leaf
tests `[−u₀(t₀)]`, `[−u₁(t₁)]` fused (#307's `locatedTest_tensor` shape, as fused in `LocatedOneClassCompleteness`), its two rays sharing
the variable `0`. -/
abbrev tensorTest (t₀ t₁ : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [listStar [ray false (.address lu₀) t₀, ray false (.address lu₁) t₁]]

/-- **A test of `X₀^⊥ ⅋ X₁^⊥` at `r₁`**: the union `[+v₀(s₀)] ⊎ [+v₁(s₁)]` of a leaf test at each
leaf (#307's `locatedTest_par` shape). -/
abbrev parTest (s₀ s₁ : Term signature) : RawConstellation signature :=
  posPair (.address lv₀) (.address lv₁) s₀ s₁

/-- **The test of the sequent**: `tensorTest ⊎ (parTest ⊎ ∅)`, a member of the pre-tensor of the
formulas' tests (`iplacedTests`) when its two parts are tests. -/
abbrev seqTest (t₀ t₁ s₀ s₁ : Term signature) : RawConstellation signature :=
  (tensorTest t₀ t₁).disjointUnion ((parTest s₀ s₁).disjointUnion (emptyConstellation signature))

theorem distinct_typed : Distinct4 lu₀ lu₁ lv₀ lv₁ :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem distinct_crossed : Distinct4 lu₀ lu₁ lv₁ lv₀ :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The par part is a test** whenever each `[+vᵢ(sᵢ)]` is a generator of `Ω'_i` at `vᵢ`: the
pre-tensor of the leaf tests lies in `¬⟦X₀^⊥ ⅋ X₁^⊥⟧ⁱ`, as in #350. Proved in Lean. -/
theorem parTest_mem {s₀ s₁ : Term signature} (hs₀ : s₀ = X ∨ s₀ = dot (idxTerm 0) X)
    (hs₁ : s₁ = X ∨ s₁ = dot (idxTerm 1) X) :
    itests (.par (.negAtom 0) (.negAtom 1)) r₁ (parTest s₀ s₁) := by
  have o₀ : OneVar s₀ := by
    rcases hs₀ with rfl | rfl
    · exact oneVar_X
    · exact oneVar_idx 0
  have o₁ : OneVar s₁ := by
    rcases hs₁ with rfl | rfl
    · exact oneVar_X
    · exact oneVar_idx 1
  have hiu : IU (formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁) (parTest s₀ s₁) :=
    posPair_iu o₀ o₁ (.inl rfl) (.inr rfl)
  refine mem_biorth hiu (mem_biorth hiu ⟨_, _, ?_, ?_, rfl⟩)
  · exact gen_mem_testsNeg' (v := lv₀) (j := 0) (hs₀.elim (fun h => .inl (by rw [h]))
      (fun h => .inr (by rw [h])))
  · exact gen_mem_testsNeg' (v := lv₁) (j := 1) (hs₁.elim (fun h => .inl (by rw [h]))
      (fun h => .inr (by rw [h])))

/-- **The test of the sequent is in `iplacedTests`**, given that its tensor part is a test of
`X₀ ⊗ X₁` (the hypothesis `hT`) and its par part is made of generators. -/
theorem seqTest_mem {t₀ t₁ s₀ s₁ : Term signature}
    (hT : itests (.tensor (.atom 0) (.atom 1)) r₀ (tensorTest t₀ t₁))
    (hs₀ : s₀ = X ∨ s₀ = dot (idxTerm 0) X) (hs₁ : s₁ = X ∨ s₁ = dot (idxTerm 1) X) :
    iplacedTests (rootPlacement Γc 0) (seqTest t₀ t₁ s₀ s₁) :=
  ⟨_, _, hT, ⟨_, _, parTest_mem hs₀ hs₁, rfl, rfl⟩, rfl⟩

/-! ### The sequent test against the two vehicles -/

open RawConstellation in
/-- `(w₀ ⊎ w₁) ⊎ (p ⊎ q)` presents `(w₀ ⊎ p) ⊎ (w₁ ⊎ q)`. -/
noncomputable def interchange (w₀ w₁ p q : RawConstellation signature) :
    ((w₀.disjointUnion w₁).disjointUnion (p.disjointUnion q)).PresentationEquiv
      ((w₀.disjointUnion p).disjointUnion (w₁.disjointUnion q)) :=
  (disjointUnion_assoc w₀ w₁ (p.disjointUnion q)).trans
    (((PresentationEquiv.refl w₀).disjointUnion (disjointUnion_assoc w₁ p q).symm).trans
      (((PresentationEquiv.refl w₀).disjointUnion
          ((disjointUnion_comm w₁ p).disjointUnion (PresentationEquiv.refl q))).trans
        (((PresentationEquiv.refl w₀).disjointUnion (disjointUnion_assoc p w₁ q)).trans
          (disjointUnion_assoc w₀ p (w₁.disjointUnion q)).symm)))

open RawConstellation in
/-- `(a ⊎ ((p ⊎ q) ⊎ ∅)) ⊎ (w₀ ⊎ w₁)` presents `((w₀ ⊎ p) ⊎ (w₁ ⊎ q)) ⊎ a`. -/
noncomputable def regroup (a p q w₀ w₁ : RawConstellation signature) :
    ((a.disjointUnion ((p.disjointUnion q).disjointUnion (emptyConstellation signature))).disjointUnion
      (w₀.disjointUnion w₁)).PresentationEquiv
      (((w₀.disjointUnion p).disjointUnion (w₁.disjointUnion q)).disjointUnion a) :=
  (((PresentationEquiv.refl a).disjointUnion (disjointUnion_empty_right _)).disjointUnion
      (PresentationEquiv.refl _)).trans
    ((disjointUnion_comm _ _).trans
      (((PresentationEquiv.refl _).disjointUnion (disjointUnion_comm a _)).trans
        ((disjointUnion_assoc _ _ a).symm.trans
          ((interchange w₀ w₁ p q).disjointUnion (PresentationEquiv.refl a)))))

open RawConstellation in
/-- **The typed union presents `U` with `(v_A, v_B) = (v₀, v₁)`.** -/
noncomputable def typedEquiv (t₀ t₁ s₀ s₁ : Term signature) :
    ((seqTest t₀ t₁ s₀ s₁).disjointUnion typedV).PresentationEquiv
      (twoWires lu₀ lu₁ lv₀ lv₁ t₀ t₁ s₀ s₁) :=
  ((PresentationEquiv.refl _).disjointUnion (oneLinkingVehicle_append [(lu₀, lv₀)] [(lu₁, lv₁)])).trans
    (regroup _ _ _ _ _)

open RawConstellation in
/-- **The crossed union presents `U` with `(v_A, v_B) = (v₁, v₀)`.** -/
noncomputable def crossedEquiv (t₀ t₁ s₀ s₁ : Term signature) :
    ((seqTest t₀ t₁ s₀ s₁).disjointUnion crossedV).PresentationEquiv
      (twoWires lu₀ lu₁ lv₁ lv₀ t₀ t₁ s₁ s₀) :=
  ((((PresentationEquiv.refl _).disjointUnion
      ((disjointUnion_comm _ _).disjointUnion (PresentationEquiv.refl _))).disjointUnion
    (oneLinkingVehicle_append [(lu₀, lv₁)] [(lu₁, lv₀)]))).trans (regroup _ _ _ _ _)

theorem fourSites_placed {vA vB : SequentVertex} (hA : vA = lv₀ ∨ vA = lv₁)
    (hB : vB = lv₀ ∨ vB = lv₁) :
    ∀ ℓ, fourSites lu₀ lu₁ vA vB ℓ → placedSites (rootPlacement Γc 0) ℓ := by
  have t : ∀ ℓ, formulaSites (.tensor (.atom 0) (.atom 1)) r₀ ℓ →
      placedSites (rootPlacement Γc 0) ℓ := fun ℓ h => ⟨_, List.mem_cons_self, h⟩
  have q : ∀ ℓ, formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁ ℓ →
      placedSites (rootPlacement Γc 0) ℓ :=
    fun ℓ h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  have v : ∀ {w}, (w = lv₀ ∨ w = lv₁) → ∀ ℓ, addressSite w ℓ →
      placedSites (rootPlacement Γc 0) ℓ := fun hw ℓ h => by
    rcases hw with rfl | rfl
    · exact q ℓ (.inl h)
    · exact q ℓ (.inr h)
  rintro ℓ ((h | h) | (h | h))
  · exact t ℓ (.inl h)
  · exact v hA ℓ h
  · exact t ℓ (.inr h)
  · exact v hB ℓ h

/-- **Gate 3, typed linking, every sequent test of this shape**: for payloads with the one
variable `0`, the typed vehicle is one class with `[−u₀(t₀), −u₁(t₁)] ⊎ ([+v₀(s₀)] ⊎ [+v₁(s₁)] ⊎ ∅)`
in `𝒰ⁱ` at the sequent's sites exactly when `t₀[x] ≤ s₀` and `t₁[x] ≤ s₁` for one `x`. -/
theorem typed_iff {t₀ t₁ s₀ s₁ : Term signature} (ht₀ : OneVar t₀) (ht₁ : OneVar t₁)
    (hs₀ : OneVar s₀) (hs₁ : OneVar s₁) :
    IOneAt (placedSites (rootPlacement Γc 0)) (seqTest t₀ t₁ s₀ s₁) typedV ↔
      JointSol t₀ t₁ s₀ s₁ := by
  constructor
  · intro h
    exact (twoWires_singleClass_iff distinct_typed ht₀ ht₁ hs₀ hs₁).mp
      (RawConstellation.SingleClass.of_presentationEquiv (typedEquiv _ _ _ _) h.2)
  · intro hj
    exact IOneAt.of_equiv (typedEquiv t₀ t₁ s₀ s₁).symm
      (fourSites_placed (.inl rfl) (.inr rfl))
      ⟨twoWires_iu distinct_typed ht₀ ht₁ hs₀ hs₁,
        (twoWires_singleClass_iff distinct_typed ht₀ ht₁ hs₀ hs₁).mpr hj⟩

/-- **Gate 3, crossed linking, the same tests**: one class exactly when `t₀[x] ≤ s₁` and
`t₁[x] ≤ s₀` for one `x`: the ends are swapped. -/
theorem crossed_iff {t₀ t₁ s₀ s₁ : Term signature} (ht₀ : OneVar t₀) (ht₁ : OneVar t₁)
    (hs₀ : OneVar s₀) (hs₁ : OneVar s₁) :
    IOneAt (placedSites (rootPlacement Γc 0)) (seqTest t₀ t₁ s₀ s₁) crossedV ↔
      JointSol t₀ t₁ s₁ s₀ := by
  constructor
  · intro h
    exact (twoWires_singleClass_iff distinct_crossed ht₀ ht₁ hs₁ hs₀).mp
      (RawConstellation.SingleClass.of_presentationEquiv (crossedEquiv _ _ _ _) h.2)
  · intro hj
    exact IOneAt.of_equiv (crossedEquiv t₀ t₁ s₀ s₁).symm
      (fourSites_placed (.inr rfl) (.inl rfl))
      ⟨twoWires_iu distinct_crossed ht₀ ht₁ hs₁ hs₀,
        (twoWires_singleClass_iff distinct_crossed ht₀ ht₁ hs₁ hs₀).mpr hj⟩

theorem subst_idxX (i : Nat) (x : Term signature) :
    Term.subst (fun _ => x) (dot (idxTerm i) X) = dot (idxTerm i) x := by
  rw [subst_dot, subst_idxTerm]; rfl

theorem not_jointSol_idx {i j : Nat} (hij : i ≠ j) {t₁ s : Term signature} :
    ¬ JointSol (dot (idxTerm i) X) t₁ (dot (idxTerm j) X) s := by
  rintro ⟨x, a, b, e, -⟩
  rw [subst_idxX, subst_idxX] at e
  exact hij (idxTerm_injective (dot_inj e).1)

/-- **The discriminating test**: `T = [−u₀(0·U), −u₁(1·U)] ⊎ ([+v₀(0·Y)] ⊎ [+v₁(1·Y)] ⊎ ∅)`. -/
abbrev discTest : RawConstellation signature :=
  seqTest (dot (idxTerm 0) X) (dot (idxTerm 1) X) (dot (idxTerm 0) X) (dot (idxTerm 1) X)

/-- **The crossed linking fails `T`**: the union is in `𝒰ⁱ` at the sequent's sites (a tree, every
link pairwise unifiable), with **no** correct saturated class: on the path
`[+v₁(1·Y)] — W_{u₀,v₁} — [−u₀(0·U), −u₁(1·U)]` the wire's `X` would be `1·_` and `0·_`. -/
theorem crossed_fails_disc :
    ¬ IOneAt (placedSites (rootPlacement Γc 0)) discTest crossedV := fun h =>
  not_jointSol_idx (by decide : (0 : Nat) ≠ 1)
    ((crossed_iff (oneVar_idx 0) (oneVar_idx 1) (oneVar_idx 0) (oneVar_idx 1)).mp h)

/-- **The typed linking passes `T`.** -/
theorem typed_passes_disc : IOneAt (placedSites (rootPlacement Γc 0)) discTest typedV :=
  (typed_iff (oneVar_idx 0) (oneVar_idx 1) (oneVar_idx 0) (oneVar_idx 1)).mpr
    ⟨X, X, X, rfl, rfl⟩

/-- **Gate 3, crossed rejected**: if `[−u₀(0·U), −u₁(1·U)]` is a test of `X₀ ⊗ X₁` at `r₀` (`hT`;
argued by hand, its Lean support is `tensorTest_gens` below), then the crossed vehicle is not in
`⟦⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥⟧ⁱ`: it fails the test `T` (whose par part is proved a test). -/
theorem crossed_rejected
    (hT : itests (.tensor (.atom 0) (.atom 1)) r₀
      (tensorTest (dot (idxTerm 0) X) (dot (idxTerm 1) X))) :
    ¬ isequent Γc crossedV := fun h =>
  crossed_fails_disc (h.2 _ (seqTest_mem hT (.inr rfl) (.inr rfl)))

/-- **The natural family, typed**: with the tensor part `[−u₀(0·U), −u₁(1·U)]`, the typed vehicle
passes the sequent test for every choice of generators `s₀ ∈ {X, 0·Y}`, `s₁ ∈ {X, 1·Y}` at the
par leaves. -/
theorem typed_passes_gens {s₀ s₁ : Term signature} (hs₀ : s₀ = X ∨ s₀ = dot (idxTerm 0) X)
    (hs₁ : s₁ = X ∨ s₁ = dot (idxTerm 1) X) :
    IOneAt (placedSites (rootPlacement Γc 0))
      (seqTest (dot (idxTerm 0) X) (dot (idxTerm 1) X) s₀ s₁) typedV := by
  have o₀ : OneVar s₀ := by
    rcases hs₀ with rfl | rfl
    · exact oneVar_X
    · exact oneVar_idx 0
  have o₁ : OneVar s₁ := by
    rcases hs₁ with rfl | rfl
    · exact oneVar_X
    · exact oneVar_idx 1
  refine (typed_iff (oneVar_idx 0) (oneVar_idx 1) o₀ o₁).mpr ⟨X, ?_⟩
  rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
  · exact ⟨dot (idxTerm 0) X, dot (idxTerm 1) X, subst_idxX 0 X, subst_idxX 1 X⟩
  · exact ⟨dot (idxTerm 0) X, X, subst_idxX 0 X, rfl⟩
  · exact ⟨X, dot (idxTerm 1) X, rfl, subst_idxX 1 X⟩
  · exact ⟨X, X, rfl, rfl⟩

/-- **The natural family, crossed**: with the same tensor part, the crossed vehicle fails every
generator choice with an indexed generator, and passes only `s₀ = s₁ = X`. -/
theorem crossed_gens_iff {s₀ s₁ : Term signature} (hs₀ : s₀ = X ∨ s₀ = dot (idxTerm 0) X)
    (hs₁ : s₁ = X ∨ s₁ = dot (idxTerm 1) X) :
    IOneAt (placedSites (rootPlacement Γc 0))
      (seqTest (dot (idxTerm 0) X) (dot (idxTerm 1) X) s₀ s₁) crossedV ↔ s₀ = X ∧ s₁ = X := by
  have o₀ : OneVar s₀ := by
    rcases hs₀ with rfl | rfl
    · exact oneVar_X
    · exact oneVar_idx 0
  have o₁ : OneVar s₁ := by
    rcases hs₁ with rfl | rfl
    · exact oneVar_X
    · exact oneVar_idx 1
  rw [crossed_iff (oneVar_idx 0) (oneVar_idx 1) o₀ o₁]
  have n0 : dot (idxTerm 0) X ≠ (X : Term signature) := fun e => by cases e
  have n1 : dot (idxTerm 1) X ≠ (X : Term signature) := fun e => by cases e
  rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
  · exact ⟨fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨X, dot (idxTerm 0) X, dot (idxTerm 1) X, subst_idxX 0 X, subst_idxX 1 X⟩⟩
  · exact ⟨fun h => absurd h (not_jointSol_idx (by decide)), fun h => absurd h.2 n1⟩
  · refine ⟨fun h => ?_, fun h => absurd h.1 n0⟩
    obtain ⟨x, a, b, -, e⟩ := h
    rw [subst_idxX, subst_idxX] at e
    exact absurd (idxTerm_injective (dot_inj e).1) (by decide)
  · exact ⟨fun h => absurd h (not_jointSol_idx (by decide)), fun h => absurd h.1 n0⟩

/-! ### Lean support for `hT`: the tensor part against the generator pairs

`G = ([+u₀(s₀)] ⊎ [+u₁(s₁)]) ⊎ [−u₀(t₀), −u₁(t₁)]`, the tensor part against a pair of the
pre-tensor at the `u`-sites, in #307's `joined` layout: stars `0`, `2` and `1`. -/

/-- `G`. -/
abbrev genPair (t₀ t₁ s₀ s₁ : Term signature) : RawConstellation signature :=
  joined (posS (.address lu₀) s₀) (posS (.address lu₁) s₁)
    [ray false (.address lu₀) t₀, ray false (.address lu₁) t₁]

theorem genPair_rayRef {t₀ t₁ s₀ s₁ : Term signature} {k p : Nat} {x : Term signature}
    (h : (genPair t₀ t₁ s₀ s₁).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true (.address lu₀) s₀) ∨
    (k = 2 ∧ p = 0 ∧ x = ray true (.address lu₁) s₁) ∨
    (k = 1 ∧ p = 0 ∧ x = ray false (.address lu₀) t₀) ∨
    (k = 1 ∧ p = 1 ∧ x = ray false (.address lu₁) t₁) := by
  rw [rayRef_joined] at h
  by_cases h0 : k % 4 = 0
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨h1, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · by_cases h2 : k % 4 = 2
    · simp (config := { decide := true }) only [h2, ↓reduceIte] at h
      obtain ⟨h1, rfl, rfl⟩ := unary_rayRef h
      exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · by_cases h1 : k = 1
      · subst h1
        simp (config := { decide := true }) only [↓reduceIte] at h
        match p, h with
        | 0, h => exact .inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))
        | 1, h => exact .inr (.inr (.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))
        | _ + 2, h => simp at h
      · simp [h0, h2, h1] at h

/-- The links of `G`: `+u₀(s₀)`–`−u₀(t₀)` and `+u₁(s₁)`–`−u₁(t₁)`. -/
def genLinks (a b : Nat × Nat) : Prop :=
  (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
  (a = (2, 0) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (2, 0))

theorem genPair_dual_iff {t₀ t₁ s₀ s₁ : Term signature} (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁)
    (hs₀ : PlainTerm s₀) (hs₁ : PlainTerm s₁) (hu₀ : Unif s₀ t₀) (hu₁ : Unif s₁ t₁)
    {a b : Nat × Nat} {x y : Term signature}
    (ha : (genPair t₀ t₁ s₀ s₁).rayRef a.1 a.2 = some x)
    (hb : (genPair t₀ t₁ s₀ s₁).rayRef b.1 b.2 = some y) :
    Dual selectStable x y ↔ genLinks a b := by
  have n : StableSite.address lu₀ ≠ .address lu₁ := by decide
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases genPair_rayRef ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases genPair_rayRef hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    simp (disch := first | assumption | exact plainTerm_X) only [dual_ray_iff] <;>
    simp [genLinks, n, n.symm, hu₀, hu₁, hu₀.symm, hu₁.symm]

theorem genPair_tree {t₀ t₁ s₀ s₁ : Term signature} (ht₀ : PlainTerm t₀) (ht₁ : PlainTerm t₁)
    (hs₀ : PlainTerm s₀) (hs₁ : PlainTerm s₁) (hu₀ : Unif s₀ t₀) (hu₁ : Unif s₁ t₁) :
    ∃ N, (genPair t₀ t₁ s₀ s₁).SupportBelow N ∧
      (genPair t₀ t₁ s₀ s₁).AtMostOnePartner selectStable ∧
      DependencyAcyclic (genPair t₀ t₁ s₀ s₁) selectStable ∧
      ∀ o o' : (genPair t₀ t₁ s₀ s₁).Occurrence,
        (genPair t₀ t₁ s₀ s₁).LinkReach selectStable o.val o'.val := by
  have side : ∀ u : SequentVertex,
      OneAt (addressSite u) (posAtom (.address u))
        (RawConstellation.ofList [listStar [stableRay false (.address u)]]) := fun u => by
    have h := oneAt_atom (StableSite.address u) (L := addressSite u) rfl
    rw [show negAtom (StableSite.address u) =
      RawConstellation.ofList [listStar [stableRay false (.address u)]] by
        unfold negAtom atomStar; rw [unaryStar_eq_listStar]] at h
    exact oneAt_symm h
  have hL : MLL.Apart (addressSite lu₀) (addressSite lu₁) := by
    rintro ℓ rfl h
    exact absurd (StableSite.address.inj h) (by decide)
  have h := singleClass_fuse hL (side lu₀) (side lu₁)
  obtain ⟨N, hN⟩ := h.1.1.1
  have hone : (genPair X X X X).AtMostOnePartner selectStable := h.1.1.2.1
  have hlink : (genPair X X X X).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked h.1.2
  have hac := hone.dependencyAcyclic_of_singleClass hN hlink h.2
  have hreach := ((hone.singleClass_iff hN hlink hac).mp h.2).2
  have hp : (genPair t₀ t₁ s₀ s₁).LinkPattern (genPair X X X X) selectStable selectStable :=
    linkPattern_of
      (shape_disjointUnion (shape_disjointUnion (unary_shape _ _) (unary_shape _ _))
        (list_shape _ _ _ _))
      (genPair_dual_iff ht₀ ht₁ hs₀ hs₁ hu₀ hu₁)
      (genPair_dual_iff plainTerm_X plainTerm_X plainTerm_X plainTerm_X (unif_X X) (unif_X X))
  exact ⟨N, supportBelow_of_shape hp.shape hN, atMostOnePartner_of_linkPattern hp hone,
    DependencyAcyclic.of_linkPattern hp hac, fun o o' =>
      (hreach ⟨o.val, RawConstellation.occurs_of_shape hp.shape o.property⟩
        ⟨o'.val, RawConstellation.occurs_of_shape hp.shape o'.property⟩).of_linkPattern hp.symm⟩

/-- **The tensor part against a pre-tensor pair at the `u`-sites**: for payloads with the one
variable `0` whose leaf links unify pairwise, `G` is in `𝒰ⁱ` with one class exactly when the joint
equations `t₀[x] ≤ s₀`, `t₁[x] ≤ s₁` are solvable: the same condition as the typed linking against
`seqTest t₀ t₁ s₀ s₁` (`typed_iff`), the relocated pair. -/
theorem genPair_iOneAt_iff {t₀ t₁ s₀ s₁ : Term signature} (ht₀ : OneVar t₀) (ht₁ : OneVar t₁)
    (hs₀ : OneVar s₀) (hs₁ : OneVar s₁) (hu₀ : Unif s₀ t₀) (hu₁ : Unif s₁ t₁) :
    IOneAt (formulaSites (.tensor (.atom 0) (.atom 1)) r₀)
        (posPair (.address lu₀) (.address lu₁) s₀ s₁) (tensorTest t₀ t₁) ↔
      JointSol t₀ t₁ s₀ s₁ := by
  obtain ⟨N, hN, hone, hac, hreach⟩ := genPair_tree ht₀.1 ht₁.1 hs₀.1 hs₁.1 hu₀ hu₁
  have hU : (genPair t₀ t₁ s₀ s₁).OneVariable := fun r => by
    rcases genPair_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact ray_oneVar hs₀
    · exact ray_oneVar hs₁
    · exact ray_oneVar ht₀
    · exact ray_oneVar ht₁
  have solved : ∀ {x a b : Term signature},
      Term.subst (fun _ => x) t₀ = Term.subst (fun _ => a) s₀ →
      Term.subst (fun _ => x) t₁ = Term.subst (fun _ => b) s₁ →
      (genPair t₀ t₁ s₀ s₁).LinksSolvedBy selectStable
        (fun k => match k with | 1 => x | 0 => a | _ => b) := by
    intro x a b e₁ e₂ i j r q hdual
    have p₀ := ht₀.1
    have p₁ := ht₁.1
    have q₀ := hs₀.1
    have q₁ := hs₁.1
    have hl := (genPair_dual_iff ht₀.1 ht₁.1 hs₀.1 hs₁.1 hu₀ hu₁ (a := (i, r.index.val))
      (b := (j, q.index.val)) r.rayRef_eq q.rayRef_eq).mp hdual
    rcases genPair_rayRef r.rayRef_eq with ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ |
        ⟨hi, hri, hrv⟩ <;>
      rcases genPair_rayRef q.rayRef_eq with ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ |
        ⟨hj, hqi, hqv⟩ <;>
      subst hi hj <;> rw [hri, hqi] at hl <;> (try simp [genLinks] at hl) <;> rw [hrv, hqv] <;>
      simp (disch := first | assumption | exact plainTerm_X) only [subst_underlying_ray] <;>
      first
        | exact congrArg (Term.app _) (funext fun _ => e₁)
        | exact congrArg (Term.app _) (funext fun _ => e₁.symm)
        | exact congrArg (Term.app _) (funext fun _ => e₂)
        | exact congrArg (Term.app _) (funext fun _ => e₂.symm)
  let P : LinkPath (genPair t₀ t₁ s₀ s₁) selectStable :=
    { len := 2, star := fun k => match k with | 0 => 0 | 1 => 1 | _ => 2,
      out := fun k => match k with | 0 => 0 | _ => 1, inn := fun _ => 0,
      outVal := fun k => match k with
        | 0 => ray true (.address lu₀) s₀ | _ => ray false (.address lu₁) t₁,
      inVal := fun k => match k with
        | 1 => ray false (.address lu₀) t₀ | _ => ray true (.address lu₁) s₁,
      out_ref := fun k hk => by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals rfl
      in_ref := fun k hk => by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals rfl
      dual := fun k hk => by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · exact (dual_ray_iff hs₀.1 ht₀.1).mpr ⟨rfl, rfl, hu₀⟩
        · exact (dual_ray_iff ht₁.1 hs₁.1).mpr ⟨rfl, rfl, hu₁.symm⟩ }
  have jointOf : P.Solvable → JointSol t₀ t₁ s₀ s₁ := by
    rintro ⟨x, hx⟩
    have h0 : Term.subst (fun _ => x 0) (Term.underlying (ray true (.address lu₀) s₀)) =
        Term.subst (fun _ => x 1) (Term.underlying (ray false (.address lu₀) t₀)) :=
      hx 0 (show 0 < 2 by decide)
    have h1 : Term.subst (fun _ => x 1) (Term.underlying (ray false (.address lu₁) t₁)) =
        Term.subst (fun _ => x 2) (Term.underlying (ray true (.address lu₁) s₁)) :=
      hx 1 (show 1 < 2 by decide)
    rw [subst_underlying_ray _ _ _ hs₀.1, subst_underlying_ray _ _ _ ht₀.1] at h0
    rw [subst_underlying_ray _ _ _ ht₁.1, subst_underlying_ray _ _ _ hs₁.1] at h1
    exact ⟨x 1, x 0, x 2, (unary_arg_inj (arity_site _) h0).symm,
      unary_arg_inj (arity_site _) h1⟩
  have npath : ¬ JointSol t₀ t₁ s₀ s₁ →
      ¬ (genPair t₀ t₁ s₀ s₁).SingleClass selectStable ∧
        (genPair t₀ t₁ s₀ s₁).FiniteClasses selectStable := fun hn =>
    P.not_singleClass hU hone (fun o => hreach o ⟨0, rfl⟩) fun hs => hn (jointOf hs)
  constructor
  · intro h
    exact Classical.byContradiction fun hn => (npath hn).1 h.2
  · rintro ⟨x, a, b, e₁, e₂⟩
    have hfin := finiteClasses_of_acyclic hN hone hU (solved e₁ e₂) hac
    refine ⟨⟨⟨⟨N, hN⟩, hone, hfin⟩, instanceLocatedAt_iff_refs.mpr fun c y hc _ => ?_⟩,
      singleClass_of_solvedTree hN hone hac ⟨⟨0, rfl⟩⟩ hreach hU (solved e₁ e₂)⟩
    rcases genPair_rayRef hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨_, .inl rfl, ray_instanceAt _ _ hs₀.1⟩
    · exact ⟨_, .inr rfl, ray_instanceAt _ _ hs₁.1⟩
    · exact ⟨_, .inl rfl, ray_instanceAt _ _ ht₀.1⟩
    · exact ⟨_, .inr rfl, ray_instanceAt _ _ ht₁.1⟩

/-- **`hT`'s Lean support**: `[−u₀(0·U), −u₁(1·U)]` is orthogonal to the pre-tensor of the
generators, `{[+u₀(X)], [+u₀(0·Y)]} ⊙ {[+u₁(X)], [+u₁(1·Y)]}`, in `𝒰ⁱ` at the tensor's sites. That
it is orthogonal to all of `Ω'_0 ⊙ Ω'_1`, i.e. a test of `X₀ ⊗ X₁`, is by hand (§2 of the previous
note: members of `Ω'_i` are one star `[+ℓ(s), r⃗]` with `i·Z` an instance of `s`). -/
theorem tensorTest_gens :
    ineg (formulaSites (.tensor (.atom 0) (.atom 1)) r₀)
      ((gens 0 (.address lu₀)).pretensor (gens 1 (.address lu₁)))
      (tensorTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)) := by
  have u01 : Unif (dot (idxTerm 0) X) (dot (idxTerm 0) X) := ⟨fun x => .var x, fun x => .var x, rfl⟩
  have u11 : Unif (dot (idxTerm 1) X) (dot (idxTerm 1) X) := ⟨fun x => .var x, fun x => .var x, rfl⟩
  have one : ∀ {s₀ s₁ : Term signature}, (s₀ = X ∨ s₀ = dot (idxTerm 0) X) →
      (s₁ = X ∨ s₁ = dot (idxTerm 1) X) →
      IOneAt (formulaSites (.tensor (.atom 0) (.atom 1)) r₀)
        (posPair (.address lu₀) (.address lu₁) s₀ s₁)
        (tensorTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)) := by
    intro s₀ s₁ hs₀ hs₁
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
    · exact (genPair_iOneAt_iff (oneVar_idx 0) (oneVar_idx 1) oneVar_X oneVar_X (unif_X _)
        (unif_X _)).mpr ⟨X, dot (idxTerm 0) X, dot (idxTerm 1) X, subst_idxX 0 X, subst_idxX 1 X⟩
    · exact (genPair_iOneAt_iff (oneVar_idx 0) (oneVar_idx 1) oneVar_X (oneVar_idx 1) (unif_X _)
        u11).mpr ⟨X, dot (idxTerm 0) X, X, subst_idxX 0 X, rfl⟩
    · exact (genPair_iOneAt_iff (oneVar_idx 0) (oneVar_idx 1) (oneVar_idx 0) oneVar_X u01
        (unif_X _)).mpr ⟨X, X, dot (idxTerm 1) X, rfl, subst_idxX 1 X⟩
    · exact (genPair_iOneAt_iff (oneVar_idx 0) (oneVar_idx 1) (oneVar_idx 0) (oneVar_idx 1) u01
        u11).mpr ⟨X, X, X, rfl, rfl⟩
  have hiu := (one (.inl rfl) (.inl rfl)).1
  refine ⟨⟨(linear_single_of_noDual one_star_occ rfl fun a c x y ha hc hd => ?_).1,
    instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩, ?_⟩
  · have hr : ∀ {k p : Nat} {z : Term signature},
        (tensorTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)).rayRef k p = some z →
        z = ray false (.address lu₀) (dot (idxTerm 0) X) ∨
          z = ray false (.address lu₁) (dot (idxTerm 1) X) := fun {k p z} h => by
      obtain ⟨-, hp, rfl⟩ := rayRef_single h
      have hp2 : p < 2 := hp
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    rcases hr ha with rfl | rfl <;> rcases hr hc with rfl | rfl <;>
      exact not_dual_same_sign (by first | exact plainTerm_idxX 0 | exact plainTerm_idxX 1)
        (by first | exact plainTerm_idxX 0 | exact plainTerm_idxX 1) hd
  · obtain ⟨-, hp, rfl⟩ := rayRef_single ha
    have hp2 : a.2 < 2 := hp
    rcases (by omega : a.2 = 0 ∨ a.2 = 1) with h | h
    · simp only [h]
      exact ⟨_, .inl rfl, ray_instanceAt _ _ (plainTerm_idxX 0)⟩
    · simp only [h]
      exact ⟨_, .inr rfl, ray_instanceAt _ _ (plainTerm_idxX 1)⟩
  · rintro _ ⟨g₀, g₁, h₀, h₁, rfl⟩
    rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl
    · exact one (.inl rfl) (.inl rfl)
    · exact one (.inl rfl) (.inr rfl)
    · exact one (.inr rfl) (.inl rfl)
    · exact one (.inr rfl) (.inr rfl)

/-- **The fused generic star `[−u₀(U), −u₁(U)]` is not a test of the generators**: against
`[+u₀(0·Y)] ⊎ [+u₁(1·Y)]` the one variable would be `0·_` and `1·_`. So the shared variable is what
lets a tensor test reject: crossed rejection goes through the indices the tensor test carries. -/
theorem genericTensor_not_test :
    ¬ IOneAt (formulaSites (.tensor (.atom 0) (.atom 1)) r₀)
      (posPair (.address lu₀) (.address lu₁) (dot (idxTerm 0) X) (dot (idxTerm 1) X))
      (tensorTest X X) := fun h => by
  obtain ⟨x, a, b, e₁, e₂⟩ := (genPair_iOneAt_iff oneVar_X oneVar_X (oneVar_idx 0) (oneVar_idx 1)
    (unif_X_right _) (unif_X_right _)).mp h
  change x = _ at e₁
  change x = _ at e₂
  rw [subst_idxX] at e₁ e₂
  exact absurd (idxTerm_injective (dot_inj (e₁.symm.trans e₂)).1) (by decide)

end Sequent

end TranscendentalSyntax.MLL.ProbeV0C


#print axioms TranscendentalSyntax.MLL.ProbeV0C.LinkPath.solvable_of_class
#print axioms TranscendentalSyntax.MLL.ProbeV0C.LinkPath.not_singleClass
#print axioms TranscendentalSyntax.MLL.ProbeV0C.LinkPath.solvable_of_linksSolvedBy
#print axioms TranscendentalSyntax.MLL.ProbeV0C.singleClass_of_solvedTree
#print axioms TranscendentalSyntax.MLL.ProbeV0C.mismatch_no_class
#print axioms TranscendentalSyntax.MLL.ProbeV0C.twoWires_singleClass_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0C.twoWires_iu
#print axioms TranscendentalSyntax.MLL.ProbeV0C.parTest_mem
#print axioms TranscendentalSyntax.MLL.ProbeV0C.typed_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0C.crossed_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0C.crossed_fails_disc
#print axioms TranscendentalSyntax.MLL.ProbeV0C.typed_passes_disc
#print axioms TranscendentalSyntax.MLL.ProbeV0C.crossed_rejected
#print axioms TranscendentalSyntax.MLL.ProbeV0C.typed_passes_gens
#print axioms TranscendentalSyntax.MLL.ProbeV0C.crossed_gens_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0C.genPair_iOneAt_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0C.tensorTest_gens
#print axioms TranscendentalSyntax.MLL.ProbeV0C.genericTensor_not_test
