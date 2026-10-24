import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.ProofStructureOrthogonality
import TranscendentalSyntax.ProofStructureTestClasses
import TranscendentalSyntax.ProofStructureTestExistence
import TranscendentalSyntax.RootsOrthogonality

/-!
# The union of a test and its vehicle, read from its dependency graph

ES2022 Thm 4.31 tests a proof-structure `S` by executing, for each switching `ϕ`, its test
`Φ = Φ_S^{test(ϕ)}` beside its vehicle `Ψ = +t.Φ^ax_S`, for `{±c} ∪ {±t}`. Its proof reads the
union's dependency graph through Lemma 4.28, `D[+t.Φ^ax_S ⊎ Φ_S^{test(ϕ)}] ≃ S^ϕ`. This module
proves the stellar half for well-formed cut-free structures: from the dependency graph of
`Φ ⊎ Ψ` to its classes and its entries. #225 computed one instance by hand, for `⊢ X⊥ ⅋ X`.

- **The links** (`ProofStructure.union_dual`). A link joins `±c.p_w(g·X)` to `∓c.p_w(g·X)`, or
  an atom's address ray `−t.p_c(π·X)` in the test to `+t.p_c(π·X)` in the vehicle.
  - The address rays of two atoms have a common instance only if their routes are comparable
    (`prefix_of_subst_pathTerm`, `dual_t_cases`).
  - Comparable addresses with one conclusion are one atom's
    (`ProofStructure.address?_comparable`), because no tensor or par link concludes at an atom
    (`ProofStructure.introducer?_eq_none_of_isAtom`). So a `t`-link instantiates nothing.
- **The local facts**, which #225 checked case by case for `⊢ X⊥ ⅋ X`:
  - unique partners (`ProofStructure.test_vehicle_uniquePartners`): the `c`-rays by #203's
    keys; the `t`-rays by keys of their own (`tKey`, `ProofStructure.addressKeys`), each
    counted once, since the axioms' ends do not repeat (`ProofStructure.count_axiomEnds_le`);
  - equal links, one variable and bounded support (`ProofStructure.test_vehicle_equalLinked`,
    `ProofStructure.test_vehicle_oneVariable`, `ProofStructure.test_vehicle_supportBelow`).
- **The free rays.** The only rays with no colour in `{±c} ∪ {±t}` are the conclusions' roots
  `p_v(X)`, at position `1` of each conclusion's star (`ProofStructure.union_unselected`). They
  are also the uncoloured rays, so `Roots(Φ ⊎ Ψ)` is the star of the conclusions' roots
  `[p_{v₁}(X), …, p_{vₙ}(X)]` (`ProofStructure.rootsStar`, `ProofStructure.union_roots`).
- **An acyclic graph** (`DependencyAcyclic`): every component is a tree, so the classes are the
  components' (#207), finitely many (`RawConstellation.finiteClasses_of_trees`), and
  `Φ ⊥^fin Ψ` holds in both readings
  (`ProofStructure.test_vehicle_orthogonalFinClasses_of_acyclic`). The entry of each
  component's class is the star of the roots of the conclusions whose stars it contains
  (`ProofStructure.componentClass_entry`, by #209).
- **Acyclic, and one star reaching every star** (`RawConstellation.LinkReach`): exactly one
  class, whose entry is `[p_{v₁}(X), …, p_{vₙ}(X)]`, Thm 4.31's equation
  (`ProofStructure.test_vehicle_entries_of_connected`,
  `ProofStructure.test_vehicle_entries_eq_rootsStar`).
  - So `Φ ⊥^R Ψ`, `Φ ⊥^1 Ψ` and `Φ ⊥^fin Ψ`, counting classes and on sets
    (`ProofStructure.test_vehicle_orthogonalRootsClasses_of_connected` and the others).
  - The behaviour `{Ψ}^⊥` contains the test and its execution, for `⊥^fin` and `⊥^1` in both
    readings (`ProofStructure.test_vehicle_mem_of_connected`; the execution by #204 and #224).
  - The same holds with nothing assumed constructed, for a well-typed structure
    (`ProofStructure.test_vehicle_entries_eq_rootsStar_of_wellTyped`, by #222).
- **Acyclic, with two stars that do not reach each other**: two classes, so neither `⊥^1` nor
  `⊥^R` counting classes (`ProofStructure.test_vehicle_not_orthogonalOneClasses_of_disconnected`).
  - With a conclusion, neither holds on sets either
    (`ProofStructure.test_vehicle_not_orthogonalOne_of_disconnected`). The class of the first
    conclusion's star has `p_{v₀}(X)` in its entry, and a component without that star has not
    (`ProofStructure.componentClass_entry_ne`).
  - A component may contain no conclusion's star at all. Switching a par detaches its other
    premise's side, and such a component's entry is the empty star. In
    `⊢ (X ⅋ X⊥) ⅋ (Y ⅋ Y⊥)` with every par switched left, the side of `Y ⅋ Y⊥` is a component
    with no conclusion (`ProofStructureTestUnionExamples.nestedPars_detached`, `Calibration`).

Scope: ES2022 Thm 4.31's (⇒) direction, and Cor 4.32's implications from an acyclic dependency
graph to finitely many classes, and from an acyclic connected one to a single entry, the star of
the uncoloured rays. All are read from the dependency graph of `Φ ⊎ Ψ` for `{±c} ∪ {±t}`, not
from `S^ϕ`: Lemma 4.28, which relates the two, is #234's. On the ray-injective
reconstruction of ES2022's execution, under `hMGU` for entries, for well-formed cut-free
structures whose test and vehicle are constructed (or well typed). `Roots` is #204's, as
printed, for the presentation `Φ ⊎ Ψ`. The local facts are new implementation mathematics; the
entries are those ES2022 computes by hand. Not here: the converses (a cycle gives infinitely many
classes, #135's T3), which are in `DependencyCycles`; Thm 4.31 itself, stated for `S^ϕ` (T4),
which `StellarCorrectness` assembles; and structures with cuts (T5), which are in
`ProofStructureTestUnionCuts`.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Tree components: how many classes -/

section TreeClasses

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **When every component is a tree, there are finitely many classes**: each is the class of
a component (#207's census), and each component has a star below the support's bound. -/
theorem RawConstellation.finiteClasses_of_trees (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) : Φ.FiniteClasses B := by
  refine ⟨(List.range N).filterMap fun i =>
    if h : (Φ i).isSome then some (Φ.componentClass hN hup hlink ⟨i, h⟩) else none, fun d => ?_⟩
  obtain ⟨o, rfl⟩ := Φ.exists_eq_componentClass hN hup hlink htree d
  exact List.mem_filterMap.mpr ⟨o.val, List.mem_range.mpr (hN o.val o.property),
    by simp [o.property]⟩

/-- **When every component is a tree and one star reaches all, there is one class**, its
component's. -/
theorem RawConstellation.singleClass_of_reach (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) (o : Φ.Occurrence)
    (hconn : ∀ o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val) : Φ.SingleClass B :=
  ⟨Φ.componentClass hN hup hlink o, fun d => by
    obtain ⟨o', rfl⟩ := Φ.exists_eq_componentClass hN hup hlink htree d
    exact ((Φ.componentClass_eq_iff hN hup hlink htree o o').mpr (hconn o')).symm⟩

/-- **When every component is a tree, two stars that do not reach each other have two
classes.** -/
theorem RawConstellation.componentClass_ne_of_not_reach (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {o o' : Φ.Occurrence}
    (hsep : ¬ Φ.LinkReach B o.val o'.val) :
    Φ.componentClass hN hup hlink o ≠ Φ.componentClass hN hup hlink o' :=
  fun h => hsep ((Φ.componentClass_eq_iff hN hup hlink htree o o').mp h)

/-- **So not one class.** -/
theorem RawConstellation.not_singleClass_of_not_reach (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {o o' : Φ.Occurrence}
    (hsep : ¬ Φ.LinkReach B o.val o'.val) : ¬ Φ.SingleClass B := by
  rintro ⟨d, hd⟩
  exact Φ.componentClass_ne_of_not_reach hN hup hlink htree hsep ((hd _).trans (hd _).symm)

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

/-! ## Keys of rays, in general -/

section Keys

variable {K : Type}

/-- **The keys of a star's rays** under `key`, in order. -/
def keysOfStarBy (key : Term signature → Option K) (s : RawStar signature) : List K :=
  (List.finRange s.1).filterMap (fun k => key (s.2 k))

/-- **The keys of a list of stars' rays** under `key`, star after star. -/
def keyListBy (key : Term signature → Option K) (L : List (RawStar signature)) : List K :=
  L.flatMap (keysOfStarBy key)

theorem keyListBy_append (key : Term signature → Option K) (L₁ L₂ : List (RawStar signature)) :
    keyListBy key (L₁ ++ L₂) = keyListBy key L₁ ++ keyListBy key L₂ := by
  unfold keyListBy
  rw [List.flatMap_append]

theorem count_pos_keysOfStarBy [BEq K] [LawfulBEq K] {key : Term signature → Option K}
    {s : RawStar signature}
    {k : Fin s.1} {κ : K} (h : key (s.2 k) = some κ) : 0 < (keysOfStarBy key s).count κ :=
  List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨k, List.mem_finRange k, h⟩)

/-- Within a star, a key counted once is at one position. -/
theorem keysOfStarBy_index_eq [BEq K] [LawfulBEq K] {key : Term signature → Option K}
    {s : RawStar signature}
    {k k' : Fin s.1} {κ : K} (hle : (keysOfStarBy key s).count κ ≤ 1) (hk : key (s.2 k) = some κ)
    (hk' : key (s.2 k') = some κ) : k = k' := by
  by_cases hkk : k = k'
  · exact hkk
  · have h2 := countP_ge_two (p := fun k => key (s.2 k) == some κ)
      (List.nodup_finRange s.1) (List.mem_finRange k) (List.mem_finRange k') hkk
      (by simp [hk]) (by simp [hk'])
    unfold keysOfStarBy at hle
    rw [List.count_filterMap] at hle
    omega

theorem count_keyListBy [BEq K] (key : Term signature → Option K) (L : List (RawStar signature))
    (κ : K) :
    (keyListBy key L).count κ = (L.map (fun st => (keysOfStarBy key st).count κ)).sum := by
  unfold keyListBy
  rw [List.count_flatMap]
  rfl

/-- **In a constellation given by a list of stars, a key counted once is at one ray**: two
rays with that key are at one star and one position. #203's `ofList_key_unique`, for any key. -/
theorem ofList_keyBy_unique [BEq K] [LawfulBEq K] {key : Term signature → Option K}
    {L : List (RawStar signature)}
    {κ : K} (hle : (keyListBy key L).count κ ≤ 1) {i j : Nat}
    (r : IndexedRay (RawConstellation.ofList L) i) (s : IndexedRay (RawConstellation.ofList L) j)
    (hr : key r.value = some κ) (hs : key s.value = some κ) :
    i = j ∧ r.index.val = s.index.val := by
  rw [count_keyListBy] at hle
  have hri : L[i]? = some ⟨r.count, r.star⟩ := r.found
  have hsj : L[j]? = some ⟨s.count, s.star⟩ := s.found
  have hr0 : 0 < (keysOfStarBy key ⟨r.count, r.star⟩).count κ :=
    count_pos_keysOfStarBy (s := ⟨r.count, r.star⟩) (k := r.index) hr
  have hs0 : 0 < (keysOfStarBy key ⟨s.count, s.star⟩).count κ :=
    count_pos_keysOfStarBy (s := ⟨s.count, s.star⟩) (k := s.index) hs
  have hij : i = j := by
    by_cases hij : i = j
    · exact hij
    · have := add_le_sum_map (g := fun st => (keysOfStarBy key st).count κ) hij hri hsj
      omega
  subst hij
  refine ⟨rfl, ?_⟩
  have hle1 := Nat.le_trans (le_sum_map_of_getElem?
    (g := fun st => (keysOfStarBy key st).count κ) hri) hle
  cases r with
  | mk nr str hr' kr =>
      cases s with
      | mk ns sts hs' ks =>
          have hst : (⟨nr, str⟩ : RawStar signature) = ⟨ns, sts⟩ :=
            Option.some.inj (hr'.symm.trans hs')
          cases hst
          exact congrArg Fin.val (keysOfStarBy_index_eq hle1 hr hs)

/-- **Every key of a list of stars is carried by a ray** of its constellation. -/
theorem ofList_keyBy_exists {key : Term signature → Option K} {L : List (RawStar signature)}
    {κ : K} (h : κ ∈ keyListBy key L) :
    ∃ (j : Nat) (s : IndexedRay (RawConstellation.ofList L) j), key s.value = some κ := by
  obtain ⟨st, hst, hκ⟩ := List.mem_flatMap.mp h
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hκ
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hst
  exact ⟨j, ⟨st.1, st.2, hj, k⟩, hk⟩

/-- A list with no repeated entry, and whose entries satisfying `P` are all equal, has at most
one entry satisfying `P`. -/
theorem countP_le_one {α : Type} [BEq α] [LawfulBEq α] {P : α → Bool} :
    ∀ {l : List α}, (∀ a, l.count a ≤ 1) → (∀ a ∈ l, ∀ b ∈ l, P a = true → P b = true → a = b) →
      l.countP P ≤ 1
  | [], _, _ => by simp
  | x :: xs, hcount, heq => by
      rw [List.countP_cons]
      have hxs : ∀ a, xs.count a ≤ 1 := fun a => by
        have := hcount a
        rw [List.count_cons] at this
        omega
      by_cases hx : P x = true
      · have hnot : x ∉ xs := by
          intro hmem
          have h1 := hcount x
          have h2 := List.count_pos_iff.mpr hmem
          simp only [List.count_cons, beq_self_eq_true, ite_true] at h1
          omega
        have h0 : xs.countP P = 0 := by
          rw [List.countP_eq_zero]
          intro a ha hPa
          exact hnot (heq a (List.mem_cons_of_mem _ ha) x List.mem_cons_self hPa hx ▸ ha)
        simp [h0, hx]
      · have := countP_le_one hxs fun a ha b hb => heq a (List.mem_cons_of_mem _ ha) b
          (List.mem_cons_of_mem _ hb)
        simp only [hx, Bool.false_eq_true, ite_false]
        omega

end Keys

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

/-- **`±t.p_c(π·X)` determines its sign, its conclusion and its route.** -/
theorem colouredWith_t_inj {b b' : Bool} {c c' : Fin n} {π π' : List Branch}
    (h : colouredWith .t b (located c (pathTerm π)) =
      colouredWith .t b' (located c' (pathTerm π'))) :
    b = b' ∧ c = c' ∧ π = π' := by
  obtain ⟨-, hb, hl⟩ := colouredWith_injective h
  obtain ⟨hc, hπ⟩ := located_injective hl
  exact ⟨hb, hc, pathTerm_injective hπ⟩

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

/-- **`±t.p_c(π·X)` and `∓t.p_c(π·X)` are linked for `{±c} ∪ {±t}`**, by the unifier sending
both variables to `X`. -/
theorem dual_t (b : Bool) (c : Fin n) (π : List Branch) :
    Dual selectCT (colouredWith .t b (located c (pathTerm π)))
      (colouredWith .t (!b) (located c (pathTerm π))) := by
  refine ⟨hasSelectedColour_colouredWith _ _ _, hasSelectedColour_colouredWith _ _ _,
    fun _ => X, ?_⟩
  show colouredWith .t b (located c
      (Term.subst (fun _ => X) (Term.rename (fun x => 2 * x) (pathTerm π)))) =
    colouredWith .t (!!b) (located c (Term.subst (fun _ => X)
      (Term.opposite (Term.rename (fun x => 2 * x + 1) (pathTerm π)))))
  rw [Bool.not_not, PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_pathTerm _)),
    Term.subst_rename, Term.subst_rename]

/-- **`±c.p_v(g·X)` and `∓c.p_v(g·X)` are linked for `{±c} ∪ {±t}`.** -/
theorem dual_cCT (b : Bool) (v : Fin n) :
    Dual selectCT (coloured b (located v gX)) (coloured (!b) (located v gX)) :=
  Dual.mono (fun _ _ h => Or.inl h) (dual_c b v)

/-- **Two `c`-rays linked for `{±c} ∪ {±t}` are linked for `{±c}`**: both have the colour `c`. -/
theorem dual_selectC_of_selectCT {b b' : Bool} {v v' : Fin n}
    (h : Dual selectCT (coloured b (located v gX)) (coloured b' (located v' gX))) :
    Dual selectC (coloured b (located v gX)) (coloured b' (located v' gX)) :=
  ⟨Or.inl rfl, Or.inl rfl, h.2.2⟩

/-! ## The keys of `t`-rays -/

open Classical in
/-- **The key of a `t`-ray** `±t.p_c(π·X)`: its sign, its conclusion `c` and its route `π`;
`none` for every other ray. -/
noncomputable def tKey (t : Term signature) : Option (Bool × Fin n × List Branch) :=
  if h : ∃ (b : Bool) (c : Fin n) (π : List Branch),
      t = colouredWith .t b (located c (pathTerm π)) then
    some (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  else none

theorem tKey_colouredWith (b : Bool) (c : Fin n) (π : List Branch) :
    tKey (colouredWith .t b (located c (pathTerm π))) = some (b, c, π) := by
  unfold tKey
  split
  case isTrue h =>
    obtain ⟨hb, hc, hπ⟩ := colouredWith_t_inj
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨hb.symm, hc.symm, hπ.symm⟩
  case isFalse h => exact absurd ⟨b, c, π, rfl⟩ h

theorem tKey_eq_some {t : Term signature} {κ : Bool × Fin n × List Branch} (h : tKey t = some κ) :
    t = colouredWith .t κ.1 (located κ.2.1 (pathTerm κ.2.2)) := by
  unfold tKey at h
  split at h
  case isFalse => simp at h
  case isTrue hex =>
    obtain rfl := Option.some.inj h
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))

/-- A `c`-ray has no `t`-key. -/
theorem tKey_coloured (b : Bool) (v : Fin n) (a : Term signature) :
    tKey (n := n) (coloured b (located v a)) = none := by
  unfold tKey
  split
  case isTrue h =>
    obtain ⟨b', c, π, h⟩ := h
    have h' := congrArg headSym h
    change 0 = 4 at h'
    exact absurd h' (by decide)
  case isFalse => rfl

/-- A plain ray has no `t`-key. -/
theorem tKey_plain {t : Term signature} (ht : PlainTerm t) : tKey (n := n) t = none := by
  unfold tKey
  split
  case isTrue h =>
    obtain ⟨b, c, π, rfl⟩ := h
    cases ht
  case isFalse => rfl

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

/-- **Each atom is an end of one axiom only, at one end**: the ends of the axioms have no
repeated entry, each live position being the target of exactly one link (Def 4.1). -/
theorem count_axiomEnds_le (hwf : p.WellFormed = true) (v : Fin n) : p.axiomEnds.count v ≤ 1 := by
  by_cases hv : v ∈ p.axiomEnds
  · have hc := (((wellFormed_iff p).mp hwf).2.2.2.2 v (live_of_mem_axiomEnds hwf hv)).1
    rw [introCount_eq_count] at hc
    omega
  · rw [List.count_eq_zero_of_not_mem hv]
    exact Nat.zero_le _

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

/-- **Distinct atoms have distinct addresses.** -/
theorem address?_inj (hwf : p.WellFormed = true) {v w : Fin n} {a : Fin n × List Branch}
    (hv : p.address? v = some a) (hw : p.address? w = some a) : v = w :=
  (address?_comparable hwf hv hw (Or.inl (List.prefix_refl _))).2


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

/-! ### The keys of the `t`-rays, counted -/

/-- **The addresses of the atoms as `t`-keys of sign `b`**, in the order of the axioms' ends. -/
def addressKeys (p : ProofStructure n) (b : Bool) : List (Bool × Fin n × List Branch) :=
  p.axiomEnds.filterMap fun w => (p.address? w).map fun a => (b, a.1, a.2)

/-- **Each `t`-key occurs at most once among the atoms' addresses**: the ends of the axioms do
not repeat, and distinct atoms have distinct addresses. -/
theorem count_addressKeys_le (hwf : p.WellFormed = true) (b : Bool)
    (κ : Bool × Fin n × List Branch) : (p.addressKeys b).count κ ≤ 1 := by
  unfold addressKeys
  rw [List.count_filterMap]
  refine countP_le_one (count_axiomEnds_le hwf) fun v _ w _ hv hw => ?_
  simp only [beq_iff_eq] at hv hw
  cases hav : p.address? v with
  | none => rw [hav] at hv; cases hv
  | some a =>
      cases haw : p.address? w with
      | none => rw [haw] at hw; cases hw
      | some a' =>
          rw [hav, Option.map_some] at hv
          rw [haw, Option.map_some] at hw
          have hh : (b, a.1, a.2) = (b, a'.1, a'.2) := Option.some.inj (hv.trans hw.symm)
          simp only [Prod.mk.injEq, true_and] at hh
          have haa : a = a' := Prod.ext hh.1 hh.2
          subst haa
          exact address?_inj hwf hav haw

/-- **An atom's address is a key.** -/
theorem mem_addressKeys {v c : Fin n} {π : List Branch} (h : p.address? v = some (c, π))
    (b : Bool) : (b, c, π) ∈ p.addressKeys b := by
  have hv : v ∈ p.axiomEnds := by
    unfold address? at h
    split at h
    case isTrue hat => exact mem_axiomEnds_of_isAtom hat
    case isFalse => cases h
  exact List.mem_filterMap.mpr ⟨v, hv, by rw [h]; rfl⟩

theorem keysOfStarBy_binary (key : Term signature → Option (Bool × Fin n × List Branch))
    (t u : Term signature) :
    keysOfStarBy key (binaryStar t u) = (key t).toList ++ (key u).toList := by
  unfold keysOfStarBy binaryStar
  rw [show List.finRange 2 = [0, 1] from rfl, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_nil]
  have h0 : (if ((0 : Fin 2) : Nat) = 0 then t else u) = t := rfl
  have h1 : (if ((1 : Fin 2) : Nat) = 0 then t else u) = u := rfl
  simp only [h0, h1]
  cases key t <;> cases key u <;> rfl

/-- A star of `c`-rays and plain rays has no `t`-key. -/
theorem keysOfStarBy_tKey_nil {s : RawStar signature}
    (h : ∀ k, (∃ (b : Bool) (w : Fin n), s.2 k = coloured b (located w gX)) ∨
      PlainTerm (s.2 k)) : keysOfStarBy (tKey (n := n)) s = [] := by
  unfold keysOfStarBy
  rw [List.filterMap_eq_nil_iff]
  intro k _
  rcases h k with ⟨b, w, hk⟩ | hk
  · rw [hk]
    exact tKey_coloured b w gX
  · exact tKey_plain hk

/-- **The `t`-keys of the atoms' stars are the atoms' addresses, negative.** -/
theorem keyListBy_atoms {atoms : List (RawStar signature)} :
    ∀ {ws : List (Fin n)}, ws.mapM p.atomTestStar? = some atoms →
      keyListBy (tKey (n := n)) atoms =
        ws.filterMap fun w => (p.address? w).map fun a => (false, a.1, a.2)
  | [], h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      rfl
  | w :: ws, h => by
      rw [List.mapM_cons] at h
      cases hw : p.atomTestStar? w with
      | none => simp [hw] at h
      | some s =>
          cases hws : ws.mapM p.atomTestStar? with
          | none => simp [hw, hws] at h
          | some ss =>
              simp only [hw, hws, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at h
              subst h
              unfold atomTestStar? at hw
              cases ha : p.address? w with
              | none => simp [ha] at hw
              | some cπ =>
                  obtain ⟨c, π⟩ := cπ
                  have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
                      (colouredWith .c true (located w gX)) = s := by simpa [ha] using hw
                  subst h'
                  unfold keyListBy at keyListBy_atoms ⊢
                  rw [List.flatMap_cons, keyListBy_atoms hws, keysOfStarBy_binary,
                    tKey_colouredWith, show colouredWith .c true (located w gX) =
                      coloured true (located w gX) from rfl, tKey_coloured, List.filterMap_cons,
                    ha]
                  rfl

/-- **The `t`-keys of a cut-free test are the atoms' addresses, negative.** -/
theorem keyListBy_test (hcut : p.cuts = []) {choices : List Bool}
    {atoms : List (RawStar signature)}
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) :
    keyListBy (tKey (n := n)) (testStars p choices atoms) = p.addressKeys false := by
  have hc : ∀ (b : Bool) (w : Fin n), (∃ (b' : Bool) (w' : Fin n),
      coloured b (located w gX) = coloured b' (located w' gX)) ∨
      PlainTerm (coloured b (located w gX)) := fun b w => Or.inl ⟨b, w, rfl⟩
  have hT : keyListBy (tKey (n := n)) (p.tensors.map tensorTestStar) = [] := by
    unfold keyListBy
    rw [List.flatMap_eq_nil_iff]
    intro s hs
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hs
    exact keysOfStarBy_tKey_nil (ternaryStar_forall (P := fun r => (∃ (b : Bool) (w : Fin n),
      r = coloured b (located w gX)) ∨ PlainTerm r) (hc false _) (hc false _) (hc true _))
  have hP : keyListBy (tKey (n := n)) ((p.pars.zip choices).flatMap
      (fun lc => parTestStars lc.1 lc.2)) = [] := by
    unfold keyListBy
    rw [List.flatMap_eq_nil_iff]
    intro s hs
    obtain ⟨⟨l, c⟩, -, hs⟩ := List.mem_flatMap.mp hs
    unfold parTestStars at hs
    apply keysOfStarBy_tKey_nil
    cases c
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl
      · exact binaryStar_forall (P := fun r => (∃ (b : Bool) (w : Fin n),
          r = coloured b (located w gX)) ∨ PlainTerm r) (hc false _) (hc true _)
      · exact unaryStar_forall (P := fun r => (∃ (b : Bool) (w : Fin n),
          r = coloured b (located w gX)) ∨ PlainTerm r) (hc false _)
    · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact unaryStar_forall (P := fun r => (∃ (b : Bool) (w : Fin n),
          r = coloured b (located w gX)) ∨ PlainTerm r) (hc false _)
      · exact binaryStar_forall (P := fun r => (∃ (b : Bool) (w : Fin n),
          r = coloured b (located w gX)) ∨ PlainTerm r) (hc false _) (hc true _)
  have hC : keyListBy (tKey (n := n)) (p.conclusions.map conclusionTestStar) = [] := by
    unfold keyListBy
    rw [List.flatMap_eq_nil_iff]
    intro s hs
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
    exact keysOfStarBy_tKey_nil (binaryStar_forall (P := fun r => (∃ (b : Bool) (w : Fin n),
      r = coloured b (located w gX)) ∨ PlainTerm r) (hc false w)
      (Or.inr (plainTerm_located w plainTerm_X)))
  unfold testStars
  rw [hcut, List.map_nil, List.append_nil, keyListBy_append, keyListBy_append, keyListBy_append,
    hT, hP, hC, keyListBy_atoms hatoms]
  simp only [List.append_nil]
  rfl

/-- **The `t`-keys of the vehicle are the atoms' addresses, positive.** -/
theorem keyListBy_vehicle :
    ∀ {es : List (Edge n)} {M : List (RawStar signature)},
      es.mapM (p.axiomStarWith? .t) = some M →
        keyListBy (tKey (n := n)) M =
          (es.flatMap fun e => [e.1, e.2]).filterMap fun w =>
            (p.address? w).map fun a => (true, a.1, a.2)
  | [], M, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      rfl
  | e :: es, M, h => by
      rw [List.mapM_cons] at h
      cases he : p.axiomStarWith? .t e with
      | none => simp [he] at h
      | some s =>
          cases hes : es.mapM (p.axiomStarWith? .t) with
          | none => simp [he, hes] at h
          | some ss =>
              simp only [he, hes, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at h
              subst h
              obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := axiomStarWith?_eq he
              unfold keyListBy at keyListBy_vehicle ⊢
              rw [List.flatMap_cons, keyListBy_vehicle hes, keysOfStarBy_binary, tKey_colouredWith,
                tKey_colouredWith, List.flatMap_cons, List.filterMap_append, List.filterMap_cons,
                List.filterMap_cons, List.filterMap_nil, h₁, h₂]
              rfl

/-! ### The union -/

/-- A ray of the union at an even index, as a ray of the left constellation. -/
def rayLeft {Φ Ψ : RawConstellation signature} {k : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) k)
    (hk : k % 2 = 0) : IndexedRay Φ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_even Φ Ψ hk).symm

/-- A ray of the union at an odd index, as a ray of the right constellation. -/
def rayRight {Φ Ψ : RawConstellation signature} {k : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) k)
    (hk : k % 2 = 1) : IndexedRay Ψ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_odd Φ Ψ hk).symm

/-- A ray of the left constellation, as a ray of the union. -/
def toUnionLeft {Φ : RawConstellation signature} (Ψ : RawConstellation signature) {j : Nat}
    (r : IndexedRay Φ j) : IndexedRay (Φ.disjointUnion Ψ) (2 * j) :=
  r.relabel (RawConstellation.disjointUnion_even Φ Ψ j)

/-- A ray of the right constellation, as a ray of the union. -/
def toUnionRight (Φ : RawConstellation signature) {Ψ : RawConstellation signature} {j : Nat}
    (r : IndexedRay Ψ j) : IndexedRay (Φ.disjointUnion Ψ) (2 * j + 1) :=
  r.relabel (RawConstellation.disjointUnion_odd Φ Ψ j)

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


/-- **Unique partners in a test beside its vehicle** (#202's `RawConstellation.UniquePartners`),
for `{±c} ∪ {±t}`, for a well-formed cut-free structure. A `c`-ray's one partner is the opposite
`c`-ray at its position, by #203's keys. An atom's address ray `−t.p_c(π·X)` in the test has one
partner, the vehicle's `+t.p_c(π·X)` at that atom's axiom end, and conversely: distinct atoms have
incomparable addresses, the axioms' ends do not repeat, and nothing else carries a `t`-colour. -/
theorem test_vehicle_uniquePartners (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) : (Φ.disjointUnion Ψ).UniquePartners selectCT := by
  obtain ⟨hlen, atoms, hatoms, hΦL⟩ := test?_stars hΦ
  obtain ⟨M, hM, hΨM⟩ := testVehicle?_stars hΨ
  have hΦL' : Φ = RawConstellation.ofList (testStars p choices atoms) := hΦL
  have hLkeys := keyListBy_test (choices := choices) hcut hatoms
  have hMkeys : keyListBy (tKey (n := n)) M = p.addressKeys true := keyListBy_vehicle hM
  subst hΦL' hΨM
  intro k r hsel
  rcases union_ray hcut hΦ hΨ r with ⟨hk, hr⟩ | ⟨hk, v, c, π, hv, hr⟩
  · rcases hr with ⟨v, c, π, hv, hr⟩ | ⟨b, w, hr⟩ | ⟨w, hr⟩
    · -- an atom's address ray in the test: its partner is in the vehicle
      obtain ⟨j, s₀, hs₀⟩ := ofList_keyBy_exists (key := tKey (n := n)) (L := M)
        (hMkeys ▸ mem_addressKeys hv true)
      have hs₀v := tKey_eq_some hs₀
      refine ⟨2 * j + 1, toUnionRight _ s₀, ?_, fun j' s' hd => ?_⟩
      · show Dual selectCT r.value s₀.value
        rw [hr, hs₀v]
        exact dual_t false c π
      · rcases union_dual hwf hcut hΦ hΨ r s' hd with ⟨b, w, hr', -, -, -⟩ |
            ⟨b, v', c', π', -, hr', hs', -, hj'⟩
        · rw [hr] at hr'
          exact absurd (colouredWith_injective hr').1 (by decide)
        · rw [hr] at hr'
          obtain ⟨rfl, rfl, rfl⟩ := colouredWith_t_inj hr'
          have hj : j' % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one j' with h | h
            · exact absurd (hj'.mp h) (by decide)
            · exact h
          have hk' : tKey (n := n) (rayRight s' hj).value = some (true, c, π) := by
            show tKey s'.value = _
            rw [hs']
            exact tKey_colouredWith _ _ _
          obtain ⟨h1, h2⟩ := ofList_keyBy_unique
            (hMkeys ▸ count_addressKeys_le hwf true (true, c, π)) (rayRight s' hj) s₀ hk' hs₀
          exact ⟨by omega, h2⟩
    · -- a `c`-ray: its partner is the opposite `c`-ray, by #203's keys
      have hkey : cKey (n := n) (rayLeft r hk).value = some (b, w) := by
        show cKey r.value = _
        rw [hr]
        exact cKey_coloured b w
      have hmem : (b, w) ∈ keyList (n := n) (testStars p choices atoms) := by
        obtain ⟨st, hst, k', hk'⟩ := RawConstellation.ofList_ray (rayLeft r hk)
        exact List.mem_flatMap.mpr ⟨st, hst,
          List.mem_filterMap.mpr ⟨k', List.mem_finRange k', hk' ▸ hkey⟩⟩
      have hw : w ∈ p.live :=
        live_of_count_keyList_pos hwf hcut hlen hatoms (List.count_pos_iff.mpr hmem)
      have hpartner : (!b, w) ∈ keyList (n := n) (testStars p choices atoms) :=
        List.count_pos_iff.mp (by rw [count_keyList_test_live hwf hcut hlen hatoms hw]; decide)
      obtain ⟨j, s₀, hs₀⟩ := ofList_key_exists hpartner
      refine ⟨2 * j, toUnionLeft _ s₀, ?_, fun j' s' hd => ?_⟩
      · show Dual selectCT r.value s₀.value
        rw [hr, hs₀]
        exact dual_cCT b w
      · rcases union_dual hwf hcut hΦ hΨ r s' hd with ⟨b', w', hr', hs', -, hj⟩ |
            ⟨b', v', c', π', -, hr', -, -, -⟩
        · rw [hr] at hr'
          obtain ⟨rfl, rfl⟩ := coloured_located_inj hr'
          have hk' : cKey (n := n) (rayLeft s' hj).value = some (!b, w) := by
            show cKey s'.value = _
            rw [hs']
            exact cKey_coloured _ _
          have hk₀ : cKey (n := n) s₀.value = some (!b, w) := by
            rw [hs₀]
            exact cKey_coloured _ _
          obtain ⟨h1, h2⟩ := ofList_key_unique (count_keyList_test_le hwf hcut hlen hatoms (!b, w))
            (rayLeft s' hj) s₀ hk' hk₀
          exact ⟨by omega, h2⟩
        · rw [hr] at hr'
          exact absurd (colouredWith_injective hr').1 (by decide)
    · rw [hr] at hsel
      exact absurd hsel (PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X))
  · -- an address ray of the vehicle: its partner is the atom's star in the test
    obtain ⟨j, s₀, hs₀⟩ := ofList_keyBy_exists (key := tKey (n := n))
      (L := testStars p choices atoms) (hLkeys ▸ mem_addressKeys hv false)
    have hs₀v := tKey_eq_some hs₀
    refine ⟨2 * j, toUnionLeft _ s₀, ?_, fun j' s' hd => ?_⟩
    · show Dual selectCT r.value s₀.value
      rw [hr, hs₀v]
      exact dual_t true c π
    · rcases union_dual hwf hcut hΦ hΨ r s' hd with ⟨b, w, hr', -, -, -⟩ |
          ⟨b, v', c', π', -, hr', hs', -, hj'⟩
      · rw [hr] at hr'
        exact absurd (colouredWith_injective hr').1 (by decide)
      · rw [hr] at hr'
        obtain ⟨rfl, rfl, rfl⟩ := colouredWith_t_inj hr'
        have hj : j' % 2 = 0 := hj'.mpr rfl
        have hk' : tKey (n := n) (rayLeft s' hj).value = some (false, c, π) := by
          show tKey s'.value = _
          rw [hs']
          exact tKey_colouredWith _ _ _
        obtain ⟨h1, h2⟩ := ofList_keyBy_unique
          (hLkeys ▸ count_addressKeys_le hwf false (false, c, π)) (rayLeft s' hj) s₀ hk' hs₀
        exact ⟨by omega, h2⟩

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

private theorem hasVar_zero_pathTerm : ∀ π : List Branch, (pathTerm π).HasVar 0
  | [] => rfl
  | _ :: π => ⟨⟨1, by decide⟩, hasVar_zero_pathTerm π⟩

private theorem hasVar_zero_gX : gX.HasVar 0 := ⟨⟨1, by decide⟩, rfl⟩

private theorem hasVar_of_located {x : Nat} (c : Fin n) {t : Term signature} (h : t.HasVar x) :
    (located c t).HasVar x :=
  ⟨⟨0, by show 0 < signature.arity (6 + 2 * c.val); rw [arity_p]; decide⟩, h⟩

private theorem hasVar_of_colouredWith {x : Nat} (k : Colour) (b : Bool) {t : Term signature}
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

/-- **The `i`-th conclusion's star** is the test's star at `|prefix| + i`. -/
theorem testStars_getElem?_conclusion (hcut : p.cuts = []) {choices : List Bool}
    {atoms : List (RawStar signature)} {i : Nat} (hi : i < p.conclusions.length) :
    (testStars p choices atoms)[(testPrefix p choices atoms).length + i]? =
      some (conclusionTestStar p.conclusions[i]) := by
  rw [testStars_eq hcut, List.getElem?_append_right (by omega),
    show (testPrefix p choices atoms).length + i - (testPrefix p choices atoms).length = i by omega,
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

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

/-- **The rays of a test beside its vehicle with no colour in `{±c} ∪ {±t}` are the conclusions'
roots**: the ray `p_{vᵢ}(X)` at position `1` of the `i`-th conclusion's star. -/
theorem union_unselected (hcut : p.cuts = []) {choices : List Bool}
    {atoms : List (RawStar signature)}
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) {Ψ : RawConstellation signature}
    (hΨ : p.testVehicle? = some Ψ) {j : Nat}
    (r : IndexedRay ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ) j)
    (h : ¬ HasSelectedColour selectCT r.value) :
    ∃ (i : Nat) (hi : i < p.conclusions.length), j = conclusionIndex p choices atoms i ∧
      r.index.val = 1 ∧ r.value = located p.conclusions[i] X := by
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hf : (RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ j =
        (testStars p choices atoms)[j / 2]? := RawConstellation.disjointUnion_of_even _ _ hj
    by_cases h1 : j / 2 < (testPrefix p choices atoms).length
    · exfalso
      obtain ⟨st, hst⟩ : ∃ st, (testPrefix p choices atoms)[j / 2]? = some st :=
        ⟨_, List.getElem?_eq_getElem h1⟩
      have hL : (testStars p choices atoms)[j / 2]? = some st := by
        rw [testStars_eq hcut, List.getElem?_append_left h1]
        exact hst
      obtain ⟨k, hk, -⟩ := r.value_of_found (hf.trans hL)
      obtain ⟨k', b, u, hu⟩ := testPrefix_coloured hatoms st (List.mem_of_getElem? hst) k
      rw [hk, hu] at h
      exact h (hasSelectedColour_colouredWith k' b u)
    · by_cases h2 : j / 2 < (testPrefix p choices atoms).length + p.conclusions.length
      · have hi : j / 2 - (testPrefix p choices atoms).length < p.conclusions.length := by omega
        have hq : (testPrefix p choices atoms).length +
            (j / 2 - (testPrefix p choices atoms).length) = j / 2 := by omega
        have hL := testStars_getElem?_conclusion hcut (choices := choices) (atoms := atoms) hi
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
        have hlen : (testStars p choices atoms).length ≤ j / 2 := by
          rw [testStars_eq hcut, List.length_append, List.length_map]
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

/-- **The roots of the conclusions**, `p_{v₁}(X), …, p_{vₙ}(X)`, in the order of the
conclusions. -/
def conclusionRoots (p : ProofStructure n) : List (Term signature) :=
  p.conclusions.map fun w => located w X

/-- **The star of the conclusions' roots**, `[p_{v₁}(X), …, p_{vₙ}(X)]`: the right-hand side of
ES2022 Thm 4.31. -/
def rootsStar (p : ProofStructure n) : UnorderedAlphaStar signature :=
  Quotient.mk _ ⟨(conclusionRoots p).length, fun k => (conclusionRoots p).get k⟩

/-- **The uncoloured rays of a test beside its vehicle are the conclusions' roots**, in order,
below any even bound past the test's stars. -/
theorem union_rootRays (hcut : p.cuts = []) {choices : List Bool}
    {atoms : List (RawStar signature)}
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
  rw [rootRays_disjointUnion_of_coloured hΨc, rootRays_ofList, List.take_of_length_le hK,
    testStars_eq hcut, List.flatMap_append]
  have hpre : (testPrefix p choices atoms).flatMap
      (fun s => (starRays s.1 s.2).filter fun t => !t.hasColour) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro st hst
    apply filter_starRays_eq_nil
    intro k
    obtain ⟨k', b, u, hu⟩ := testPrefix_coloured hatoms st hst k
    rw [hu]
    rfl
  rw [hpre, List.nil_append, List.flatMap_map]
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

/-- **`Roots` of a test beside its vehicle is the star of the conclusions' roots**, below any
bound of its support. -/
theorem union_roots (hcut : p.cuts = []) {choices : List Bool} {Φ Ψ : RawConstellation signature}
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
  rw [union_rootRays hcut hatoms hΨ (by omega)]
  rfl


/-! ## The free ports of a component: the conclusions' roots -/

/-- **The test beside its vehicle**, `Φ ⊎ Ψ`, with the test given by its list of stars. -/
abbrev testUnion (p : ProofStructure n) (choices : List Bool) (atoms : List (RawStar signature))
    (Ψ : RawConstellation signature) : RawConstellation signature :=
  (RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ

section Ports

variable {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
  {N o : Nat}

/-- The `i`-th conclusion's star, in the union. -/
theorem union_conclusion (hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length) :
    testUnion p choices atoms Ψ (conclusionIndex p choices atoms i) =
      some (conclusionTestStar p.conclusions[i]) := by
  unfold conclusionIndex testUnion
  rw [RawConstellation.disjointUnion_even]
  exact testStars_getElem?_conclusion hcut hi

/-- **The `i`-th conclusion's root** `p_{vᵢ}(X)`, a ray of the union. -/
def rootRay (hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length) :
    IndexedRay (testUnion p choices atoms Ψ) (conclusionIndex p choices atoms i) :=
  ⟨2, (conclusionTestStar p.conclusions[i]).2, union_conclusion hcut hi, ⟨1, by decide⟩⟩

theorem rootRay_value (hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length) :
    (rootRay (choices := choices) (atoms := atoms) (Ψ := Ψ) hcut hi).value =
      located p.conclusions[i] X :=
  rfl

variable (hN : (testUnion p choices atoms Ψ).SupportBelow N)
  (hup : (testUnion p choices atoms Ψ).UniquePartners selectCT)
  (ho : (testUnion p choices atoms Ψ o).isSome)

/-- **The `i`-th conclusion's root is a free port** of the diagram of a component that contains
its star. -/
theorem rootPort_free (hcut : p.cuts = []) {i : Nat} (hi : i < p.conclusions.length)
    (hm : conclusionIndex p choices atoms i ∈
      (testUnion p choices atoms Ψ).component selectCT N o) :
    FreePort (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho))
      ⟨(testUnion p choices atoms Ψ).componentVertex N o hm, 1⟩ :=
  ((testUnion p choices atoms Ψ).componentDiagram_freePort_iff hN hup ho
    ⟨(testUnion p choices atoms Ψ).componentVertex N o hm, 1⟩
    ((rootRay hcut hi).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm))) rfl).mpr
    fun h => PlainTerm.not_hasSelectedColour (plainTerm_located p.conclusions[i] plainTerm_X) h

/-- **Every free port of a component's diagram is a conclusion's root**: the ray `p_{vᵢ}(X)` at
position `1` of the `i`-th conclusion's star. -/
theorem freePort_root (hcut : p.cuts = [])
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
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
  obtain ⟨i, hi, hj, hidx, hval⟩ := union_unselected hcut hatoms hΨ r hsel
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
roots, one for each conclusion.** -/
noncomputable def rootPorts (hcut : p.cuts = [])
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o) :
    IndexBijection (Fin (conclusionRoots p).length)
      {q : RayPort
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho).presentation.graph //
        FreePort (presentedDiagramOver
          ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)) q} where
  forward i := ⟨⟨(testUnion p choices atoms Ψ).componentVertex N o
    (hall i.val lt_of_conclusionRoots), 1⟩, rootPort_free hN hup ho hcut lt_of_conclusionRoots _⟩
  backward q := ⟨((testUnion p choices atoms Ψ).componentDiagram N o hN hup
      ho).presentation.map.vertex q.val.vertex / 2 - (testPrefix p choices atoms).length, by
    obtain ⟨i, hi, hj, -, -⟩ := freePort_root hN hup ho hcut hatoms hΨ q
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
    obtain ⟨i, hi, hj, hpos, -⟩ := freePort_root hN hup ho hcut hatoms hΨ q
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

/-- **The free ray of `rootPorts` at `i` is the `i`-th conclusion's root.** -/
theorem freeRayValue_rootPorts (hcut : p.cuts = [])
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o)
    (i : Fin (conclusionRoots p).length) :
    (presentedDiagramOver
        ((testUnion p choices atoms Ψ).componentDiagram N o hN hup ho)).freeRayValue
          ((rootPorts hN hup ho hcut hatoms hΨ hall).forward i) =
      (conclusionRoots p).get i := by
  refine ((presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o hN hup
    ho)).freeRayValue_eq ((rootPorts hN hup ho hcut hatoms hΨ hall).forward i)
      ((rootRay hcut lt_of_conclusionRoots).relabel (congrArg (testUnion p choices atoms Ψ)
        ((testUnion p choices atoms Ψ).componentVertex_label (hall i.val lt_of_conclusionRoots))))
      rfl).trans ?_
  show located (p.conclusions[i.val]'lt_of_conclusionRoots) X = (conclusionRoots p).get i
  rw [List.get_eq_getElem]
  simp only [conclusionRoots, List.getElem_map]

end Ports

/-! ## The classes of a test beside its vehicle -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entry of a component that contains every conclusion's star is the star of the
conclusions' roots** `[p_{v₁}(X), …, p_{vₙ}(X)]`: its free rays (#209), which are the roots. -/
theorem componentClass_entry_rootsStar (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion
      Ψ).SupportBelow N)
    (o : ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ).Occurrence)
    (hall : ∀ (i : Nat) (_ : i < p.conclusions.length), conclusionIndex p choices atoms i ∈
      ((RawConstellation.ofList (testStars p choices atoms)).disjointUnion Ψ).component selectCT
        N o.val) :
    rayInjectiveExecution hMGU (((RawConstellation.ofList (testStars p choices atoms)).disjointUnion
      Ψ).componentClass hN (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)) o) =
      rootsStar p := by
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  refine rayInjectiveExecution_oneVariable_eq hMGU _ rfl (test_vehicle_oneVariable hcut hΦ hΨ)
    (test_vehicle_equalLinked hwf hcut hΦ hΨ) (fun i => (conclusionRoots p).get i)
    (rootPorts hN hup o.property hcut hatoms hΨ hall)
    (freeRayValue_rootPorts hN hup o.property hcut hatoms hΨ hall)

end Classes


section Distinct

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The `i`-th conclusion's star, as an occurrence of the union. -/
def conclusionOcc (hcut : p.cuts = []) {choices : List Bool} {atoms : List (RawStar signature)}
    {Ψ : RawConstellation signature} {i : Nat} (hi : i < p.conclusions.length) :
    (testUnion p choices atoms Ψ).Occurrence :=
  ⟨conclusionIndex p choices atoms i, by rw [union_conclusion hcut hi]; rfl⟩

/-- **The entries of two components differ** when one contains the first conclusion's star and
the other does not: the first entry has the root `p_{v₀}(X)`, and every ray of the second is the
root of a conclusion whose star it contains. -/
theorem componentClass_entry_ne (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : (testUnion p choices atoms Ψ).SupportBelow N)
    (htree : ∀ o : (testUnion p choices atoms Ψ).Occurrence,
      (testUnion p choices atoms Ψ).TreeComponent selectCT N o.val)
    (h0 : 0 < p.conclusions.length) {o : (testUnion p choices atoms Ψ).Occurrence}
    (hsep : ¬ (testUnion p choices atoms Ψ).LinkReach selectCT (conclusionIndex p choices atoms 0)
      o.val) :
    rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClass hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
        (conclusionOcc hcut h0)) ≠
      rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClass hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
          o) := by
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  have hE : (testUnion p choices atoms Ψ).EqualLinked selectCT :=
    test_vehicle_equalLinked hwf hcut hΦ hΨ
  have hU : (testUnion p choices atoms Ψ).OneVariable := test_vehicle_oneVariable hcut hΦ hΨ
  let m₀ := conclusionOcc (choices := choices) (atoms := atoms) (Ψ := Ψ) hcut h0
  let δ₀ := presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N m₀.val hN hup
    m₀.property)
  let δ := presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN hup
    o.property)
  rw [rayInjectiveExecution_oneVariable_freeRayStar hMGU δ₀ rfl hU hE,
    rayInjectiveExecution_oneVariable_freeRayStar hMGU δ rfl hU hE]
  intro heq
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact heq
  -- the first conclusion's root is a free ray of the first component
  have hm₀ : conclusionIndex p choices atoms 0 ∈ (testUnion p choices atoms Ψ).component selectCT N
      m₀.val := (testUnion p choices atoms Ψ).self_mem_component hN m₀.property
  let q₀ : {q // FreePort δ₀ q} := ⟨_, rootPort_free hN hup m₀.property hcut h0 hm₀⟩
  have hv₀ : δ₀.freeRayValue q₀ = located (p.conclusions[0]'h0) X :=
    δ₀.freeRayValue_eq q₀ ((rootRay hcut h0).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm₀))) rfl
  have hray := hρ (δ₀.freePortOrder.backward q₀)
  change Term.rename ρ.forward (δ₀.freeRayValue (δ₀.freePortOrder.forward
    (δ₀.freePortOrder.backward q₀))) = δ.freeRayValue (δ.freePortOrder.forward _) at hray
  rw [δ₀.freePortOrder.rightInv, hv₀] at hray
  -- every free ray of the second component is the root of a conclusion it contains
  obtain ⟨i, hi, hj, -, hv⟩ := freePort_root hN hup o.property hcut hatoms hΨ
    (δ.freePortOrder.forward (π.forward (δ₀.freePortOrder.backward q₀)))
  rw [hv] at hray
  have hc : p.conclusions[0]'h0 = p.conclusions[i] :=
    (located_injective (n := n) hray).1
  have hnd : p.conclusions.Nodup :=
    List.Nodup.sublist List.filter_sublist ((wellFormed_iff p).mp hwf).1
  have hi0 : i = 0 := by
    have h1 := hnd.idxOf_getElem 0 h0
    have h2 := hnd.idxOf_getElem i hi
    rw [hc] at h1
    omega
  subst hi0
  apply hsep
  have hmem : conclusionIndex p choices atoms 0 ∈ (testUnion p choices atoms Ψ).component selectCT N
      o.val := by
    rw [← hj]
    exact List.getElem_mem _
  have hreach := ((testUnion p choices atoms Ψ).mem_component.mp hmem).2.2
  have heqc := ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup
    (RawConstellation.EqualLinked.renamingLinked hE) htree o m₀).mpr hreach
  exact ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup
    (RawConstellation.EqualLinked.renamingLinked hE) htree m₀ o).mp heqc.symm


/-- **The entry of each component's class is the star of the roots of the conclusions whose stars
it contains**: it is the star of the free rays of the component's diagram (#209), each of which
is a conclusion's root `p_{vᵢ}(X)` whose star lies in the component, and each such root is one of
them. -/
theorem componentClass_entry (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {atoms : List (RawStar signature)} {Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some (RawConstellation.ofList (testStars p choices atoms)))
    (hatoms : p.axiomEnds.mapM p.atomTestStar? = some atoms) (hΨ : p.testVehicle? = some Ψ)
    {N : Nat} (hN : (testUnion p choices atoms Ψ).SupportBelow N)
    (o : (testUnion p choices atoms Ψ).Occurrence) :
    rayInjectiveExecution hMGU ((testUnion p choices atoms Ψ).componentClass hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
        (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)) o) =
      Quotient.mk _ (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ) o.property)).freeRayStar ∧
    (∀ k, ∃ (i : Nat) (hi : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o.val ∧
      (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN
        (test_vehicle_uniquePartners hwf hcut hΦ hΨ) o.property)).freeRayStar.2 k =
          located p.conclusions[i] X) ∧
    ∀ (i : Nat) (hi : i < p.conclusions.length),
      conclusionIndex p choices atoms i ∈ (testUnion p choices atoms Ψ).component selectCT N o.val →
        ∃ k, (presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN
          (test_vehicle_uniquePartners hwf hcut hΦ hΨ) o.property)).freeRayStar.2 k =
            located p.conclusions[i] X := by
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  let δ := presentedDiagramOver ((testUnion p choices atoms Ψ).componentDiagram N o.val hN hup
    o.property)
  refine ⟨rayInjectiveExecution_oneVariable_freeRayStar hMGU δ rfl
    (test_vehicle_oneVariable hcut hΦ hΨ) (test_vehicle_equalLinked hwf hcut hΦ hΨ), fun k => ?_,
    fun i hi hm => ?_⟩
  · obtain ⟨i, hi, hj, -, hv⟩ := freePort_root hN hup o.property hcut hatoms hΨ
      (δ.freePortOrder.forward k)
    refine ⟨i, hi, ?_, hv⟩
    rw [← hj]
    exact List.getElem_mem _
  · let q : {q // FreePort δ q} := ⟨_, rootPort_free hN hup o.property hcut hi hm⟩
    refine ⟨δ.freePortOrder.backward q, ?_⟩
    change δ.freeRayValue (δ.freePortOrder.forward (δ.freePortOrder.backward q)) = _
    rw [δ.freePortOrder.rightInv]
    exact δ.freeRayValue_eq q ((rootRay hcut hi).relabel (congrArg (testUnion p choices atoms Ψ)
      ((testUnion p choices atoms Ψ).componentVertex_label hm))) rfl

end Distinct

/-! ## The theorems, for a test and its vehicle -/

section Union

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {choices : List Bool} {Φ Ψ : RawConstellation signature}

/-- **When the union's dependency graph is acyclic, every component is a tree.** -/
theorem test_vehicle_treeComponent (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT)
    (N : Nat) (o : (Φ.disjointUnion Ψ).Occurrence) :
    (Φ.disjointUnion Ψ).TreeComponent selectCT N o.val :=
  hacyc.treeComponent N o.val

/-- **ES2022 Cor 4.32 (first point, one direction), from the dependency graph**: when the
union of a test and its vehicle has an acyclic dependency graph, it has finitely many classes,
one for each component, so `Φ ⊥^fin Ψ` counting classes. -/
theorem test_vehicle_orthogonalFinClasses_of_acyclic (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) :
    OrthogonalFinClasses selectCT Φ Ψ :=
  let ⟨_, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  RawConstellation.finiteClasses_of_trees hN (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
    (test_vehicle_treeComponent hacyc _)

/-- **So `Φ ⊥^fin Ψ` on sets of entries too.** -/
theorem test_vehicle_orthogonalFin_of_acyclic (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) : OrthogonalFin hMGU selectCT Φ Ψ :=
  OrthogonalFinClasses.orthogonalFin hMGU selectCT
    (test_vehicle_orthogonalFinClasses_of_acyclic hwf hcut hΦ hΨ hacyc)

/-- **ES2022 Thm 4.31 (⇒), from the dependency graph**: when the union of a test and its vehicle
has an acyclic dependency graph in which one star reaches every star, it has exactly one class,
and its execution has exactly one entry, the star of the conclusions' roots
`[p_{v₁}(X), …, p_{vₙ}(X)]`. -/
theorem test_vehicle_entries_of_connected (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    ∃ N, (Φ.disjointUnion Ψ).SupportBelow N ∧
      ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ.disjointUnion Ψ)) selectCT,
        (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p := by
  obtain ⟨-, atoms, hatoms, hΦL⟩ := test?_stars hΦ
  have hΦL' : Φ = RawConstellation.ofList (testStars p choices atoms) := hΦL
  subst hΦL'
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  have hlink : (testUnion p choices atoms Ψ).RenamingLinked selectCT :=
    RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)
  have htree : ∀ o : (testUnion p choices atoms Ψ).Occurrence,
      (testUnion p choices atoms Ψ).TreeComponent selectCT N o.val :=
    test_vehicle_treeComponent hacyc N
  have hall : ∀ (i : Nat) (hi : i < p.conclusions.length), conclusionIndex p choices atoms i ∈
      (testUnion p choices atoms Ψ).component selectCT N o.val := fun i hi =>
    (testUnion p choices atoms Ψ).mem_component.mpr
      ⟨hN _ (conclusionOcc hcut hi).property, (conclusionOcc hcut hi).property,
        hconn (conclusionOcc hcut hi)⟩
  refine ⟨N, hN, (testUnion p choices atoms Ψ).componentClass hN hup hlink o, fun d => ?_, ?_⟩
  · obtain ⟨o', rfl⟩ := (testUnion p choices atoms Ψ).exists_eq_componentClass hN hup hlink htree d
    exact (((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree o o').mpr
      (hconn o')).symm
  · exact componentClass_entry_rootsStar hMGU hwf hcut hΦ hatoms hΨ hN o hall


/-- **ES2022 Thm 4.31's equation, from the dependency graph**: the execution of the union has
exactly one entry, `[p_{v₁}(X), …, p_{vₙ}(X)]`. -/
theorem test_vehicle_entries_eq_rootsStar (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    ∀ s, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT s ↔ s = rootsStar p := by
  obtain ⟨-, -, d, hd, hentry⟩ :=
    test_vehicle_entries_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn
  intro s
  constructor
  · rintro ⟨d', rfl⟩
    rw [hd d', hentry]
  · rintro rfl
    exact ⟨d, hentry⟩

/-- **`Φ ⊥^R Ψ`, counting classes** (thesis §69.4), when the union's dependency graph is acyclic
and one star reaches every star: the one class's entry is the star of the conclusions' roots,
which is `Roots(Φ ⊎ Ψ)`. -/
theorem test_vehicle_orthogonalRootsClasses_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalRootsClasses hMGU selectCT Φ Ψ := by
  obtain ⟨N, hN, d, hd, hentry⟩ :=
    test_vehicle_entries_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn
  exact ⟨N, hN, d, hd, hentry.trans (union_roots hcut hΦ hΨ hN).symm⟩

/-- **`Φ ⊥^1 Ψ`, counting classes.** -/
theorem test_vehicle_orthogonalOneClasses_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalOneClasses selectCT Φ Ψ :=
  let ⟨_, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  RawConstellation.singleClass_of_reach hN (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
    (test_vehicle_treeComponent hacyc _) o hconn

/-- **`Φ ⊥^R Ψ`, on sets of entries.** -/
theorem test_vehicle_orthogonalRoots_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalRoots hMGU selectCT Φ Ψ :=
  OrthogonalRootsClasses.orthogonalRoots hMGU selectCT
    (test_vehicle_orthogonalRootsClasses_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn)

/-- **`Φ ⊥^1 Ψ`, on sets of entries.** -/
theorem test_vehicle_orthogonalOne_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    OrthogonalOne hMGU selectCT Φ Ψ :=
  OrthogonalRoots.orthogonalOne hMGU selectCT
    (test_vehicle_orthogonalRoots_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn)

/-- **The behaviour of the vehicle contains the test and its execution**, for `⊥^fin` and `⊥^1`,
on sets of entries and counting classes, when the union's dependency graph is acyclic and one star
reaches every star: the test by `Φ ⊥ Ψ` and symmetry, its execution by Lemma 5.2's instance for
tests (#204 on sets, #224 counting classes). -/
theorem test_vehicle_mem_of_connected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) (o : (Φ.disjointUnion Ψ).Occurrence)
    (hconn : ∀ o' : (Φ.disjointUnion Ψ).Occurrence,
      (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    (∀ O ∈ [OrthogonalFin hMGU selectCT, OrthogonalOne hMGU selectCT,
        OrthogonalFinClasses selectCT, OrthogonalOneClasses selectCT],
      PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ) Φ ∧
        PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU Φ selectCT)) := by
  have hfin := test_vehicle_orthogonalFin_of_acyclic hMGU hwf hcut hΦ hΨ hacyc
  have hone := test_vehicle_orthogonalOne_of_connected hMGU hwf hcut hΦ hΨ hacyc o hconn
  have hfinc := test_vehicle_orthogonalFinClasses_of_acyclic hwf hcut hΦ hΨ hacyc
  have honec := test_vehicle_orthogonalOneClasses_of_connected hwf hcut hΦ hΨ hacyc o hconn
  intro O hO
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
  rcases hO with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> rintro _ rfl
  · exact (orthogonalFin_comm hMGU selectCT _ _).mp hfin
  · exact (vehicle_test_orthogonalFin_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalFin_comm hMGU selectCT _ _).mp hfin)
  · exact (orthogonalOne_comm hMGU selectCT _ _).mp hone
  · exact (vehicle_test_orthogonalOne_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalOne_comm hMGU selectCT _ _).mp hone)
  · exact (orthogonalFinClasses_comm selectCT _ _).mp hfinc
  · exact (vehicle_test_orthogonalFinClasses_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalFinClasses_comm selectCT _ _).mp hfinc)
  · exact (orthogonalOneClasses_comm selectCT _ _).mp honec
  · exact (vehicle_test_orthogonalOneClasses_iff hMGU hwf hcut hΦ hΨ).mp
      ((orthogonalOneClasses_comm selectCT _ _).mp honec)

/-- **ES2022 Cor 4.32's MIX side, counting classes, from the dependency graph**: when the
union's dependency graph is acyclic and two stars do not reach each other, the union has at
least two classes, so neither `Φ ⊥^1 Ψ` nor `Φ ⊥^R Ψ` counting classes; `Φ ⊥^fin Ψ` still holds
(`test_vehicle_orthogonalFinClasses_of_acyclic`). -/
theorem test_vehicle_not_orthogonalOneClasses_of_disconnected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) {o o' : (Φ.disjointUnion Ψ).Occurrence}
    (hsep : ¬ (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) :
    ¬ OrthogonalOneClasses selectCT Φ Ψ ∧ ¬ OrthogonalRootsClasses hMGU selectCT Φ Ψ := by
  obtain ⟨_, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  have h := RawConstellation.not_singleClass_of_not_reach hN
    (test_vehicle_uniquePartners hwf hcut hΦ hΨ)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ))
    (test_vehicle_treeComponent hacyc _) hsep
  exact ⟨h, fun ⟨_, _, d, hd, _⟩ => h ⟨d, hd⟩⟩

/-- **The same on sets of entries**, when the structure has a conclusion: the class of the first
conclusion's star has the root `p_{v₀}(X)` in its entry, and a class whose component does not
contain that star has not. A component may contain no conclusion's star: switching a par
detaches a premise's side, and the entry of such a component is the empty star. -/
theorem test_vehicle_not_orthogonalOne_of_disconnected (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
    (hacyc : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT) {o o' : (Φ.disjointUnion Ψ).Occurrence}
    (hsep : ¬ (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) (hc : p.conclusions ≠ []) :
    ¬ OrthogonalOne hMGU selectCT Φ Ψ ∧ ¬ OrthogonalRoots hMGU selectCT Φ Ψ := by
  obtain ⟨-, atoms, hatoms, hΦL⟩ := test?_stars hΦ
  have hΦL' : Φ = RawConstellation.ofList (testStars p choices atoms) := hΦL
  subst hΦL'
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hΦ hΨ
  have hup : (testUnion p choices atoms Ψ).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hΦ hΨ
  have hlink : (testUnion p choices atoms Ψ).RenamingLinked selectCT :=
    RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hΦ hΨ)
  have htree : ∀ o : (testUnion p choices atoms Ψ).Occurrence,
      (testUnion p choices atoms Ψ).TreeComponent selectCT N o.val :=
    test_vehicle_treeComponent hacyc N
  have h0 : 0 < p.conclusions.length := List.length_pos_iff.mpr hc
  let m₀ := conclusionOcc (choices := choices) (atoms := atoms) (Ψ := Ψ) hcut h0
  -- one of the two stars is not reached from the first conclusion's star
  have hsep' : ∃ o'' : (testUnion p choices atoms Ψ).Occurrence,
      ¬ (testUnion p choices atoms Ψ).LinkReach selectCT m₀.val o''.val := by
    by_cases h₁ : (testUnion p choices atoms Ψ).LinkReach selectCT m₀.val o.val
    · by_cases h₂ : (testUnion p choices atoms Ψ).LinkReach selectCT m₀.val o'.val
      · exfalso
        apply hsep
        have e₁ := ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree m₀
          o).mpr h₁
        have e₂ := ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree m₀
          o').mpr h₂
        exact ((testUnion p choices atoms Ψ).componentClass_eq_iff hN hup hlink htree o o').mp
          (e₁.symm.trans e₂)
      · exact ⟨o', h₂⟩
    · exact ⟨o, h₁⟩
  obtain ⟨o'', ho''⟩ := hsep'
  have hne := componentClass_entry_ne hMGU hwf hcut hΦ hatoms hΨ hN htree h0 ho''
  have hone :
      ¬ OrthogonalOne hMGU selectCT (RawConstellation.ofList (testStars p choices atoms)) Ψ := by
    rintro ⟨s₀, hs₀⟩
    exact hne (((hs₀ _).mp ⟨_, rfl⟩).trans ((hs₀ _).mp ⟨_, rfl⟩).symm)
  exact ⟨hone, fun h => hone (OrthogonalRoots.orthogonalOne hMGU selectCT h)⟩


/-- **The same with nothing assumed constructed**, for a well-typed structure (#222): for each
switching, the test and the vehicle exist, and if their union's dependency graph is acyclic with
one star reaching every star, its execution has exactly one entry, `[p_{v₁}(X), …, p_{vₙ}(X)]`. -/
theorem test_vehicle_entries_eq_rootsStar_of_wellTyped (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (DependencyAcyclic (Φ.disjointUnion Ψ) selectCT → ∀ o : (Φ.disjointUnion Ψ).Occurrence,
        (∀ o' : (Φ.disjointUnion Ψ).Occurrence,
          (Φ.disjointUnion Ψ).LinkReach selectCT o.val o'.val) →
            ∀ s, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT s ↔
              s = rootsStar p) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, fun hacyc o hconn =>
    test_vehicle_entries_eq_rootsStar hMGU hwf hcut hΦ hΨ hacyc o hconn⟩

end Union

end ProofStructure

end TranscendentalSyntax.MLL
