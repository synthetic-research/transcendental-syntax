import Calibration.BehavioursExamples
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# The test of `⊢ X⊥ ⅋ X` passes against its vehicle

A calibration of `Orthogonality` and `Behaviours` (ES2022 Def 5.1 and Lemma 5.12, thesis
§69.4; #135), as the reviews of #218 and #219 asked. For #201's cut-free `parAxiom`
(`⊢ X⊥ ⅋ X`), #218 showed that the behaviour of the vehicle contains the test exactly when
it contains the test's execution, without deciding either membership. Here both are
decided. For either switching, let `Φ` be the test (`parAxiom_test`) and `Ψ` the vehicle
`[+t.p₂(l·X), +t.p₂(r·X)]` (`parAxiom_vehicle`), with `{±c, ±t}` selected. In `Φ ⊎ Ψ`
(`U`), the test's five stars are at the even indices `0` to `8` and the vehicle's star is
at `1`.
- **The links.** Two rays are dual exactly when they have opposite polarities, one colour
  and one address (`dual_iff`). So every ray but the root `p₂(X)` has exactly one partner
  (`uniquePartners`). Linked rays are equal once colours are erased (`equalLinked`), and
  every ray has the one variable `X` (`oneVariable`).
- **A path.** The five links join the six stars in a path: `8 — 4 — 0 — 1 — 2 — 6` when
  the par is switched left, `4 — 0 — 1 — 2 — 6 — 8` when it is switched right. A walk that
  does not turn back keeps its direction along the path (`walk_monotone`), so the
  dependency graph is acyclic (`acyclic`). #207's leaf-end criterion does not apply: the
  link between the vehicle and an atom's star joins two stars with two linked rays each.
- **One class, with the entry `[p₂(X)]`.** By #207's census, every correct saturated
  class is that of the one component (`eq_pathClass`). Its one free ray is the root
  (`freePort_iff`), so by #209's lemma its entry is `[p₂(X)]` (`pathClass_entry`). The
  execution of `Φ ⊎ Ψ` has exactly the entry `[p₂(X)]` (`entries_eq`). The root is also
  its one uncoloured ray, so `Roots(Φ ⊎ Ψ) = [p₂(X)]` (`roots_eq`).
- **Orthogonality.** So `Φ ⊥^R Ψ`, `Φ ⊥^1 Ψ` and `Φ ⊥^fin Ψ`, both counting classes
  (`orthogonalRootsClasses`, `orthogonalOneClasses`, `orthogonalFinClasses`) and on sets
  of entries (`orthogonalRoots`, `orthogonalOne`, `orthogonalFin`).
- **Membership.** The behaviour `{Ψ}^⊥` (`vehicleBehaviour`) contains `Φ`, and so, by
  #218's equivalence (`BehavioursExamples.parAxiom_lemma5_12`), `Ex(Φ)`, for `⊥^fin` and
  `⊥^1` read on sets of entries (`parAxiom_test_mem`). Counting classes, it contains `Φ`
  (`parAxiom_test_mem_classes`) and, by #224's transfers, `Ex(Φ)`
  (`parAxiom_execution_mem_classes`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU` for entries.
`Roots` is #204's, as printed, for the presentation `Φ ⊎ Ψ`. Not here: whether `{Ψ}^⊥`
contains `Ex(Φ)` for `⊥^R`. The stars of `Ex(Φ)` are chosen representatives, and `Roots`
depends on the presentation (#223), so that needs those representatives' uncoloured rays,
not only the class bijection that serves `⊥^fin` and `⊥^1`.
-/

namespace TranscendentalSyntax.MLL.TestMembershipExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples

/-- `−t.p₂(β · X)`, an atom's address ray in the test. -/
def tm (β : Branch) : Term signature := colouredWith .t false (located (2 : Fin 3) (pathTerm [β]))

/-- `+t.p₂(β · X)`, an axiom end in the vehicle. -/
def tp (β : Branch) : Term signature := colouredWith .t true (located (2 : Fin 3) (pathTerm [β]))

/-- `±c.p_v(g·X)`. -/
def cr (positive : Bool) (v : Fin 3) : Term signature := coloured positive (located v gX)

/-- The root `p₂(X)`. -/
def root : Term signature := located (2 : Fin 3) X

/-- The test's stars for the switching `b`. -/
def testStars : Bool → List (RawStar signature)
  | false => [binaryStar (tm .left) (cr true 0), binaryStar (tm .right) (cr true 1),
      binaryStar (cr false 0) (cr true 2), unaryStar (cr false 1), binaryStar (cr false 2) root]
  | true => [binaryStar (tm .left) (cr true 0), binaryStar (tm .right) (cr true 1),
      unaryStar (cr false 0), binaryStar (cr false 1) (cr true 2), binaryStar (cr false 2) root]

/-- The test `Φ` for the switching `b`. -/
abbrev Φ (b : Bool) : RawConstellation signature := RawConstellation.ofList (testStars b)

/-- **The test of `⊢ X⊥ ⅋ X` for the switching `b`.** -/
theorem parAxiom_test (b : Bool) : parAxiom.test? [b] = some (Φ b) := by
  cases b <;> rfl

/-- The vehicle's one star. -/
def vehicleStar : RawStar signature := binaryStar (tp .left) (tp .right)

/-- The vehicle `Ψ`. -/
abbrev Ψ : RawConstellation signature := RawConstellation.ofList [vehicleStar]

/-- **The vehicle of `⊢ X⊥ ⅋ X`.** -/
theorem parAxiom_vehicle : parAxiom.testVehicle? = some Ψ := rfl

/-- The test beside the vehicle, `Φ ⊎ Ψ`. -/
def U (b : Bool) : RawConstellation signature := (Φ b).disjointUnion Ψ

example : U false 0 = some (binaryStar (tm .left) (cr true 0)) := rfl
example : U false 1 = some vehicleStar := rfl
example : U false 8 = some (binaryStar (cr false 2) root) := rfl
example : U false 3 = none := rfl
example : U true 9 = none := rfl

/-! ## Duality -/

private theorem selCT_t (b : Bool) : selectCT b Colour.t.symbol := Or.inr rfl

/-- **A `c`-ray is dual to its opposite.** -/
theorem dual_cr (b : Bool) (v : Fin 3) : Dual selectCT (cr b v) (cr (!b) v) :=
  Dual.mono (fun _ _ h => Or.inl h) (dual_c b v)

/-- **A `t`-ray is dual to its opposite.** -/
theorem dual_t (b : Bool) (β : Branch) :
    Dual selectCT (colouredWith .t b (located (2 : Fin 3) (pathTerm [β])))
      (colouredWith .t (!b) (located (2 : Fin 3) (pathTerm [β]))) := by
  refine ⟨Or.inl (selCT_t b), Or.inl (selCT_t (!b)), fun _ => X, ?_⟩
  show colouredWith .t b (located (2 : Fin 3)
      (Term.subst (fun _ => X) (Term.rename (fun x => 2 * x) (pathTerm [β])))) =
    colouredWith .t (!!b) (located (2 : Fin 3) (Term.subst (fun _ => X)
      (Term.opposite (Term.rename (fun x => 2 * x + 1) (pathTerm [β])))))
  rw [Bool.not_not, PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_pathTerm _)),
    Term.subst_rename, Term.subst_rename]

/-! ## Telling rays apart -/

private def headOf : Term signature → Option (Head signature)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
theorem dual_heads {A : Bool → Nat → Prop} {k k' : Colour} {b b' : Bool} {u u' : Term signature}
    (h : Dual A (colouredWith k b u) (colouredWith k' b' u')) : b = !b' ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour b k.symbol k.colourable) =
    some (Head.colour (!b') k'.symbol k'.colourable) at hh
  injection hh with hh
  injection hh with hb hk
  refine ⟨hb, ?_⟩
  cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)

/-- **The root has no colour.** -/
theorem not_selected_root {A : Bool → Nat → Prop} : ¬ HasSelectedColour A root := by
  rintro ⟨_, h⟩
  exact h

/-- **Linked `c`-rays are at one position.** -/
theorem dual_cr_eq {b b' : Bool} {v w : Fin 3} (h : Dual selectCT (cr b v) (cr b' w)) : v = w :=
  located_eq_of_dual ⟨Or.inl rfl, Or.inl rfl, h.2.2⟩

private def argZero : Term signature → Term signature
  | .var x => .var x
  | .app h args => if hpos : 0 < h.arity then args ⟨0, hpos⟩ else .var 0

private def headSym : Term signature → Nat
  | .app h _ => h.underlying
  | .var _ => 0

/-- The symbol of the branch constant in `±t.p₂(β · X)`. -/
private def branchSym (t : Term signature) : Nat := headSym (argZero (argZero (argZero t)))

/-- **Linked `t`-rays have one branch.** -/
theorem dual_t_eq {A : Bool → Nat → Prop} {b b' : Bool} {β β' : Branch}
    (h : Dual A (colouredWith .t b (located (2 : Fin 3) (pathTerm [β])))
      (colouredWith .t b' (located (2 : Fin 3) (pathTerm [β'])))) : β = β' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hs := congrArg branchSym hθ
  cases β <;> cases β'
  · rfl
  · change 2 = 3 at hs
    exact absurd hs (by decide)
  · change 3 = 2 at hs
    exact absurd hs (by decide)
  · rfl

/-! ## The rays of the union -/

/-- The rays of the test beside the vehicle, by star and position. -/
def uray : Nat → Nat → Term signature
  | 0, 0 => tm .left
  | 0, _ => cr true 0
  | 1, 0 => tp .left
  | 1, _ => tp .right
  | 2, 0 => tm .right
  | 2, _ => cr true 1
  | 4, 0 => cr false 0
  | 4, _ => cr true 2
  | 6, 0 => cr false 1
  | 6, _ => cr true 2
  | _, 0 => cr false 2
  | _, _ => root

/-- The rays the union has for the switching `b`. -/
def RayKind : Bool → Nat → Nat → Prop
  | false, i, n => ((i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8) ∧ n < 2) ∨ (i = 6 ∧ n = 0)
  | true, i, n => ((i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 8) ∧ n < 2) ∨ (i = 4 ∧ n = 0)

/-- Which rays the union has is decidable. -/
instance (b : Bool) (i n : Nat) : Decidable (RayKind b i n) := by
  cases b <;> unfold RayKind <;> infer_instance

/-- Every ray of either switching's union is among these twelve. -/
def AnyRay (i n : Nat) : Prop :=
  (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8) ∧ n < 2

/-- A ray of either switching's union is among the twelve. -/
theorem RayKind.anyRay {b : Bool} {i n : Nat} (h : RayKind b i n) : AnyRay i n := by
  unfold AnyRay
  cases b <;> simp only [RayKind] at h <;> omega

/-- The test has five stars. -/
theorem testStars_length (b : Bool) : (testStars b).length = 5 := by cases b <;> rfl

/-- **The union's stars are at `0`, `1`, `2`, `4`, `6` and `8`**: the test's at even
indices, the vehicle's at `1`. -/
theorem U_occ {b : Bool} {i : Nat} (h : (U b i).isSome) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 := by
  unfold U Φ Ψ RawConstellation.disjointUnion RawConstellation.ofList at h
  split at h
  · have hlt : i / 2 < (testStars b).length := by
      by_cases hl : i / 2 < (testStars b).length
      · exact hl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
        cases h
    rw [testStars_length] at hlt
    omega
  · have hlt : i / 2 < [vehicleStar].length := by
      by_cases hl : i / 2 < [vehicleStar].length
      · exact hl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h
        cases h
    simp only [List.length_singleton] at hlt
    omega

/-- The rays of a star of the union, read off its definition. -/
private theorem star_value {b : Bool} {i c : Nat} {st : Fin c → Term signature}
    (hs : U b i = some ⟨c, st⟩) (hst : ∀ n (h : n < c), st ⟨n, h⟩ = uray i n)
    (r : IndexedRay (U b) i) : r.index.val < c ∧ r.value = uray i r.index.val := by
  have hc : r.count = c := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have hb : r.index.val < c := by
    have := r.index.isLt
    omega
  let s : IndexedRay (U b) i :=
    { count := c, star := st, found := hs, index := ⟨r.index.val, hb⟩ }
  refine ⟨hb, ?_⟩
  rw [IndexedRay.value_eq_of_position r s rfl]
  exact hst r.index.val hb

private theorem two_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega

/-- **Every ray of the union is one of its rays, with its value.** -/
theorem ray_cases {b : Bool} {i : Nat} (r : IndexedRay (U b) i) :
    RayKind b i r.index.val ∧ r.value = uray i r.index.val := by
  have hocc := U_occ (b := b) (i := i) (by rw [r.found]; rfl)
  cases b <;> simp only [RayKind] <;> rcases hocc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (obtain ⟨hb, hv⟩ := star_value (c := 2) rfl
          (fun n h => by rcases two_cases h with rfl | rfl <;> rfl) r
       exact ⟨by omega, hv⟩)
    | (obtain ⟨hb, hv⟩ := star_value (c := 1) rfl
          (fun n h => by rcases (by omega : n = 0) with rfl; rfl) r
       exact ⟨by omega, hv⟩)

/-! ## The links -/

/-- A ray's polarity, colour and address (the position of a `c`-ray, the branch of a
`t`-ray); the root has none. -/
def attr : Nat → Nat → Option (Bool × Nat × Nat)
  | 0, 0 => some (false, 4, 0)
  | 0, _ => some (true, 0, 0)
  | 1, 0 => some (true, 4, 0)
  | 1, _ => some (true, 4, 1)
  | 2, 0 => some (false, 4, 1)
  | 2, _ => some (true, 0, 1)
  | 4, 0 => some (false, 0, 0)
  | 4, _ => some (true, 0, 2)
  | 6, 0 => some (false, 0, 1)
  | 6, _ => some (true, 0, 2)
  | _, 0 => some (false, 0, 2)
  | _, _ => none

/-- Two rays form a link: opposite polarities, one colour, one address. -/
def linkB (i n j m : Nat) : Bool :=
  match attr i n, attr j m with
  | some (p, c, a), some (p', c', a') => p == !p' && c == c' && a == a'
  | _, _ => false

/-- **Two rays of the union are dual for `{±c, ±t}` exactly when they form a link.** -/
theorem dual_iff {i n j m : Nat} (hl : AnyRay i n) (hr : AnyRay j m) :
    Dual selectCT (uray i n) (uray j m) ↔ linkB i n j m = true := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases two_cases hn with rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases two_cases hm with rfl | rfl
  all_goals first
    | exact ⟨fun _ => rfl, fun _ => dual_cr _ _⟩
    | exact ⟨fun _ => rfl, fun _ => dual_t _ _⟩
    | exact ⟨fun h => absurd h.1 not_selected_root, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h.2.1 not_selected_root, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (dual_heads h) (by decide), fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (dual_cr_eq h) (by decide), fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (dual_t_eq h) (by decide), fun h => absurd h (by decide)⟩

/-- **Two rays of the union are dual exactly when they form a link.** -/
theorem dual_iff' {b : Bool} {i j : Nat} (r : IndexedRay (U b) i) (s : IndexedRay (U b) j) :
    Dual selectCT r.value s.value ↔ linkB i r.index.val j s.index.val = true := by
  obtain ⟨hl, hlv⟩ := ray_cases r
  obtain ⟨hm, hsv⟩ := ray_cases s
  rw [hlv, hsv]
  exact dual_iff hl.anyRay hm.anyRay

/-- **The union has bounded support.** -/
theorem supportBelow (b : Bool) : (U b).SupportBelow 9 := by
  intro i hi
  have := U_occ hi
  omega

/-- The partner of a ray of the union, by star and position. -/
def partner (b : Bool) : Nat → Nat → Nat × Nat
  | 0, 0 => (1, 0)
  | 0, _ => (4, 0)
  | 1, 0 => (0, 0)
  | 1, _ => (2, 0)
  | 2, 0 => (1, 1)
  | 2, _ => (6, 0)
  | 4, 0 => (0, 1)
  | 4, _ => (8, 0)
  | 6, 0 => (2, 1)
  | 6, _ => (8, 0)
  | _, _ => if b then (6, 1) else (4, 1)

/-- A ray other than the root has its partner in the union. -/
private theorem partner_kind (b : Bool) : ∀ i, i < 9 → ∀ n, n < 2 → RayKind b i n →
    attr i n ≠ none → RayKind b (partner b i n).1 (partner b i n).2 := by
  cases b <;> decide

/-- A ray other than the root links to its partner. -/
private theorem partner_link (b : Bool) : ∀ i, i < 9 → ∀ n, n < 2 → RayKind b i n →
    attr i n ≠ none → linkB i n (partner b i n).1 (partner b i n).2 = true := by
  cases b <;> decide

set_option synthInstance.maxSize 1024 in
/-- **A ray links to its partner alone.** -/
private theorem partner_unique (b : Bool) : ∀ i, i < 9 → ∀ n, n < 2 → ∀ j, j < 9 → ∀ m, m < 2 →
    RayKind b i n → RayKind b j m → linkB i n j m = true →
      j = (partner b i n).1 ∧ m = (partner b i n).2 := by
  cases b <;> decide

/-- A ray's star is below `9` and its position below `2`. -/
theorem RayKind.lt {b : Bool} {i n : Nat} (h : RayKind b i n) : i < 9 ∧ n < 2 := by
  cases b <;> simp only [RayKind] at h <;> omega

/-- The star of the union at an occurrence. -/
private theorem star_at {b : Bool} {j : Nat} (h : (U b j).isSome) :
    ∃ c st, U b j = some ⟨c, st⟩ := by
  cases hj : U b j with
  | none => rw [hj] at h; cases h
  | some s => exact ⟨s.1, s.2, rfl⟩

/-- The number of rays of the union's star at `j`. -/
def cnt : Bool → Nat → Nat
  | false, 6 => 1
  | true, 4 => 1
  | _, _ => 2

/-- A ray's position is below its star's number of rays. -/
private theorem rayKind_count (b : Bool) :
    ∀ j, j < 9 → ∀ m, m < 2 → RayKind b j m → m < cnt b j := by
  cases b <;> decide

/-- The number of rays of the star at a ray's occurrence. -/
theorem U_count {b : Bool} {j m : Nat} (h : RayKind b j m) :
    (U b j).map Sigma.fst = some (cnt b j) := by
  cases b <;> simp only [RayKind] at h <;>
    rcases h with ⟨rfl | rfl | rfl | rfl | rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- **A star and position of the union carry a ray.** -/
theorem exists_ray {b : Bool} {j m : Nat} (h : RayKind b j m) :
    ∃ s : IndexedRay (U b) j, s.index.val = m := by
  obtain ⟨hj, hm⟩ := h.lt
  have hocc : (U b j).isSome := by
    obtain ⟨hj', -⟩ := h.anyRay
    cases b <;> rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨c, st, hst⟩ := star_at hocc
  have hmc : m < c := by
    have hc : some (cnt b j) = some c :=
      (U_count h).symm.trans (congrArg (Option.map Sigma.fst) hst)
    have hcnt := rayKind_count b j hj m hm h
    rw [Option.some.inj hc] at hcnt
    exact hcnt
  exact ⟨{ count := c, star := st, found := hst, index := ⟨m, hmc⟩ }, rfl⟩

/-- **Every ray of the union with a colour in `{±c, ±t}` has exactly one partner.** -/
theorem uniquePartners (b : Bool) : (U b).UniquePartners selectCT := by
  intro i r hsel
  obtain ⟨hk, hv⟩ := ray_cases r
  obtain ⟨hi, hn⟩ := hk.lt
  have hroot : attr i r.index.val ≠ none := by
    intro hnone
    have h81 : i = 8 ∧ r.index.val = 1 := by
      have hany := hk.anyRay
      unfold AnyRay at hany
      rcases hany with ⟨hi' | hi' | hi' | hi' | hi' | hi', hn'⟩ <;> subst hi' <;>
        rcases two_cases hn' with h' | h' <;> rw [h'] at hnone <;>
        first | exact absurd hnone (by decide) | exact ⟨rfl, h'⟩
    obtain ⟨rfl, h1⟩ := h81
    rw [hv, h1] at hsel
    exact not_selected_root hsel
  have hpk := partner_kind b i hi r.index.val hn hk hroot
  have hpl := partner_link b i hi r.index.val hn hk hroot
  have huniq : ∀ j', j' < 9 → ∀ m', m' < 2 → RayKind b j' m' → linkB i r.index.val j' m' = true →
      j' = (partner b i r.index.val).1 ∧ m' = (partner b i r.index.val).2 :=
    fun j' hj' m' hm' hk' hl' => partner_unique b i hi r.index.val hn j' hj' m' hm' hk hk' hl'
  generalize hjm : partner b i r.index.val = jm at hpk hpl huniq
  obtain ⟨j, m⟩ := jm
  dsimp only at hpk hpl huniq
  obtain ⟨s, rfl⟩ := exists_ray hpk
  refine ⟨j, s, (dual_iff' r s).mpr hpl, fun j' s' hd => ?_⟩
  obtain ⟨hk', -⟩ := ray_cases s'
  obtain ⟨hj', hm'⟩ := hk'.lt
  exact huniq j' hj' s'.index.val hm' hk' ((dual_iff' r s').mp hd)

/-- **Linked rays have equal colour-erased terms.** -/
theorem equalLinked (b : Bool) : (U b).EqualLinked selectCT := by
  intro i j s s' hd
  obtain ⟨hl, hlv⟩ := ray_cases s
  obtain ⟨hm, hsv⟩ := ray_cases s'
  have hlink := (dual_iff' s s').mp hd
  rw [hlv, hsv]
  obtain ⟨hi, hn⟩ := hl.anyRay
  obtain ⟨hj, hm'⟩ := hm.anyRay
  generalize s.index.val = n at hn hlink
  generalize s'.index.val = m at hm' hlink
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases two_cases hn with rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases two_cases hm' with rfl | rfl <;>
    first | rfl | exact absurd hlink (by decide)

/-! ## One variable -/

private theorem arity_colour_pos (b : Bool) (k : Colour) :
    0 < (Head.colour b k.symbol k.colourable : Head signature).arity := by
  show 0 < signature.arity k.symbol
  cases k <;> decide

private theorem arity_located_pos (v : Fin 3) :
    0 < (Head.plain (6 + 2 * v.val) : Head signature).arity := by
  show 0 < (if 6 + 2 * v.val = 1 then 2 else
    if 6 + 2 * v.val = 2 ∨ 6 + 2 * v.val = 3 ∨ 6 + 2 * v.val = 5 then 0 else 1)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  exact Nat.one_pos

private theorem noVar_gTerm (z : Nat) : ¬ gTerm.HasVar z := fun ⟨i, _⟩ => Fin.elim0 i

private theorem noVar_branchTerm (β : Branch) (z : Nat) : ¬ (branchTerm β).HasVar z := by
  cases β <;> exact fun ⟨i, _⟩ => Fin.elim0 i

private theorem hasVar_dotX {c : Term signature} (hc : ∀ z, ¬ c.HasVar z) :
    (dot c X).HasVar 0 ∧ ∀ z, (dot c X).HasVar z → z = 0 := by
  refine ⟨⟨⟨1, by decide⟩, rfl⟩, fun z ⟨i, hi⟩ => ?_⟩
  by_cases h : i.val = 0
  · change (if i.val = 0 then c else X).HasVar z at hi
    simp only [h, ite_true] at hi
    exact absurd hi (hc z)
  · change (if i.val = 0 then c else X).HasVar z at hi
    simp only [h, ite_false] at hi
    exact hi.symm

private theorem oneVar_cr (b : Bool) (v : Fin 3) :
    (cr b v).HasVar 0 ∧ ∀ z, (cr b v).HasVar z → z = 0 := by
  obtain ⟨h0, hz⟩ := hasVar_dotX noVar_gTerm
  exact ⟨⟨⟨0, arity_colour_pos b .c⟩, ⟨0, arity_located_pos v⟩, h0⟩, fun z ⟨_, _, h⟩ => hz z h⟩

private theorem oneVar_t (b : Bool) (β : Branch) :
    (colouredWith .t b (located (2 : Fin 3) (pathTerm [β]))).HasVar 0 ∧
      ∀ z, (colouredWith .t b (located (2 : Fin 3) (pathTerm [β]))).HasVar z → z = 0 := by
  obtain ⟨h0, hz⟩ := hasVar_dotX (noVar_branchTerm β)
  exact ⟨⟨⟨0, arity_colour_pos b .t⟩, ⟨0, arity_located_pos 2⟩, h0⟩, fun z ⟨_, _, h⟩ => hz z h⟩

private theorem oneVar_root : root.HasVar 0 ∧ ∀ z, root.HasVar z → z = 0 :=
  ⟨⟨⟨0, by decide⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- **Every ray of the union has the one variable `X`.** -/
theorem oneVariable (b : Bool) : (U b).OneVariable := by
  intro i r
  obtain ⟨hk, hv⟩ := ray_cases r
  rw [hv]
  obtain ⟨hi, hn⟩ := hk.anyRay
  generalize r.index.val = n at hn
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases two_cases hn with rfl | rfl <;>
    first | exact oneVar_cr _ _ | exact oneVar_t _ _ | exact oneVar_root

/-! ## The union is a path -/

/-- The occurrences of the union. -/
def Occ (i : Nat) : Prop := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8

/-- A star's place along the path: for `⅋L`, `8 — 4 — 0 — 1 — 2 — 6`; for `⅋R`,
`4 — 0 — 1 — 2 — 6 — 8`. -/
def rank : Bool → Nat → Nat
  | false, 8 => 0
  | false, 4 => 1
  | false, 0 => 2
  | false, 1 => 3
  | false, 2 => 4
  | false, _ => 5
  | true, 4 => 0
  | true, 0 => 1
  | true, 1 => 2
  | true, 2 => 3
  | true, 6 => 4
  | true, _ => 5

/-- The position of a star's ray linking to the next star along the path. -/
def upPos : Bool → Nat → Nat
  | false, 1 => 1
  | false, 2 => 1
  | true, 1 => 1
  | true, 2 => 1
  | true, 6 => 1
  | _, _ => 0

/-- The position of a star's ray linking to the previous star along the path. -/
def downPos : Bool → Nat → Nat
  | false, 4 => 1
  | false, 0 => 1
  | true, 0 => 1
  | _, _ => 0

set_option synthInstance.maxSize 8192 in
/-- **Every link joins neighbours along the path**, by the ray linking up at the lower and
the ray linking down at the higher. -/
private theorem link_dir (b : Bool) : ∀ i, i < 9 → ∀ n, n < 2 → ∀ j, j < 9 → ∀ m, m < 2 →
    RayKind b i n → RayKind b j m → linkB i n j m = true →
      (rank b j = rank b i + 1 ∧ n = upPos b i ∧ m = downPos b j) ∨
        (rank b i = rank b j + 1 ∧ n = downPos b i ∧ m = upPos b j) := by
  cases b <;> decide

set_option synthInstance.maxSize 8192 in
/-- Places along the path are distinct. -/
private theorem rank_inj (b : Bool) : ∀ i, i < 9 → ∀ j, j < 9 → Occ i → Occ j →
    rank b i = rank b j → i = j := by
  unfold Occ
  cases b <;> decide

/-- A ray is at a star of the union. -/
theorem RayKind.occ {b : Bool} {i n : Nat} (h : RayKind b i n) : Occ i := by
  unfold Occ
  cases b <;> simp only [RayKind] at h <;> omega

/-- The union's stars are below `9`. -/
theorem Occ.lt {i : Nat} (h : Occ i) : i < 9 := by
  unfold Occ at h
  omega

/-- A traversal **goes up** the path. -/
def DartUp (b : Bool) (t : DependencyDart (U b) selectCT) : Prop :=
  Occ t.tail ∧ Occ t.head ∧ rank b t.head = rank b t.tail + 1 ∧
    t.tailPosition = upPos b t.tail ∧ t.headPosition = downPos b t.head

/-- A traversal **goes down** the path. -/
def DartDown (b : Bool) (t : DependencyDart (U b) selectCT) : Prop :=
  Occ t.tail ∧ Occ t.head ∧ rank b t.tail = rank b t.head + 1 ∧
    t.tailPosition = downPos b t.tail ∧ t.headPosition = upPos b t.head

/-- **Every traversal goes up or down the path.** -/
theorem dart_cases {b : Bool} (t : DependencyDart (U b) selectCT) : DartUp b t ∨ DartDown b t := by
  obtain ⟨d, rev⟩ := t
  obtain ⟨hl, -⟩ := ray_cases d.left
  obtain ⟨hr, -⟩ := ray_cases d.right
  have hlink := (dual_iff' d.left d.right).mp d.dual
  obtain ⟨hi, hn⟩ := hl.lt
  obtain ⟨hj, hm⟩ := hr.lt
  have hdir := link_dir b _ hi _ hn _ hj _ hm hl hr hlink
  have hoi := hl.occ
  have hoj := hr.occ
  cases rev <;>
    rcases hdir with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp only [DartUp, DartDown, DependencyDart.head, DependencyDart.tail,
      DependencyDart.tailPosition, DependencyDart.headPosition, Bool.false_eq_true, ite_false,
      ite_true] <;>
    first
      | exact .inl ⟨hoi, hoj, h1, h2, h3⟩
      | exact .inr ⟨hoi, hoj, h1, h2, h3⟩
      | exact .inl ⟨hoj, hoi, h1, h3, h2⟩
      | exact .inr ⟨hoj, hoi, h1, h3, h2⟩

/-- **Turning back after going up traverses the link back.** -/
theorem reverses_up_down {b : Bool} {t u : DependencyDart (U b) selectCT} (ht : DartUp b t)
    (hu : DartDown b u) (hc : u.tail = t.head) : t.Reverses u := by
  obtain ⟨hot, hoh, ht1, ht2, ht3⟩ := ht
  obtain ⟨hout, houh, hu1, hu2, hu3⟩ := hu
  have hh : u.head = t.tail :=
    rank_inj b _ houh.lt _ hot.lt houh hot (by rw [hc] at hu1; omega)
  exact ⟨hc, by rw [hu2, hc, ht3], hh, by rw [hu3, hh, ht2]⟩

/-- **Likewise after going down.** -/
theorem reverses_down_up {b : Bool} {t u : DependencyDart (U b) selectCT} (ht : DartDown b t)
    (hu : DartUp b u) (hc : u.tail = t.head) : t.Reverses u := by
  obtain ⟨hot, hoh, ht1, ht2, ht3⟩ := ht
  obtain ⟨hout, houh, hu1, hu2, hu3⟩ := hu
  have hh : u.head = t.tail :=
    rank_inj b _ houh.lt _ hot.lt houh hot (by rw [hc] at hu1; omega)
  exact ⟨hc, by rw [hu2, hc, ht3], hh, by rw [hu3, hh, ht2]⟩

/-- **A walk that does not go back keeps its direction.** -/
theorem walk_monotone {b : Bool} {t l : DependencyDart (U b) selectCT} (hw : DependencyWalk t l) :
    (DartUp b t → DartUp b l ∧ rank b t.tail < rank b l.head) ∧
      (DartDown b t → DartDown b l ∧ rank b l.head < rank b t.tail) := by
  induction hw with
  | single t =>
      exact ⟨fun h => ⟨h, by have := h.2.2.1; omega⟩, fun h => ⟨h, by have := h.2.2.1; omega⟩⟩
  | @cons t u l chain forward rest ih =>
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · rcases dart_cases u with hu | hu
        · obtain ⟨hl, hlt⟩ := ih.1 hu
          refine ⟨hl, ?_⟩
          have h1 := ht.2.2.1
          rw [chain] at hlt
          omega
        · exact absurd (reverses_up_down ht hu chain) forward
      · rcases dart_cases u with hu | hu
        · exact absurd (reverses_down_up ht hu chain) forward
        · obtain ⟨hl, hlt⟩ := ih.2 hu
          refine ⟨hl, ?_⟩
          have h1 := ht.2.2.1
          rw [chain] at hlt
          omega

/-- **The union's dependency graph is acyclic.** -/
theorem acyclic (b : Bool) : DependencyAcyclic (U b) selectCT := by
  intro t l hw hcycle
  rcases dart_cases t with ht | ht
  · have := ((walk_monotone hw).1 ht).2
    rw [hcycle] at this
    omega
  · have := ((walk_monotone hw).2 ht).2
    rw [hcycle] at this
    omega

/-! ## One class -/

/-- The union has a star at `0`. -/
theorem zero_isSome (b : Bool) : (U b 0).isSome := by cases b <;> rfl

/-- **Rays forming a link link their stars.** -/
theorem linked {b : Bool} {i n j m : Nat} (hl : RayKind b i n) (hr : RayKind b j m)
    (h : linkB i n j m = true) : (U b).Linked selectCT i j := by
  obtain ⟨r, rfl⟩ := exists_ray hl
  obtain ⟨s, rfl⟩ := exists_ray hr
  exact ⟨r, s, (dual_iff' r s).mpr h⟩

/-- **Every star of the union is in the component of the star at `0`.** -/
theorem mem_component (b : Bool) {j : Nat} (hj : Occ j) :
    j ∈ (U b).component selectCT 9 0 := by
  have hN := supportBelow b
  have h0 := (U b).self_mem_component (B := selectCT) hN (zero_isSome b)
  have h4 := (U b).mem_component_of_linked hN h0
    (linked (n := 1) (j := 4) (m := 0) (by cases b <;> decide) (by cases b <;> decide) rfl)
  have h1 := (U b).mem_component_of_linked hN h0
    (linked (n := 0) (j := 1) (m := 0) (by cases b <;> decide) (by cases b <;> decide) rfl)
  have h2 := (U b).mem_component_of_linked hN h1
    (linked (n := 1) (j := 2) (m := 0) (by cases b <;> decide) (by cases b <;> decide) rfl)
  have h6 := (U b).mem_component_of_linked hN h2
    (linked (n := 1) (j := 6) (m := 0) (by cases b <;> decide) (by cases b <;> decide) rfl)
  have h8 : 8 ∈ (U b).component selectCT 9 0 := by
    cases b
    · exact (U false).mem_component_of_linked hN h4
        (linked (n := 1) (j := 8) (m := 0) (by decide) (by decide) rfl)
    · exact (U true).mem_component_of_linked hN h6
        (linked (n := 1) (j := 8) (m := 0) (by decide) (by decide) rfl)
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h4
  · exact h6
  · exact h8

/-- **The class of the union**: #202's diagram of its one component, correct by equal
links. -/
noncomputable def pathClass (b : Bool) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (U b)) selectCT :=
  (U b).componentClass (supportBelow b) (uniquePartners b)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked b)) ⟨0, zero_isSome b⟩

/-- Its diagram. -/
noncomputable abbrev pathDiagram (b : Bool) : DiagramOver (quotientOfRaw (U b)) selectCT :=
  presentedDiagramOver ((U b).componentDiagram 9 0 (supportBelow b) (uniquePartners b)
    (zero_isSome b))

/-- **Every correct saturated class of the union is the path's**: #207's census, every
star being in the one tree component. -/
theorem eq_pathClass (b : Bool)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (U b)) selectCT) :
    d = pathClass b := by
  have htree : ∀ o : (U b).Occurrence, (U b).TreeComponent selectCT 9 o.val :=
    fun o => DependencyAcyclic.treeComponent (acyclic b) 9 o.val
  obtain ⟨o, rfl⟩ := (U b).exists_eq_componentClass (supportBelow b) (uniquePartners b)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked b)) htree d
  refine ((htree o).eq_componentClass (supportBelow b) (uniquePartners b)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked b)) ?_).symm
  exact ((U b).componentClass_hasVertexAt_iff (supportBelow b) (uniquePartners b)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked b)) ⟨0, zero_isSome b⟩).mpr
    (mem_component b (by unfold Occ; exact U_occ o.property))

/-! ## The entry -/

/-- The conclusion's star is in the component. -/
theorem eight_mem (b : Bool) : 8 ∈ (U b).component selectCT 9 0 :=
  mem_component b (by unfold Occ; omega)

/-- The vertex of the conclusion's star. -/
noncomputable abbrev v8 (b : Bool) : Fin ((U b).component selectCT 9 0).length :=
  (U b).componentVertex 9 0 (eight_mem b)

/-- Its vertex is labelled by the star `8`. -/
theorem label_v8 (b : Bool) : (pathDiagram b).diagram.presentation.map.vertex (v8 b) = 8 :=
  (U b).componentVertex_label (eight_mem b)

/-- A vertex labelled by the star `8` is `v8`. -/
theorem eq_v8 {b : Bool} {v : Fin ((U b).component selectCT 9 0).length}
    (h : (pathDiagram b).diagram.presentation.map.vertex v = 8) : v = v8 b :=
  (U b).component_vertex_inj (h.trans (label_v8 b).symm)

/-- The conclusion's star, `[−c.p₂(g·X), p₂(X)]`, for either switching. -/
theorem U_eight (b : Bool) : U b 8 = some (binaryStar (cr false 2) root) := by cases b <;> rfl

/-- The root's ray, at position `1` of the conclusion's star. -/
def rootRay (b : Bool) : IndexedRay (U b) 8 :=
  { count := 2, star := (binaryStar (cr false 2) root).2, found := U_eight b, index := 1 }

/-- A ray at a star, as a ray at a vertex labelled by that star. -/
private def atLabel {b : Bool} {i j : Nat} (h : j = i) (r : IndexedRay (U b) i) :
    IndexedRay (U b) j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- **The one ray with no colour in `{±c, ±t}` is the root.** -/
private theorem unselected_ray {b : Bool} {i : Nat} (r : IndexedRay (U b) i)
    (h : ¬ HasSelectedColour selectCT r.value) : i = 8 ∧ r.index.val = 1 := by
  obtain ⟨hk, hv⟩ := ray_cases r
  rw [hv] at h
  obtain ⟨hi, hn⟩ := hk.anyRay
  generalize r.index.val = n at hn h ⊢
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases two_cases hn with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd (dual_cr _ _).1 h | exact absurd (dual_t _ _).1 h

/-- **A port of the path's diagram is free exactly when it is the root.** -/
theorem freePort_iff (b : Bool) (p : RayPort (pathDiagram b).diagram.presentation.graph) :
    FreePort (pathDiagram b) p ↔ p.vertex = v8 b ∧ p.position = 1 := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (pathDiagram b).rawRayAtAvailablePort p hp.1
    have hsel := ((U b).componentDiagram_freePort_iff (supportBelow b) (uniquePartners b)
      (zero_isSome b) p r hr).mp hp
    obtain ⟨hi, hn⟩ := unselected_ray r hsel
    exact ⟨eq_v8 hi, hr ▸ hn⟩
  · rintro ⟨hv, hpos⟩
    obtain ⟨w, k⟩ := p
    change w = v8 b at hv
    change k = 1 at hpos
    subst hv hpos
    exact ((U b).componentDiagram_freePort_iff (supportBelow b) (uniquePartners b)
      (zero_isSome b) ⟨v8 b, 1⟩ (atLabel (label_v8 b) (rootRay b)) rfl).mpr
      not_selected_root

/-- The free port, the root. -/
noncomputable def portRoot (b : Bool) :
    {p : RayPort (pathDiagram b).diagram.presentation.graph // FreePort (pathDiagram b) p} :=
  ⟨⟨v8 b, 1⟩, (freePort_iff b _).mpr ⟨rfl, rfl⟩⟩

/-- The one free port. -/
noncomputable def rootOrder (b : Bool) :
    IndexBijection (Fin 1)
      {p : RayPort (pathDiagram b).diagram.presentation.graph // FreePort (pathDiagram b) p} where
  forward _ := portRoot b
  backward _ := 0
  leftInv j := Fin.ext (by have := j.isLt; omega)
  rightInv p := by
    obtain ⟨hv, hpos⟩ := (freePort_iff b p.val).mp p.property
    obtain ⟨⟨w, k⟩, hp⟩ := p
    change w = v8 b at hv
    change k = 1 at hpos
    subst hv hpos
    rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entry of the path's class is the root `[p₂(X)]`**: its one free ray, by #209's
lemma. -/
theorem pathClass_entry (b : Bool) :
    rayInjectiveExecution hMGU (pathClass b) = Quotient.mk _ ⟨1, fun _ => root⟩ :=
  rayInjectiveExecution_oneVariable_eq hMGU (pathDiagram b) rfl (oneVariable b)
    (equalLinked b) (fun _ => root) (rootOrder b) fun _ =>
      (pathDiagram b).freeRayValue_eq (portRoot b) (atLabel (label_v8 b) (rootRay b)) rfl

/-- **The execution of the union has exactly one entry, `[p₂(X)]`.** -/
theorem entries_eq (b : Bool) :
    rayInjectiveExecutionEntries hMGU (U b) selectCT = fun s =>
      s = Quotient.mk _ ⟨1, fun _ => root⟩ := by
  funext s
  apply propext
  constructor
  · rintro ⟨d, rfl⟩
    rw [eq_pathClass b d]
    exact pathClass_entry hMGU b
  · rintro rfl
    exact ⟨pathClass b, pathClass_entry hMGU b⟩

/-! ## The root -/

/-- **The union's one uncoloured ray is the root.** -/
theorem rootRays_eq (b : Bool) : (U b).rootRays 9 = [root] := by cases b <;> rfl

private theorem get_root (k : Fin 1) : [root].get k = root := by
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = 0 := by omega
  rfl

/-- **`Roots` of the union is `[p₂(X)]`.** -/
theorem roots_eq (b : Bool) : (U b).roots 9 = Quotient.mk _ ⟨1, fun _ => root⟩ := by
  unfold RawConstellation.roots
  rw [rootRays_eq b]
  exact congrArg (fun s : Star signature 1 =>
    Quotient.mk (RawStar.variantSetoid signature) (⟨1, s⟩ : RawStar signature)) (funext get_root)

/-! ## Orthogonality -/

/-- **`Φ ⊎ Ψ` has exactly one class.** -/
theorem singleClass (b : Bool) : (U b).SingleClass selectCT := ⟨pathClass b, eq_pathClass b⟩

/-- **`Φ ⊥^1 Ψ`, counting classes** (thesis §69.4). -/
theorem orthogonalOneClasses (b : Bool) : OrthogonalOneClasses selectCT (Φ b) Ψ :=
  singleClass b

/-- **`Φ ⊥^fin Ψ`, counting classes.** -/
theorem orthogonalFinClasses (b : Bool) : OrthogonalFinClasses selectCT (Φ b) Ψ :=
  ⟨[pathClass b], fun d => by rw [eq_pathClass b d]; exact List.mem_singleton_self _⟩

/-- **`Φ ⊥^R Ψ`, counting classes**: the one class's entry is `Roots(Φ ⊎ Ψ) = [p₂(X)]`. -/
theorem orthogonalRootsClasses (b : Bool) : OrthogonalRootsClasses hMGU selectCT (Φ b) Ψ :=
  ⟨9, supportBelow b, pathClass b, eq_pathClass b,
    (pathClass_entry hMGU b).trans (roots_eq b).symm⟩

/-- **`Φ ⊥^R Ψ`, on sets of entries.** -/
theorem orthogonalRoots (b : Bool) : OrthogonalRoots hMGU selectCT (Φ b) Ψ :=
  OrthogonalRootsClasses.orthogonalRoots hMGU selectCT (orthogonalRootsClasses hMGU b)

/-- **`Φ ⊥^1 Ψ`, on sets of entries.** -/
theorem orthogonalOne (b : Bool) : OrthogonalOne hMGU selectCT (Φ b) Ψ :=
  OrthogonalRoots.orthogonalOne hMGU selectCT (orthogonalRoots hMGU b)

/-- **`Φ ⊥^fin Ψ`, on sets of entries.** -/
theorem orthogonalFin (b : Bool) : OrthogonalFin hMGU selectCT (Φ b) Ψ :=
  OrthogonalFinClasses.orthogonalFin hMGU selectCT (orthogonalFinClasses b)

/-! ## The behaviour of the vehicle -/

/-- **The behaviour `{Ψ}^⊥`** of the vehicle, for an orthogonality `O`. -/
def vehicleBehaviour (O : RawConstellation signature → RawConstellation signature → Prop) :
    PreBehaviour signature :=
  PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ)

/-- It is a behaviour. -/
theorem isBehaviour (O : RawConstellation signature → RawConstellation signature → Prop) :
    PreBehaviour.IsBehaviour O (vehicleBehaviour O) :=
  ⟨_, rfl⟩

/-- **The behaviour of the vehicle contains the test and its execution**, for either
switching, for `⊥^fin` and `⊥^1` read on sets of entries: the test by `Φ ⊥ Ψ`, then its
execution by #218's equivalence. -/
theorem parAxiom_test_mem (b : Bool) :
    vehicleBehaviour (OrthogonalFin hMGU selectCT) (Φ b) ∧
      vehicleBehaviour (OrthogonalFin hMGU selectCT)
        (rayInjectiveExecutionRaw hMGU (Φ b) selectCT) ∧
      vehicleBehaviour (OrthogonalOne hMGU selectCT) (Φ b) ∧
      vehicleBehaviour (OrthogonalOne hMGU selectCT)
        (rayInjectiveExecutionRaw hMGU (Φ b) selectCT) := by
  obtain ⟨Φ₀, Ψ₀, hΦ, hΨ, hfin, hone⟩ := BehavioursExamples.parAxiom_lemma5_12 hMGU b
  obtain rfl : Φ₀ = Φ b := Option.some.inj (hΦ.symm.trans (parAxiom_test b))
  obtain rfl : Ψ₀ = Ψ := Option.some.inj (hΨ.symm.trans parAxiom_vehicle)
  have hmFin : vehicleBehaviour (OrthogonalFin hMGU selectCT) (Φ b) := by
    rintro _ rfl
    exact (orthogonalFin_comm hMGU selectCT _ _).mp (orthogonalFin hMGU b)
  have hmOne : vehicleBehaviour (OrthogonalOne hMGU selectCT) (Φ b) := by
    rintro _ rfl
    exact (orthogonalOne_comm hMGU selectCT _ _).mp (orthogonalOne hMGU b)
  exact ⟨hmFin, hfin.mp hmFin, hmOne, hone.mp hmOne⟩

/-- **Counting classes, the behaviour of the vehicle contains the test**, for `⊥^fin` and
`⊥^1`. -/
theorem parAxiom_test_mem_classes (b : Bool) :
    vehicleBehaviour (OrthogonalFinClasses selectCT) (Φ b) ∧
      vehicleBehaviour (OrthogonalOneClasses selectCT) (Φ b) := by
  refine ⟨?_, ?_⟩ <;> rintro _ rfl
  · exact (orthogonalFinClasses_comm selectCT _ _).mp (orthogonalFinClasses b)
  · exact (orthogonalOneClasses_comm selectCT _ _).mp (orthogonalOneClasses b)

/-- **Counting classes, the behaviour of the vehicle contains the test's execution too**, for
`⊥^fin` and `⊥^1`, by #224's transfers (`test_vehicle_orthogonalFinClasses_iff`,
`test_vehicle_orthogonalOneClasses_iff`), which keep the producing classes. -/
theorem parAxiom_execution_mem_classes (b : Bool) :
    vehicleBehaviour (OrthogonalFinClasses selectCT)
        (rayInjectiveExecutionRaw hMGU (Φ b) selectCT) ∧
      vehicleBehaviour (OrthogonalOneClasses selectCT)
        (rayInjectiveExecutionRaw hMGU (Φ b) selectCT) := by
  have hwf : parAxiom.WellFormed = true := by decide
  refine ⟨?_, ?_⟩ <;> rintro _ rfl
  · exact (orthogonalFinClasses_comm selectCT _ _).mp
      ((test_vehicle_orthogonalFinClasses_iff hMGU hwf parAxiom_cutFree (parAxiom_test b)
        parAxiom_vehicle).mp (orthogonalFinClasses b))
  · exact (orthogonalOneClasses_comm selectCT _ _).mp
      ((test_vehicle_orthogonalOneClasses_iff hMGU hwf parAxiom_cutFree (parAxiom_test b)
        parAxiom_vehicle).mp (orthogonalOneClasses b))

end TranscendentalSyntax.MLL.TestMembershipExamples
