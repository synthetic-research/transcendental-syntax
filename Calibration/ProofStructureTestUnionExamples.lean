import Calibration.TestMembershipExamples
import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.ProofStructureTestUnionCuts

/-!
# The general test-union theorems on `⊢ X⊥ ⅋ X`, against #225's computation

A calibration of `ProofStructureTestUnion` (#135). For #201's `parAxiom` (`⊢ X⊥ ⅋ X`) and either
switching `b`, #225 showed by hand that the union `U b` of the test and the vehicle is a path with
one class, whose entry is the root `[p₂(X)]` (`TestMembershipExamples`). Here the general theorems
are applied to the same union. Of #225's computation they are given only the path's acyclicity
(`TestMembershipExamples.acyclic`) and the reach of its star `0`
(`TestMembershipExamples.mem_component`).
- **The local facts** hold by the general theorems, with no case analysis: unique partners, equal
  links and one variable (`uniquePartners_general`, `equalLinked_general`, `oneVariable_general`).
- **The one entry is the star of the conclusions' roots** (`entries_general`). The structure's one
  conclusion is `2`, so that star is #225's `[p₂(X)]` (`rootsStar_eq`), and the general theorem's
  entries are #225's (`entries_agree`). Its `Roots` agree too (`roots_agree`).
- **The orthogonality relations and the memberships** follow without #225's census
  (`orthogonalRootsClasses_general`, `orthogonalOne_general`, `mem_general`).

**A disconnected union** (Cor 4.32's MIX side). `mix` has the two axioms `(0, 1)` and `(2, 3)`
and no other link, so all four positions are conclusions (`mix_test`, `mix_vehicle`).
- Its union is acyclic, by #221's criterion (`mix_acyclic`). Each link is oriented towards its
  component's first conclusion (`mixPos`, `mix_oriented`), each star has at most one positive
  ray (`mix_atMostOnePositive`), and each step up lowers a rank (`mix_upAcyclic`). The finite
  checks are by `decide`, through a decoding of each ray's polarity, colour and position
  (`decode`).
- The first atom's star does not reach the third's (`mix_not_reach`).
- So, by the general theorems, `⊥^fin` holds in both readings, and neither `⊥^1` nor `⊥^R` holds
  in either (`mix_orthogonality`).

**A component with no conclusion** (#237's review). `nestedPars` is `⊢ (X ⅋ X⊥) ⅋ (Y ⅋ Y⊥)`:
the axioms `(0, 1)` and `(3, 4)`, the pars `2 = 0 ⅋ 1` and `5 = 3 ⅋ 4`, and the par `6 = 2 ⅋ 5`
(`nestedPars_facts`). The switching that keeps every left premise detaches `5`, with the par and
the axiom above it.
- Its correction graph is acyclic but not connected (`nestedPars_forest`,
  `nestedPars_not_connected`). By #234's Lemma 4.28, so is the union's dependency graph.
- The component through the conclusion's star has the entry `[p₆(X)]`, the star of the
  conclusions' roots. Some other component contains no conclusion's star, and its entry is the
  empty star: a switched par can detach a component with no conclusion. The two classes
  differ, and so do their entries (`nestedPars_detached`).
- So `⊥^fin` holds in both readings, and `⊥^1` in neither. The reading on sets uses the
  conclusion `6`: two components with no conclusion would both have the empty star.

Scope: the ray-injective reconstruction, under `hMGU` for entries.
-/

namespace TranscendentalSyntax.MLL.ProofStructureTestUnionExamples

open SourceStellar ProofStructure ProofStructureTestExecutionExamples TestMembershipExamples

theorem wellFormed : parAxiom.WellFormed = true := by decide

/-- The star `0` of the union, an occurrence. -/
def occ0 (b : Bool) : ((Φ b).disjointUnion Ψ).Occurrence := ⟨0, zero_isSome b⟩

/-- **The star `0` reaches every star of the union**: #225's `mem_component`. -/
theorem reach (b : Bool) :
    ∀ o' : ((Φ b).disjointUnion Ψ).Occurrence,
      ((Φ b).disjointUnion Ψ).LinkReach selectCT (occ0 b).val o'.val := fun o' =>
  ((U b).mem_component.mp (mem_component b (by unfold Occ; exact U_occ o'.property))).2.2

/-- **Unique partners, by the general theorem.** -/
theorem uniquePartners_general (b : Bool) : ((Φ b).disjointUnion Ψ).UniquePartners selectCT :=
  test_vehicle_uniquePartners wellFormed parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle

/-- **Equal links, by the general theorem.** -/
theorem equalLinked_general (b : Bool) : ((Φ b).disjointUnion Ψ).EqualLinked selectCT :=
  test_vehicle_equalLinked wellFormed parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle

/-- **One variable, by the general theorem.** -/
theorem oneVariable_general (b : Bool) : ((Φ b).disjointUnion Ψ).OneVariable :=
  test_vehicle_oneVariable parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle

/-- The structure's one conclusion is `2`, so the conclusions' roots are `[p₂(X)]`. -/
theorem conclusionRoots_eq : conclusionRoots parAxiom = [root] := rfl

private theorem get_root (k : Fin 1) : [root].get k = root := by
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = 0 := by omega
  rfl

/-- **The star of the conclusions' roots is #225's `[p₂(X)]`.** -/
theorem rootsStar_eq : rootsStar parAxiom = Quotient.mk _ ⟨1, fun _ => root⟩ := by
  unfold rootsStar
  rw [conclusionRoots_eq]
  exact congrArg (fun s : Star signature 1 =>
    Quotient.mk (RawStar.variantSetoid signature) (⟨1, s⟩ : RawStar signature)) (funext get_root)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **By the general theorem, the union's execution has exactly one entry, the star of the
conclusions' roots.** -/
theorem entries_general (b : Bool) :
    ∀ s, rayInjectiveExecutionEntries hMGU ((Φ b).disjointUnion Ψ) selectCT s ↔
      s = rootsStar parAxiom :=
  test_vehicle_entries_eq_rootsStar hMGU wellFormed parAxiom_cutFree (parAxiom_test b)
    parAxiom_vehicle (acyclic b) (occ0 b) (reach b)

/-- **The general theorem's entries are #225's**: one entry, `[p₂(X)]`. -/
theorem entries_agree (b : Bool) :
    (∀ s, rayInjectiveExecutionEntries hMGU ((Φ b).disjointUnion Ψ) selectCT s ↔
      s = rootsStar parAxiom) ∧
    rayInjectiveExecutionEntries hMGU (U b) selectCT = fun s =>
      s = Quotient.mk _ ⟨1, fun _ => root⟩ :=
  ⟨entries_general hMGU b, entries_eq hMGU b⟩

/-- **`Roots(U b)` by the general theorem is #225's.** -/
theorem roots_agree (b : Bool) :
    ((Φ b).disjointUnion Ψ).roots 9 = rootsStar parAxiom ∧ (U b).roots 9 = rootsStar parAxiom :=
  ⟨union_roots parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle (supportBelow b),
    (roots_eq b).trans rootsStar_eq.symm⟩

/-- **`Φ ⊥^R Ψ` counting classes, by the general theorem**: #225's `orthogonalRootsClasses`, now
without its census. -/
theorem orthogonalRootsClasses_general (b : Bool) : OrthogonalRootsClasses hMGU selectCT (Φ b) Ψ :=
  test_vehicle_orthogonalRootsClasses_of_connected hMGU wellFormed parAxiom_cutFree
    (parAxiom_test b) parAxiom_vehicle (acyclic b) (occ0 b) (reach b)

/-- **`Φ ⊥^1 Ψ` on sets of entries, by the general theorem.** -/
theorem orthogonalOne_general (b : Bool) : OrthogonalOne hMGU selectCT (Φ b) Ψ :=
  test_vehicle_orthogonalOne_of_connected hMGU wellFormed parAxiom_cutFree (parAxiom_test b)
    parAxiom_vehicle (acyclic b) (occ0 b) (reach b)

/-- **The behaviour of the vehicle contains the test and its execution**, for `⊥^fin` and `⊥^1`
in both readings, by the general theorem: #225's `parAxiom_test_mem`,
`parAxiom_test_mem_classes` and `parAxiom_execution_mem_classes` at once. -/
theorem mem_general (b : Bool) :
    ∀ O ∈ [OrthogonalFin hMGU selectCT, OrthogonalOne hMGU selectCT,
        OrthogonalFinClasses selectCT, OrthogonalOneClasses selectCT],
      PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ) (Φ b) ∧
        PreBehaviour.orthogonal O (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU (Φ b) selectCT) :=
  test_vehicle_mem_of_connected hMGU wellFormed parAxiom_cutFree (parAxiom_test b) parAxiom_vehicle
    (acyclic b) (occ0 b) (reach b)


/-! ## Two axioms side by side: a disconnected union -/

section Mix

/-- **Two axioms side by side**, `(0, 1)` and `(2, 3)`, with no other link: all four positions
are conclusions. Labelled `⊢ X⊥, X, Y⊥, Y`, it is the MIX of two axioms: its correction graph is
acyclic but has two components. -/
def mix : ProofStructure 4 where
  live := [0, 1, 2, 3]
  axioms := [(0, 1), (2, 3)]
  tensors := []
  pars := []
  cuts := []

theorem mix_wellFormed : mix.WellFormed = true := by decide

theorem mix_cutFree : mix.cuts = [] := rfl

/-- An address ray `±t.p_v(X)`: each atom is a conclusion, so its route is empty. -/
def tRay (b : Bool) (v : Fin 4) : Term signature := colouredWith .t b (located v (pathTerm []))

/-- The test's stars: the four atoms', then the four conclusions'. -/
def mixTestStars : List (RawStar signature) :=
  [binaryStar (tRay false 0) (colouredWith .c true (located (0 : Fin 4) gX)),
    binaryStar (tRay false 1) (colouredWith .c true (located (1 : Fin 4) gX)),
    binaryStar (tRay false 2) (colouredWith .c true (located (2 : Fin 4) gX)),
    binaryStar (tRay false 3) (colouredWith .c true (located (3 : Fin 4) gX)),
    conclusionTestStar (0 : Fin 4), conclusionTestStar (1 : Fin 4), conclusionTestStar (2 : Fin 4),
    conclusionTestStar (3 : Fin 4)]

/-- The vehicle's stars, one for each axiom. -/
def mixVehicleStars : List (RawStar signature) :=
  [binaryStar (tRay true 0) (tRay true 1), binaryStar (tRay true 2) (tRay true 3)]

/-- **The test of `mix`**, for its one, empty, switching. -/
theorem mix_test : mix.test? [] = some (RawConstellation.ofList mixTestStars) := rfl

/-- **The vehicle of `mix`.** -/
theorem mix_vehicle : mix.testVehicle? = some (RawConstellation.ofList mixVehicleStars) := rfl

/-- The union: the test's stars at `0, 2, …, 14`, the vehicle's at `1` and `3`. -/
abbrev mixU : RawConstellation signature :=
  (RawConstellation.ofList mixTestStars).disjointUnion (RawConstellation.ofList mixVehicleStars)

/-- A ray's polarity, colour and position symbol, read off its first two heads. -/
def decode : Term signature → Option (Bool × Nat × Nat)
  | .app (.colour pol f _) args =>
      if h : 0 < signature.arity f then
        match args ⟨0, h⟩ with
        | .app h' _ => some (pol, f, h'.underlying)
        | .var _ => none
      else none
  | _ => none

/-- The opposite polarity, colour and position. -/
def flipKey : Option (Bool × Nat × Nat) → Option (Bool × Nat × Nat) :=
  Option.map fun k => (!k.1, k.2.1, k.2.2)

theorem decode_coloured (b : Bool) (w : Fin 4) {t : Term signature} :
    decode (coloured b (located w t)) = some (b, 0, 6 + 2 * w.val) := rfl

theorem decode_t (b : Bool) (c : Fin 4) {t : Term signature} :
    decode (colouredWith .t b (located c t)) = some (b, 4, 6 + 2 * c.val) := rfl

/-- **Linked rays have opposite polarities of one colour at one position**, by
`ProofStructure.union_dual`: the colour is `c` or `t`, and the position one of the four. -/
theorem mix_dual {i j : Nat} (r : IndexedRay mixU i) (s : IndexedRay mixU j)
    (h : Dual selectCT r.value s.value) :
    ∃ (b : Bool) (f : Nat) (v : Fin 4), (f = 0 ∨ f = 4) ∧
      decode r.value = some (b, f, 6 + 2 * v.val) ∧
        decode s.value = some (!b, f, 6 + 2 * v.val) := by
  rcases union_dual mix_wellFormed mix_cutFree mix_test mix_vehicle r s h with
      ⟨b, w, hr, hs, -, -⟩ | ⟨b, v, c, π, -, hr, hs, -, -⟩
  · rw [hr, hs, decode_coloured, decode_coloured]
    exact ⟨b, 0, w, Or.inl rfl, rfl, rfl⟩
  · rw [hr, hs, decode_t, decode_t]
    exact ⟨b, 4, c, Or.inr rfl, rfl, rfl⟩

/-- The positive end of each link: towards the first conclusion of its component. -/
def posKeys : List (Option (Bool × Nat × Nat)) :=
  [some (true, 0, 6), some (false, 0, 8), some (true, 0, 10), some (false, 0, 12),
    some (true, 4, 6), some (false, 4, 8), some (true, 4, 10), some (false, 4, 12)]

/-- A ray is **positive** when its key is in `posKeys`. -/
def mixPos (r : Term signature) : Prop := decode r ∈ posKeys

instance (r : Term signature) : Decidable (mixPos r) := inferInstanceAs (Decidable (_ ∈ _))

/-- **The links are oriented**: of opposite keys, exactly one is positive. -/
theorem mix_oriented : mixU.Oriented selectCT mixPos := by
  intro i j r s h
  obtain ⟨b, f, v, hf, hr, hs⟩ := mix_dual r s h
  unfold mixPos
  rw [hr, hs]
  clear hr hs
  rcases hf with rfl | rfl <;> revert b v <;> decide

/-- Every star of the union has at most one positive ray. -/
def onePosOK (i : Nat) : Bool :=
  match mixU i with
  | some st => (List.finRange st.1).all fun k => (List.finRange st.1).all fun k' =>
      !(decide (mixPos (st.2 k)) && decide (mixPos (st.2 k'))) || decide (k = k')
  | none => true

theorem onePosOK_all : ∀ i < 22, onePosOK i = true := by decide +kernel

theorem mix_supportBelow : mixU.SupportBelow 22 := union_supportBelow

/-- **Each star has at most one positive ray.** -/
theorem mix_atMostOnePositive : mixU.AtMostOnePositive selectCT mixPos := by
  intro i r s _ _ hr hs
  have hi := mix_supportBelow i r.isSome
  have hok := onePosOK_all i hi
  obtain ⟨st, hst⟩ : ∃ st, mixU i = some st := Option.isSome_iff_exists.mp r.isSome
  obtain ⟨k, hk, hkr⟩ := r.value_of_found hst
  obtain ⟨k', hk', hks⟩ := s.value_of_found hst
  unfold onePosOK at hok
  rw [hst] at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at hok
  rw [hk] at hr
  rw [hk'] at hs
  rcases hok k k' with (h | h) | h
  · exact absurd hr h
  · exact absurd hs h
  · rw [← hkr, ← hks, h]

/-- The place of a star along its component's path, from its first conclusion's star. -/
def mixRank : Nat → Nat
  | 8 => 0 | 0 => 1 | 1 => 2 | 2 => 3 | 10 => 4
  | 12 => 0 | 4 => 1 | 3 => 2 | 6 => 3 | 14 => 4
  | _ => 0

/-- A step up from a positive ray lowers the rank. -/
def rankOK (i j : Nat) : Bool :=
  match mixU i, mixU j with
  | some st, some st' => (List.finRange st.1).all fun k => (List.finRange st'.1).all fun k' =>
      !decide (mixPos (st.2 k)) || decode (st'.2 k') != flipKey (decode (st.2 k)) ||
        decide (mixRank j < mixRank i)
  | _, _ => true

theorem rankOK_all : ∀ i < 22, ∀ j < 22, rankOK i j = true := by decide +kernel

/-- **The steps up never return**: each lowers the rank. -/
theorem mix_upAcyclic : mixU.UpAcyclic selectCT mixPos := by
  refine RawConstellation.upAcyclic_of_rank mixRank fun {x y k} hstep => ?_
  obtain ⟨r, s, hr, hd, -⟩ := hstep
  obtain ⟨b, f, v, -, hdr, hds⟩ := mix_dual r s hd
  have hflip : decode s.value = flipKey (decode r.value) := by rw [hdr, hds]; rfl
  have hx := mix_supportBelow x r.isSome
  have hy := mix_supportBelow y s.isSome
  have hok := rankOK_all x hx y hy
  obtain ⟨st, hst⟩ : ∃ st, mixU x = some st := Option.isSome_iff_exists.mp r.isSome
  obtain ⟨st', hst'⟩ : ∃ st', mixU y = some st' := Option.isSome_iff_exists.mp s.isSome
  obtain ⟨k, hk, -⟩ := r.value_of_found hst
  obtain ⟨k', hk', -⟩ := s.value_of_found hst'
  unfold rankOK at hok
  rw [hst, hst'] at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
  rw [hk] at hr
  rw [hk, hk'] at hflip
  rcases hok k k' with (h | h) | h
  · exact absurd hr h
  · exact absurd hflip h
  · exact h

/-- **The union of `mix`'s test and vehicle is acyclic**, by #221's criterion. -/
theorem mix_acyclic : DependencyAcyclic mixU selectCT :=
  RawConstellation.UniquePartners.dependencyAcyclic_of_oriented
    (test_vehicle_uniquePartners mix_wellFormed mix_cutFree mix_test mix_vehicle)
    mix_oriented mix_atMostOnePositive mix_upAcyclic

/-- The stars that the first atom's star reaches: its component. -/
def compA : List Nat := [0, 1, 2, 8, 10]

/-- Links from the component stay in it. -/
def closedOK (j k : Nat) : Bool :=
  match mixU j, mixU k with
  | some st, some st' => (List.finRange st.1).all fun r => (List.finRange st'.1).all fun s =>
      decode (st.2 r) == none || decode (st'.2 s) != flipKey (decode (st.2 r)) || compA.contains k
  | _, _ => true

theorem closedOK_all : ∀ j ∈ compA, ∀ k < 22, closedOK j k = true := by decide +kernel

/-- **The first atom's star does not reach the third's**: the stars it reaches stay in `compA`. -/
theorem mix_not_reach : ¬ mixU.LinkReach selectCT 0 4 := by
  have key : ∀ {j : Nat}, mixU.LinkReach selectCT 0 j → j ∈ compA := by
    intro j h
    induction h with
    | refl => decide
    | @tail j k _ hl ih =>
        obtain ⟨r, s, hd⟩ := hl
        obtain ⟨b, f, v, -, hdr, hds⟩ := mix_dual r s hd
        have hne : decode r.value ≠ none := by rw [hdr]; simp
        have hflip : decode s.value = flipKey (decode r.value) := by rw [hdr, hds]; rfl
        have hk := mix_supportBelow k s.isSome
        have hok := closedOK_all j ih k hk
        obtain ⟨st, hst⟩ : ∃ st, mixU j = some st := Option.isSome_iff_exists.mp r.isSome
        obtain ⟨st', hst'⟩ : ∃ st', mixU k = some st' := Option.isSome_iff_exists.mp s.isSome
        obtain ⟨a, ha, -⟩ := r.value_of_found hst
        obtain ⟨a', ha', -⟩ := s.value_of_found hst'
        unfold closedOK at hok
        rw [hst, hst'] at hok
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem] at hok
        rw [ha] at hne
        rw [ha, ha'] at hflip
        rcases hok a a' with (h | h) | h
        · exact absurd h hne
        · exact absurd hflip h
        · exact h
  intro h
  exact absurd (key h) (by decide)

/-- A star of the union, as an occurrence. -/
def mixOcc (i : Nat) (h : (mixU i).isSome) : mixU.Occurrence := ⟨i, h⟩

/-- **Cor 4.32's MIX side, from the dependency graph**: the union of `mix`'s test and vehicle is
acyclic with two components, so it has finitely many classes, `⊥^fin` in both readings, but not
one class, nor, with its conclusions, one entry: neither `⊥^1` nor `⊥^R`, in either reading. -/
theorem mix_orthogonality
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    OrthogonalFinClasses selectCT (RawConstellation.ofList mixTestStars)
        (RawConstellation.ofList mixVehicleStars) ∧
      OrthogonalFin hMGU selectCT (RawConstellation.ofList mixTestStars)
        (RawConstellation.ofList mixVehicleStars) ∧
      ¬ OrthogonalOneClasses selectCT (RawConstellation.ofList mixTestStars)
        (RawConstellation.ofList mixVehicleStars) ∧
      ¬ OrthogonalRootsClasses hMGU selectCT (RawConstellation.ofList mixTestStars)
        (RawConstellation.ofList mixVehicleStars) ∧
      ¬ OrthogonalOne hMGU selectCT (RawConstellation.ofList mixTestStars)
        (RawConstellation.ofList mixVehicleStars) ∧
      ¬ OrthogonalRoots hMGU selectCT (RawConstellation.ofList mixTestStars)
        (RawConstellation.ofList mixVehicleStars) := by
  have hsep : ¬ mixU.LinkReach selectCT (mixOcc 0 rfl).val (mixOcc 4 rfl).val := mix_not_reach
  obtain ⟨h1, h2⟩ := test_vehicle_not_orthogonalOneClasses_of_disconnected hMGU mix_wellFormed
    mix_cutFree mix_test mix_vehicle mix_acyclic hsep
  obtain ⟨h3, h4⟩ := test_vehicle_not_orthogonalOne_of_disconnected hMGU mix_wellFormed
    mix_cutFree mix_test mix_vehicle mix_acyclic hsep (by decide)
  exact ⟨test_vehicle_orthogonalFinClasses_of_acyclic mix_wellFormed mix_cutFree mix_test
      mix_vehicle mix_acyclic,
    test_vehicle_orthogonalFin_of_acyclic hMGU mix_wellFormed mix_cutFree mix_test mix_vehicle
      mix_acyclic, h1, h2, h3, h4⟩

end Mix

/-! ## A component that a switched par detaches -/

section Detached

/-- **`⊢ (X ⅋ X⊥) ⅋ (Y ⅋ Y⊥)`**: the axioms `(0, 1)` and `(3, 4)`, the pars `2 = 0 ⅋ 1` and
`5 = 3 ⅋ 4`, and the par `6 = 2 ⅋ 5` below them. -/
def nestedPars : ProofStructure 7 where
  live := [0, 1, 2, 3, 4, 5, 6]
  axioms := [(0, 1), (3, 4)]
  tensors := []
  pars := [⟨2, 0, 1⟩, ⟨5, 3, 4⟩, ⟨6, 2, 5⟩]
  cuts := []

/-- The labels `X`, `X⊥`, `X ⅋ X⊥`, `Y`, `Y⊥`, `Y ⅋ Y⊥` and `(X ⅋ X⊥) ⅋ (Y ⅋ Y⊥)`. -/
def nestedParsLabel (v : Fin 7) : Formula :=
  if v.val = 0 then .atom 0 else if v.val = 1 then .negAtom 0
  else if v.val = 2 then .par (.atom 0) (.negAtom 0) else if v.val = 3 then .atom 1
  else if v.val = 4 then .negAtom 1 else if v.val = 5 then .par (.atom 1) (.negAtom 1)
  else .par (.par (.atom 0) (.negAtom 0)) (.par (.atom 1) (.negAtom 1))

/-- **Well formed and typed, with the one conclusion `6`.** -/
theorem nestedPars_facts :
    nestedPars.WellFormed = true ∧ nestedPars.WellTyped nestedParsLabel = true ∧
      nestedPars.conclusions = [6] := by
  decide

/-- The switching that keeps every par's left premise: the par `6` keeps `2` and detaches `5`,
with the par `5` and the axiom `(3, 4)` above it. -/
def leftChoices : List Bool := [false, false, false]

/-- **Its correction graph is acyclic**, by the library's check. -/
theorem nestedPars_forest : (nestedPars.switching leftChoices).forest = true := by decide

/-- **But not connected**: `5` and what lies above it are cut off from `6`. -/
theorem nestedPars_not_connected : (nestedPars.switching leftChoices).connected = false := by
  decide

/-- A star with no ray is the empty star. -/
private theorem star_eq_empty {s : RawStar signature} (h : s.1 = 0) : s = ⟨0, Fin.elim0⟩ := by
  obtain ⟨c, f⟩ := s
  change c = 0 at h
  subst h
  congr
  funext k
  exact k.elim0

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A switched par detaches a component with no conclusion** (#237's review). For the switching
that keeps every left premise, the union of `nestedPars`'s test and vehicle is acyclic but not
connected, by #234's Lemma 4.28 and the checks above. Its component through the conclusion's
star has the star of the conclusions' roots, `[p₆(X)]`, as its entry
(`componentClass_entry_rootsStar`). Some other component contains no conclusion's star, so its
entry is the empty star (`componentClass_entry`). The two classes differ, and so do their
entries (`componentClass_entry_ne`, which needs the conclusion). So `⊥^fin` holds in both
readings, and `⊥^1` in neither. -/
theorem nestedPars_detached :
    ∃ R V : RawConstellation signature, nestedPars.test? leftChoices = some R ∧
      nestedPars.testVehicle? = some V ∧
      DependencyAcyclic (R.disjointUnion V) selectCT ∧
      ¬ (R.disjointUnion V).LinkConnected selectCT ∧
      (∃ d₁ d₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
        d₁ ≠ d₂ ∧ rayInjectiveExecution hMGU d₁ = rootsStar nestedPars ∧
          rayInjectiveExecution hMGU d₂ = Quotient.mk _ ⟨0, Fin.elim0⟩) ∧
      OrthogonalFinClasses selectCT R V ∧ OrthogonalFin hMGU selectCT R V ∧
      ¬ OrthogonalOneClasses selectCT R V ∧ ¬ OrthogonalOne hMGU selectCT R V := by
  obtain ⟨hwf, hty, hconc⟩ := nestedPars_facts
  have hcut : nestedPars.cuts = [] := rfl
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (test?_isSome hwf hty (choices := leftChoices) rfl)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  have hacyc : DependencyAcyclic (R.disjointUnion V) selectCT :=
    (dependencyAcyclic_iff_forest hwf hcut hR hV).mpr nestedPars_forest
  have hdisc : ¬ (R.disjointUnion V).LinkConnected selectCT := fun h => by
    have hc := (linkConnected_iff_connected hwf hcut hR hV).mp h
    rw [nestedPars_not_connected] at hc
    exact absurd hc (by decide)
  have hpair : ∃ o o' : (R.disjointUnion V).Occurrence,
      ¬ (R.disjointUnion V).LinkReach selectCT o.val o'.val :=
    Classical.byContradiction fun hno => hdisc fun i j hi hj =>
      Classical.byContradiction fun hr => hno ⟨⟨i, hi⟩, ⟨j, hj⟩, hr⟩
  obtain ⟨o, o', hsep⟩ := hpair
  have hcne : nestedPars.conclusions ≠ [] := by rw [hconc]; exact List.cons_ne_nil _ _
  have hfin := test_vehicle_orthogonalFinClasses_of_acyclic hwf hcut hR hV hacyc
  have hfin' := test_vehicle_orthogonalFin_of_acyclic hMGU hwf hcut hR hV hacyc
  have hone := (test_vehicle_not_orthogonalOneClasses_of_disconnected hMGU hwf hcut hR hV hacyc
    hsep).1
  have hone' := (test_vehicle_not_orthogonalOne_of_disconnected hMGU hwf hcut hR hV hacyc hsep
    hcne).1
  obtain ⟨-, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars nestedPars leftChoices atoms) := hRL
  subst hRL'
  obtain ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  have hup : (testUnion nestedPars leftChoices atoms V).UniquePartners selectCT :=
    test_vehicle_uniquePartners hwf hcut hR hV
  have hlink : (testUnion nestedPars leftChoices atoms V).RenamingLinked selectCT :=
    RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hR hV)
  have htree : ∀ o : (testUnion nestedPars leftChoices atoms V).Occurrence,
      (testUnion nestedPars leftChoices atoms V).TreeComponent selectCT N o.val :=
    test_vehicle_treeComponent hacyc N
  have h0 : 0 < nestedPars.conclusions.length := by rw [hconc]; decide
  let m₀ := conclusionOcc (choices := leftChoices) (atoms := atoms) (Ψ := V) hcut h0
  -- a star that the conclusion's star does not reach
  have hsep' : ∃ o'' : (testUnion nestedPars leftChoices atoms V).Occurrence,
      ¬ (testUnion nestedPars leftChoices atoms V).LinkReach selectCT m₀.val o''.val := by
    by_cases h₁ : (testUnion nestedPars leftChoices atoms V).LinkReach selectCT m₀.val o.val
    · by_cases h₂ : (testUnion nestedPars leftChoices atoms V).LinkReach selectCT m₀.val o'.val
      · exact absurd (h₁.symm.trans h₂) hsep
      · exact ⟨o', h₂⟩
    · exact ⟨o, h₁⟩
  obtain ⟨o'', ho''⟩ := hsep'
  refine ⟨_, V, hR, hV, hacyc, hdisc, ⟨(testUnion nestedPars leftChoices atoms V).componentClass
      hN hup hlink m₀, (testUnion nestedPars leftChoices atoms V).componentClass hN hup hlink o'',
      fun h => componentClass_entry_ne hMGU hwf hcut hR hatoms hV hN htree h0 ho''
        (congrArg (rayInjectiveExecution hMGU) h), ?_, ?_⟩, hfin, hfin', hone, hone'⟩
  · refine componentClass_entry_rootsStar hMGU hwf hcut hR hatoms hV hN m₀ fun i hi => ?_
    have hi0 : i = 0 := by
      rw [hconc] at hi
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst hi0
    exact (testUnion nestedPars leftChoices atoms V).self_mem_component hN m₀.property
  · obtain ⟨hentry, hfree, -⟩ := componentClass_entry hMGU hwf hcut hR hatoms hV hN o''
    rw [hentry]
    congr 1
    apply star_eq_empty
    refine Nat.eq_zero_of_not_pos fun hpos => ?_
    obtain ⟨i, hi, hmem, -⟩ := hfree ⟨0, hpos⟩
    have hi0 : i = 0 := by
      rw [hconc] at hi
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst hi0
    exact ho'' ((testUnion nestedPars leftChoices atoms V).mem_component.mp hmem).2.2.symm

end Detached

end TranscendentalSyntax.MLL.ProofStructureTestUnionExamples
