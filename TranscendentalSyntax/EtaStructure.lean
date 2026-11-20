import TranscendentalSyntax.LeafAdequacy
import TranscendentalSyntax.ProofStructureCoverage

/-!
# The η-expanded proof-structure of `⊢ A, A^⊥`, and its stable vehicle

The bridge that #305's and #306's reviews (section 2 of each) asked for in #58's C3 programme: a
well-typed proof-structure whose #294 stable vehicle is #305's recursively defined η-expanded
vehicle `ξ_A` (`etaVehicle`), for every formula `A`. A reconstruction (#58's evidence label 6):
the proof-structures are ES2022 Def 4.1's, with the library's typing (`ProofStructure.WellTyped`,
which reads Figure 24's axioms as atomic, so proofs as η-expanded), and the vehicle is #294's
stable reading (`ProofStructure.stableVehicle?`), one star `[+ℓ₁(X), +ℓ₂(X)]` for each axiom at
its ends' address sites. ES2022 states no η-expansion lemma; nothing here is an instance of a
printed result.

**The structure** (`etaStructure`, `etaLabel`). On `2·|A|` positions: those of `A`'s syntax tree
numbered in post-order from `0`, then the same tree, for `A^⊥`, from `|A|`. For each atom leaf at
the route `π` there is one axiom joining the leaf of `A` to the leaf of `A^⊥` at `π`, the positive
atom first (`EtaStructure.axiomOf`); each compound node of `A` gives a link of its connective, and
the node of `A^⊥` at the same route a link of the dual connective (`EtaStructure.links`). There
are no cuts. It is built by recursion on `A` (`EtaStructure.leaves`, `EtaStructure.links`), and
labelled by the subformula at each position, dualised on the side of `A^⊥`.

**Proved, for every formula `A`.**
- It is well formed (`EtaStructure.wellFormed`, Def 4.1's constraints) and well typed
  (`EtaStructure.wellTyped`), with the conclusions `A` and `A^⊥`, in this order
  (`EtaStructure.conclusions_eq`, `EtaStructure.conclusions_label`).
- The address (Def 4.9) of the leaf at the route `π` is `π` under the root of `A` for its position
  in `A`, and under the root of `A^⊥` for its position in `A^⊥` (`EtaStructure.address_left`,
  `EtaStructure.address_right`).
- Its stable vehicle exists and is the list of the leaves' link stars
  `[+s_{(0,π)}(X), +s_{(1,π)}(X)]`, the positive end first (`EtaStructure.stableVehicle_eq`), and
  that is a presentation of `ξ_A` (`EtaStructure.etaVehicle_presentationEquivalent`,
  `EtaStructure.stableVehicle_etaVehicle`): an equivalence of presentations
  (`RawConstellation.PresentationEquivalent`), not an equality. The two have the same stars, ray
  for ray; only the indices of the stars differ, as `ξ_A` interleaves the stars of a compound
  formula's premises (`RawConstellation.disjointUnion`) and the stable vehicle lists them. So the
  order of the two rays in a star already agrees: both put the positive atom's end first.
- **Semantic membership of the well-typed η-structure's stable vehicle**
  (`EtaStructure.stableVehicle_mem`): over a located
  basis of the linear base (#302's `LocatedBasis linearBase`) that realises every atomic axiom, the
  stable vehicle of `etaStructure A` lies in `⟦⊢ A, A^⊥⟧`. From #306's
  `LocatedBasis.etaVehicle_mem_of_root` and the bridge, since an indexed behaviour does not see
  presentations (`EtaStructure.carrier_congr`: its carrier is an orthogonal relative to `𝒰_L`, a
  pole whose base does not see them). This is not proof-net correctness: `WellTyped` checks labels,
  not switching cycles. Correctness (`CorrectMLL` and `CorrectMIX` of `etaStructure A`) is proved
  separately, independently of the semantics, in `EtaStructureCorrectness`. Nor is the structure
  shown to be Figure 24's translation of a sequent proof, so this is not a formalised inference
  rule, source Thm 6.7, or a refutation of #304's cross-atom acceptance. It is conditional on every
  atomic axiom and on #302's basis axioms.

**Scope.** The corollary is in #292's linear base (finite support, at most one partner for each
ray, finitely many correct saturated classes; the counting-classes reading), at the stable sites,
on the library's ray-injective reconstruction, which ES2022 Def 2.16 does not ask for, and under
#302's basis axioms, a strong uniformity assumption. Atom matching is the typing layer's, as #58's
decision has it: `etaStructure A` is typed because its axioms join `Xᵢ` to `Xᵢ^⊥`, and the
semantics does not check it (#304, and `LocatedBasis.etaVehicle_mem_mismatched_of_root`). The
structure is the η-expansion of one axiom, built here; that it is the translation of a sequent
proof (Figure 24) is not stated.

**Not claimed here.** Correctness of `etaStructure A` (the Danos–Regnier criterion, proved in
`EtaStructureCorrectness`; the switching tests of `LocatedSwitchingTests`, not treated), cut, Thm 6.7 in full, the normalising bases, and typed
completeness. The structure is one presentation: other numberings of its positions, or orders of
its links, are not treated.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

namespace EtaStructure

/-! ## The layout -/

/-- A formula has at least one position. -/
theorem size_pos : ∀ A : Formula, 0 < A.size
  | .atom _ => Nat.one_pos
  | .negAtom _ => Nat.one_pos
  | .tensor _ _ => Nat.succ_pos _
  | .par _ _ => Nat.succ_pos _

/-- A leaf one step lower: its route behind the branch `b`. -/
def under (b : Branch) (x : Nat × List Branch × Bool) : Nat × List Branch × Bool :=
  (x.1, b :: x.2.1, x.2.2)

/-- **The atom leaves** of `B`, its positions numbered in post-order from `o`: each leaf's
position, its route from `B`'s root, and whether its atom is positive. -/
def leaves : Formula → Nat → List (Nat × List Branch × Bool)
  | .atom _, o => [(o, [], true)]
  | .negAtom _, o => [(o, [], false)]
  | .tensor a b, o => (leaves a o).map (under .left) ++ (leaves b (o + a.size)).map (under .right)
  | .par a b, o => (leaves a o).map (under .left) ++ (leaves b (o + a.size)).map (under .right)

/-- The link of a compound node `a ∘ b` at `o`, on the side shifted by `s`: whether it is a
tensor, its conclusion, and its two premises, the roots of `a` and `b`. -/
def node (s : Nat) (t : Bool) (a b : Formula) (o : Nat) : Bool × Nat × Nat × Nat :=
  (t, s + o + a.size + b.size, s + o + a.size - 1, s + o + a.size + b.size - 1)

/-- **The tensor and par links** of `B` at `o`, on the side shifted by `s`; `f` exchanges the two
connectives (the side of `B^⊥`). -/
def links (s : Nat) (f : Bool) : Formula → Nat → List (Bool × Nat × Nat × Nat)
  | .atom _, _ => []
  | .negAtom _, _ => []
  | .tensor a b, o => links s f a o ++ links s f b (o + a.size) ++ [node s (!f) a b o]
  | .par a b, o => links s f a o ++ links s f b (o + a.size) ++ [node s f a b o]

/-- The subformula of `B` at the position `k`, numbered in post-order. -/
def subAt : Formula → Nat → Formula
  | .tensor a b, k =>
      if k < a.size then subAt a k else if k < a.size + b.size then subAt b (k - a.size)
      else .tensor a b
  | .par a b, k =>
      if k < a.size then subAt a k else if k < a.size + b.size then subAt b (k - a.size)
      else .par a b
  | B, _ => B

/-- `1` on the `m` numbers from `a`, `0` elsewhere. -/
def ind (a m v : Nat) : Nat := if a ≤ v ∧ v < a + m then 1 else 0

theorem ind_split (a m m' v : Nat) :
    ind a (m + m' + 1) v = ind a m v + ind (a + m) m' v + if a + m + m' = v then 1 else 0 := by
  unfold ind
  split <;> split <;> split <;> split <;> omega

theorem ind_one (a v : Nat) : ind a 1 v = if a = v then 1 else 0 := by
  unfold ind
  split <;> split <;> omega

theorem count_singleton (u v : Nat) : [u].count v = if u = v then 1 else 0 := by
  by_cases h : u = v <;> simp [h]

/-! ## Bounds -/

/-- A leaf of `B` at `o` lies in `B`'s positions, and its route is shorter than `B`. -/
theorem leaves_bounds : ∀ (B : Formula) (o : Nat), ∀ x ∈ leaves B o,
    o ≤ x.1 ∧ x.1 < o + B.size ∧ x.2.1.length < B.size
  | .atom _, o, x, hx => by simp [leaves] at hx; subst hx; simp [Formula.size]
  | .negAtom _, o, x, hx => by simp [leaves] at hx; subst hx; simp [Formula.size]
  | .tensor a b, o, x, hx | .par a b, o, x, hx => by
      simp only [leaves, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have := leaves_bounds a o y hy
        simp only [under, List.length_cons, Formula.size]
        omega
      · have := leaves_bounds b _ y hy
        simp only [under, List.length_cons, Formula.size]
        omega

/-- The links of `B` at `o` join positions of `B` on their side. -/
theorem links_bounds (s : Nat) (f : Bool) : ∀ (B : Formula) (o : Nat), ∀ l ∈ links s f B o,
    s + o ≤ l.2.1 ∧ l.2.1 < s + o + B.size ∧ s + o ≤ l.2.2.1 ∧ l.2.2.1 < s + o + B.size ∧
      s + o ≤ l.2.2.2 ∧ l.2.2.2 < s + o + B.size
  | .atom _, o, l, hl => by simp [links] at hl
  | .negAtom _, o, l, hl => by simp [links] at hl
  | .tensor a b, o, l, hl | .par a b, o, l, hl => by
      have ha := size_pos a
      have hb := size_pos b
      simp only [links, List.mem_append, List.mem_singleton] at hl
      rcases hl with (hl | hl) | rfl
      · have := links_bounds s f a o l hl
        simp only [Formula.size]
        omega
      · have := links_bounds s f b _ l hl
        simp only [Formula.size]
        omega
      · simp only [node, Formula.size]
        omega

/-! ## Counting -/

/-- **Each position of a side is the target of exactly one link**: a leaf of one axiom end, a
compound node of one tensor or par link. -/
theorem count_targets (s : Nat) (f : Bool) (v : Nat) : ∀ (B : Formula) (o : Nat),
    ((leaves B o).map (fun x => s + x.1)).count v + ((links s f B o).map (·.2.1)).count v =
      ind (s + o) B.size v
  | .atom _, o | .negAtom _, o => by
      simp only [leaves, links, List.map_cons, List.map_nil, List.count_nil, Nat.add_zero,
        count_singleton]
      exact (ind_one (s + o) v).symm
  | .tensor a b, o | .par a b, o => by
      have ha := count_targets s f v a o
      have hb := count_targets s f v b (o + a.size)
      simp only [leaves, links, List.map_append, List.map_map, List.count_append,
        List.map_cons, List.map_nil, count_singleton, Formula.size, node] at ha hb ⊢
      have e : ∀ c : Branch, (fun x : Nat × List Branch × Bool => s + x.1) ∘ under c =
          fun x => s + x.1 := fun _ => rfl
      rw [e, e, ind_split, show s + o + a.size = s + (o + a.size) by omega, ← ha, ← hb]
      omega

/-- **Each position of a side but its root is the premise of exactly one link.** -/
theorem count_premises (s : Nat) (f : Bool) (v : Nat) : ∀ (B : Formula) (o : Nat),
    ((links s f B o).flatMap fun l => [l.2.2.1, l.2.2.2]).count v = ind (s + o) (B.size - 1) v
  | .atom _, o | .negAtom _, o => by simp [links, ind, Formula.size]
  | .tensor a b, o | .par a b, o => by
      have ha := count_premises s f v a o
      have hb := count_premises s f v b (o + a.size)
      have hsa := size_pos a
      have hsb := size_pos b
      simp only [links, List.flatMap_append, List.count_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, node, List.count_cons, List.count_nil,
        Formula.size] at ha hb ⊢
      rw [ha, hb]
      unfold ind
      simp only [beq_iff_eq]
      split <;> split <;> split <;> split <;> split <;> omega


/-! ## Subformulas -/

/-- The root of `B` is its last position in post-order. -/
theorem subAt_last : ∀ B : Formula, subAt B (B.size - 1) = B
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp [subAt, Formula.size, show ¬ a.size + b.size < a.size by omega]
  | .par a b => by simp [subAt, Formula.size, show ¬ a.size + b.size < a.size by omega]

/-- `B` on the side of `A` (`false`) or of `A^⊥` (`true`). -/
def orient : Bool → Formula → Formula
  | false, B => B
  | true, B => B.dual

/-- The connective of a link: tensor or par. -/
def connective : Bool → Formula → Formula → Formula
  | true, a, b => .tensor a b
  | false, a, b => .par a b

/-- **The links are typed** by a labelling that agrees with `B` at `o`, on its side. -/
theorem links_typed (s : Nat) (f : Bool) (lab : Nat → Formula) : ∀ (B : Formula) (o : Nat),
    (∀ k < B.size, lab (s + o + k) = orient f (subAt B k)) →
      ∀ l ∈ links s f B o, lab l.2.1 = connective l.1 (lab l.2.2.1) (lab l.2.2.2)
  | .atom _, _, _, l, hl => by simp [links] at hl
  | .negAtom _, _, _, l, hl => by simp [links] at hl
  | .tensor a b, o, h, l, hl | .par a b, o, h, l, hl => by
      have hsa := size_pos a
      have hsb := size_pos b
      have h' := h
      simp only [Formula.size] at h'
      have ha : ∀ k < a.size, lab (s + o + k) = orient f (subAt a k) := fun k hk => by
        rw [h' k (by omega)]
        simp [subAt, hk]
      have hb : ∀ k < b.size, lab (s + (o + a.size) + k) = orient f (subAt b k) := fun k hk => by
        rw [show s + (o + a.size) + k = s + o + (a.size + k) by omega, h' _ (by omega)]
        simp [subAt, show ¬ a.size + k < a.size by omega, show a.size + k < a.size + b.size by omega]
      simp only [links, List.mem_append, List.mem_singleton] at hl
      rcases hl with (hl | hl) | rfl
      · exact links_typed s f lab a o ha l hl
      · exact links_typed s f lab b _ hb l hl
      · have e₁ := h' (a.size + b.size) (by omega)
        rw [← Nat.add_assoc] at e₁
        have e₂ : lab (s + o + a.size - 1) = orient f a := by
          rw [show s + o + a.size - 1 = s + o + (a.size - 1) by omega, ha _ (by omega),
            subAt_last]
        have e₃ : lab (s + o + a.size + b.size - 1) = orient f b := by
          rw [show s + o + a.size + b.size - 1 = s + (o + a.size) + (b.size - 1) by omega,
            hb _ (by omega), subAt_last]
        simp only [node, e₁, e₂, e₃, subAt, Nat.lt_irrefl, ite_false,
          show ¬ a.size + b.size < a.size by omega]
        cases f <;> rfl

/-- **The leaves are atoms**, positive or negative as recorded. -/
theorem leaves_typed (lab : Nat → Formula) : ∀ (B : Formula) (o : Nat),
    (∀ k < B.size, lab (o + k) = subAt B k) → ∀ x ∈ leaves B o,
      ∃ i, (x.2.2 = true ∧ lab x.1 = .atom i) ∨ (x.2.2 = false ∧ lab x.1 = .negAtom i)
  | .atom i, o, h, x, hx => by
      simp only [leaves, List.mem_singleton] at hx
      subst hx
      exact ⟨i, .inl ⟨rfl, h 0 Nat.one_pos⟩⟩
  | .negAtom i, o, h, x, hx => by
      simp only [leaves, List.mem_singleton] at hx
      subst hx
      exact ⟨i, .inr ⟨rfl, h 0 Nat.one_pos⟩⟩
  | .tensor a b, o, h, x, hx | .par a b, o, h, x, hx => by
      have h' := h
      simp only [Formula.size] at h'
      have ha : ∀ k < a.size, lab (o + k) = subAt a k := fun k hk => by
        rw [h' k (by omega)]
        simp [subAt, hk]
      have hb : ∀ k < b.size, lab (o + a.size + k) = subAt b k := fun k hk => by
        rw [show o + a.size + k = o + (a.size + k) by omega, h' _ (by omega)]
        simp [subAt, show ¬ a.size + k < a.size by omega, show a.size + k < a.size + b.size by omega]
      simp only [leaves, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact leaves_typed lab a o ha y hy
      · exact leaves_typed lab b _ hb y hy


/-! ## The structure -/

variable (A : Formula)

/-- The position `k` of the structure of `⊢ A, A^⊥`, on `2·|A|` positions. -/
def pos (k : Nat) : Fin (2 * A.size) :=
  ⟨k % (2 * A.size), Nat.mod_lt _ (by have := size_pos A; omega)⟩

/-- The axiom of a leaf of `A`: its position and that of the same leaf of `A^⊥`, the positive
atom first. -/
def axiomOf (x : Nat × List Branch × Bool) : Edge (2 * A.size) :=
  if x.2.2 then (pos A x.1, pos A (A.size + x.1)) else (pos A (A.size + x.1), pos A x.1)

/-- A link as a tensor or par link of the structure. -/
def toLink (l : Bool × Nat × Nat × Nat) : BinaryLink (2 * A.size) :=
  ⟨pos A l.2.1, pos A l.2.2.1, pos A l.2.2.2⟩

/-- The tensor and par links of both sides: `A`'s at `0`, and `A^⊥`'s at `|A|`. -/
def allLinks : List (Bool × Nat × Nat × Nat) := links 0 false A 0 ++ links A.size true A 0

end EtaStructure

open EtaStructure in
/-- **The η-expanded proof-structure of `⊢ A, A^⊥`.** -/
def etaStructure (A : Formula) : ProofStructure (2 * A.size) where
  live := (List.range (2 * A.size)).map (pos A)
  axioms := (leaves A 0).map (axiomOf A)
  tensors := ((allLinks A).filter (·.1)).map (toLink A)
  pars := ((allLinks A).filter (fun l => !l.1)).map (toLink A)
  cuts := []

open EtaStructure in
/-- **Its typing** (`ProofStructure.WellTyped`'s labels): the positions of `A`, then those of `A^⊥`, labelled by their subformulas. -/
def etaLabel (A : Formula) (v : Fin (2 * A.size)) : Formula :=
  if v.val < A.size then subAt A v.val else (subAt A (v.val - A.size)).dual

namespace EtaStructure

variable {A}

/-- A position below `2·|A|` is itself. -/
theorem pos_val {k : Nat} (h : k < 2 * A.size) : (pos A k).val = k := Nat.mod_eq_of_lt h

theorem pos_eq_iff {k : Nat} {v : Fin (2 * A.size)} (h : k < 2 * A.size) :
    pos A k = v ↔ k = v.val :=
  ⟨fun e => by rw [← e, pos_val h], fun e => Fin.ext (by rw [pos_val h, e])⟩

theorem pos_of_val (v : Fin (2 * A.size)) : pos A v.val = v := (pos_eq_iff v.isLt).mpr rfl

theorem allLinks_bounds : ∀ l ∈ allLinks A,
    l.2.1 < 2 * A.size ∧ l.2.2.1 < 2 * A.size ∧ l.2.2.2 < 2 * A.size := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · have := links_bounds 0 false A 0 l hl
    omega
  · have := links_bounds A.size true A 0 l hl
    omega

theorem tensors_eq : (etaStructure A).tensors = ((allLinks A).filter (·.1)).map (toLink A) := rfl

theorem pars_eq :
    (etaStructure A).pars = ((allLinks A).filter fun l => !l.1).map (toLink A) := rfl

/-- Every position is live. -/
theorem mem_live (v : Fin (2 * A.size)) : v ∈ (etaStructure A).live :=
  List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, pos_of_val v⟩

/-! ## Counting at a position -/

/-- The axioms' ends at `v`, counted leaf by leaf. -/
theorem sum_endCount (v : Fin (2 * A.size)) : ∀ L : List (Nat × List Branch × Bool),
    (∀ x ∈ L, x.1 < A.size) →
      ((L.map (axiomOf A)).map (ProofStructure.endCount v)).sum =
        (L.map fun x => 0 + x.1).count v.val + (L.map fun x => A.size + x.1).count v.val
  | [], _ => rfl
  | x :: L, h => by
      have hx := h x List.mem_cons_self
      have ih := sum_endCount v L fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq, Nat.zero_add]
      have e : ProofStructure.endCount v (axiomOf A x) =
          (if x.1 = v.val then 1 else 0) + (if A.size + x.1 = v.val then 1 else 0) := by
        unfold axiomOf ProofStructure.endCount
        have h₁ := pos_eq_iff (A := A) (v := v) (show x.1 < 2 * A.size by omega)
        have h₂ := pos_eq_iff (A := A) (v := v) (show A.size + x.1 < 2 * A.size by omega)
        cases x.2.2
        · simp only [Bool.false_eq_true, ite_false, h₁, h₂]
          omega
        · simp only [ite_true, h₁, h₂]
      rw [e]
      omega

/-- The links concluding at `v`, tensors and pars together. -/
theorem sum_principalCount (v : Fin (2 * A.size)) : ∀ L : List (Bool × Nat × Nat × Nat),
    (∀ l ∈ L, l.2.1 < 2 * A.size) →
      (((L.filter (·.1)).map (toLink A)).map (ProofStructure.principalCount v)).sum +
          (((L.filter fun l => !l.1).map (toLink A)).map (ProofStructure.principalCount v)).sum =
        (L.map (·.2.1)).count v.val
  | [], _ => rfl
  | l :: L, h => by
      have hl := h l List.mem_cons_self
      have ih := sum_principalCount v L fun y hy => h y (List.mem_cons_of_mem l hy)
      have e : ProofStructure.principalCount v (toLink A l) = if l.2.1 = v.val then 1 else 0 := by
        simp only [ProofStructure.principalCount, toLink, pos_eq_iff hl]
      cases hb : l.1 <;>
        simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, List.map_cons, List.sum_cons, List.count_cons, List.map_map,
          beq_iff_eq, e] at ih ⊢ <;> omega

/-- The links with a premise at `v`, tensors and pars together. -/
theorem sum_premiseCount (v : Fin (2 * A.size)) : ∀ L : List (Bool × Nat × Nat × Nat),
    (∀ l ∈ L, l.2.2.1 < 2 * A.size ∧ l.2.2.2 < 2 * A.size) →
      ((((L.filter (·.1)).map (toLink A)) ++ ((L.filter fun l => !l.1).map (toLink A))).map
          (ProofStructure.premiseCount v)).sum =
        (L.flatMap fun l => [l.2.2.1, l.2.2.2]).count v.val
  | [], _ => rfl
  | l :: L, h => by
      have hl := h l List.mem_cons_self
      have ih := sum_premiseCount v L fun y hy => h y (List.mem_cons_of_mem l hy)
      have e : ProofStructure.premiseCount v (toLink A l) =
          (if l.2.2.1 = v.val then 1 else 0) + (if l.2.2.2 = v.val then 1 else 0) := by
        simp only [ProofStructure.premiseCount, toLink, pos_eq_iff hl.1, pos_eq_iff hl.2]
      simp only [List.map_append, List.sum_append] at ih ⊢
      cases hb : l.1 <;>
        simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append,
          List.count_cons, List.count_nil, beq_iff_eq, e] at ih ⊢ <;> omega

theorem leaves_lt : ∀ x ∈ leaves A 0, x.1 < A.size := fun x hx => by
  have := leaves_bounds A 0 x hx
  omega

/-- **Every position is the target of exactly one link.** -/
theorem introCount_eq (v : Fin (2 * A.size)) : (etaStructure A).introCount v = 1 := by
  rw [ProofStructure.introCount_eq_sum]
  show ((((leaves A 0).map (axiomOf A)).map _).sum + _ + _ = 1)
  rw [sum_endCount v _ leaves_lt, Nat.add_assoc, tensors_eq, pars_eq,
    sum_principalCount v _ fun l hl => (allLinks_bounds l hl).1]
  have h₁ := count_targets 0 false v.val A 0
  have h₂ := count_targets A.size true v.val A 0
  simp only [allLinks, List.map_append, List.count_append, Nat.add_zero] at h₁ h₂ ⊢
  have := v.isLt
  unfold ind at h₁ h₂
  split at h₁ <;> split at h₂ <;> omega

/-- **Every position is the premise of at most one link, and the two roots of none.** -/
theorem useCount_eq (v : Fin (2 * A.size)) :
    (etaStructure A).useCount v = ind 0 (A.size - 1) v.val + ind A.size (A.size - 1) v.val := by
  rw [ProofStructure.useCount_eq_sum]
  show (((((allLinks A).filter (·.1)).map (toLink A)) ++
    (((allLinks A).filter fun l => !l.1).map (toLink A))).map _).sum + ([].map _).sum = _
  rw [sum_premiseCount v _ fun l hl => (allLinks_bounds l hl).2]
  have h₁ := count_premises 0 false v.val A 0
  have h₂ := count_premises A.size true v.val A 0
  simp only [allLinks, List.flatMap_append, List.count_append, Nat.add_zero, List.map_nil,
    List.sum_nil] at h₁ h₂ ⊢
  omega

/-- **It is well formed** (ES2022 Def 4.1). -/
theorem wellFormed : (etaStructure A).WellFormed = true := by
  refine (ProofStructure.wellFormed_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {x y} hx hy hne e => hne ?_)
    have := congrArg Fin.val e
    rwa [pos_val (List.mem_range.mp hx), pos_val (List.mem_range.mp hy)] at this
  · exact fun _ _ => ⟨mem_live _, mem_live _⟩
  · exact fun _ _ => ⟨mem_live _, mem_live _, mem_live _⟩
  · intro e h
    simp [etaStructure] at h
  · intro v _
    refine ⟨introCount_eq v, ?_⟩
    rw [useCount_eq]
    unfold ind
    have := v.isLt
    split <;> split <;> omega


/-! ## The typing -/

/-- A position of `A` is labelled by its subformula. -/
theorem etaLabel_left {k : Nat} (hk : k < A.size) : etaLabel A (pos A k) = subAt A k := by
  simp [etaLabel, pos_val (A := A) (show k < 2 * A.size by omega), hk]

/-- A position of `A^⊥` is labelled by the dual of the subformula of `A` there. -/
theorem etaLabel_right {k : Nat} (hk : k < A.size) :
    etaLabel A (pos A (A.size + k)) = (subAt A k).dual := by
  simp [etaLabel, pos_val (A := A) (show A.size + k < 2 * A.size by omega),
    show ¬ A.size + k < A.size by omega]

/-- Each link carries the connective of its premises' labels. -/
theorem allLinks_typed : ∀ l ∈ allLinks A, etaLabel A (pos A l.2.1) =
    connective l.1 (etaLabel A (pos A l.2.2.1)) (etaLabel A (pos A l.2.2.2)) := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact links_typed 0 false (fun k => etaLabel A (pos A k)) A 0
      (fun k hk => by simp only [Nat.zero_add, orient]; exact etaLabel_left hk) l hl
  · exact links_typed A.size true (fun k => etaLabel A (pos A k)) A 0
      (fun k hk => by simp only [Nat.add_zero, orient]; exact etaLabel_right hk) l hl

/-- **It is well typed** (`ProofStructure.WellTyped`): each axiom joins an atom to its negation,
and each link carries its connective. -/
theorem wellTyped : (etaStructure A).WellTyped (etaLabel A) = true := by
  unfold ProofStructure.WellTyped
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun e h => by simp [etaStructure] at h⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have hb := leaves_bounds A 0 x hx
    obtain ⟨i, h⟩ := leaves_typed (subAt A) A 0 (fun k _ => by rw [Nat.zero_add]) x hx
    rcases h with ⟨hp, hl⟩ | ⟨hp, hl⟩ <;>
      simp [axiomOf, hp, etaLabel_left (A := A) (show x.1 < A.size by omega),
        etaLabel_right (A := A) (show x.1 < A.size by omega), hl, Formula.dual,
        Formula.IsAtomic]
  · intro l hl
    rw [tensors_eq] at hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨hl'', ht⟩ := List.mem_filter.mp hl'
    have := allLinks_typed l' hl''
    simp only [toLink, this, ht, connective, beq_self_eq_true]
  · intro l hl
    rw [pars_eq] at hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨hl'', ht⟩ := List.mem_filter.mp hl'
    have := allLinks_typed l' hl''
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ht
    simp only [toLink, this, ht, connective, beq_self_eq_true]

/-! ## The conclusions -/

/-- The roots of `A` and of `A^⊥` are the positions that are the premise of no link. -/
theorem useCount_pos_eq {k : Nat} (hk : k < 2 * A.size) :
    (etaStructure A).useCount (pos A k) = 0 ↔ k = A.size - 1 ∨ k = A.size + A.size - 1 := by
  rw [useCount_eq, pos_val hk]
  unfold ind
  split <;> split <;> omega

/-- **Its conclusions are the roots of `A` and of `A^⊥`**, in this order. -/
theorem conclusions_eq :
    (etaStructure A).conclusions = [pos A (A.size - 1), pos A (A.size + A.size - 1)] := by
  have hN := size_pos A
  unfold ProofStructure.conclusions
  show ((List.range (2 * A.size)).map (pos A)).filter _ = _
  rw [List.filter_map]
  show _ = [A.size - 1, A.size + A.size - 1].map (pos A)
  congr 1
  have hq : ∀ k < 2 * A.size, (((fun v => (etaStructure A).useCount v == 0) ∘ pos A) k = true ↔
      k = A.size - 1 ∨ k = A.size + A.size - 1) := fun k hk => by
    rw [Function.comp_apply, beq_iff_eq]
    exact useCount_pos_eq hk
  have hnil : ∀ (L : List Nat), (∀ k ∈ L, k < 2 * A.size ∧ k ≠ A.size - 1 ∧
      k ≠ A.size + A.size - 1) →
      L.filter ((fun v => (etaStructure A).useCount v == 0) ∘ pos A) = [] := fun L hL =>
    List.filter_eq_nil_iff.mpr fun k hk h => by
      have := hL k hk
      rcases (hq k this.1).mp h with h | h <;> omega
  have hr : List.range (2 * A.size) = (List.range (A.size - 1) ++ [A.size - 1]) ++
      (List.range (A.size - 1) ++ [A.size - 1]).map (fun x => (A.size - 1 + 1) + x) := by
    rw [show 2 * A.size = (A.size - 1 + 1) + (A.size - 1 + 1) by omega, List.range_add,
      List.range_succ]
  rw [hr, List.map_append, List.filter_append, List.filter_append, List.filter_append,
    hnil (List.range _) (fun k hk => by have := List.mem_range.mp hk; omega),
    hnil (List.map _ (List.range _)) (fun k hk => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
      have := List.mem_range.mp hj
      omega)]
  simp only [List.nil_append, List.map_cons, List.map_nil]
  rw [List.filter_cons_of_pos ((hq _ (by omega)).mpr (.inl rfl)), List.filter_nil,
    List.filter_cons_of_pos ((hq _ (by omega)).mpr (.inr (by omega))), List.filter_nil,
    show A.size - 1 + 1 + (A.size - 1) = A.size + A.size - 1 by omega]
  rfl

/-- **Its conclusions are labelled `A` and `A^⊥`.** -/
theorem conclusions_label : (etaStructure A).conclusions.map (etaLabel A) = [A, A.dual] := by
  have hN := size_pos A
  rw [conclusions_eq, show A.size + A.size - 1 = A.size + (A.size - 1) by omega]
  simp only [List.map_cons, List.map_nil, etaLabel_left (A := A) (show A.size - 1 < A.size by omega),
    etaLabel_right (A := A) (show A.size - 1 < A.size by omega), subAt_last]

/-! ## The addresses -/

/-- Each link of either side is a tensor or a par link of the structure. -/
theorem toLink_mem {l : Bool × Nat × Nat × Nat} (hl : l ∈ allLinks A) :
    toLink A l ∈ (etaStructure A).tensors ++ (etaStructure A).pars := by
  rw [tensors_eq, pars_eq]
  cases ht : l.1
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp [ht]⟩))
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, ht⟩))

/-- One step of the climb (`ProofStructure.climb`), through a parent. -/
theorem climb_step {v w : Fin (2 * A.size)} {b : Branch}
    (h : (etaStructure A).parent? v = some (w, b)) (m : Nat) (path : List Branch) :
    (etaStructure A).climb (m + 1) v path = (etaStructure A).climb m w (b :: path) := by
  simp [ProofStructure.climb, h]

/-- The climb stops at a position with no parent. -/
theorem climb_root {v : Fin (2 * A.size)} (h : (etaStructure A).parent? v = none) (m : Nat)
    (path : List Branch) : (etaStructure A).climb m v path = some (v, path) := by
  cases m <;> simp [ProofStructure.climb, h]

/-- A position that is the premise of no link has no parent. -/
theorem parent?_root {v : Fin (2 * A.size)} (h : (etaStructure A).useCount v = 0) :
    (etaStructure A).parent? v = none := by
  cases hp : (etaStructure A).parent? v with
  | none => rfl
  | some wb =>
      obtain ⟨w, b⟩ := wb
      obtain ⟨l, hl, -, hb⟩ := ProofStructure.parent?_eq_some hp
      have h1 := ProofStructure.premiseCount_pos (v := v) (l := l)
        (by cases b <;> simp only [BinaryLink.premise] at hb <;> simp [hb])
      have h2 := le_sum_map_of_mem (ProofStructure.premiseCount v) hl
      rw [ProofStructure.useCount_eq_sum] at h
      omega

/-- **The climb from a leaf of a side reaches its root along the leaf's route.** -/
theorem climb_leaf (s : Nat) (f : Bool) : ∀ (B : Formula) (o : Nat),
    (∀ l ∈ links s f B o, toLink A l ∈ (etaStructure A).tensors ++ (etaStructure A).pars) →
      ∀ x ∈ leaves B o, ∀ fuel path, x.2.1.length ≤ fuel →
        (etaStructure A).climb fuel (pos A (s + x.1)) path =
          (etaStructure A).climb (fuel - x.2.1.length) (pos A (s + o + B.size - 1))
            (x.2.1 ++ path)
  | .atom _, o, _, x, hx, fuel, path, _ | .negAtom _, o, _, x, hx, fuel, path, _ => by
      simp only [leaves, List.mem_singleton] at hx
      subst hx
      simp [Formula.size]
  | .tensor a b, o, hL, x, hx, fuel, path, hf | .par a b, o, hL, x, hx, fuel, path, hf => by
      have hsa := size_pos a
      have hsb := size_pos b
      have hLa : ∀ l ∈ links s f a o, toLink A l ∈ (etaStructure A).tensors ++
          (etaStructure A).pars := fun l hl => hL l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ hl))
      have hLb : ∀ l ∈ links s f b (o + a.size), toLink A l ∈ (etaStructure A).tensors ++
          (etaStructure A).pars := fun l hl => hL l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ hl))
      have hn := hL _ (by unfold links; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hpleft := ProofStructure.parent?_premise wellFormed hn .left
      have hpright := ProofStructure.parent?_premise wellFormed hn .right
      simp only [node, toLink, BinaryLink.premise] at hpleft hpright
      simp only [leaves, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · simp only [under, List.length_cons] at hf ⊢
        rw [climb_leaf s f a o hLa y hy fuel path (by omega),
          show fuel - y.2.1.length = (fuel - (y.2.1.length + 1)) + 1 by omega,
          climb_step hpleft]
        simp only [Formula.size]
        rw [show s + o + (a.size + b.size + 1) - 1 = s + o + a.size + b.size by omega]
        rfl
      · simp only [under, List.length_cons] at hf ⊢
        rw [climb_leaf s f b _ hLb y hy fuel path (by omega),
          show fuel - y.2.1.length = (fuel - (y.2.1.length + 1)) + 1 by omega,
          show s + (o + a.size) + b.size - 1 = s + o + a.size + b.size - 1 by omega,
          climb_step hpright]
        simp only [Formula.size]
        rw [show s + o + (a.size + b.size + 1) - 1 = s + o + a.size + b.size by omega]
        rfl

/-- The ends of an axiom are atoms (Notation 4.4). -/
theorem isAtom_of_axiom {x : Nat × List Branch × Bool} (hx : x ∈ leaves A 0) {v : Fin _}
    (hv : v = (axiomOf A x).1 ∨ v = (axiomOf A x).2) : (etaStructure A).IsAtom v = true := by
  unfold ProofStructure.IsAtom
  rw [List.any_eq_true]
  exact ⟨axiomOf A x, List.mem_map_of_mem hx, by rcases hv with rfl | rfl <;> simp⟩

/-- **The address of a leaf of `A`** (ES2022 Def 4.9): at the root of `A`, along its route. -/
theorem address_left {x : Nat × List Branch × Bool} (hx : x ∈ leaves A 0) :
    (etaStructure A).address? (pos A x.1) = some (pos A (A.size - 1), x.2.1) := by
  have hb := leaves_bounds A 0 x hx
  unfold ProofStructure.address?
  rw [ite_eq_left (isAtom_of_axiom hx (by unfold axiomOf; cases x.2.2 <;> simp))]
  have h := climb_leaf 0 false A 0 (fun l hl => toLink_mem (List.mem_append_left _ hl)) x hx
    (2 * A.size) [] (by omega)
  simp only [Nat.zero_add, List.append_nil] at h
  rw [h, climb_root (parent?_root ((useCount_pos_eq (by omega)).mpr (.inl rfl)))]

/-- **The address of a leaf of `A^⊥`**: at the root of `A^⊥`, along the same route. -/
theorem address_right {x : Nat × List Branch × Bool} (hx : x ∈ leaves A 0) :
    (etaStructure A).address? (pos A (A.size + x.1)) =
      some (pos A (A.size + A.size - 1), x.2.1) := by
  have hb := leaves_bounds A 0 x hx
  unfold ProofStructure.address?
  rw [ite_eq_left (isAtom_of_axiom hx (by unfold axiomOf; cases x.2.2 <;> simp))]
  have h := climb_leaf A.size true A 0 (fun l hl => toLink_mem (List.mem_append_right _ hl)) x hx
    (2 * A.size) [] (by omega)
  simp only [Nat.add_zero, List.append_nil] at h
  rw [h, climb_root (parent?_root ((useCount_pos_eq (by omega)).mpr (.inr rfl)))]


/-! ## The stable vehicle -/

/-- **The link star of a leaf**, `A` at `w` and `A^⊥` at `w'`: `[+s_{w·π}(X), +s_{w'·π}(X)]` for
a positive atom at the route `π`, the two ends exchanged for a negative one. -/
def starOf (w w' : SequentVertex) (x : Nat × List Branch × Bool) : RawStar signature :=
  if x.2.2 then linkStar (w.1, w.2 ++ x.2.1) (w'.1, w'.2 ++ x.2.1)
  else linkStar (w'.1, w'.2 ++ x.2.1) (w.1, w.2 ++ x.2.1)

/-- The roots of `A` and `A^⊥` are the conclusions `0` and `1`. -/
theorem idxOf_conclusions :
    (etaStructure A).conclusions.idxOf (pos A (A.size - 1)) = 0 ∧
      (etaStructure A).conclusions.idxOf (pos A (A.size + A.size - 1)) = 1 := by
  have hN := size_pos A
  have hne : pos A (A.size - 1) ≠ pos A (A.size + A.size - 1) := fun e => by
    have := (pos_eq_iff (A := A) (show A.size - 1 < 2 * A.size by omega)).mp e
    rw [pos_val (show A.size + A.size - 1 < 2 * A.size by omega)] at this
    omega
  rw [conclusions_eq]
  simp [List.idxOf_cons, hne]

/-- **The stable star of each axiom is its leaf's link star.** -/
theorem stableAxiomStar_axiomOf {x : Nat × List Branch × Bool} (hx : x ∈ leaves A 0) :
    (etaStructure A).stableAxiomStar? (axiomOf A x) = some (starOf (0, []) (1, []) x) := by
  have h₁ := address_left hx
  have h₂ := address_right hx
  obtain ⟨i₀, i₁⟩ := idxOf_conclusions (A := A)
  unfold axiomOf starOf
  cases x.2.2 <;>
    simp [ProofStructure.stableAxiomStar?, h₁, h₂, ProofStructure.addressSiteOf, i₀, i₁] <;> rfl

/-- `mapM` in `Option` of a function that succeeds on every entry. -/
theorem mapM_map_some {α β γ : Type} {f : β → Option γ} {h : α → β} {g : α → γ} :
    ∀ L : List α, (∀ x ∈ L, f (h x) = some (g x)) → (L.map h).mapM f = some (L.map g)
  | [], _ => rfl
  | x :: L, hL => by
      simp [hL x List.mem_cons_self,
        mapM_map_some L fun y hy => hL y (List.mem_cons_of_mem x hy)]

/-- **The stable vehicle (#294) is the list of the leaves' link stars**, one for each axiom, in
the order of the leaves. -/
theorem stableVehicle_eq : (etaStructure A).stableVehicle? =
    some (RawConstellation.ofList ((leaves A 0).map (starOf (0, []) (1, [])))) := by
  unfold ProofStructure.stableVehicle?
  rw [show (etaStructure A).axioms = (leaves A 0).map (axiomOf A) from rfl,
    mapM_map_some _ fun x hx => stableAxiomStar_axiomOf hx]
  rfl

/-- **The leaves' link stars present `ξ_B`** (`etaVehicle`): the same stars, up to the order of
the stars. -/
theorem etaVehicle_presentationEquivalent : ∀ (B : Formula) (o : Nat) (w w' : SequentVertex),
    (RawConstellation.ofList ((leaves B o).map (starOf w w'))).PresentationEquivalent
      (etaVehicle B w w')
  | .atom i, o, w, w' => by
      have e : (leaves (.atom i) o).map (starOf w w') = [linkStar w w'] := by
        simp [leaves, starOf]
      rw [e]
      exact ⟨.refl _⟩
  | .negAtom i, o, w, w' => by
      have e : (leaves (.negAtom i) o).map (starOf w w') = [linkStar w' w] := by
        simp [leaves, starOf]
      rw [e]
      exact ⟨.refl _⟩
  | .tensor a b, o, w, w' | .par a b, o, w, w' => by
      have e : ∀ (c : Branch) (L : List (Nat × List Branch × Bool)),
          (L.map (under c)).map (starOf w w') = L.map (starOf (child w c) (child w' c)) :=
        fun c L => by simp [List.map_map, Function.comp_def, under, starOf, child]
      obtain ⟨ea⟩ := etaVehicle_presentationEquivalent a o (child w .left) (child w' .left)
      obtain ⟨eb⟩ := etaVehicle_presentationEquivalent b (o + a.size) (child w .right)
        (child w' .right)
      simp only [leaves, List.map_append, e]
      exact ⟨(RawConstellation.ofListAppend _ _).trans (ea.disjointUnion eb)⟩

/-- **The bridge**: #294's stable vehicle of `etaStructure A` exists and is a presentation of
`ξ_A`. -/
theorem stableVehicle_etaVehicle : ∃ V, (etaStructure A).stableVehicle? = some V ∧
    V.PresentationEquivalent (etaVehicle A (0, []) (1, [])) :=
  ⟨_, stableVehicle_eq, etaVehicle_presentationEquivalent A 0 _ _⟩

/-! ## Semantic membership of the typed η-structure's stable vehicle -/

/-- **An indexed behaviour does not see presentations**: its carrier is an orthogonal relative to
`𝒰_L`, whose base does not see them. -/
theorem carrier_congr {U : PreBehaviour signature} (hU : PreBehaviour.BaseUniverse selectStable U)
    (B : IndexedBehaviour U) {X Y : RawConstellation signature} (e : X.PresentationEquiv Y) :
    B.carrier X ↔ B.carrier Y := by
  obtain ⟨T, -, hT⟩ := B.isBehaviour
  rw [hT]
  exact (Locations.isPole_universeAt hU B.sites).orthogonalIn_congr e

/-- **Semantic membership of the typed η-expanded structure's stable vehicle** (not proof-net
correctness): over a located basis of the linear
base that realises every atomic axiom, the stable vehicle of `etaStructure A` lies in
`⟦⊢ A, A^⊥⟧`. -/
theorem stableVehicle_mem (Ω : LocatedBasis linearBase)
    (h : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (A : Formula) :
    ∃ V, (etaStructure A).stableVehicle? = some V ∧ (Ω.sequent [A, A.dual]).carrier V := by
  obtain ⟨V, hV, ⟨e⟩⟩ := stableVehicle_etaVehicle (A := A)
  exact ⟨V, hV, (carrier_congr baseUniverse_linearBase _ e).mpr (Ω.etaVehicle_mem_of_root h A)⟩

end EtaStructure

end TranscendentalSyntax.MLL
