import Experiments.CaseTyped.ConstraintCompiler
import Experiments.CaseTyped.NegativeGuardProofs

/-!
# R_c⁺: the finite local constraint compiler, proved (H8-15a, H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves statements of the statement-first
specification `CaseTyped.ConstraintCompiler`, H8-15a's uniform compiler (#58 record 7342327667,
ll. 7–13) with H8-15c's restriction and substitution (l. 31), in the specification's order. No
Gate 0 definition, base target, existing module or checker changes, and no proof uses `HMGU`
except that of `constraintCompiler_composition`, which takes it as its statement does.

**Two things are kept apart,** as in the specification.
- *The supplied encoding*: sections 1 to 4 are about lists, records and cylinders' values. They
  do not mention the pole, a test or a behaviour.
- *What the pole gives*: section 5 instantiates #520's `guardedBehaviour_members_iff_holds` and
  `guardedBehaviour_classification_holds` at the compiled family. Nothing about `P_sh` is proved
  again.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. The supplied encoding: leaves, records and cylinders (H8-15a, l. 7)

A comb's values are its leaves, an index at or beyond the field's size being the reserved leaf. A
record's value is a value of the shape's sort, every value is one, and a cylinder of a partial
record holds a record's value iff the two agree, leaf by leaf, where the partial record is
defined. The inductions are on the bracketing, with the coordinates numbered from any `n`, as
#520's cylinders are. -/

section Leaves

/-- **Every leaf index gives a value of the comb** (support; ledger S0.pres; H8-15a, l. 7): an
allowed value below the field's size, and the reserved leaf from there on. -/
theorem isValue_combLeaf : ∀ n k : Nat, IsValue genSignature (combSort n) (combLeaf n k)
  | 0, _ => InTWith.unit
  | _ + 1, 0 => InTWith.inl InTWith.unit
  | n + 1, k + 1 => InTWith.inr (isValue_combLeaf n k)

/-- **The values of a comb are its leaves** (support; ledger S0.pres; H8-15a, l. 7, "|A_i|+1 unit
leaves"): by inversion, as #520's rigidity reads a comb. -/
theorem exists_combLeaf_of_isValue : ∀ (n : Nat) {v : Term signature},
    IsValue genSignature (combSort n) v → ∃ k, k ≤ n ∧ v = combLeaf n k
  | 0, _, hv => ⟨0, Nat.le_refl 0, eq_unitTerm_of_isValue_one hv⟩
  | n + 1, v, hv => by
      have hv' : InTWith genSignature (fun _ _ => False) (.sum .one (combSort n)) v := hv
      cases hv' with
      | var h => exact h.elim
      | inl hu =>
          rw [eq_unitTerm_of_isValue_one hu]
          exact ⟨0, Nat.zero_le _, rfl⟩
      | inr hu =>
          obtain ⟨k, hk, rfl⟩ := exists_combLeaf_of_isValue n hu
          exact ⟨k + 1, Nat.succ_le_succ hk, rfl⟩

/-- **Two indices give one leaf iff they agree up to the reserved leaf** (support; ledger S0.pres;
H8-15a, l. 7): the leaves of `combSort n` are distinct for the indices `0`, …, `n`, by the
constructors' injectivity and distinct heads (`ctorTerm_inj`), and every index from `n` on gives
the reserved leaf. -/
theorem combLeaf_eq_iff : ∀ n k k' : Nat, combLeaf n k = combLeaf n k' ↔ min k n = min k' n
  | 0, k, k' => ⟨fun _ => by rw [Nat.min_zero, Nat.min_zero], fun _ => rfl⟩
  | _ + 1, 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, 0, k' + 1 =>
      ⟨fun e => absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).1 (by decide), fun e => by
        rw [Nat.zero_min, Nat.succ_min_succ] at e
        exact absurd e.symm (Nat.succ_ne_zero _)⟩
  | n + 1, k + 1, 0 =>
      ⟨fun e => absurd (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).1 (by decide), fun e => by
        rw [Nat.zero_min, Nat.succ_min_succ] at e
        exact absurd e (Nat.succ_ne_zero _)⟩
  | n + 1, k + 1, k' + 1 =>
      ⟨fun e => by
        rw [Nat.succ_min_succ, Nat.succ_min_succ,
          (combLeaf_eq_iff n k k').mp (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).2], fun e => by
        rw [Nat.succ_min_succ, Nat.succ_min_succ] at e
        exact congrArg inrTerm ((combLeaf_eq_iff n k k').mpr (Nat.succ.inj e))⟩

/-- **The leaf at the field's size is the reserved leaf** (support; ledger S0.pres; H8-15a, l. 7,
"last leaf reserved j_i"). -/
theorem combLeaf_self : ∀ n : Nat, combLeaf n n = combReserved n
  | 0 => rfl
  | n + 1 => congrArg inrTerm (combLeaf_self n)

/-- **A leaf is the reserved one iff its index is at or beyond the field's size** (support; ledger
S0.pres; H8-15a, l. 7). -/
theorem combLeaf_eq_combReserved_iff (n k : Nat) : combLeaf n k = combReserved n ↔ n ≤ k := by
  rw [← combLeaf_self n, combLeaf_eq_iff, Nat.min_self]
  exact ⟨fun h => h ▸ Nat.min_le_left k n, fun h => Nat.min_eq_right h⟩

/-- **Two allowed values with one leaf are equal** (support; ledger S0.pres): `combLeaf_eq_iff`
below the field's size. -/
theorem eq_of_combLeaf_eq {n k k' : Nat} (hk : k < n) (hk' : k' < n)
    (h : combLeaf n k = combLeaf n k') : k = k' := by
  have h' := (combLeaf_eq_iff n k k').mp h
  rw [Nat.min_eq_left (Nat.le_of_lt hk), Nat.min_eq_left (Nat.le_of_lt hk')] at h'
  exact h'

end Leaves

/-- A property of the numbers below `m + n` is one of those below `m` and of `m + j`, `j < n`: the
coordinates of a product are those of its two sides. -/
private theorem forall_lt_add_iff {m n : Nat} {Q : Nat → Prop} :
    (∀ j, j < m + n → Q j) ↔ (∀ j, j < m → Q j) ∧ ∀ j, j < n → Q (m + j) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_add_right n hj),
      fun j hj => h (m + j) (Nat.add_lt_add_left hj m)⟩
  · rintro ⟨h₁, h₂⟩ j hj
    rcases Nat.lt_or_ge j m with hjm | hjm
    · exact h₁ j hjm
    · have h := h₂ (j - m) (Nat.sub_lt_left_of_lt_add hjm hj)
      rw [Nat.add_sub_cancel' hjm] at h
      exact h

/-- Some number below `m + n` has a property iff one below `m` has it, or `m + j` for a
`j < n`. -/
private theorem exists_lt_add_iff {m n : Nat} {Q : Nat → Prop} :
    (∃ j, j < m + n ∧ Q j) ↔ (∃ j, j < m ∧ Q j) ∨ ∃ j, j < n ∧ Q (m + j) := by
  constructor
  · rintro ⟨j, hj, hQ⟩
    rcases Nat.lt_or_ge j m with hjm | hjm
    · exact .inl ⟨j, hjm, hQ⟩
    · refine .inr ⟨j - m, Nat.sub_lt_left_of_lt_add hjm hj, ?_⟩
      rw [Nat.add_sub_cancel' hjm]
      exact hQ
  · rintro (⟨j, hj, hQ⟩ | ⟨j, hj, hQ⟩)
    · exact ⟨j, Nat.lt_add_right n hj, hQ⟩
    · exact ⟨m + j, Nat.add_lt_add_left hj m, hQ⟩

namespace CombProduct

/-- **A product has as many sizes as coordinates** (support; ledger S0.sorts). -/
theorem sizes_length : ∀ P : CombProduct, P.sizes.length = P.arity
  | .comb _ => rfl
  | .prod l r => by
      show (l.sizes ++ r.sizes).length = l.arity + r.arity
      rw [List.length_append, sizes_length l, sizes_length r]

/-- **The sizes of a product's left coordinates** (support; ledger S0.sorts). -/
theorem sizes_getD_left (l r : CombProduct) {j : Nat} (hj : j < l.arity) :
    (CombProduct.prod l r).sizes.getD j 0 = l.sizes.getD j 0 := by
  show (l.sizes ++ r.sizes).getD j 0 = l.sizes.getD j 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [sizes_length]; exact hj)]

/-- **The sizes of a product's right coordinates** (support; ledger S0.sorts). -/
theorem sizes_getD_right (l r : CombProduct) (j : Nat) :
    (CombProduct.prod l r).sizes.getD (l.arity + j) 0 = r.sizes.getD j 0 := by
  show (l.sizes ++ r.sizes).getD (l.arity + j) 0 = r.sizes.getD j 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [sizes_length]; exact Nat.le_add_right _ _), sizes_length,
    Nat.add_sub_cancel_left]

/-- **A record's value reads the record at the shape's coordinates only** (support; ledger
S0.pres), numbered from any `n`. -/
theorem valueFrom_congr : ∀ (P : CombProduct) {a b : Nat → Nat} {n : Nat},
    (∀ j, j < P.arity → a (n + j) = b (n + j)) → P.valueFrom a n = P.valueFrom b n
  | .comb m, _, _, _, h => congrArg (combLeaf m) (h 0 Nat.one_pos)
  | .prod l r, a, b, n, h => by
      have h' := forall_lt_add_iff.mp h
      have hr : ∀ j, j < r.arity → a (n + l.arity + j) = b (n + l.arity + j) := fun j hj => by
        rw [Nat.add_assoc]
        exact h'.2 j hj
      show pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity)) =
        pairTerm (l.valueFrom b n) (r.valueFrom b (n + l.arity))
      rw [valueFrom_congr l h'.1, valueFrom_congr r hr]

/-- **A record's value is a value of the product's sort** (support; ledger S0.pres; H8-15a, l. 7),
whatever the record: every leaf index gives a leaf (`isValue_combLeaf`). -/
theorem isValue_valueFrom : ∀ (P : CombProduct) (a : Nat → Nat) (n : Nat),
    IsValue genSignature P.sort (P.valueFrom a n)
  | .comb m, a, n => isValue_combLeaf m (a n)
  | .prod l r, a, n => InTWith.pair (isValue_valueFrom l a n) (isValue_valueFrom r a (n + l.arity))

/-- **Every value of the product's sort is a record's value** (support; ledger S0.pres; H8-15a,
l. 7), with the coordinates numbered from any `n`: a comb's value is a leaf
(`exists_combLeaf_of_isValue`), and the records of a pair's two sides are joined, each on its own
coordinates (`valueFrom_congr`). -/
theorem exists_valueFrom_of_isValue : ∀ (P : CombProduct) {v : Term signature},
    IsValue genSignature P.sort v → ∀ n : Nat, ∃ a : Nat → Nat, v = P.valueFrom a n
  | .comb m, _, hv, _ =>
      let ⟨k, _, hk⟩ := exists_combLeaf_of_isValue m hv
      ⟨fun _ => k, hk⟩
  | .prod l r, v, hv, n => by
      have hv' : InTWith genSignature (fun _ _ => False) (.prod l.sort r.sort) v := hv
      cases hv' with
      | var h => exact h.elim
      | pair hu hw =>
          obtain ⟨a₁, rfl⟩ := exists_valueFrom_of_isValue l hu n
          obtain ⟨a₂, rfl⟩ := exists_valueFrom_of_isValue r hw (n + l.arity)
          refine ⟨fun i => if i < n + l.arity then a₁ i else a₂ i, ?_⟩
          show pairTerm _ _ = pairTerm (l.valueFrom _ n) (r.valueFrom _ (n + l.arity))
          rw [valueFrom_congr l (a := fun i => if i < n + l.arity then a₁ i else a₂ i) (b := a₁)
              fun j hj => ite_eq_left (Nat.add_lt_add_left hj n),
            valueFrom_congr r (a := fun i => if i < n + l.arity then a₁ i else a₂ i) (b := a₂)
              fun j _ => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]

/-- **Two records give one value iff they hold the same leaf at every coordinate** (support;
ledger S0.pres; H8-15a, l. 7), numbered from any `n`: `pair` is injective (`pairTerm_inj`), and so
are a comb's leaves up to the reserved one (`combLeaf_eq_iff`). -/
theorem valueFrom_eq_iff : ∀ (P : CombProduct) (a b : Nat → Nat) (n : Nat),
    P.valueFrom a n = P.valueFrom b n ↔
      ∀ j, j < P.arity → min (a (n + j)) (P.sizes.getD j 0) = min (b (n + j)) (P.sizes.getD j 0)
  | .comb m, a, b, n =>
      (combLeaf_eq_iff m (a n) (b n)).trans
        ⟨fun h j hj => by
          rw [Nat.lt_one_iff.mp hj]
          exact h, fun h => h 0 Nat.one_pos⟩
  | .prod l r, a, b, n => by
      show pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity)) =
        pairTerm (l.valueFrom b n) (r.valueFrom b (n + l.arity)) ↔ _
      refine Iff.trans ⟨pairTerm_inj, fun h => by rw [h.1, h.2]⟩ ?_
      rw [valueFrom_eq_iff l a b n, valueFrom_eq_iff r a b (n + l.arity)]
      refine Iff.trans ?_ forall_lt_add_iff.symm
      refine and_congr ?_ ?_
      · exact forall_congr' fun j => imp_congr_right fun hj => by rw [sizes_getD_left l r hj]
      · exact forall_congr' fun j => imp_congr_right fun _ => by
          rw [sizes_getD_right l r j, Nat.add_assoc]

/-- **The values with a reserved leaf** (support; ledger S0.pres; H8-15a, l. 7; H8-14b, l. 28):
a record's value has a reserved leaf in some coordinate iff the record's index there is at or
beyond the field's size, numbered from any `n` (`combLeaf_eq_combReserved_iff`). -/
theorem hasReservedLeaf_valueFrom_iff : ∀ (P : CombProduct) (a : Nat → Nat) (n : Nat),
    P.HasReservedLeaf (P.valueFrom a n) ↔ ∃ j, j < P.arity ∧ P.sizes.getD j 0 ≤ a (n + j)
  | .comb m, a, n =>
      (combLeaf_eq_combReserved_iff m (a n)).trans
        ⟨fun h => ⟨0, Nat.one_pos, h⟩, fun ⟨j, hj, h⟩ => by
          rw [Nat.lt_one_iff.mp hj] at h
          exact h⟩
  | .prod l r, a, n => by
      have hpair : ∀ u v : Term signature, (CombProduct.prod l r).HasReservedLeaf (pairTerm u v) ↔
          l.HasReservedLeaf u ∨ r.HasReservedLeaf v := fun u v =>
        ⟨fun ⟨u', v', he, h⟩ => by
          obtain ⟨rfl, rfl⟩ := pairTerm_inj he
          exact h, fun h => ⟨u, v, rfl, h⟩⟩
      refine (hpair _ _).trans ?_
      rw [hasReservedLeaf_valueFrom_iff l a n, hasReservedLeaf_valueFrom_iff r a (n + l.arity)]
      refine Iff.trans ?_ exists_lt_add_iff.symm
      refine or_congr ?_ ?_
      · exact exists_congr fun j => and_congr_right fun hj => by rw [sizes_getD_left l r hj]
      · exact exists_congr fun j => and_congr_right fun _ => by
          rw [sizes_getD_right l r j, Nat.add_assoc]

/-- **The cylinder of a partial record at a fixed coordinate** (support; ledger S0.pres). -/
theorem cylinderFrom_comb_some {m n k : Nat} {σ : Nat → Option Nat} (h : σ n = some k) :
    (CombProduct.comb m).cylinderFrom σ n = .fixed (combSort m) (combLeaf m k) := by
  show (match σ n with
    | some k => Cylinder.fixed (combSort m) (combLeaf m k)
    | none => Cylinder.wild (combSort m)) = _
  rw [h]

/-- **The cylinder of a partial record at a free coordinate** (support; ledger S0.pres). -/
theorem cylinderFrom_comb_none {m n : Nat} {σ : Nat → Option Nat} (h : σ n = none) :
    (CombProduct.comb m).cylinderFrom σ n = .wild (combSort m) := by
  show (match σ n with
    | some k => Cylinder.fixed (combSort m) (combLeaf m k)
    | none => Cylinder.wild (combSort m)) = _
  rw [h]

/-- **The cylinder of a partial record is well-formed** (support; ledger S0.pres; H8-15a, l. 7),
whatever the partial record: a fixed coordinate holds a leaf, a value of its comb. -/
theorem cylinderFrom_wellFormed : ∀ (P : CombProduct) (σ : Nat → Option Nat) (n : Nat),
    (P.cylinderFrom σ n).WellFormed
  | .comb m, σ, n => by
      cases h : σ n with
      | none =>
          rw [cylinderFrom_comb_none h]
          exact trivial
      | some k =>
          rw [cylinderFrom_comb_some h]
          exact isValue_combLeaf m k
  | .prod l r, σ, n => ⟨cylinderFrom_wellFormed l σ n, cylinderFrom_wellFormed r σ (n + l.arity)⟩

/-- **The cylinder of a partial record is over the product's sort** (support; ledger S0.sorts;
H8-15a, l. 7). -/
theorem cylinderFrom_sort : ∀ (P : CombProduct) (σ : Nat → Option Nat) (n : Nat),
    (P.cylinderFrom σ n).sort = P.sort
  | .comb m, σ, n => by
      cases h : σ n with
      | none => rw [cylinderFrom_comb_none h]; rfl
      | some k => rw [cylinderFrom_comb_some h]; rfl
  | .prod l r, σ, n => by
      show CaseSort.prod (l.cylinderFrom σ n).sort (r.cylinderFrom σ (n + l.arity)).sort =
        CaseSort.prod l.sort r.sort
      rw [cylinderFrom_sort l σ n, cylinderFrom_sort r σ (n + l.arity)]

/-- **A cylinder of a partial record holds a record's value iff they agree where the partial
record is defined** (support; ledger S0.pres; H8-15a, l. 7, "fixing exactly J"), leaf by leaf,
numbered from any `n`: a fixed coordinate holds its one leaf, and a free one every leaf. -/
theorem mem_cylinderFrom_valueFrom_iff : ∀ (P : CombProduct) (σ : Nat → Option Nat)
    (a : Nat → Nat) (n : Nat), (P.cylinderFrom σ n).Mem (P.valueFrom a n) ↔
      ∀ j, j < P.arity → ∀ k, σ (n + j) = some k →
        combLeaf (P.sizes.getD j 0) k = combLeaf (P.sizes.getD j 0) (a (n + j))
  | .comb m, σ, a, n => by
      cases h : σ n with
      | none =>
          rw [cylinderFrom_comb_none h]
          refine ⟨fun _ j hj k hk => ?_, fun _ => isValue_combLeaf m (a n)⟩
          rw [Nat.lt_one_iff.mp hj] at hk
          exact absurd (h.symm.trans hk) (by simp)
      | some k₀ =>
          rw [cylinderFrom_comb_some h]
          refine ⟨fun hm j hj k hk => ?_, fun hall => (hall 0 Nat.one_pos k₀ h).symm⟩
          rw [Nat.lt_one_iff.mp hj] at hk ⊢
          cases Option.some.inj (h.symm.trans hk)
          exact (show combLeaf m (a n) = combLeaf m k₀ from hm).symm
  | .prod l r, σ, a, n => by
      show (Cylinder.prod (l.cylinderFrom σ n) (r.cylinderFrom σ (n + l.arity))).Mem
        (pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity))) ↔ _
      rw [Cylinder.mem_prod_pairTerm_iff, mem_cylinderFrom_valueFrom_iff l σ a n,
        mem_cylinderFrom_valueFrom_iff r σ a (n + l.arity)]
      refine Iff.trans ?_ forall_lt_add_iff.symm
      refine and_congr ?_ ?_
      · exact forall_congr' fun j => imp_congr_right fun hj => by rw [sizes_getD_left l r hj]
      · exact forall_congr' fun j => imp_congr_right fun _ => by
          rw [sizes_getD_right l r j, Nat.add_assoc]

/-- **The cylinder of a partial record defined nowhere is the all-wildcard cylinder** (support;
ledger S0.pres; H8-15a, l. 7, "the all-wildcard guard"). -/
theorem cylinderFrom_eq_wildCylinder : ∀ (P : CombProduct) {σ : Nat → Option Nat} {n : Nat},
    (∀ j, j < P.arity → σ (n + j) = none) → P.cylinderFrom σ n = P.wildCylinder
  | .comb _, _, _, h => cylinderFrom_comb_none (h 0 Nat.one_pos)
  | .prod l r, σ, n, h => by
      have h' := forall_lt_add_iff.mp h
      have hr : ∀ j, j < r.arity → σ (n + l.arity + j) = none := fun j hj => by
        rw [Nat.add_assoc]
        exact h'.2 j hj
      show Cylinder.prod (l.cylinderFrom σ n) (r.cylinderFrom σ (n + l.arity)) =
        Cylinder.prod l.wildCylinder r.wildCylinder
      rw [cylinderFrom_eq_wildCylinder l h'.1, cylinderFrom_eq_wildCylinder r hr]

/-- **One reserve cylinder for each field** (support; ledger S0.pres; H8-15a, l. 7, "(i) one
reserve cylinder fixing j_i for each i"). -/
theorem reserveCylinders_length : ∀ P : CombProduct, P.reserveCylinders.length = P.arity
  | .comb _ => rfl
  | .prod l r => by
      show (l.reserveCylinders.map (fun c => Cylinder.prod c r.wildCylinder) ++
        r.reserveCylinders.map (fun c => Cylinder.prod l.wildCylinder c)).length =
          l.arity + r.arity
      rw [List.length_append, List.length_map, List.length_map, reserveCylinders_length l,
        reserveCylinders_length r]

end CombProduct

namespace RecordShape

/-- **A shape has as many sizes as coordinates** (support; ledger S0.sorts). -/
theorem sizes_length : ∀ S : RecordShape, S.sizes.length = S.arity
  | .unit => rfl
  | .fields P => P.sizes_length

/-- **Beyond the shape's coordinates the size is `0`** (support; ledger S0.sorts). -/
theorem size_eq_zero_of_le (S : RecordShape) {i : Nat} (h : S.arity ≤ i) : S.size i = 0 := by
  show S.sizes.getD i 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [sizes_length]; exact h)]
  rfl

/-- **A coordinate with an allowed value is a coordinate of the shape** (support; ledger
S0.sorts). -/
theorem lt_arity_of_lt_size (S : RecordShape) {i k : Nat} (h : k < S.size i) : i < S.arity :=
  Nat.lt_of_not_le fun hle => by
    rw [S.size_eq_zero_of_le hle] at h
    exact Nat.not_lt_zero k h

/-- **A record's value is a value of the shape's sort** (support; ledger S0.pres; H8-15a, l. 7),
whatever the record; at the zero-coordinate product it is `⋆`. -/
theorem isValue_value : ∀ (S : RecordShape) (a : Nat → Nat),
    IsValue genSignature S.sort (S.value a)
  | .unit, _ => InTWith.unit
  | .fields P, a => P.isValue_valueFrom a 0

/-- **Every value of the shape's sort is a record's value** (support; ledger S0.pres; H8-15a,
l. 7): `CombProduct.exists_valueFrom_of_isValue`; at the zero-coordinate product the one value is
`⋆`. -/
theorem exists_value_of_isValue : ∀ (S : RecordShape) {v : Term signature},
    IsValue genSignature S.sort v → ∃ a : Nat → Nat, v = S.value a
  | .unit, _, hv => ⟨fun _ => 0, eq_unitTerm_of_isValue_one hv⟩
  | .fields P, _, hv => P.exists_valueFrom_of_isValue hv 0

/-- **Two records give one value iff they hold the same leaf at every coordinate** (support;
ledger S0.pres; H8-15a, l. 7): `CombProduct.valueFrom_eq_iff`. -/
theorem value_eq_iff : ∀ (S : RecordShape) (a b : Nat → Nat), S.value a = S.value b ↔
    ∀ i, i < S.arity → min (a i) (S.size i) = min (b i) (S.size i)
  | .unit, _, _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | .fields P, a, b => by
      have h := P.valueFrom_eq_iff a b 0
      simp only [Nat.zero_add] at h
      exact h

/-- **A record with allowed values is determined by its value** (support; ledger S0.pres):
a record with the value of one that has an allowed value at every coordinate agrees with it on
the coordinates. -/
theorem eq_of_value_eq (S : RecordShape) {a b : Nat → Nat} (h : S.value a = S.value b)
    (hb : ∀ i, i < S.arity → b i < S.size i) {i : Nat} (hi : i < S.arity) : a i = b i := by
  have h' := (S.value_eq_iff a b).mp h i hi
  rw [Nat.min_eq_left (Nat.le_of_lt (hb i hi))] at h'
  rcases Nat.lt_or_ge (a i) (S.size i) with hlt | hge
  · rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at h'
    exact h'
  · rw [Nat.min_eq_right hge] at h'
    exact absurd (h' ▸ hb i hi) (Nat.lt_irrefl _)

/-- **The cylinder of a partial record is well-formed** (support; ledger S0.pres; H8-15a, l. 7),
whatever the partial record. -/
theorem cylinder_wellFormed : ∀ (S : RecordShape) (σ : Nat → Option Nat),
    (S.cylinder σ).WellFormed
  | .unit, _ => trivial
  | .fields P, σ => P.cylinderFrom_wellFormed σ 0

/-- **The cylinder of a partial record is over the shape's sort** (support; ledger S0.sorts;
H8-15a, l. 7). -/
theorem cylinder_sort : ∀ (S : RecordShape) (σ : Nat → Option Nat), (S.cylinder σ).sort = S.sort
  | .unit, _ => rfl
  | .fields P, σ => P.cylinderFrom_sort σ 0

/-- **A cylinder of a partial record holds a record's value iff they agree where the partial
record is defined** (support; ledger S0.pres; H8-15a, l. 7, "fixing exactly J"), leaf by leaf:
`CombProduct.mem_cylinderFrom_valueFrom_iff`. At the zero-coordinate product the one cylinder
holds the one value. -/
theorem mem_cylinder_value_iff : ∀ (S : RecordShape) (σ : Nat → Option Nat) (a : Nat → Nat),
    (S.cylinder σ).Mem (S.value a) ↔
      ∀ i, i < S.arity → ∀ k, σ i = some k → combLeaf (S.size i) k = combLeaf (S.size i) (a i)
  | .unit, _, _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => InTWith.unit⟩
  | .fields P, σ, a => by
      have h := P.mem_cylinderFrom_valueFrom_iff σ a 0
      simp only [Nat.zero_add] at h
      exact h

/-- **The cylinder of a partial record defined at no coordinate is the all-wildcard cylinder**
(support; ledger S0.pres; H8-15a, l. 7, "the all-wildcard guard"). -/
theorem cylinder_eq_wildCylinder : ∀ (S : RecordShape) {σ : Nat → Option Nat},
    (∀ i, i < S.arity → σ i = none) → S.cylinder σ = S.wildCylinder
  | .unit, _, _ => rfl
  | .fields P, _, h => P.cylinderFrom_eq_wildCylinder fun j hj => by
      rw [Nat.zero_add]
      exact h j hj

/-- **The all-wildcard cylinder is well-formed** (support; ledger S0.pres). -/
theorem wildCylinder_wellFormed : ∀ S : RecordShape, S.wildCylinder.WellFormed
  | .unit => trivial
  | .fields P => P.wildCylinder_wellFormed

/-- **The all-wildcard cylinder is over the shape's sort** (support; ledger S0.sorts). -/
theorem wildCylinder_sort : ∀ S : RecordShape, S.wildCylinder.sort = S.sort
  | .unit => rfl
  | .fields P => P.wildCylinder_sort

/-- **The all-wildcard cylinder holds every value of the shape's sort, and only them** (support;
ledger S0.pres; H8-15a, l. 7). -/
theorem mem_wildCylinder_iff : ∀ (S : RecordShape) {v : Term signature},
    S.wildCylinder.Mem v ↔ IsValue genSignature S.sort v
  | .unit, _ => Iff.rfl
  | .fields P, _ => P.mem_wildCylinder_iff

/-- **One reserve cylinder for each field** (support; ledger S0.pres; H8-15a, l. 7): none at the
zero-coordinate product. -/
theorem reserveCylinders_length : ∀ S : RecordShape, S.reserveCylinders.length = S.arity
  | .unit => rfl
  | .fields P => P.reserveCylinders_length

/-- **The reserve cylinders are well-formed, over the shape's sort** (support; ledger S0.pres;
H8-15a, l. 7): #520's `CombProduct.reserveCylinders_wellFormed` and
`CombProduct.reserveCylinders_sort`. -/
theorem reserveCylinders_wellFormed : ∀ (S : RecordShape), ∀ c ∈ S.reserveCylinders,
    c.WellFormed ∧ c.sort = S.sort
  | .unit, _, hc => absurd hc List.not_mem_nil
  | .fields P, c, hc => ⟨P.reserveCylinders_wellFormed c hc, P.reserveCylinders_sort c hc⟩

/-- **The reserve cylinders hold a record's value iff some coordinate is reserved** (support;
ledger S0.pres; H8-15a, l. 7): #520's exact union
(`CombProduct.hasReservedLeaf_iff_mem_reserveCylinders`), read on the record
(`CombProduct.hasReservedLeaf_valueFrom_iff`). At the zero-coordinate product there is neither a
reserve cylinder nor a coordinate. -/
theorem exists_mem_reserveCylinders_value_iff : ∀ (S : RecordShape) (a : Nat → Nat),
    (∃ c ∈ S.reserveCylinders, c.Mem (S.value a)) ↔ ∃ i, i < S.arity ∧ S.size i ≤ a i
  | .unit, _ =>
      ⟨fun ⟨_, hc, _⟩ => absurd hc List.not_mem_nil,
        fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | .fields P, a => by
      refine (P.hasReservedLeaf_iff_mem_reserveCylinders (P.isValue_valueFrom a 0)).symm.trans ?_
      have h := P.hasReservedLeaf_valueFrom_iff a 0
      simp only [Nat.zero_add] at h
      exact h

end RecordShape

/-- **1. The supplied encoding is exact, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, l. 7): `constraintCompiler_records`. The values of a
shape's sort are its records' values (`RecordShape.exists_value_of_isValue`,
`RecordShape.isValue_value`); two records give one value iff they hold the same leaf at every
coordinate (`RecordShape.value_eq_iff`); and the values with a reserved leaf are those of the
records with an index at or beyond a field's size (`CombProduct.hasReservedLeaf_valueFrom_iff`).
About the supplied encoding only; no axiom of choice. -/
theorem constraintCompiler_records_holds : constraintCompiler_records :=
  ⟨fun S => ⟨fun _ => ⟨S.exists_value_of_isValue, fun ⟨a, ha⟩ => ha ▸ S.isValue_value a⟩,
      S.value_eq_iff⟩,
    fun P a => by
      have h := P.hasReservedLeaf_valueFrom_iff a 0
      simp only [Nat.zero_add] at h
      exact h⟩

/-! ## 2. Scopes, tuples and aliasing (H8-15a, ll. 7 and 13)

A tuple on a scope is a partial record, read at each coordinate's first slot. The assignments of
allowed values to a scope are the tuples below the fields' sizes; on a scope with no coordinate
twice, such a tuple is the record's tuple iff the record agrees with it. The aliased constraint
has the distinct coordinates, holds of the same records, and is its own aliased form. -/

section Slots

/-- **A tuple gives values to the scope's coordinates only** (support; ledger L.encoding). -/
theorem mem_of_slotValue_eq_some : ∀ {J u : List Nat} {i k : Nat},
    slotValue J u i = some k → i ∈ J
  | [], _, _, _, h => by simp [slotValue] at h
  | _ :: _, [], _, _, h => by simp [slotValue] at h
  | j :: J, x :: u, i, k, h => by
      have h' : (if i = j then some x else slotValue J u i) = some k := h
      by_cases hij : i = j
      · rw [hij]
        exact List.mem_cons_self
      · rw [ite_eq_right hij] at h'
        exact List.mem_cons_of_mem _ (mem_of_slotValue_eq_some h')

/-- **A record's tuple on a scope gives each of the scope's coordinates the record's value**
(support; ledger L.encoding; H8-15a, l. 13, "consistent valuations"). -/
theorem slotValue_map (a : Nat → Nat) : ∀ {J : List Nat} {i : Nat},
    i ∈ J → slotValue J (J.map a) i = some (a i)
  | j :: J, i, hi => by
      show (if i = j then some (a j) else slotValue J (J.map a) i) = some (a i)
      by_cases hij : i = j
      · rw [ite_eq_left hij, hij]
      · rw [ite_eq_right hij]
        exact slotValue_map a ((List.mem_cons.mp hi).resolve_left hij)

/-- **The distinct coordinates of a scope are its coordinates** (support; ledger L.encoding;
H8-15a, l. 13). -/
theorem mem_distinctCoordinates : ∀ {J : List Nat} {i : Nat},
    i ∈ distinctCoordinates J ↔ i ∈ J
  | [], _ => Iff.rfl
  | j :: J, i => by
      show i ∈ j :: (distinctCoordinates J).filter (fun x => decide (x ≠ j)) ↔ i ∈ j :: J
      rw [List.mem_cons, List.mem_cons, List.mem_filter, mem_distinctCoordinates,
        decide_eq_true_iff]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact .inl h
        · exact .inr h
      · rintro (h | h)
        · exact .inl h
        · by_cases hij : i = j
          · exact .inl hij
          · exact .inr ⟨h, hij⟩

/-- **The distinct coordinates of a scope are distinct** (support; ledger L.encoding; H8-15a,
l. 7, "distinct coordinate identities"). -/
theorem nodup_distinctCoordinates : ∀ J : List Nat, (distinctCoordinates J).Nodup
  | [] => List.nodup_nil
  | _ :: J => List.nodup_cons.mpr
      ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2 rfl,
        List.Pairwise.filter _ (nodup_distinctCoordinates J)⟩

/-- **A scope with no coordinate twice is its own distinct coordinates** (support; ledger
L.encoding). -/
theorem distinctCoordinates_of_nodup : ∀ {J : List Nat}, J.Nodup → distinctCoordinates J = J
  | [], _ => rfl
  | j :: J, h => by
      have h' := List.nodup_cons.mp h
      show j :: (distinctCoordinates J).filter (fun x => decide (x ≠ j)) = j :: J
      have hf : (J.filter fun x => decide (x ≠ j)) = J :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true fun (e : x = j) => h'.1 (e ▸ hx)
      rw [distinctCoordinates_of_nodup h'.2, hf]

/-- **The tuples below the bounds `n :: ns`** (support; ledger L.encoding): an index below `n`,
then a tuple below `ns`. -/
theorem mem_tuplesBelow_cons {n : Nat} {ns u : List Nat} :
    u ∈ tuplesBelow (n :: ns) ↔ ∃ k u', k < n ∧ u' ∈ tuplesBelow ns ∧ u = k :: u' := by
  show u ∈ (List.range n).flatMap (fun k => (tuplesBelow ns).map (k :: ·)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hu⟩
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    exact ⟨k, u', List.mem_range.mp hk, hu', rfl⟩
  · rintro ⟨k, u', hk, hu', rfl⟩
    exact ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨u', hu', rfl⟩⟩

/-- **A record with allowed values on a scope gives one of the scope's assignments** (support;
ledger L.encoding; H8-15a, l. 7, `∏_{i∈J} A_i`). -/
theorem map_mem_tuplesBelow {a sz : Nat → Nat} : ∀ {J : List Nat},
    (∀ i ∈ J, a i < sz i) → J.map a ∈ tuplesBelow (J.map sz)
  | [], _ => List.mem_singleton.mpr rfl
  | j :: J, h => mem_tuplesBelow_cons.mpr ⟨a j, J.map a, h j List.mem_cons_self,
      map_mem_tuplesBelow fun i hi => h i (List.mem_cons_of_mem _ hi), rfl⟩

/-- **An assignment gives each coordinate an allowed value** (support; ledger L.encoding; H8-15a,
l. 7): a value below the coordinate's bound. -/
theorem lt_of_slotValue_of_mem_tuplesBelow {sz : Nat → Nat} : ∀ {J u : List Nat} {i k : Nat},
    u ∈ tuplesBelow (J.map sz) → slotValue J u i = some k → k < sz i
  | [], _, _, _, _, h => by simp [slotValue] at h
  | j :: J, u, i, k, hu, h => by
      obtain ⟨k₀, u', hk₀, hu', rfl⟩ := mem_tuplesBelow_cons.mp hu
      have h' : (if i = j then some k₀ else slotValue J u' i) = some k := h
      by_cases hij : i = j
      · rw [ite_eq_left hij] at h'
        cases h'
        rw [hij]
        exact hk₀
      · rw [ite_eq_right hij] at h'
        exact lt_of_slotValue_of_mem_tuplesBelow hu' h'

/-- **On a scope with no coordinate twice, an assignment that a record agrees with is the
record's tuple** (support; ledger L.encoding; H8-15a, l. 13). Without the hypothesis a later slot
of a repeated coordinate could hold another value: the reason for aliasing first. -/
theorem eq_map_of_mem_tuplesBelow {sz a : Nat → Nat} : ∀ {J u : List Nat}, J.Nodup →
    u ∈ tuplesBelow (J.map sz) → (∀ i k, slotValue J u i = some k → a i = k) → u = J.map a
  | [], _, _, hu, _ => List.mem_singleton.mp hu
  | j :: J, u, hJ, hu, h => by
      obtain ⟨k₀, u', -, hu', rfl⟩ := mem_tuplesBelow_cons.mp hu
      have hJ' := List.nodup_cons.mp hJ
      have h₀ : a j = k₀ :=
        h j k₀ (show (if j = j then some k₀ else slotValue J u' j) = some k₀ from ite_eq_left rfl)
      have hrest : ∀ i k, slotValue J u' i = some k → a i = k := fun i k hik => by
        have hne : i ≠ j := fun e => hJ'.1 (e ▸ mem_of_slotValue_eq_some hik)
        exact h i k (show (if i = j then some k₀ else slotValue J u' i) = some k from
          (ite_eq_right hne).trans hik)
      show k₀ :: u' = a j :: J.map a
      rw [h₀, eq_map_of_mem_tuplesBelow hJ'.2 hu' hrest]

end Slots

namespace LocalConstraint

/-- **The aliased constraint holds of the same records** (support; ledger L.encoding; #58 record
7342327667, H8-15a, l. 13: "identify aliases BEFORE enumerating forbidden assignments, or
enumerate consistent valuations on distinct coordinates"): a record's tuple on the scope as
written is consistent, and is read back from its distinct coordinates (`slotValue_map`); and a
consistent tuple that agrees with a record on the distinct coordinates is the record's tuple. -/
theorem alias_holds_iff (c : LocalConstraint) (a : Nat → Nat) : c.alias.Holds a ↔ c.Holds a := by
  show (distinctCoordinates c.scope).map a ∈ (c.allowed.filter fun t =>
      decide (c.scope.map (slotValue c.scope t) = t.map some)).map (fun t =>
        (distinctCoordinates c.scope).map fun i => (slotValue c.scope t i).getD 0) ↔
    c.scope.map a ∈ c.allowed
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, hproj⟩
    obtain ⟨hmem, hcons⟩ := List.mem_filter.mp ht
    have hcons' : c.scope.map (slotValue c.scope t) = t.map some := of_decide_eq_true hcons
    have hval : ∀ i ∈ c.scope, slotValue c.scope t i = some (a i) := by
      intro i hi
      have h₁ : slotValue c.scope t i ∈ t.map some := hcons' ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h₁
      have h₂ : (slotValue c.scope t i).getD 0 = a i :=
        List.map_inj_left.mp hproj i (mem_distinctCoordinates.mpr hi)
      rw [← hx] at h₂ ⊢
      exact congrArg some h₂
    have ht' : t = c.scope.map a := by
      refine (List.map_inj_right fun x y h => Option.some.inj h).mp ?_
      rw [← hcons', List.map_map]
      exact List.map_congr_left hval
    rw [← ht']
    exact hmem
  · intro h
    refine ⟨c.scope.map a, List.mem_filter.mpr ⟨h, decide_eq_true ?_⟩, ?_⟩
    · rw [List.map_map]
      exact List.map_congr_left fun i hi => slotValue_map a hi
    · exact List.map_congr_left fun i hi => by
        rw [slotValue_map a (mem_distinctCoordinates.mp hi)]
        rfl

/-- **Aliasing changes nothing in a constraint on distinct coordinates whose tuples have one value
for each slot** (support; ledger L.encoding): the scope is its own distinct coordinates, every
tuple is consistent, and is read back as itself. -/
theorem alias_eq_self {c : LocalConstraint} (hnd : c.scope.Nodup)
    (hform : ∀ s ∈ c.allowed, ∃ g : Nat → Nat, s = c.scope.map g) : c.alias = c := by
  obtain ⟨scope, allowed⟩ := c
  have hnd' : scope.Nodup := hnd
  have hform' : ∀ s ∈ allowed, ∃ g : Nat → Nat, s = scope.map g := hform
  have hD : distinctCoordinates scope = scope := distinctCoordinates_of_nodup hnd'
  have hfilter : allowed.filter (fun t => decide (scope.map (slotValue scope t) = t.map some)) =
      allowed := List.filter_eq_self.mpr fun s hs => by
    obtain ⟨g, rfl⟩ := hform' s hs
    refine decide_eq_true ?_
    rw [List.map_map]
    exact List.map_congr_left fun i hi => slotValue_map g hi
  have hmap : allowed.map (fun t => scope.map fun i => (slotValue scope t i).getD 0) =
      allowed := by
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    obtain ⟨g, rfl⟩ := hform' s hs
    exact List.map_congr_left fun i hi => by
      rw [slotValue_map g hi]
      rfl
  show LocalConstraint.mk (distinctCoordinates scope) ((allowed.filter fun t =>
      decide (scope.map (slotValue scope t) = t.map some)).map fun t =>
        (distinctCoordinates scope).map fun i => (slotValue scope t i).getD 0) =
    LocalConstraint.mk scope allowed
  rw [hD, hfilter, hmap]

/-- **Aliasing twice is aliasing once** (support; ledger L.encoding; H8-15a, l. 13): the aliased
constraint is on distinct coordinates, and its tuples are read on them (`alias_eq_self`). -/
theorem alias_alias (c : LocalConstraint) : c.alias.alias = c.alias :=
  alias_eq_self (nodup_distinctCoordinates c.scope) fun _ hs =>
    let ⟨t, _, ht⟩ := List.mem_map.mp hs
    ⟨fun i => (slotValue c.scope t i).getD 0, ht.symm⟩

end LocalConstraint

/-- **Compiling the aliased constraints is compiling the constraints** (support; ledger S0.pres;
H8-15a, l. 13), as lists: the compiler aliases each constraint, and aliasing twice is aliasing
once. -/
theorem RecordShape.compile_map_alias (S : RecordShape) (cs : List LocalConstraint) :
    S.compile (cs.map LocalConstraint.alias) = S.compile cs := by
  show S.reserveCylinders ++ (cs.map LocalConstraint.alias).flatMap
      (fun c => S.constraintCylinders c.alias) =
    S.reserveCylinders ++ cs.flatMap fun c => S.constraintCylinders c.alias
  rw [List.flatMap_map]
  have h : (fun c : LocalConstraint => S.constraintCylinders c.alias.alias) =
      fun c => S.constraintCylinders c.alias := funext fun c => by rw [c.alias_alias]
  rw [h]

end TranscendentalSyntax.MLL.CaseTyped
