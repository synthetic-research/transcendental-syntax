import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Contraction.Algebra

/-!
# Series and programmes

The contraction paper at a38b294d, Section 3: Definition 3.3 (series and programmes, the
exponential and the logarithm) and the coefficientwise part of Definition 3.6 (the augmentation of
a series, and its value at `z = 1`).

* Series are `PowerSeries (ConfigurationAlgebra k Symbol)`, and `z` is `PowerSeries.X`. A
  *programme* (`IsProgramme`) is a series without constant term; its *clauses* (`clauses`) are the
  pairs `(n, C)` of a degree and a configuration with a nonzero coefficient, its *weight*. A
  *finite programme* (`finiteProgramme`) is `∑ wᵢ z Cᵢ`.
* For a series `F` without constant term, `seriesExp F = e^F` and, for `H` with constant term `1`,
  `seriesLog H = log H`, the series `log(1 + G) = ∑ (-1)^(k+1)/k Gᵏ` at `G = H - 1`. They are
  defined by substitution into Mathlib's `PowerSeries.exp` and `PowerSeries.log`, and the paper's
  formulas, in which only `k ≤ n` contribute in degree `n`, are `coeff_seriesExp` and
  `coeff_seriesLog`.
* The exponential and the logarithm are inverse bijections between series without constant term
  and series with constant term `1` (`seriesLog_seriesExp`, `seriesExp_seriesLog`), with
  `e^(F + G) = e^F e^G` (`seriesExp_add`), and they commute with every ring homomorphism applied
  coefficientwise (`map_seriesExp`, `map_seriesLog`).

These facts hold for series over any commutative `ℚ`-algebra `B`; the configuration algebra over a
field of characteristic `0` is one.
-/

namespace Contraction

open PowerSeries

universe u

/-! ## The exponential and the logarithm -/

section Exp

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- `e^F` for a series `F` without constant term (Definition 3.3). -/
noncomputable def seriesExp (F : PowerSeries B) : PowerSeries B := (exp B).subst F

/-- `log H` for a series `H` with constant term `1`: the series `log(1 + G)` of Definition 3.3 at
`G = H - 1`. -/
noncomputable def seriesLog (H : PowerSeries B) : PowerSeries B := (log B).subst (H - 1)

omit [Algebra ℚ B] in
theorem hasSubst_of_constantCoeff {F : PowerSeries B} (hF : constantCoeff F = 0) : HasSubst F :=
  HasSubst.of_constantCoeff_zero' hF

omit [Algebra ℚ B] in
/-- A power of a series without constant term has no coefficient below its exponent. -/
theorem coeff_pow_eq_zero_of_lt {F : PowerSeries B} (hF : constantCoeff F = 0) {n d : ℕ}
    (h : n < d) : coeff n (F ^ d) = 0 := by
  obtain ⟨G, rfl⟩ := X_dvd_iff.2 hF
  rw [mul_pow, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

omit [Algebra ℚ B] in
private theorem coeff_subst_eq_sum {f F : PowerSeries B} (hF : constantCoeff F = 0) (n : ℕ) :
    coeff n (f.subst F) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (F ^ d) := by
  rw [coeff_subst' (hasSubst_of_constantCoeff hF),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hd ⊢
    by_contra h
    exact hd (by rw [coeff_pow_eq_zero_of_lt hF (by omega), smul_zero])

/-- **Definition 3.3**: in degree `n`, `e^F = ∑_{k ≤ n} Fᵏ / k!`. -/
theorem coeff_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) (n : ℕ) :
    coeff n (seriesExp F) =
      ∑ j ∈ Finset.range (n + 1), algebraMap ℚ B (1 / j.factorial) * coeff n (F ^ j) := by
  rw [seriesExp, coeff_subst_eq_sum hF]
  simp

/-- **Definition 3.3**: in degree `n`, `log(1 + G) = ∑_{1 ≤ k ≤ n} (-1)^(k+1) Gᵏ / k`. -/
theorem coeff_seriesLog {H : PowerSeries B} (hH : constantCoeff H = 1) (n : ℕ) :
    coeff n (seriesLog H) =
      ∑ j ∈ Finset.range (n + 1),
        (if j = 0 then 0 else algebraMap ℚ B ((-1) ^ (j + 1) / j)) * coeff n ((H - 1) ^ j) := by
  rw [seriesLog, coeff_subst_eq_sum (by simp [hH])]
  simp

omit [Algebra ℚ B] in
theorem subst_one {F : PowerSeries B} (hF : constantCoeff F = 0) :
    (1 : PowerSeries B).subst F = 1 := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff hF), map_one]

theorem constantCoeff_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) :
    constantCoeff (seriesExp F) = 1 := by
  rw [seriesExp, ← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hF]
  simp

theorem constantCoeff_seriesLog {H : PowerSeries B} (hH : constantCoeff H = 1) :
    constantCoeff (seriesLog H) = 0 := by
  rw [seriesLog, ← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum (by simp [hH])]
  simp

@[simp] theorem seriesExp_zero : seriesExp (0 : PowerSeries B) = 1 := by
  ext n
  rw [coeff_seriesExp (map_zero _)]
  rcases n with _ | n
  · simp
  · rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      rcases j with _ | j <;> simp

/-- The logarithm undoes the exponential. -/
theorem seriesLog_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) :
    seriesLog (seriesExp F) = F := by
  have hF' := hasSubst_of_constantCoeff hF
  have h : seriesExp F - 1 = (exp B - 1).subst F := by
    rw [subst_sub hF', subst_one hF, seriesExp]
  rw [seriesLog, h, ← subst_comp_subst_apply HasSubst.exp_sub_one hF', subst_log_exp_sub_one,
    subst_X hF']

/-- The exponential undoes the logarithm. -/
theorem seriesExp_seriesLog {H : PowerSeries B} (hH : constantCoeff H = 1) :
    seriesExp (seriesLog H) = H := by
  have hH' : HasSubst (H - 1) := hasSubst_of_constantCoeff (by simp [hH])
  rw [seriesExp, seriesLog, ← subst_comp_subst_apply HasSubst.log hH', subst_exp_log,
    subst_add hH', subst_one (by simp [hH]), subst_X hH', add_sub_cancel]

/-- The exponential is determined by its derivative: `(e^F)' = e^F F'`. -/
theorem derivative_seriesExp {F : PowerSeries B} (hF : constantCoeff F = 0) :
    d⁄dX (seriesExp F) = seriesExp F * d⁄dX F := by
  rw [seriesExp, derivative_subst (hasSubst_of_constantCoeff hF), derivative_exp]

/-- **`e^(F + G) = e^F e^G`** for series without constant term. -/
theorem seriesExp_add {F G : PowerSeries B} (hF : constantCoeff F = 0)
    (hG : constantCoeff G = 0) : seriesExp (F + G) = seriesExp F * seriesExp G := by
  have : HasUniqueDiv B := .of_module_rat B
  have hFG : constantCoeff (F + G) = 0 := by simp [hF, hG]
  set V := seriesExp F * seriesExp G
  have hV : constantCoeff V = 1 := by
    simp [V, constantCoeff_seriesExp hF, constantCoeff_seriesExp hG]
  have : Invertible V := (isUnit_iff_constantCoeff.2 (by simp [hV])).invertible
  have hV' : d⁄dX V = V * (d⁄dX F + d⁄dX G) := by
    simp only [V, Derivation.leibniz, derivative_seriesExp hF, derivative_seriesExp hG,
      smul_eq_mul]
    ring
  have hU' : d⁄dX (seriesExp (F + G)) = seriesExp (F + G) * (d⁄dX F + d⁄dX G) := by
    rw [derivative_seriesExp hFG, map_add]
  have key : seriesExp (F + G) * ⅟V = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_invOf, hU', hV', derivative_one, smul_eq_mul,
        smul_eq_mul]
      have : V * ⅟V = 1 := mul_invOf_self V
      linear_combination (-(seriesExp (F + G) * (d⁄dX F + d⁄dX G) * ⅟V)) * this
    · have h₁ := congrArg constantCoeff (mul_invOf_self V)
      rw [map_mul, hV, one_mul, map_one] at h₁
      rw [map_mul, h₁, map_one, constantCoeff_seriesExp hFG, mul_one]
  calc seriesExp (F + G) = seriesExp (F + G) * ⅟V * V := by rw [mul_assoc, invOf_mul_self, mul_one]
    _ = V := by rw [key, one_mul]

/-- `e^(∑ Fᵢ) = ∏ e^Fᵢ` for finitely many series without constant term. -/
theorem seriesExp_sum {ι : Type*} (s : Finset ι) {F : ι → PowerSeries B}
    (hF : ∀ i ∈ s, constantCoeff (F i) = 0) :
    seriesExp (∑ i ∈ s, F i) = ∏ i ∈ s, seriesExp (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      seriesExp_add (hF a (Finset.mem_insert_self a s))
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- The exponential commutes with ring homomorphisms applied coefficientwise. -/
theorem map_seriesExp {B' : Type*} [CommRing B'] [Algebra ℚ B'] (φ : B →+* B')
    {F : PowerSeries B} (hF : constantCoeff F = 0) :
    map φ (seriesExp F) = seriesExp (map φ F) := by
  have h := map_subst (hasSubst_of_constantCoeff hF) (h := φ) (exp B)
  change map φ (seriesExp F) = (map φ (exp B)).subst (map φ F) at h
  rw [h, map_exp]
  rfl

/-- The logarithm commutes with ring homomorphisms applied coefficientwise. -/
theorem map_seriesLog {B' : Type*} [CommRing B'] [Algebra ℚ B'] (φ : B →+* B')
    {H : PowerSeries B} (hH : constantCoeff H = 1) :
    map φ (seriesLog H) = seriesLog (map φ H) := by
  have h := map_subst (hasSubst_of_constantCoeff (by simp [hH] : constantCoeff (H - 1) = 0))
    (h := φ) (log B)
  change map φ (seriesLog H) = (map φ (log B)).subst (map φ (H - 1)) at h
  rw [h, map_log, map_sub, map_one]
  rfl

end Exp

/-! ## Series of configurations and programmes -/

section Programmes

variable {Symbol : Type u} {k : Type*} [Field k]

/-- A *programme* (Definition 3.3): a series of configurations without constant term. -/
def IsProgramme (S : PowerSeries (ConfigurationAlgebra k Symbol)) : Prop := constantCoeff S = 0

/-- The *clauses* of a series (Definition 3.3): the pairs `(n, C)` of a degree and a
configuration whose coefficient, the *weight* of the clause, is not zero. -/
def clauses (S : PowerSeries (ConfigurationAlgebra k Symbol)) : Set (ℕ × Configuration Symbol) :=
  {p | (coeff p.1 S).coeff p.2 ≠ 0}

/-- The *finite programme* `∑ wᵢ z Cᵢ` of finitely many configurations with weights
(Definition 3.3). -/
noncomputable def finiteProgramme {ι : Type*} [Fintype ι] (C : ι → Configuration Symbol)
    (w : ι → k) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  ∑ i, w i • (X * PowerSeries.C (MonoidAlgebra.single (C i) 1))

theorem isProgramme_finiteProgramme {ι : Type*} [Fintype ι] (C : ι → Configuration Symbol)
    (w : ι → k) : IsProgramme (finiteProgramme C w) := by
  simp [IsProgramme, finiteProgramme]

/-- A linear map of the configuration algebra applied coefficientwise to series. -/
noncomputable def coeffwise (T : ConfigurationAlgebra k Symbol →ₗ[k] ConfigurationAlgebra k Symbol) :
    PowerSeries (ConfigurationAlgebra k Symbol) →ₗ[k] PowerSeries (ConfigurationAlgebra k Symbol)
    where
  toFun F := PowerSeries.mk fun n => T (coeff n F)
  map_add' F G := by ext n; simp
  map_smul' c F := by ext n; simp

@[simp] theorem coeff_coeffwise (T : ConfigurationAlgebra k Symbol →ₗ[k] ConfigurationAlgebra k Symbol)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) (n : ℕ) :
    coeff n (coeffwise T F) = T (coeff n F) := by
  simp [coeffwise]

theorem coeffwise_comp (T T' : ConfigurationAlgebra k Symbol →ₗ[k] ConfigurationAlgebra k Symbol)
    (F : PowerSeries (ConfigurationAlgebra k Symbol)) :
    coeffwise T (coeffwise T' F) = coeffwise (T ∘ₗ T') F := by
  ext n
  simp

/-- The augmentation applied coefficientwise (Definition 3.6). -/
noncomputable def seriesAugmentation :
    PowerSeries (ConfigurationAlgebra k Symbol) →+* PowerSeries k :=
  map (augmentation k Symbol).toRingHom

/-- The value at `z = 1` of a series with nonnegative real coefficients (Definition 3.6):
`∑ₙ Fₙ`, in `[0, ∞]`. -/
noncomputable def valueAtOne (F : PowerSeries ℝ) : ENNReal :=
  ∑' n, ENNReal.ofReal (coeff n F)

end Programmes

end Contraction
