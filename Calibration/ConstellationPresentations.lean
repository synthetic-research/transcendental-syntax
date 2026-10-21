import TranscendentalSyntax.ConstellationIdentity

/-!
# Equivalent presentations of a constellation

A calibration of `RawConstellation.PresentationEquiv` (#135, gate 1), on the two
ground stars `a = [+c]` and `b = [−c]`:
- **Occurrences can be reindexed.** `[a] + [b]` and `[b] + [a]` are equivalent
  presentations (`swap_equivalent`) of different constellations (`swap_ne`).
- **Duplicates are kept.** `[a] + [a]` is not equivalent to `[a]`
  (`duplicate_not_equivalent`): an equivalence matches occurrences one to one,
  so the multiplicity that thesis §52.3 counts is preserved.
- **Rays can be reindexed.** The one-star constellations `[+c, −c]` and
  `[−c, +c]` are equivalent (`rays_equivalent`) and different (`rays_ne`).

Equality of constellations keeps the occurrences and the order of each star's
rays; equivalence of presentations forgets both, but not the multiplicity.
-/

namespace TranscendentalSyntax.SourceStellar.ConstellationPresentations

/-- One colour `c`, with no arguments. -/
private def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0

private def plus : Term σ := .app (.colour true 0 rfl) Fin.elim0
private def minus : Term σ := .app (.colour false 0 rfl) Fin.elim0

private theorem rename_plus (ρ : Nat → Nat) : Term.rename ρ plus = plus :=
  congrArg (Term.app _) (funext fun i => Fin.elim0 i)

private theorem plus_ne_minus : plus ≠ minus := by
  intro h
  injection h with hh
  injection hh with hpol
  exact absurd hpol (by decide)

/-- Two stars whose rays are ground and differ at position `j` are not
α-equivalent. -/
private theorem not_alphaEq {n : Nat} {s t : Star σ n} (j : Fin n) (hs : s j = plus)
    (ht : t j = minus) : ¬ AlphaEq s t := by
  rintro ⟨ρ, h⟩
  have hj := congrFun h j
  change Term.rename ρ.forward (s j) = t j at hj
  rw [hs, ht, rename_plus] at hj
  exact plus_ne_minus hj

/-- Constellations that differ in the α-class at index `0` are different. -/
private theorem quotientOfRaw_ne {Φ Φ' : RawConstellation σ} {n : Nat} {s t : Star σ n}
    (hΦ : Φ 0 = some ⟨n, s⟩) (hΦ' : Φ' 0 = some ⟨n, t⟩) (hst : ¬ AlphaEq s t) :
    quotientOfRaw Φ ≠ quotientOfRaw Φ' := by
  intro h
  have h0 := congrFun h 0
  change (Φ 0).map alphaClassOfRaw = (Φ' 0).map alphaClassOfRaw at h0
  rw [hΦ, hΦ'] at h0
  injection h0 with h1
  injection h1 with _ h2
  exact hst (Quotient.exact h2)

/-- `[+c]`. -/
def a : RawStar σ := ⟨1, fun _ => plus⟩

/-- `[−c]`. -/
def b : RawStar σ := ⟨1, fun _ => minus⟩

/-! ## Reindexing occurrences -/

/-- `[a] + [b]`. -/
def ab : RawConstellation σ := fun i => if i = 0 then some a else if i = 1 then some b else none

/-- `[b] + [a]`. -/
def ba : RawConstellation σ := fun i => if i = 0 then some b else if i = 1 then some a else none

private theorem occurrence_ab {i : Nat} (h : (ab i).isSome) : i = 0 ∨ i = 1 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr h1
    · simp [ab, h0, h1] at h

private theorem occurrence_ba {i : Nat} (h : (ba i).isSome) : i = 0 ∨ i = 1 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr h1
    · simp [ba, h0, h1] at h

private def swapAB (i : ab.Occurrence) : ba.Occurrence :=
  if i.val = 0 then ⟨1, rfl⟩ else ⟨0, rfl⟩

private def swapBA (i : ba.Occurrence) : ab.Occurrence :=
  if i.val = 0 then ⟨1, rfl⟩ else ⟨0, rfl⟩

private theorem starAt_swap (i : ab.Occurrence) : ab.starAt i = ba.starAt (swapAB i) := by
  obtain ⟨i, hi⟩ := i
  rcases occurrence_ab hi with rfl | rfl <;> rfl

/-- **`[a] + [b]` and `[b] + [a]` are equivalent presentations**: the occurrences
swap. -/
def swapEquiv : ab.PresentationEquiv ba where
  occurrence :=
    { forward := swapAB
      backward := swapBA
      leftInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_ab hi with rfl | rfl <;> rfl
      rightInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_ba hi with rfl | rfl <;> rfl }
  star i := RawStar.VariantMap.ofEq (starAt_swap i)

theorem swap_equivalent : ab.PresentationEquivalent ba := ⟨swapEquiv⟩

/-- **But they are different constellations**: at index `0`, `[+c]` is not `[−c]`. -/
theorem swap_ne : quotientOfRaw ab ≠ quotientOfRaw ba :=
  quotientOfRaw_ne (n := 1) (s := fun _ => plus) (t := fun _ => minus) rfl rfl
    (not_alphaEq 0 rfl rfl)

/-! ## Duplicates -/

/-- `[a] + [a]`. -/
def aa : RawConstellation σ := fun i => if i = 0 then some a else if i = 1 then some a else none

/-- `[a]`. -/
def a₀ : RawConstellation σ := fun i => if i = 0 then some a else none

private theorem occurrence_a₀ (i : a₀.Occurrence) : i.val = 0 := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i = 0
  · exact h0
  · simp [a₀, h0] at hi

/-- **`[a] + [a]` is not equivalent to `[a]`**: two occurrences cannot match one. -/
theorem duplicate_not_equivalent : ¬ aa.PresentationEquivalent a₀ := by
  rintro ⟨e⟩
  have h : e.occurrence.forward ⟨0, rfl⟩ = e.occurrence.forward ⟨1, rfl⟩ :=
    Subtype.ext ((occurrence_a₀ _).trans (occurrence_a₀ _).symm)
  have h' := congrArg e.occurrence.backward h
  rw [e.occurrence.leftInv, e.occurrence.leftInv] at h'
  exact absurd (congrArg Subtype.val h') (by decide)

/-! ## Reindexing rays -/

/-- `[+c, −c]`. -/
def r : RawStar σ := ⟨2, fun j => if j.val = 0 then plus else minus⟩

/-- `[−c, +c]`. -/
def r' : RawStar σ := ⟨2, fun j => if j.val = 0 then minus else plus⟩

/-- The one-star constellation `[+c, −c]`. -/
def single : RawConstellation σ := fun i => if i = 0 then some r else none

/-- The one-star constellation `[−c, +c]`. -/
def single' : RawConstellation σ := fun i => if i = 0 then some r' else none

private theorem occurrence_single {i : Nat} (h : (single i).isSome) : i = 0 := by
  by_cases h0 : i = 0
  · exact h0
  · simp [single, h0] at h

private theorem occurrence_single' {i : Nat} (h : (single' i).isSome) : i = 0 := by
  by_cases h0 : i = 0
  · exact h0
  · simp [single', h0] at h

private theorem starAt_single (i : single.Occurrence) : single.starAt i = r := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := occurrence_single hi
  rfl

private theorem starAt_single' (i : single'.Occurrence) : single'.starAt i = r' := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := occurrence_single' hi
  rfl

/-- Swapping the two rays of `[+c, −c]` gives `[−c, +c]`. -/
private def swapRays : r.VariantMap r' where
  rays :=
    { forward := fun j => ⟨1 - j.val, by have : j.val < 2 := j.isLt; change 1 - j.val < 2; omega⟩
      backward := fun j => ⟨1 - j.val, by have : j.val < 2 := j.isLt; change 1 - j.val < 2; omega⟩
      leftInv := fun j => Fin.ext (by
        have : j.val < 2 := j.isLt
        change 1 - (1 - j.val) = j.val
        omega)
      rightInv := fun j => Fin.ext (by
        have : j.val < 2 := j.isLt
        change 1 - (1 - j.val) = j.val
        omega) }
  permutation := VariablePermutation.identity
  maps j := by
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    change Term.rename id (if j.val = 0 then plus else minus) =
      if 1 - j.val = 0 then minus else plus
    rcases hj with h | h <;> simp [h, Term.rename_id]

/-- **`[+c, −c]` and `[−c, +c]` are equivalent presentations**: the rays swap. -/
def raysEquiv : single.PresentationEquiv single' where
  occurrence :=
    { forward := fun i => ⟨i.val, by rw [occurrence_single i.property]; rfl⟩
      backward := fun i => ⟨i.val, by rw [occurrence_single' i.property]; rfl⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  star i := ((RawStar.VariantMap.ofEq (starAt_single i)).trans swapRays).trans
    (RawStar.VariantMap.ofEq (starAt_single' _).symm)

theorem rays_equivalent : single.PresentationEquivalent single' := ⟨raysEquiv⟩

/-- **But they are different constellations**: their first rays differ. -/
theorem rays_ne : quotientOfRaw single ≠ quotientOfRaw single' :=
  quotientOfRaw_ne (n := 2) (s := r.2) (t := r'.2) rfl rfl (not_alphaEq 0 rfl rfl)

end TranscendentalSyntax.SourceStellar.ConstellationPresentations
