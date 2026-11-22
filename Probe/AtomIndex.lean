import Calibration.AtomSeparationExamples

/-!
Probe (study only, #58 C3 atom-index study): term-level facts about atom indices as payloads at
the stable sites.

- `idxTerm i`: a ground numeral (`r`, `l·r`, `l·(l·r)`, …) in ES2022's signature, used as the
  index `i` in a payload `i·X`.
- `idxRay b ℓ i = ±ℓ(i·X)`.
- (1) `idxRay_not_at`: `±ℓ(i·X)` is at no stable site (`Locations.At` allows renamings only).
- (2) `idxRay_instanceAt`: it is an *instance* of the pattern `ℓ(X)`.
- (3) `stableRay_dual_idxRay`: `+ℓ(X)` and `−ℓ(i·X)` are linked (pairwise duality).
- (4) `idxRay_dual_iff`: `+ℓ(i·X)` and `−ℓ(j·X)` are linked iff `i = j`.
- (5) `wire_joint_unsat` / `wire_joint_sat`: the equations of the diagram
  `[−u(i·Y)] — [+u(X), −v(X)] — [+v(j·Z)]` have a solution iff `i = j`.
- (6) `indexedLocations`: sites labelled by `(site, index)` with pattern `ℓ(i·X)` are a
  `Locations` system; `indexedLocations_not_colourSeparated`: it is not colour-separated.
-/

namespace TranscendentalSyntax.MLL.ProbeAtomIndex

open SourceStellar AtomSeparationExamples

/-- The index `i` as a ground numeral: `r`, `l·r`, `l·(l·r)`, … -/
def idxTerm : Nat → Term signature
  | 0 => branchTerm .right
  | i + 1 => dot (branchTerm .left) (idxTerm i)

theorem plainTerm_idxTerm : ∀ i, PlainTerm (idxTerm i)
  | 0 => plainTerm_branchTerm _
  | i + 1 => plainTerm_dot (plainTerm_branchTerm _) (plainTerm_idxTerm i)

theorem subst_dot (θ : Nat → Term signature) (t u : Term signature) :
    Term.subst θ (dot t u) = dot (Term.subst θ t) (Term.subst θ u) := by
  show Term.app _ _ = Term.app _ _
  congr 1
  funext k
  dsimp only
  split <;> rfl

theorem rename_dot (ρ : Nat → Nat) (t u : Term signature) :
    Term.rename ρ (dot t u) = dot (Term.rename ρ t) (Term.rename ρ u) := by
  show Term.app _ _ = Term.app _ _
  congr 1
  funext k
  dsimp only
  split <;> rfl

theorem subst_branchTerm (θ : Nat → Term signature) (b : Branch) :
    Term.subst θ (branchTerm b) = branchTerm b := by
  cases b <;> (show Term.app _ _ = Term.app _ _; congr 1; funext k; exact k.elim0)

theorem rename_branchTerm (ρ : Nat → Nat) (b : Branch) :
    Term.rename ρ (branchTerm b) = branchTerm b := by
  cases b <;> (show Term.app _ _ = Term.app _ _; congr 1; funext k; exact k.elim0)

theorem subst_idxTerm (θ : Nat → Term signature) : ∀ i, Term.subst θ (idxTerm i) = idxTerm i
  | 0 => subst_branchTerm θ _
  | i + 1 => by
      show Term.subst θ (dot _ _) = dot _ _
      rw [subst_dot, subst_branchTerm, subst_idxTerm θ i]

theorem rename_idxTerm (ρ : Nat → Nat) : ∀ i, Term.rename ρ (idxTerm i) = idxTerm i
  | 0 => rename_branchTerm ρ _
  | i + 1 => by
      show Term.rename ρ (dot _ _) = dot _ _
      rw [rename_dot, rename_branchTerm, rename_idxTerm ρ i]

theorem dot_inj {t u t' u' : Term signature} (h : dot t u = dot t' u') : t = t' ∧ u = u' := by
  unfold dot at h
  injection h with _ ha
  exact ⟨by simpa using congrFun ha ⟨0, by decide⟩, by simpa using congrFun ha ⟨1, by decide⟩⟩

theorem dot_ne_branchTerm (t u : Term signature) (b : Branch) : dot t u ≠ branchTerm b := by
  intro h
  cases b <;> (unfold dot branchTerm at h; injection h with hh; injection hh with hf; omega)

theorem idxTerm_injective : ∀ {i j : Nat}, idxTerm i = idxTerm j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (dot_ne_branchTerm _ _ _)
  | _ + 1, 0, h => absurd h (dot_ne_branchTerm _ _ _)
  | _ + 1, _ + 1, h => congrArg (· + 1) (idxTerm_injective (dot_inj h).2)

/-- **The ray `±ℓ(i·X)`.** -/
def idxRay (b : Bool) (ℓ : StableSite) (i : Nat) : Term signature :=
  colouredBy ℓ.colour ℓ.colour_colourable b (dot (idxTerm i) X)

theorem plainTerm_idxX (i : Nat) : PlainTerm (dot (idxTerm i) X) :=
  plainTerm_dot (plainTerm_idxTerm i) plainTerm_X

/-! ## (1) Not at a stable site; (2) an instance of the pattern -/

/-- The first argument of a term, if it is an application of positive arity. -/
def firstArgIsVar : Term signature → Prop
  | .var _ => False
  | .app h args => ∃ hh : 0 < h.arity, ∃ x, args ⟨0, hh⟩ = .var x

theorem idxRay_not_at (b : Bool) (ℓ ℓ' : StableSite) (i : Nat) :
    ¬ stableLocations.At ℓ' (idxRay b ℓ i) := by
  intro h
  obtain ⟨x, hx⟩ := underlying_of_stableAt h
  have h1 : firstArgIsVar (Term.underlying (idxRay b ℓ i)) := by
    rw [hx]
    exact ⟨by show 0 < signature.arity ℓ'.colour; rw [arity_colour]; decide, x, rfl⟩
  obtain ⟨_, y, hy⟩ := h1
  change Term.underlying (dot (idxTerm i) X) = .var y at hy
  rw [PlainTerm.underlying_eq (plainTerm_idxX i)] at hy
  unfold dot at hy
  cases hy

/-- **A located ray read as an instance of the pattern**, not a renaming of it. -/
def InstanceAt (ℓ : StableSite) (r : Term signature) : Prop :=
  ∃ θ : Nat → Term signature, Term.underlying r = Term.subst θ (stableLocations.pattern ℓ)

theorem idxRay_instanceAt (b : Bool) (ℓ : StableSite) (i : Nat) :
    InstanceAt ℓ (idxRay b ℓ i) := by
  refine ⟨fun _ => dot (idxTerm i) X, ?_⟩
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying (dot (idxTerm i) X)) =
    Term.app (.plain ℓ.colour) (fun _ => dot (idxTerm i) X)
  rw [PlainTerm.underlying_eq (plainTerm_idxX i)]

/-! ## (3), (4) Pairwise links -/

/-- **`+ℓ(X)` and `−ℓ(i·X)` are linked**: a variable payload links with every index. -/
theorem stableRay_dual_idxRay (ℓ : StableSite) (i : Nat) :
    Dual selectStable (stableRay true ℓ) (idxRay false ℓ i) := by
  unfold stableRay idxRay
  rw [dual_colouredBy_iff plainTerm_X (plainTerm_idxX i)]
  refine ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, rfl, rfl, fun x => if x = 0 then dot (idxTerm i) (.var 1)
    else .var x, ?_⟩
  rw [PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_idxX i)), rename_dot,
    rename_idxTerm, subst_dot, subst_idxTerm]
  rfl

/-- **`+ℓ(i·X)` and `−ℓ(j·X)` are linked exactly when `i = j`.** -/
theorem idxRay_dual_iff (ℓ : StableSite) (i j : Nat) :
    Dual selectStable (idxRay true ℓ i) (idxRay false ℓ j) ↔ i = j := by
  unfold idxRay
  rw [dual_colouredBy_iff (plainTerm_idxX i) (plainTerm_idxX j)]
  constructor
  · rintro ⟨-, -, -, -, θ, hθ⟩
    rw [PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_idxX j)), rename_dot, rename_dot,
      rename_idxTerm, rename_idxTerm, subst_dot, subst_dot, subst_idxTerm, subst_idxTerm] at hθ
    exact idxTerm_injective (dot_inj hθ).1
  · rintro rfl
    refine ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, rfl, rfl, fun _ => X, ?_⟩
    rw [PlainTerm.opposite_eq (PlainTerm.rename _ (plainTerm_idxX i)), rename_dot, rename_dot,
      rename_idxTerm, rename_idxTerm, subst_dot, subst_dot, subst_idxTerm]
    rfl

/-! ## (5) The equations of a diagram through the wire

The wire `[+u(X), −v(X)]` (variable `0`, shared by its two rays) between the test rays
`−u(i·Y)` (`Y` renamed apart to `1`) and `+v(j·Z)` (`Z` renamed apart to `2`). Each link is a
pairwise link by (3); the diagram's equations are the two below. -/

theorem wire_joint_unsat {i j : Nat} (h : i ≠ j) (θ : Nat → Term signature) :
    ¬ (Term.subst θ X = Term.subst θ (dot (idxTerm i) (.var 1)) ∧
      Term.subst θ X = Term.subst θ (dot (idxTerm j) (.var 2))) := by
  rintro ⟨h1, h2⟩
  rw [h1, subst_dot, subst_dot, subst_idxTerm, subst_idxTerm] at h2
  exact h (idxTerm_injective (dot_inj h2).1)

theorem wire_joint_sat (i : Nat) :
    ∃ θ : Nat → Term signature, Term.subst θ X = Term.subst θ (dot (idxTerm i) (.var 1)) ∧
      Term.subst θ X = Term.subst θ (dot (idxTerm i) (.var 2)) := by
  refine ⟨fun x => if x = 0 then dot (idxTerm i) (.var 1) else .var 1, ?_, ?_⟩ <;>
    rw [subst_dot, subst_idxTerm] <;> rfl

/-! ## (6) Sites labelled by `(site, index)` with the pattern `ℓ(i·X)` -/

theorem hasVar_idxTerm (x : Nat) : ∀ i, ¬ (idxTerm i).HasVar x
  | 0 => fun ⟨k, _⟩ => k.elim0
  | i + 1 => by
      rintro ⟨⟨k, hk⟩, h⟩
      match k, hk, h with
      | 0, _, ⟨k', _⟩ => exact k'.elim0
      | 1, _, h => exact hasVar_idxTerm x i h

/-- **The system `(ℓ, i) ↦ ℓ(i·X)`**: a `Locations` system in the library's sense. -/
def indexedLocations : Locations signature (StableSite × Nat) where
  pattern p := .app (.plain p.1.colour) (fun _ => dot (idxTerm p.2) X)
  pattern_hasVar_eq p x y hx hy := by
    have key : ∀ z, (Term.app (.plain p.1.colour) (fun _ => dot (idxTerm p.2) X) :
        Term signature).HasVar z → z = 0 := by
      rintro z ⟨_, ⟨⟨k, hk⟩, h⟩⟩
      match k, hk, h with
      | 0, _, h => exact absurd h (hasVar_idxTerm z _)
      | 1, _, h => exact h.symm
    exact (key x hx).trans (key y hy).symm
  pattern_apart {p q} hne θ θ' h := by
    apply hne
    injection h with hh ha
    injection hh with hc
    have hℓ := StableSite.colour_injective hc
    obtain ⟨ℓ, i⟩ := p
    obtain ⟨ℓ', j⟩ := q
    simp only at hℓ
    subst hℓ
    have h0 : 0 < signature.arity ℓ.colour := by rw [arity_colour]; decide
    have ha : Term.subst θ (dot (idxTerm i) X) = Term.subst θ' (dot (idxTerm j) X) :=
      congrFun (eq_of_heq ha) ⟨0, h0⟩
    rw [subst_dot, subst_dot, subst_idxTerm, subst_idxTerm] at ha
    rw [idxTerm_injective (dot_inj ha).1]

theorem idxRay_at_indexed (b : Bool) (ℓ : StableSite) (i : Nat) :
    indexedLocations.At (ℓ, i) (idxRay b ℓ i) :=
  ⟨VariablePermutation.identity, by
    show Term.app (.plain ℓ.colour) (fun _ => Term.underlying (dot (idxTerm i) X)) =
      Term.rename id (Term.app (.plain ℓ.colour) (fun _ => dot (idxTerm i) X))
    rw [Term.rename_id, PlainTerm.underlying_eq (plainTerm_idxX i)]⟩

/-- **Not colour-separated**: `(ℓ, 0)` and `(ℓ, 1)` share the colour of `ℓ`. -/
theorem indexedLocations_not_colourSeparated (ℓ : StableSite) :
    ¬ indexedLocations.ColourSeparated := by
  intro h
  have := h (idxRay_at_indexed true ℓ 0) (idxRay_at_indexed true ℓ 1) rfl rfl
  simp at this

end TranscendentalSyntax.MLL.ProbeAtomIndex

#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.idxRay_not_at
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.idxRay_instanceAt
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.stableRay_dual_idxRay
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.idxRay_dual_iff
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.wire_joint_unsat
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.wire_joint_sat
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.indexedLocations
#print axioms TranscendentalSyntax.MLL.ProbeAtomIndex.indexedLocations_not_colourSeparated
