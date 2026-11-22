import Calibration.AtomSeparationExamples
import Calibration.LocatedOneClassSoundnessExamples
import TranscendentalSyntax.ExecutionMatching
import TranscendentalSyntax.DependencyCycles
import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.LocatedSwitchingConnectivity

/-! Copied verbatim from `Probe/B2Experiment.lean` (the previous experiment), so that this probe is
self-contained. The new material is in the namespace `ProbeV0` below. -/

namespace TranscendentalSyntax.MLL.ProbeB2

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


/-! ## Sites labelled by (site, index), used only to obtain renaming links -/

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


/-! ## The relaxed universe -/

theorem InstanceAt.of_at {ℓ : StableSite} {r : Term signature} (h : stableLocations.At ℓ r) :
    InstanceAt ℓ r := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨fun x => .var (π.forward x), by rw [hπ, Term.rename_eq_subst]⟩

theorem InstanceAt.rename {ℓ : StableSite} {r : Term signature} (ρ : Nat → Nat)
    (h : InstanceAt ℓ r) : InstanceAt ℓ (Term.rename ρ r) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨fun x => Term.rename ρ (θ x), by rw [Term.underlying_rename, hθ, SourceDualDescent.rename_subst]⟩

theorem InstanceAt.of_rename {ℓ : StableSite} {r : Term signature} (π : VariablePermutation)
    (h : InstanceAt ℓ (Term.rename π.forward r)) : InstanceAt ℓ r := by
  have h' := h.rename π.backward
  rwa [Term.rename_backward_forward] at h'

/-- **Located by instances**: `Locations.LocatedAt` for `stableLocations`, with `InstanceAt` in
place of `Locations.At`. -/
def InstanceLocatedAt (L : StableSite → Prop) (Φ : RawConstellation signature) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour selectStable r.value →
    ∃ ℓ, L ℓ ∧ InstanceAt ℓ r.value

theorem instanceLocatedAt_iff_refs {L : StableSite → Prop} {Φ : RawConstellation signature} :
    InstanceLocatedAt L Φ ↔ ∀ (a : Nat × Nat) (v : Term signature), Φ.rayRef a.1 a.2 = some v →
      HasSelectedColour selectStable v → ∃ ℓ, L ℓ ∧ InstanceAt ℓ v :=
  ⟨fun h a v ha hs => by
      obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
      exact h r hs,
    fun h _ r hs => h (_, r.index.val) r.value r.rayRef_eq hs⟩

theorem InstanceLocatedAt.of_presentationEquiv {L : StableSite → Prop}
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ')
    (h : InstanceLocatedAt L Φ) : InstanceLocatedAt L Φ' := by
  intro i r hr
  have hv := e.symm.ray_value r
  obtain ⟨ℓ, hℓ, hat⟩ := h (e.symm.ray r)
    (by rw [hv]; exact (hasSelectedColour_rename selectStable _ _).mpr hr)
  rw [hv] at hat
  exact ⟨ℓ, hℓ, hat.of_rename _⟩

/-- **The instance-based universe `𝒰ⁱ_L`**: the linear base, located by instances at `L`. -/
def IU (L : StableSite → Prop) : PreBehaviour signature :=
  fun Φ => linearBase Φ ∧ InstanceLocatedAt L Φ

/-- **It contains the library's `𝒰_L`**: the change is a relaxation. -/
theorem iu_of_universeAt {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : stableLocations.UniverseAt selectStable linearBase L Φ) : IU L Φ :=
  ⟨h.1, fun r hr => let ⟨ℓ, hℓ, hat⟩ := h.2 r hr; ⟨ℓ, hℓ, InstanceAt.of_at hat⟩⟩

/-- **`O¹` in the instance universe**: `X ⊎ Y ∈ 𝒰ⁱ_L` with exactly one correct saturated class. -/
def IOneAt (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  IU L (X.disjointUnion Y) ∧ (X.disjointUnion Y).SingleClass selectStable

theorem iOneAt_symm {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : IOneAt L X Y) : IOneAt L Y X :=
  ⟨⟨((baseUniverse_linearConstellations selectStable).congr
        (RawConstellation.disjointUnion_comm X Y)).mp h.1.1,
      InstanceLocatedAt.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h.1.2⟩,
    RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h.2⟩

/-- **The negation**: the `IOneAt`-orthogonal taken in `𝒰ⁱ_L`. -/
def ineg (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (IU L) (IOneAt L) A

/-! ## Rays of one sign are never linked -/

theorem not_dual_same_sign {f g : Nat} {hf : signature.colourable f} {hg : signature.colourable g}
    {b : Bool} {u u' : Term signature} (hu : PlainTerm u) (hu' : PlainTerm u') :
    ¬ Dual selectStable (colouredBy f hf b u) (colouredBy g hg b u') := by
  rw [dual_colouredBy_iff hu hu']
  rintro ⟨-, -, h, -⟩
  cases b <;> simp at h

theorem idxRay_not_dual_same (b : Bool) (ℓ ℓ' : StableSite) (i j : Nat) :
    ¬ Dual selectStable (idxRay b ℓ i) (idxRay b ℓ' j) :=
  not_dual_same_sign (plainTerm_idxX i) (plainTerm_idxX j)

/-! ## One star with no link: linear, one class -/

theorem linear_single_of_noDual {Φ : RawConstellation signature}
    (hocc : ∀ j, (Φ j).isSome → j = 0) (h0 : (Φ 0).isSome)
    (hnd : ∀ (a b : Nat × Nat) (v w : Term signature), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w) :
    linearBase Φ ∧ Φ.SingleClass selectStable := by
  have hN : Φ.SupportBelow 1 := fun j hj => by rw [hocc j hj]; omega
  have hone : Φ.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b _ _ _ _ ha hb _ hd _ =>
      absurd hd (hnd a b _ _ ha hb)
  have hlink : Φ.RenamingLinked selectStable := fun s s' hd =>
    absurd hd (hnd (_, s.index.val) (_, s'.index.val) _ _ s.rayRef_eq s'.rayRef_eq)
  have hac : DependencyAcyclic Φ selectStable := fun t _ _ _ => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    exact hnd _ _ _ _ hv hw hd
  have hf : Φ.FiniteClasses selectStable :=
    (hone.finiteClasses_iff_dependencyAcyclic hN hlink).mpr hac
  refine ⟨⟨⟨1, hN⟩, hone, hf⟩, (hone.singleClass_iff hN hlink hac).mpr
    ⟨⟨⟨0, h0⟩⟩, fun o o' => ?_⟩⟩
  rw [hocc _ o.property, hocc _ o'.property]
  exact .refl

/-! ## The constellations -/

/-- The generator `[+ℓ(i·Y)]`. -/
def gen (ℓ : StableSite) (i : Nat) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (idxRay true ℓ i)]

/-- The test `T_ij = [−ℓ(i·U), −ℓ(j·V)]` (one star; its two rays share the variable, which is
immaterial: they are never linked to each other, and the class argument is by the library's
merge, which erases the merged rays). -/
def test (ℓ : StableSite) (i j : Nat) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (idxRay false ℓ i) (idxRay false ℓ j)]

/-- The generic `[+ℓ(X)]` is the library's `posAtom ℓ`. -/
abbrev generic (ℓ : StableSite) : RawConstellation signature :=
  LocatedOneClassConnectivesExamples.posAtom ℓ

theorem gen_rayRef {ℓ : StableSite} {i k t : Nat} {x : Term signature}
    (h : (gen ℓ i).rayRef k t = some x) : k = 0 ∧ t = 0 ∧ x = idxRay true ℓ i := by
  obtain ⟨rfl, ht, rfl⟩ := LocatedOneClassSoundnessExamples.rayRef_single h
  have : t < 1 := ht
  obtain rfl : t = 0 := by omega
  exact ⟨rfl, rfl, rfl⟩

theorem test_rayRef {ℓ : StableSite} {i j k t : Nat} {x : Term signature}
    (h : (test ℓ i j).rayRef k t = some x) :
    k = 0 ∧ ((t = 0 ∧ x = idxRay false ℓ i) ∨ (t = 1 ∧ x = idxRay false ℓ j)) := by
  obtain ⟨rfl, ht, rfl⟩ := LocatedOneClassSoundnessExamples.rayRef_single h
  have : t < 2 := ht
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

theorem one_star_occ {s : RawStar signature} (j : Nat)
    (h : (RawConstellation.ofList [s] j).isSome) : j = 0 := by
  unfold RawConstellation.ofList at h
  rcases j with _ | j
  · rfl
  · simp at h

/-- **`T_ij` and `[+ℓ(i·Y)]` alone are in `𝒰ⁱ_ℓ`**: one star each, no link. -/
theorem test_iu (ℓ : StableSite) (i j : Nat) : IU (· = ℓ) (test ℓ i j) := by
  refine ⟨(linear_single_of_noDual (one_star_occ) rfl fun a b v w ha hb => ?_).1,
    instanceLocatedAt_iff_refs.mpr fun a v ha _ => ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := test_rayRef ha <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := test_rayRef hb <;>
      exact idxRay_not_dual_same _ _ _ _ _
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := test_rayRef ha <;> exact ⟨ℓ, rfl, idxRay_instanceAt _ _ _⟩

theorem gen_iu (ℓ : StableSite) (i : Nat) : IU (· = ℓ) (gen ℓ i) := by
  refine ⟨(linear_single_of_noDual (one_star_occ) rfl fun a b v w ha hb => ?_).1,
    instanceLocatedAt_iff_refs.mpr fun a v ha _ => ?_⟩
  · obtain ⟨-, -, rfl⟩ := gen_rayRef ha
    obtain ⟨-, -, rfl⟩ := gen_rayRef hb
    exact idxRay_not_dual_same _ _ _ _ _
  · obtain ⟨-, -, rfl⟩ := gen_rayRef ha
    exact ⟨ℓ, rfl, idxRay_instanceAt _ _ _⟩

/-- **The generic `[+ℓ(X)]` is in `𝒰ⁱ_ℓ`** (it is in the library's `𝒰_ℓ`). -/
theorem generic_iu (ℓ : StableSite) : IU (· = ℓ) (generic ℓ) :=
  iu_of_universeAt (LocatedOneClassConnectivesExamples.atoms_mem_universe ℓ).2


/-! ## Obligation 1: `T_ij` is a test of `[+ℓ(i·Y)]`, and the generic ray fails it -/

section Obligation1

variable {ℓ : StableSite} {i j : Nat}

/-- `[+ℓ(i·Y)] ⊎ T_ij`. -/
abbrev genTest (ℓ : StableSite) (i j : Nat) : RawConstellation signature :=
  (gen ℓ i).disjointUnion (test ℓ i j)

theorem genTest_rayRef {a : Nat × Nat} {v : Term signature}
    (h : (genTest ℓ i j).rayRef a.1 a.2 = some v) :
    (a = (0, 0) ∧ v = idxRay true ℓ i) ∨ (a = (1, 0) ∧ v = idxRay false ℓ i) ∨
      (a = (1, 1) ∧ v = idxRay false ℓ j) := by
  obtain ⟨k, t⟩ := a
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h₀, rfl, rfl⟩ := gen_rayRef h
    exact .inl ⟨Prod.ext (by show k = 0; omega) rfl, rfl⟩
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h₀, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := test_rayRef h
    · exact .inr (.inl ⟨Prod.ext (by show k = 1; omega) rfl, rfl⟩)
    · exact .inr (.inr ⟨Prod.ext (by show k = 1; omega) rfl, rfl⟩)

/-- **Its only link** is `+ℓ(i·Y)` with `−ℓ(i·U)`: pairwise unification refuses `−ℓ(j·V)`. -/
theorem genTest_dual (hij : i ≠ j) {a b : Nat × Nat} {v w : Term signature}
    (ha : (genTest ℓ i j).rayRef a.1 a.2 = some v) (hb : (genTest ℓ i j).rayRef b.1 b.2 = some w)
    (hd : Dual selectStable v w) : (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) := by
  rcases genTest_rayRef ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases genTest_rayRef hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hd (idxRay_not_dual_same _ _ _ _ _)
  · exact .inl ⟨rfl, rfl⟩
  · exact absurd ((idxRay_dual_iff ℓ i j).mp hd) hij
  · exact .inr ⟨rfl, rfl⟩
  · exact absurd hd (idxRay_not_dual_same _ _ _ _ _)
  · exact absurd hd (idxRay_not_dual_same _ _ _ _ _)
  · exact absurd ((idxRay_dual_iff ℓ i j).mp hd.symm) hij
  · exact absurd hd (idxRay_not_dual_same _ _ _ _ _)
  · exact absurd hd (idxRay_not_dual_same _ _ _ _ _)

theorem genTest_isSome {k : Nat} (h : (genTest ℓ i j k).isSome) : k < 2 := by
  unfold genTest RawConstellation.disjointUnion gen test RawConstellation.ofList at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have : k / 2 < 1 := by simpa using h
    omega
  · simp only [hk, ↓reduceIte] at h
    have : k / 2 < 1 := by simpa using h
    omega

/-- **The link is a merge setup** (#301's `MergeSetup`). -/
theorem genTest_merge (hij : i ≠ j) :
    MergeSetup selectStable (.var 0) (genTest ℓ i j) 0 1 0 0 (unaryStar (idxRay true ℓ i))
      (binaryStar (idxRay false ℓ i) (idxRay false ℓ j)) (idxRay true ℓ i)
      (idxRay false ℓ i) where
  first := rfl
  second := rfl
  ne := by decide
  left := rfl
  right := rfl
  dual := (idxRay_dual_iff ℓ i i).mpr rfl
  erased := not_selected_var 0
  only_left b w hb hd := by
    rcases genTest_dual hij (a := (0, 0)) rfl hb hd with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · cases h
  only_right b w hb hd := by
    rcases genTest_dual hij (a := (1, 0)) rfl hb hd with ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · exact h

/-- The merge: one star `[Z, Z, −ℓ(j·V)]`. -/
abbrev genTestMerged (ℓ : StableSite) (i j : Nat) : RawConstellation signature :=
  (genTest ℓ i j).replaceTwo 0 1 (RawStar.mergeErasing (.var 0) (unaryStar (idxRay true ℓ i)) 0
    (binaryStar (idxRay false ℓ i) (idxRay false ℓ j)) 0)

theorem genTestMerged_isSome {k : Nat} (h : (genTestMerged ℓ i j k).isSome) : k = 0 := by
  unfold genTestMerged RawConstellation.replaceTwo at h
  by_cases h₁ : k = 1
  · simp [h₁] at h
  by_cases h₀ : k = 0
  · exact h₀
  · simp only [h₁, h₀, ↓reduceIte] at h
    have := genTest_isSome h
    omega

theorem genTestMerged_rays {a : Nat × Nat} {v : Term signature}
    (h : (genTestMerged ℓ i j).rayRef a.1 a.2 = some v) : v = .var 0 ∨ v = idxRay false ℓ j := by
  obtain ⟨k, t⟩ := a
  have hk : k = 0 := genTestMerged_isSome (by
    unfold RawConstellation.rayRef at h
    cases hk : genTestMerged ℓ i j k with
    | none => rw [hk] at h; cases h
    | some _ => rfl)
  subst hk
  unfold genTestMerged RawConstellation.rayRef RawConstellation.replaceTwo at h
  simp only [Nat.zero_ne_one, ↓reduceIte] at h
  by_cases ht : t < 3
  · simp only [RawStar.mergeErasing, unaryStar, binaryStar] at h
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp at h
    · exact .inl h.symm
    · exact .inl h.symm
    · exact .inr h.symm
  · simp [RawStar.mergeErasing, unaryStar, binaryStar, ht] at h

/-- **Obligation 1, first half: `T_ij ⊥ [+ℓ(i·Y)]`** in the instance universe at `ℓ`, for
`i ≠ j`: the union is linear and has exactly one correct saturated class. -/
theorem iOneAt_gen_test (hij : i ≠ j) : IOneAt (· = ℓ) (gen ℓ i) (test ℓ i j) := by
  have H := genTest_merge (ℓ := ℓ) hij
  have hlocIdx : indexedLocations.LocatedAt (fun p => p.1 = ℓ) selectStable (genTest ℓ i j) :=
    Locations.locatedAt_iff_refs.mpr fun a v ha _ => by
      rcases genTest_rayRef ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨(ℓ, i), rfl, idxRay_at_indexed _ _ _⟩
      · exact ⟨(ℓ, i), rfl, idxRay_at_indexed _ _ _⟩
      · exact ⟨(ℓ, j), rfl, idxRay_at_indexed _ _ _⟩
  have hloc : InstanceLocatedAt (· = ℓ) (genTest ℓ i j) :=
    instanceLocatedAt_iff_refs.mpr fun a v ha _ => by
      rcases genTest_rayRef ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        exact ⟨ℓ, rfl, idxRay_instanceAt _ _ _⟩
  have hN : (genTest ℓ i j).SupportBelow 2 := fun _ h => genTest_isSome h
  have hone : (genTest ℓ i j).AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha hb hc hd hd' => by
      rcases genTest_dual hij ha hb hd with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;>
        rcases genTest_dual hij ha hc hd' with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
      · rfl
      · exact absurd (h₁.symm.trans h₂) (by decide)
      · exact absurd (h₁.symm.trans h₂) (by decide)
      · rfl
  have hm := linear_single_of_noDual (Φ := genTestMerged ℓ i j) (fun _ h => genTestMerged_isSome h)
    rfl fun a b v w ha hb hd => by
      rcases genTestMerged_rays ha with rfl | rfl
      · exact not_selected_var 0 hd.1
      · rcases genTestMerged_rays hb with rfl | rfl
        · exact not_selected_var 0 hd.2.1
        · exact idxRay_not_dual_same _ _ _ _ _ hd
  exact ⟨⟨(H.linearConstellations_iff hlocIdx).mpr hm.1, hloc⟩,
    (H.singleClass_iff hlocIdx hN hone).mpr hm.2⟩

/-- **Obligation 1, second half: the generic `+ℓ(X)` has two partners in `T_ij`**, `−ℓ(i·U)` and
`−ℓ(j·V)`, for any `i`, `j`: pairwise unification accepts both links. -/
theorem test_generic_two_partners (ℓ : StableSite) (i j : Nat) :
    ¬ ((test ℓ i j).disjointUnion (generic ℓ)).AtMostOnePartner selectStable := by
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro h
  have := h (1, 0) (0, 0) (0, 1) (stableRay true ℓ) (idxRay false ℓ i) (idxRay false ℓ j) rfl rfl
    rfl (stableRay_dual_idxRay ℓ i) (stableRay_dual_idxRay ℓ j)
  simp at this

/-- **So `[+ℓ(X)] ⊎ T_ij` is not even in the linear base.** -/
theorem not_iOneAt_test_generic (L : StableSite → Prop) (ℓ : StableSite) (i j : Nat) :
    ¬ IOneAt L (test ℓ i j) (generic ℓ) := fun h =>
  test_generic_two_partners ℓ i j h.1.1.2.1

/-- **`Ω_i = {[+ℓ(i·Y)]}^⊥⊥`** in the instance universe at `ℓ`. -/
def Ω (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  ineg (· = ℓ) (ineg (· = ℓ) (· = gen ℓ i))

/-- **`T_ij ∈ Ω_i^⊥`** (`= {[+ℓ(i·Y)]}^⊥`), for `i ≠ j`. -/
theorem test_mem_neg (hij : i ≠ j) : ineg (· = ℓ) (· = gen ℓ i) (test ℓ i j) :=
  ⟨test_iu ℓ i j, fun _ hg => hg ▸ iOneAt_gen_test hij⟩

theorem gen_mem : Ω i ℓ (gen ℓ i) :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => iOneAt_symm)
    (fun _ h => h ▸ gen_iu ℓ i) _ rfl

/-- **Obligation 1: `[+ℓ(X)] ∉ Ω_i`**, for any `j ≠ i`: it fails the test `T_ij`. -/
theorem generic_not_mem (hij : i ≠ j) : ¬ Ω i ℓ (generic ℓ) := fun h =>
  not_iOneAt_test_generic _ ℓ i j (h.2 _ (test_mem_neg hij))

/-- **Variant (V0): with `[+ℓ(X)]` added as a generator, `T_ij` is no longer a test.** -/
theorem test_not_mem_neg_augmented (L : StableSite → Prop) :
    ¬ ineg L (fun Φ => Φ = gen ℓ i ∨ Φ = generic ℓ) (test ℓ i j) := fun h =>
  not_iOneAt_test_generic L ℓ i j (iOneAt_symm (h.2 _ (.inr rfl)))

end Obligation1


/-! ## Obligation 2: the generic wire does not realise the typed axiom -/

section Obligation2

variable {i j : Nat} {u v : SequentVertex}

/-- **The tests of `Xᵢ` at `u`**: `¬Ω_i` at `u`'s address site (`OneClassBasis.tests` at an
atom). -/
def iTestsAtom (i : Nat) (u : SequentVertex) : PreBehaviour signature :=
  ineg (addressSite u) (Ω i (.address u))

/-- **The tests of `Xᵢ^⊥` at `v`**: `¬¬Ω_i` at `v`'s address site. -/
def iTestsNegAtom (i : Nat) (v : SequentVertex) : PreBehaviour signature :=
  ineg (addressSite v) (ineg (addressSite v) (Ω i (.address v)))

/-- **`⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v` in the instance universe**: the library's
`OneClassBasis.placed [(.atom i, u), (.negAtom i, v)]`, with `ineg` for `negOneAt`. -/
def iAxiomPar (i : Nat) (u v : SequentVertex) : PreBehaviour signature :=
  ineg (placedSites [(.atom i, u), (.negAtom i, v)])
    ((iTestsAtom i u).pretensor
      ((iTestsNegAtom i v).pretensor fun Φ => Φ = emptyConstellation signature))

/-- **`OneClassBasis.AxiomRealised` for `Ω` in the instance universe.** -/
def IAxiomRealised : Prop :=
  ∀ i u v, u ≠ v → iAxiomPar i u v (oneLinkingVehicle [(u, v)])

/-- **`T_ij` at `u` is a test of `Xᵢ` at `u`**, for `i ≠ j`. -/
theorem test_mem_iTestsAtom (hij : i ≠ j) : iTestsAtom i u (test (.address u) i j) :=
  ⟨test_iu _ i j, fun _ hm => iOneAt_symm (hm.2 _ (test_mem_neg hij))⟩

/-- **The generator at `v` is a test of `Xᵢ^⊥` at `v`.** -/
theorem gen_mem_iTestsNegAtom : iTestsNegAtom i v (gen (.address v) i) :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => iOneAt_symm) (fun _ h => h.1) _ gen_mem

/-- **The failing test**: `T_ij` at `u`, with `[+s_v(i·Y)]` at `v`. -/
abbrev wireTest (i j : Nat) (u v : SequentVertex) : RawConstellation signature :=
  (test (.address u) i j).disjointUnion
    ((gen (.address v) i).disjointUnion (emptyConstellation signature))

theorem wireTest_mem (hij : i ≠ j) :
    ((iTestsAtom i u).pretensor
      ((iTestsNegAtom i v).pretensor fun Φ => Φ = emptyConstellation signature))
      (wireTest i j u v) :=
  ⟨_, _, test_mem_iTestsAtom hij, ⟨_, _, gen_mem_iTestsNegAtom, rfl, rfl⟩, rfl⟩

/-- **The wire's positive end `+s_u(X)` has two partners in the test**, `−s_u(i·U)` and
`−s_u(j·V)`. -/
theorem wire_two_partners (i j : Nat) (u v : SequentVertex) :
    ¬ ((wireTest i j u v).disjointUnion (oneLinkingVehicle [(u, v)])).AtMostOnePartner
      selectStable := by
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro h
  have := h (1, 0) (0, 0) (0, 1) (stableRay true (.address u)) (idxRay false (.address u) i)
    (idxRay false (.address u) j) rfl rfl rfl (stableRay_dual_idxRay _ i)
    (stableRay_dual_idxRay _ j)
  simp at this

/-- **Obligation 2 fails: the generic wire `[+s_u(X), −s_v(X)]` is not in `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v`**
in the instance universe, for `Ω_i = {[+s_w(i·Y)]}^⊥⊥`: the test `T_ij ⊎ [+s_v(i·Y)]` (any
`j ≠ i`) gives its positive end two partners. -/
theorem wire_not_realised (hij : i ≠ j) : ¬ iAxiomPar i u v (oneLinkingVehicle [(u, v)]) :=
  fun h => wire_two_partners i j u v (h.2 _ (wireTest_mem hij)).1.1.2.1

theorem not_iAxiomRealised : ¬ IAxiomRealised := fun h =>
  wire_not_realised (i := 0) (j := 1) (u := (0, [])) (v := (1, [])) (by decide)
    (h 0 (0, []) (1, []) (by decide))

end Obligation2

end TranscendentalSyntax.MLL.ProbeB2


/-!
# Probe (experiment only, #58 C3): (V0), the generic generator added to the basis

The universe, the relation and the negation are the previous experiment's `IU`, `IOneAt` and
`ineg` (instances in place of renamings at stable sites; the library's `Dual`, `AtMostOnePartner`,
linear base, `SingleClass`, `orthogonalIn` and `pretensor` unchanged). The basis is
`Ω'_i = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` (`Ω'`), the wire the index-free `[+s_u(X), −s_v(X)]` (`wire`).

- **Classes are components without renaming links** (`classes_components`, `singleClass_iff`,
  `finiteClasses_of_acyclic`): the library's argument, with every diagram made correct by one
  variable per ray and an assignment on the stars solving the links (#209's `LinksSolvedBy`) in
  place of renaming links.
- **Item 1** (`wire_iff`, `reloc_iff`, `transport_iff`): for one-ray stars with payloads having the
  one variable `0`, `[−s_u(t)] ⊎ (W ⊎ [+s_v(s)])` and `[−s_u(t)] ⊎ [+s_u(s)]` are each one class
  exactly when `t` and `s` unify. When they do not, the wire union has no correct saturated class
  (`unif_of_class`).
- **Item 2** (`negS_test_iff`, `twoTest_mem`, `not_mem_instance`, `typed_passes_oneRay`): the
  one-ray tests are the `[−ℓ(t)]` with `t` unifying with `i·Y`; a test may carry a positive ray of
  another index; a member's payload must unify with every test payload; the typed axiom passes
  against every one-ray test and both generators.
- **Item 3** (`mistyped_pieces`, `mistyped_iu`, `mistyped_no_class`, `mistyped_rejected`): the
  mistyped axiom is rejected over `Ω'`.

Counting classes, ray-injective execution, stable sites with instance payloads; not ES2022
Def 6.1 or Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0

open SourceStellar AtomSeparationExamples ProbeB2 LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples

/-! ## Classes are components when one assignment on the stars solves the links

The library's `AtMostOnePartner.singleClass_iff` asks for renaming links only to know that every
diagram is correct. Here that is obtained from rays with the one variable `0` and an assignment on
the stars solving the links (`RawConstellation.LinksSolvedBy`, #209/ExecutionMatching), which
covers links that unify without being renamings. -/

section Classes

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

theorem oneVariable_eraseUnlinked (hU : Φ.OneVariable) : (Φ.eraseUnlinked B).OneVariable := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i r
  rw [RawConstellation.eraseUnlinked_value (r.across hc.symm.shape) r rfl]
  obtain ⟨h0, hx⟩ := hU (r.across hc.symm.shape)
  unfold RawConstellation.eraseIfUnlinked
  split
  · exact ⟨h0, hx⟩
  · exact ⟨h0.underlying, fun x h => hx x h.of_underlying⟩

theorem linksSolvedBy_eraseUnlinked {κ : Nat → Term σ} (h : Φ.LinksSolvedBy B κ) :
    (Φ.eraseUnlinked B).LinksSolvedBy B κ := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i j s s' hd
  have h' := h (s.across hc.symm.shape) (s'.across hc.symm.shape)
    ((hc.dual_iff _ _ s s' rfl rfl).mpr hd)
  rw [RawConstellation.eraseUnlinked_value (s.across hc.symm.shape) s rfl,
    RawConstellation.eraseUnlinked_value (s'.across hc.symm.shape) s' rfl,
    RawConstellation.underlying_eraseIfUnlinked, RawConstellation.underlying_eraseIfUnlinked]
  exact h'

/-- **One variable and an assignment solving the links make every diagram correct.** -/
theorem diagramsCorrect_of_linksSolvedBy (hU : Φ.OneVariable) {κ : Nat → Term σ}
    (h : Φ.LinksSolvedBy B κ) : Φ.DiagramsCorrect B :=
  fun δ => DiagramOver.correct2022_of_linksSolvedBy _ hU
    (RawConstellation.LinksSolvedBy.diagram (δ := presentedDiagramOver δ) h)

/-- **Classes are components**, as `AtMostOnePartner.classes_components`, with one variable and an
assignment solving the links in place of renaming links. -/
theorem classes_components (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hU : Φ.OneVariable) {κ : Nat → Term σ} (hκ : Φ.LinksSolvedBy B κ)
    (hacyc : DependencyAcyclic Φ B) :
    ∃ f : Φ.Occurrence → RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      (∀ d, ∃ o, f o = d) ∧ ∀ o o', f o = f o' ↔ Φ.LinkReach B o.val o'.val := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  have hp := hc.linkPattern
  let E := Φ.eraseUnlinked B
  have hNE : E.SupportBelow N := hN.eraseUnlinked
  have hup : E.UniquePartners B := hone.uniquePartners_eraseUnlinked
  have hcorr : E.DiagramsCorrect B :=
    diagramsCorrect_of_linksSolvedBy (oneVariable_eraseUnlinked hU) (linksSolvedBy_eraseUnlinked hκ)
  have hacE : DependencyAcyclic E B := DependencyAcyclic.of_linkPattern hp.symm hacyc
  have htree : ∀ o : E.Occurrence, E.TreeComponent B N o.val := fun o => hacE.treeComponent N o.val
  let bij := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
  let toE : Φ.Occurrence → E.Occurrence := fun o =>
    ⟨o.val, RawConstellation.occurs_of_shape hc.shape o.property⟩
  refine ⟨fun o => bij.backward (E.componentClassOf hNE hup hcorr (toE o)), fun d => ?_,
    fun o o' => ?_⟩
  · obtain ⟨o, ho⟩ := E.exists_eq_componentClassOf hNE hup hcorr htree (bij.forward d)
    refine ⟨⟨o.val, RawConstellation.occurs_of_shape hc.symm.shape o.property⟩, ?_⟩
    show bij.backward _ = d
    have : toE ⟨o.val, RawConstellation.occurs_of_shape hc.symm.shape o.property⟩ = o := rfl
    rw [this, ← ho, bij.leftInv]
  · constructor
    · intro h
      have h' := congrArg bij.forward h
      rw [bij.rightInv, bij.rightInv, E.componentClassOf_eq_iff hNE hup hcorr htree] at h'
      exact h'.of_linkPattern hp.symm
    · intro h
      show bij.backward _ = bij.backward _
      rw [(E.componentClassOf_eq_iff hNE hup hcorr htree (toE o) (toE o')).mpr
        (h.of_linkPattern hp)]

/-- **One class exactly when one component**, with one variable and an assignment solving the
links in place of renaming links. -/
theorem singleClass_iff (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hU : Φ.OneVariable) {κ : Nat → Term σ} (hκ : Φ.LinksSolvedBy B κ)
    (hacyc : DependencyAcyclic Φ B) :
    Φ.SingleClass B ↔
      Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val := by
  obtain ⟨f, hsurj, hiff⟩ := classes_components hN hone hU hκ hacyc
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨o, -⟩ := hsurj d
    exact ⟨⟨o⟩, fun o o' => (hiff o o').mp ((hd _).trans (hd _).symm)⟩
  · rintro ⟨⟨o⟩, h⟩
    exact ⟨f o, fun d => by
      obtain ⟨o', rfl⟩ := hsurj d
      exact (hiff o' o).mpr (h o' o)⟩

/-- **Finitely many classes when acyclic**, with one variable and an assignment solving the
links. -/
theorem finiteClasses_of_acyclic (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hU : Φ.OneVariable) {κ : Nat → Term σ} (hκ : Φ.LinksSolvedBy B κ)
    (hacyc : DependencyAcyclic Φ B) : Φ.FiniteClasses B := by
  obtain ⟨f, hsurj, -⟩ := classes_components hN hone hU hκ hacyc
  classical
  refine ⟨(List.range N).filterMap fun i => if hi : (Φ i).isSome then some (f ⟨i, hi⟩) else none,
    fun d => ?_⟩
  obtain ⟨o, rfl⟩ := hsurj d
  rw [List.mem_filterMap]
  exact ⟨o.val, List.mem_range.mpr (hN o.val o.property), by simp [o.property]⟩

/-- **At most one partner is reflected by a pattern of links.** -/
theorem atMostOnePartner_of_linkPattern {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (h : R.LinkPattern R' S S') (h' : R'.AtMostOnePartner S') : R.AtMostOnePartner S := by
  intro i j j' r s s' hs hs'
  exact h' (r.across h.shape) (s.across h.shape) (s'.across h.shape)
    ((h.dual_iff r s _ _ rfl rfl).mp hs) ((h.dual_iff r s' _ _ rfl rfl).mp hs')

theorem supportBelow_of_shape {R R' : RawConstellation σ}
    (h : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst) (hN : R'.SupportBelow N) :
    R.SupportBelow N := fun i hi => hN i (RawConstellation.occurs_of_shape h hi)

theorem shape_disjointUnion {X X' Y Y' : RawConstellation σ}
    (hX : ∀ i, (X i).map Sigma.fst = (X' i).map Sigma.fst)
    (hY : ∀ i, (Y i).map Sigma.fst = (Y' i).map Sigma.fst) :
    ∀ i, ((X.disjointUnion Y) i).map Sigma.fst = ((X'.disjointUnion Y') i).map Sigma.fst := by
  intro i
  unfold RawConstellation.disjointUnion
  split
  · exact hX _
  · exact hY _

end Classes

/-! ## Rays with any payload, and unification of payloads -/

/-- **The ray `±ℓ(t)`.** `stableRay b ℓ` is `ray b ℓ X`, and `idxRay b ℓ i` is `ray b ℓ (i·X)`. -/
def ray (b : Bool) (ℓ : StableSite) (t : Term signature) : Term signature :=
  colouredBy ℓ.colour ℓ.colour_colourable b t

/-- **A payload with the one variable `0`**: plain, with `0` and no other variable. -/
def OneVar (t : Term signature) : Prop :=
  PlainTerm t ∧ t.HasVar 0 ∧ ∀ x, t.HasVar x → x = 0

theorem oneVar_X : OneVar X := ⟨plainTerm_X, rfl, fun _ h => h.symm⟩

theorem oneVar_idx (i : Nat) : OneVar (dot (idxTerm i) X) := by
  refine ⟨plainTerm_idxX i, ⟨⟨1, by decide⟩, rfl⟩, fun x hx => ?_⟩
  obtain ⟨⟨k, hk⟩, h⟩ := hx
  match k, hk, h with
  | 0, _, h => exact absurd h (hasVar_idxTerm x i)
  | 1, _, h => exact h.symm

/-- **Two payloads unify** once their variables are kept apart: two substitutions make them
equal. -/
def Unif (t s : Term signature) : Prop :=
  ∃ α β : Nat → Term signature, Term.subst α t = Term.subst β s

theorem Unif.symm {t s : Term signature} (h : Unif t s) : Unif s t :=
  let ⟨α, β, e⟩ := h; ⟨β, α, e.symm⟩

theorem subst_var_self (t : Term signature) : Term.subst (fun x => .var x) t = t := by
  have := Term.rename_eq_subst (σ := signature) id t
  rw [Term.rename_id] at this
  exact this.symm

/-- **The variable unifies with every payload.** -/
theorem unif_X (s : Term signature) : Unif X s := ⟨fun _ => s, fun x => .var x, by
  rw [subst_var_self]; rfl⟩

theorem subst_underlying_ray (θ : Nat → Term signature) (b : Bool) (ℓ : StableSite)
    {t : Term signature} (ht : PlainTerm t) :
    Term.subst θ (Term.underlying (ray b ℓ t)) =
      .app (.plain ℓ.colour) (fun _ => Term.subst θ t) := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.subst θ (Term.underlying t)) = _
  rw [PlainTerm.underlying_eq ht]

/-- **`±ℓ(t)` and `∓ℓ'(s)` are linked exactly when `ℓ = ℓ'`, the signs are opposite and the
payloads unify.** -/
theorem dual_ray_iff {b b' : Bool} {ℓ ℓ' : StableSite} {t s : Term signature}
    (ht : PlainTerm t) (hs : PlainTerm s) :
    Dual selectStable (ray b ℓ t) (ray b' ℓ' s) ↔ b = !b' ∧ ℓ = ℓ' ∧ Unif t s := by
  unfold ray
  rw [dual_colouredBy_iff ht hs, PlainTerm.opposite_eq (PlainTerm.rename _ hs)]
  constructor
  · rintro ⟨-, -, hb, hc, θ, hθ⟩
    refine ⟨hb, StableSite.colour_injective hc, fun x => θ (2 * x), fun x => θ (2 * x + 1), ?_⟩
    rw [Term.subst_rename, Term.subst_rename] at hθ
    exact hθ
  · rintro ⟨hb, rfl, α, β, e⟩
    refine ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, hb, rfl, fun x => if x % 2 = 0 then α (x / 2) else β (x / 2), ?_⟩
    rw [Term.subst_rename, Term.subst_rename]
    have h1 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x)) = α :=
      funext fun x => by
        show (if 2 * x % 2 = 0 then α (2 * x / 2) else β (2 * x / 2)) = α x
        simp only [show 2 * x % 2 = 0 by omega, ↓reduceIte, show 2 * x / 2 = x by omega]
    have h2 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x + 1)) = β :=
      funext fun x => by
        show (if (2 * x + 1) % 2 = 0 then α ((2 * x + 1) / 2) else β ((2 * x + 1) / 2)) = β x
        simp only [show ¬ (2 * x + 1) % 2 = 0 by omega, ↓reduceIte,
          show (2 * x + 1) / 2 = x by omega]
    rw [h1, h2]
    exact e

theorem ray_instanceAt (b : Bool) (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    InstanceAt ℓ (ray b ℓ t) := by
  refine ⟨fun _ => t, ?_⟩
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) =
    Term.app (.plain ℓ.colour) (fun _ => t)
  rw [PlainTerm.underlying_eq ht]

theorem ray_hasVar_iff {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat} :
    (ray b ℓ t).HasVar x ↔ t.HasVar x := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨⟨0, by show 0 < signature.arity ℓ.colour; rw [arity_colour]; decide⟩, h⟩

theorem ray_oneVar {b : Bool} {ℓ : StableSite} {t : Term signature} (ht : OneVar t) :
    (ray b ℓ t).HasVar 0 ∧ ∀ x, (ray b ℓ t).HasVar x → x = 0 :=
  ⟨ray_hasVar_iff.mpr ht.2.1, fun x h => ht.2.2 x (ray_hasVar_iff.mp h)⟩

/-- **With one variable each, unifiable payloads have one common instance** by substitutions
constant on the variables. -/
theorem Unif.const {t s : Term signature} (ht : OneVar t) (hs : OneVar s) (h : Unif t s) :
    ∃ α β : Term signature, Term.subst (fun _ => α) t = Term.subst (fun _ => β) s := by
  obtain ⟨α, β, e⟩ := h
  refine ⟨α 0, β 0, ?_⟩
  rw [Term.subst_congr_hasVar (fun _ => α 0) α (fun x hx => by rw [ht.2.2 x hx]),
    Term.subst_congr_hasVar (fun _ => β 0) β (fun x hx => by rw [hs.2.2 x hx])]
  exact e

/-- **`i·X` and `j·X` unify exactly when `i = j`.** -/
theorem unif_idx_iff (i j : Nat) : Unif (dot (idxTerm i) X) (dot (idxTerm j) X) ↔ i = j := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [subst_dot, subst_dot, subst_idxTerm, subst_idxTerm] at e
    exact idxTerm_injective (dot_inj e).1
  · rintro rfl
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩

/-! ## One-ray stars -/

/-- `[−ℓ(t)]`. -/
def negS (ℓ : StableSite) (t : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (ray false ℓ t)]

/-- `[+ℓ(s)]`. -/
def posS (ℓ : StableSite) (s : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (ray true ℓ s)]

theorem unary_shape (x y : Term signature) :
    ∀ i, (RawConstellation.ofList [unaryStar x] i).map Sigma.fst =
      (RawConstellation.ofList [unaryStar y] i).map Sigma.fst
  | 0 => rfl
  | _ + 1 => by simp [RawConstellation.ofList]

theorem unary_rayRef {x v : Term signature} {k p : Nat}
    (h : (RawConstellation.ofList [unaryStar x]).rayRef k p = some v) : k = 0 ∧ p = 0 ∧ v = x := by
  obtain ⟨rfl, hp, rfl⟩ := LocatedOneClassSoundnessExamples.rayRef_single h
  have : p < 1 := hp
  obtain rfl : p = 0 := by omega
  exact ⟨rfl, rfl, rfl⟩


/-! ## Saturated diagrams: a ray that can be linked is linked

Copied from `Calibration.LocatedBehavioursExamples` (`edge_at_port`, `incident_of_dual`), which
states them for its own signature. -/

section Diagrams

variable {Ψ : RawConstellation signature} (δ : PresentedDiagram Ψ selectStable)

theorem edge_at_port
    {θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm signature (Fin δ.presentation.graph.vertexCount)}
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    (hinc : PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩) :
    ∃ (w : Fin δ.presentation.graph.vertexCount) (s : IndexedRay Ψ (δ.presentation.map.vertex w)),
      (Dual selectStable r.value s.value ∨ Dual selectStable s.value r.value) ∧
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
    {j : Nat} (s : IndexedRay Ψ j) (hd : Dual selectStable r.value s.value) :
    PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩ :=
  Classical.byContradiction fun h => hsat _ h ⟨true, ⟨_, j, r, s, hd⟩, rfl, rfl⟩

end Diagrams

/-- **Forgetting scopes**: a scoped term read as a term, each variable keeping its name. -/
def forget {V : Type} : ScopedTerm signature V → Term signature
  | .var _ x => .var x
  | .app h args => .app h (fun i => forget (args i))

theorem forget_subst_fromTerm {V : Type} (θ : V → Nat → ScopedTerm signature V) (w : V)
    (t : Term signature) :
    forget (ScopedTerm.subst θ (ScopedTerm.fromTerm w t)) =
      Term.subst (fun x => forget (θ w x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => forget (ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i)))) =
        Term.app head (fun i => Term.subst _ (args i))
      exact congrArg (Term.app head) (funext ih)

theorem unary_arg_inj {c : Nat} {a b : Term signature} (hc : 0 < signature.arity c)
    (h : (Term.app (.plain c) (fun _ => a) : Term signature) = .app (.plain c) (fun _ => b)) :
    a = b := by
  injection h with _ h2
  exact congrFun h2 ⟨0, hc⟩

theorem arity_site (ℓ : StableSite) : 0 < signature.arity ℓ.colour := by
  rw [arity_colour]; decide

/-! ## Item 1: the generic wire against one-ray stars -/

section Transport

variable {u v : SequentVertex}

/-- The index-free wire `W_{u,v} = [+s_u(X), −s_v(X)]`, the library's polarised link star. -/
abbrev wire (u v : SequentVertex) : RawConstellation signature := oneLinkingVehicle [(u, v)]

/-- `[−s_u(t)] ⊎ (W_{u,v} ⊎ [+s_v(s)])`. -/
abbrev wireUnion (u v : SequentVertex) (t s : Term signature) : RawConstellation signature :=
  (negS (.address u) t).disjointUnion ((wire u v).disjointUnion (posS (.address v) s))

/-- `[−ℓ(t)] ⊎ [+ℓ(s)]`: direct interaction at one site. -/
abbrev relocUnion (ℓ : StableSite) (t s : Term signature) : RawConstellation signature :=
  (negS ℓ t).disjointUnion (posS ℓ s)

theorem wire_rayRef {t s : Term signature} {k p : Nat} {x : Term signature}
    (h : (wireUnion u v t s).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray false (.address u) t) ∨
      (k = 1 ∧ p = 0 ∧ x = ray true (.address u) X) ∨
      (k = 1 ∧ p = 1 ∧ x = ray false (.address v) X) ∨
      (k = 3 ∧ p = 0 ∧ x = ray true (.address v) s) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · simp only [hk, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hk' : k / 2 % 2 = 0
    · simp only [hk', ↓reduceIte] at h
      obtain ⟨h0, hp, rfl⟩ := LocatedOneClassSoundnessExamples.rayRef_single
        (s := oneLinkStar u v) h
      have hk1 : k = 1 := by omega
      have hp2 : p < 2 := hp
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact .inr (.inl ⟨hk1, rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨hk1, rfl, rfl⟩))
    · simp only [hk', ↓reduceIte] at h
      obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
      exact .inr (.inr (.inr ⟨by omega, rfl, rfl⟩))

theorem wire_isSome {t s : Term signature} {k : Nat} (h : (wireUnion u v t s k).isSome) :
    k = 0 ∨ k = 1 ∨ k = 3 := by
  replace h : ((negS (.address u) t).disjointUnion ((wire u v).disjointUnion
    (posS (.address v) s)) k).isSome := h
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp at this
    omega
  · simp only [hk, ↓reduceIte] at h
    by_cases hk' : k / 2 % 2 = 0
    · simp only [hk', ↓reduceIte] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp at this
      omega
    · simp only [hk', ↓reduceIte] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp at this
      omega

/-- The links of `[−s_u(t)] ⊎ (W ⊎ [+s_v(s)])`, by star and position: `a`–`W⁺` and `W⁻`–`b`. -/
def wireLinks (a b : Nat × Nat) : Prop :=
  (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
    (a = (1, 1) ∧ b = (3, 0)) ∨ (a = (3, 0) ∧ b = (1, 1))

theorem unif_X_right (t : Term signature) : Unif t X := (unif_X t).symm

/-- **The links of the wire union do not depend on the payloads**: `+s_u(X)` links with `−s_u(t)`
and `−s_v(X)` with `+s_v(s)`, whatever `t` and `s`, and nothing else is linked. -/
theorem wire_dual_iff (huv : u ≠ v) {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s)
    {a b : Nat × Nat} {x y : Term signature}
    (ha : (wireUnion u v t s).rayRef a.1 a.2 = some x)
    (hb : (wireUnion u v t s).rayRef b.1 b.2 = some y) :
    Dual selectStable x y ↔ wireLinks a b := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hX := plainTerm_X
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases wire_rayRef ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases wire_rayRef hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    (first
      | rw [dual_ray_iff ht ht] | rw [dual_ray_iff ht hX] | rw [dual_ray_iff ht hs]
      | rw [dual_ray_iff hX ht] | rw [dual_ray_iff hX hX] | rw [dual_ray_iff hX hs]
      | rw [dual_ray_iff hs ht] | rw [dual_ray_iff hs hX] | rw [dual_ray_iff hs hs]) <;>
    simp [wireLinks, hne, hne.symm, unif_X, unif_X_right]

/-- **Two wire unions have the same pattern of links**, whatever their payloads. -/
theorem wire_linkPattern (huv : u ≠ v) {t s t' s' : Term signature} (ht : PlainTerm t)
    (hs : PlainTerm s) (ht' : PlainTerm t') (hs' : PlainTerm s') :
    (wireUnion u v t s).LinkPattern (wireUnion u v t' s') selectStable selectStable where
  shape := shape_disjointUnion (unary_shape _ _)
    (shape_disjointUnion (fun _ => rfl) (unary_shape _ _))
  dual_iff r q r' q' hr hq := by
    rw [wire_dual_iff huv ht hs (a := (_, r.index.val)) (b := (_, q.index.val)) r.rayRef_eq
      q.rayRef_eq, wire_dual_iff huv ht' hs' (a := (_, r'.index.val)) (b := (_, q'.index.val))
      r'.rayRef_eq q'.rayRef_eq, hr, hq]

/-- **The stable proxy** `[−s_u(X)] ⊎ (W ⊎ [+s_v(X)])` is one class in the library's `𝒰` (#350's
`oneAt_linkGen`), so it is acyclic and connected. -/
theorem proxy_facts (huv : u ≠ v) :
    ∃ N, (wireUnion u v X X).SupportBelow N ∧
      (wireUnion u v X X).AtMostOnePartner selectStable ∧
      DependencyAcyclic (wireUnion u v X X) selectStable ∧
      ∀ o o' : (wireUnion u v X X).Occurrence,
        (wireUnion u v X X).LinkReach selectStable o.val o'.val := by
  have h := oneAt_linkGen huv (oneAt_atom (.address u) (L := addressSite u) rfl)
  obtain ⟨N, hN⟩ := h.1.1.1
  have hone : (wireUnion u v X X).AtMostOnePartner selectStable := h.1.1.2.1
  have hlink : (wireUnion u v X X).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked h.1.2
  have hac := hone.dependencyAcyclic_of_singleClass hN hlink h.2
  exact ⟨N, hN, hone, hac, ((hone.singleClass_iff hN hlink hac).mp h.2).2⟩

/-- **Item 1, wire side, unifiable payloads**: if `t` and `s` unify, then
`[−s_u(t)] ⊎ (W_{u,v} ⊎ [+s_v(s)])` is in `𝒰ⁱ_{u,v}` and one class. The links `+s_u(X)`–`−s_u(t)`
and `−s_v(X)`–`+s_v(s)` are not renamings in general; every diagram is correct by the assignment
`α`, `t[α]`, `β` on the three stars (`singleClass_iff` above). -/
theorem wire_iOneAt (huv : u ≠ v) {t s : Term signature} (ht : OneVar t) (hs : OneVar s)
    (h : Unif t s) :
    IOneAt (sitesUnion (addressSite u) (addressSite v)) (negS (.address u) t)
      ((wire u v).disjointUnion (posS (.address v) s)) := by
  obtain ⟨N, hN, hone, hac, hreach⟩ := proxy_facts huv
  have hp := wire_linkPattern huv ht.1 hs.1 plainTerm_X plainTerm_X
  have hN' := supportBelow_of_shape hp.shape hN
  have hone' : (wireUnion u v t s).AtMostOnePartner selectStable :=
    atMostOnePartner_of_linkPattern hp hone
  have hac' := DependencyAcyclic.of_linkPattern hp hac
  have hU : (wireUnion u v t s).OneVariable := fun r => by
    rcases wire_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact ray_oneVar ht
    · exact ray_oneVar oneVar_X
    · exact ray_oneVar oneVar_X
    · exact ray_oneVar hs
  obtain ⟨α, β, e⟩ := h.const ht hs
  let κ : Nat → Term signature := fun k =>
    if k = 0 then α else if k = 1 then Term.subst (fun _ => α) t else β
  have hκ : (wireUnion u v t s).LinksSolvedBy selectStable κ := by
    intro i j r q hd
    have hl := (wire_dual_iff huv ht.1 hs.1 (a := (i, r.index.val)) (b := (j, q.index.val))
      r.rayRef_eq q.rayRef_eq).mp hd
    rcases wire_rayRef r.rayRef_eq with ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ |
        ⟨hi, hri, hrv⟩ <;>
      rcases wire_rayRef q.rayRef_eq with ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ |
        ⟨hj, hqi, hqv⟩ <;>
      subst hi hj <;> rw [hri, hqi] at hl <;> (try simp [wireLinks] at hl) <;> rw [hrv, hqv]
    · rw [subst_underlying_ray _ _ _ ht.1, subst_underlying_ray _ _ _ plainTerm_X]; rfl
    · rw [subst_underlying_ray _ _ _ ht.1, subst_underlying_ray _ _ _ plainTerm_X]; rfl
    · rw [subst_underlying_ray _ _ _ hs.1, subst_underlying_ray _ _ _ plainTerm_X]
      show Term.app _ (fun _ => Term.subst (fun _ => α) t) = Term.app _ (fun _ => Term.subst _ s)
      rw [e]; rfl
    · rw [subst_underlying_ray _ _ _ hs.1, subst_underlying_ray _ _ _ plainTerm_X]
      show Term.app _ (fun _ => Term.subst _ s) = Term.app _ (fun _ => Term.subst (fun _ => α) t)
      rw [e]; rfl
  have hfin := finiteClasses_of_acyclic hN' hone' hU hκ hac'
  refine ⟨⟨⟨⟨N, hN'⟩, hone', hfin⟩, instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩, ?_⟩
  · rcases wire_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨_, .inl rfl, ray_instanceAt _ _ ht.1⟩
    · exact ⟨_, .inl rfl, ray_instanceAt _ _ plainTerm_X⟩
    · exact ⟨_, .inr rfl, ray_instanceAt _ _ plainTerm_X⟩
    · exact ⟨_, .inr rfl, ray_instanceAt _ _ hs.1⟩
  · exact (singleClass_iff hN' hone' hU hκ hac').mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' =>
      (hreach ⟨o.val, RawConstellation.occurs_of_shape hp.shape o.property⟩
        ⟨o'.val, RawConstellation.occurs_of_shape hp.shape o'.property⟩).of_linkPattern hp.symm⟩

theorem wireLinks_symm {a b : Nat × Nat} (h : wireLinks a b) : wireLinks b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr (.inl ⟨h2, h1⟩)
  · exact .inl ⟨h2, h1⟩
  · exact .inr (.inr (.inr ⟨h2, h1⟩))
  · exact .inr (.inr (.inl ⟨h2, h1⟩))

/-- **Item 1, wire side, converse: every correct saturated class unifies the payloads.** A
saturated diagram uses every ray that can be linked (`rayInjectiveSaturated_iff_not_linkable`), so
it has a vertex at the wire, linked at `+s_u(X)` to a vertex at `[−s_u(t)]` and at `−s_v(X)` to a
vertex at `[+s_v(s)]`. A solution of the two equations puts one term for the wire's `X`, which is
an instance of `t` and of `s`. So, when `t` and `s` do not unify, the union has **no** correct
saturated class, although its two links exist pairwise. -/
theorem unif_of_class (huv : u ≠ v) {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (wireUnion u v t s)) selectStable) :
    Unif t s := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  have partner : ∀ {w : Fin D.onRaw.presentation.graph.vertexCount} {k p : Nat}
      (q : IndexedRay (wireUnion u v t s) (D.onRaw.presentation.map.vertex w)) {x : Term signature},
      (wireUnion u v t s).rayRef k p = some x →
      (Dual selectStable x q.value ∨ Dual selectStable q.value x) →
      wireLinks (k, p) (D.onRaw.presentation.map.vertex w, q.index.val) := by
    intro w k p q x hx hd
    rcases hd with hd | hd
    · exact (wire_dual_iff huv ht hs (a := (k, p)) (b := (_, q.index.val)) hx q.rayRef_eq).mp hd
    · exact wireLinks_symm
        ((wire_dual_iff huv ht hs (a := (_, q.index.val)) (b := (k, p)) q.rayRef_eq hx).mp hd)
  let wr0 : IndexedRay (wireUnion u v t s) 1 := ⟨2, (oneLinkStar u v).2, rfl, ⟨0, by decide⟩⟩
  let wr1 : IndexedRay (wireUnion u v t s) 1 := ⟨2, (oneLinkStar u v).2, rfl, ⟨1, by decide⟩⟩
  let ar : IndexedRay (wireUnion u v t s) 0 := ⟨1, (unaryStar (ray false (.address u) t)).2, rfl, 0⟩
  let br : IndexedRay (wireUnion u v t s) 3 := ⟨1, (unaryStar (ray true (.address v) s)).2, rfl, 0⟩
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hdA : Dual selectStable (ray false (.address u) t) (ray true (.address u) X) :=
    (dual_ray_iff ht plainTerm_X).mpr ⟨rfl, rfl, unif_X_right t⟩
  have hdB : Dual selectStable (ray true (.address v) s) (ray false (.address v) X) :=
    (dual_ray_iff hs plainTerm_X).mpr ⟨rfl, rfl, unif_X_right s⟩
  -- a vertex at the wire
  obtain ⟨w, hw⟩ : ∃ w, D.onRaw.presentation.map.vertex w = 1 := by
    let v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
    have hocc : ((wireUnion u v t s) (D.onRaw.presentation.map.vertex v₀)).isSome :=
      D.onRaw.presentation.map.vertexDefined v₀
    rcases wire_isSome hocc with h | h | h
    · let r : IndexedRay (wireUnion u v t s) (D.onRaw.presentation.map.vertex v₀) :=
        ⟨1, (unaryStar (ray false (.address u) t)).2, by rw [h]; rfl, 0⟩
      obtain ⟨w, q, hdq, -⟩ := edge_at_port D.onRaw hθ r (incident_of_dual D.onRaw hsat r wr0 hdA)
      have hl := partner q (k := 0) (p := 0) (x := ray false (.address u) t) rfl hdq
      simp [wireLinks] at hl
      exact ⟨w, hl.1⟩
    · exact ⟨v₀, h⟩
    · let r : IndexedRay (wireUnion u v t s) (D.onRaw.presentation.map.vertex v₀) :=
        ⟨1, (unaryStar (ray true (.address v) s)).2, by rw [h]; rfl, 0⟩
      obtain ⟨w, q, hdq, -⟩ := edge_at_port D.onRaw hθ r (incident_of_dual D.onRaw hsat r wr1 hdB)
      have hl := partner q (k := 3) (p := 0) (x := ray true (.address v) s) rfl hdq
      simp [wireLinks] at hl
      exact ⟨w, hl.1⟩
  -- its two links
  let r0 : IndexedRay (wireUnion u v t s) (D.onRaw.presentation.map.vertex w) :=
    ⟨2, (oneLinkStar u v).2, by rw [hw]; rfl, ⟨0, by decide⟩⟩
  let r1 : IndexedRay (wireUnion u v t s) (D.onRaw.presentation.map.vertex w) :=
    ⟨2, (oneLinkStar u v).2, by rw [hw]; rfl, ⟨1, by decide⟩⟩
  obtain ⟨wa, qa, hda, ea⟩ := edge_at_port D.onRaw hθ r0
    (incident_of_dual D.onRaw hsat r0 ar hdA.symm)
  obtain ⟨wb, qb, hdb, eb⟩ := edge_at_port D.onRaw hθ r1
    (incident_of_dual D.onRaw hsat r1 br hdB.symm)
  have la := partner qa (k := 1) (p := 0) (x := ray true (.address u) X) rfl hda
  have lb := partner qb (k := 1) (p := 1) (x := ray false (.address v) X) rfl hdb
  simp [wireLinks] at la lb
  obtain ⟨la1, -⟩ := la
  obtain ⟨lb1, -⟩ := lb
  have hva : qa.value = ray false (.address u) t := by
    rcases wire_rayRef qa.rayRef_eq with ⟨-, -, h⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · exact h
    all_goals omega
  have hvb : qb.value = ray true (.address v) s := by
    rcases wire_rayRef qb.rayRef_eq with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, -, h⟩
    · omega
    · omega
    · omega
    · exact h
  have fa := (forget_subst_fromTerm θ w _).symm.trans
    ((congrArg forget ea).trans (forget_subst_fromTerm θ wa _))
  have fb := (forget_subst_fromTerm θ w _).symm.trans
    ((congrArg forget eb).trans (forget_subst_fromTerm θ wb _))
  rw [hva,
    show r0.value = ray true (.address u) X from rfl, subst_underlying_ray _ _ _ plainTerm_X,
    subst_underlying_ray _ _ _ ht] at fa
  rw [hvb,
    show r1.value = ray false (.address v) X from rfl, subst_underlying_ray _ _ _ plainTerm_X,
    subst_underlying_ray _ _ _ hs] at fb
  exact ⟨_, _, (unary_arg_inj (arity_site _) fa).symm.trans (unary_arg_inj (arity_site _) fb)⟩

/-- **Item 1, wire side**: `[−s_u(t)] ⊎ (W_{u,v} ⊎ [+s_v(s)])` is in `𝒰ⁱ_{u,v}` with one class
exactly when `t` and `s` unify. -/
theorem wire_iff (huv : u ≠ v) {t s : Term signature} (ht : OneVar t) (hs : OneVar s) :
    IOneAt (sitesUnion (addressSite u) (addressSite v)) (negS (.address u) t)
      ((wire u v).disjointUnion (posS (.address v) s)) ↔ Unif t s :=
  ⟨fun h => let ⟨D, _⟩ := h.2; unif_of_class huv ht.1 hs.1 D, wire_iOneAt huv ht hs⟩

/-! ### Direct interaction at one site -/

theorem reloc_rayRef {ℓ : StableSite} {t s : Term signature} {k p : Nat} {x : Term signature}
    (h : (relocUnion ℓ t s).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray false ℓ t) ∨ (k = 1 ∧ p = 0 ∧ x = ray true ℓ s) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

theorem unif_comm {t s : Term signature} : Unif s t ↔ Unif t s := ⟨Unif.symm, Unif.symm⟩

theorem reloc_dual_iff {ℓ : StableSite} {t s : Term signature} (ht : PlainTerm t)
    (hs : PlainTerm s) {a b : Nat × Nat} {x y : Term signature}
    (ha : (relocUnion ℓ t s).rayRef a.1 a.2 = some x)
    (hb : (relocUnion ℓ t s).rayRef b.1 b.2 = some y) :
    Dual selectStable x y ↔ Unif t s ∧ ((a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases reloc_rayRef ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases reloc_rayRef hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (first
      | rw [dual_ray_iff ht ht] | rw [dual_ray_iff ht hs] | rw [dual_ray_iff hs ht]
      | rw [dual_ray_iff hs hs]) <;>
    simp [unif_comm]

theorem reloc_linkPattern {ℓ : StableSite} {t s t' s' : Term signature} (ht : PlainTerm t)
    (hs : PlainTerm s) (ht' : PlainTerm t') (hs' : PlainTerm s') (h : Unif t s ↔ Unif t' s') :
    (relocUnion ℓ t s).LinkPattern (relocUnion ℓ t' s') selectStable selectStable where
  shape := shape_disjointUnion (unary_shape _ _) (unary_shape _ _)
  dual_iff r q r' q' hr hq := by
    rw [reloc_dual_iff ht hs (a := (_, r.index.val)) (b := (_, q.index.val)) r.rayRef_eq
      q.rayRef_eq, reloc_dual_iff ht' hs' (a := (_, r'.index.val)) (b := (_, q'.index.val))
      r'.rayRef_eq q'.rayRef_eq, hr, hq, h]

theorem reloc_oneVariable {ℓ : StableSite} {t s : Term signature} (ht : OneVar t)
    (hs : OneVar s) : (relocUnion ℓ t s).OneVariable := fun r => by
  rcases reloc_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · exact ray_oneVar ht
  · exact ray_oneVar hs

/-- **Direct interaction**: `[−ℓ(t)] ⊎ [+ℓ(s)]` is in `𝒰ⁱ_ℓ` with one class exactly when `t` and
`s` unify. -/
theorem reloc_iff {ℓ : StableSite} {t s : Term signature} (ht : OneVar t) (hs : OneVar s) :
    IOneAt (· = ℓ) (negS ℓ t) (posS ℓ s) ↔ Unif t s := by
  have h := oneAt_atom ℓ (L := (· = ℓ)) rfl
  obtain ⟨N, hN⟩ := h.1.1.1
  have hone : (relocUnion ℓ X X).AtMostOnePartner selectStable := h.1.1.2.1
  have hlink : (relocUnion ℓ X X).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked h.1.2
  have hac := hone.dependencyAcyclic_of_singleClass hN hlink h.2
  have hreach := ((hone.singleClass_iff hN hlink hac).mp h.2).2
  have hshape : ∀ i, ((relocUnion ℓ t s) i).map Sigma.fst = ((relocUnion ℓ X X) i).map Sigma.fst :=
    shape_disjointUnion (unary_shape _ _) (unary_shape _ _)
  have hN' := supportBelow_of_shape hshape hN
  have hU : (relocUnion ℓ t s).OneVariable := reloc_oneVariable ht hs
  constructor
  · rintro ⟨-, hsc⟩
    refine Classical.byContradiction fun hn => ?_
    have nodual : ∀ {a b : Nat × Nat} {x y : Term signature},
        (relocUnion ℓ t s).rayRef a.1 a.2 = some x → (relocUnion ℓ t s).rayRef b.1 b.2 = some y →
        ¬ Dual selectStable x y := fun ha hb hd => hn ((reloc_dual_iff ht.1 hs.1 ha hb).mp hd).1
    have hone' : (relocUnion ℓ t s).AtMostOnePartner selectStable :=
      fun r q _ hd _ => absurd hd (nodual (a := (_, r.index.val)) (b := (_, q.index.val)) r.rayRef_eq q.rayRef_eq)
    have hκ : (relocUnion ℓ t s).LinksSolvedBy selectStable (fun _ => X) :=
      fun r q hd => absurd hd (nodual (a := (_, r.index.val)) (b := (_, q.index.val)) r.rayRef_eq q.rayRef_eq)
    have hac' : DependencyAcyclic (relocUnion ℓ t s) selectStable := fun d _ _ _ => by
      obtain ⟨x, y, hx, hy, hd⟩ := d.linkedRefs
      exact nodual hx hy hd
    have hr := ((singleClass_iff hN' hone' hU hκ hac').mp hsc).2 ⟨0, rfl⟩ ⟨1, rfl⟩
    cases hr with
    | tail _ hl =>
        obtain ⟨r, q, hd⟩ := hl
        exact nodual (a := (_, r.index.val)) (b := (_, q.index.val)) r.rayRef_eq q.rayRef_eq hd
  · intro hu
    have hp := reloc_linkPattern (ℓ := ℓ) ht.1 hs.1 plainTerm_X plainTerm_X
      ⟨fun _ => unif_X X, fun _ => hu⟩
    have hone' : (relocUnion ℓ t s).AtMostOnePartner selectStable :=
      atMostOnePartner_of_linkPattern hp hone
    have hac' := DependencyAcyclic.of_linkPattern hp hac
    obtain ⟨α, β, e⟩ := hu.const ht hs
    let κ : Nat → Term signature := fun k => if k = 0 then α else β
    have hκ : (relocUnion ℓ t s).LinksSolvedBy selectStable κ := by
      intro i j r q hd
      have hl := ((reloc_dual_iff ht.1 hs.1 (a := (i, r.index.val)) (b := (j, q.index.val))
        r.rayRef_eq q.rayRef_eq).mp hd).2
      rcases reloc_rayRef r.rayRef_eq with ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ <;>
        rcases reloc_rayRef q.rayRef_eq with ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ <;>
        subst hi hj <;> rw [hri, hqi] at hl <;> (try simp at hl) <;> rw [hrv, hqv]
      · rw [subst_underlying_ray _ _ _ ht.1, subst_underlying_ray _ _ _ hs.1]
        show Term.app _ (fun _ => Term.subst (fun _ => α) t) = Term.app _ (fun _ => Term.subst _ s)
        rw [e]; rfl
      · rw [subst_underlying_ray _ _ _ ht.1, subst_underlying_ray _ _ _ hs.1]
        show Term.app _ (fun _ => Term.subst _ s) = Term.app _ (fun _ => Term.subst (fun _ => α) t)
        rw [e]; rfl
    have hfin := finiteClasses_of_acyclic hN' hone' hU hκ hac'
    refine ⟨⟨⟨⟨N, hN'⟩, hone', hfin⟩, instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩, ?_⟩
    · rcases reloc_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨_, rfl, ray_instanceAt _ _ ht.1⟩
      · exact ⟨_, rfl, ray_instanceAt _ _ hs.1⟩
    · exact (singleClass_iff hN' hone' hU hκ hac').mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' =>
        (hreach ⟨o.val, RawConstellation.occurs_of_shape hshape o.property⟩
          ⟨o'.val, RawConstellation.occurs_of_shape hshape o'.property⟩).of_linkPattern hp.symm⟩

/-- **Item 1: generic-wire transport for one-ray stars.** For payloads `t`, `s` with the one
variable `0` and `u ≠ v`: `[−s_u(t)]` against `W_{u,v} ⊎ [+s_v(s)]` is one class in `𝒰ⁱ_{u,v}`
exactly when `[−s_u(t)]` against `[+s_u(s)]`, `[+s_v(s)]` moved to `u`, is one class in `𝒰ⁱ_u`;
both say that `t` and `s` unify. -/
theorem transport_iff (huv : u ≠ v) {t s : Term signature} (ht : OneVar t) (hs : OneVar s) :
    IOneAt (sitesUnion (addressSite u) (addressSite v)) (negS (.address u) t)
        ((wire u v).disjointUnion (posS (.address v) s)) ↔
      IOneAt (addressSite u) (negS (.address u) t) (posS (.address u) s) :=
  (wire_iff huv ht hs).trans (reloc_iff ht hs).symm

end Transport

/-! ## The basis `Ω'_i = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` -/

section Basis

/-- **The generators of (V0)** at `ℓ`: the generic `[+ℓ(X)]` and the indexed `[+ℓ(i·Y)]`. -/
def gens (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  fun Φ => Φ = posS ℓ X ∨ Φ = posS ℓ (dot (idxTerm i) X)

/-- **(V0)'s basis** `Ω'_i = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`, in `𝒰ⁱ_ℓ`. -/
def Ω' (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  ineg (· = ℓ) (ineg (· = ℓ) (gens i ℓ))

/-- A one-ray star is in `𝒰ⁱ_ℓ`. -/
theorem oneStar_iu (b : Bool) (ℓ : StableSite) {s : Term signature} (hs : PlainTerm s) :
    IU (· = ℓ) (RawConstellation.ofList [unaryStar (ray b ℓ s)]) := by
  refine ⟨(linear_single_of_noDual one_star_occ rfl fun a c x y ha hc => ?_).1,
    instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩
  · obtain ⟨-, -, rfl⟩ := unary_rayRef ha
    obtain ⟨-, -, rfl⟩ := unary_rayRef hc
    exact not_dual_same_sign hs hs
  · obtain ⟨-, -, rfl⟩ := unary_rayRef ha
    exact ⟨ℓ, rfl, ray_instanceAt _ _ hs⟩

theorem gens_iu {i : Nat} {ℓ : StableSite} : ∀ Φ, gens i ℓ Φ → IU (· = ℓ) Φ := by
  rintro _ (rfl | rfl)
  · exact oneStar_iu true ℓ plainTerm_X
  · exact oneStar_iu true ℓ (plainTerm_idxX i)

theorem gens_mem {i : Nat} {ℓ : StableSite} : ∀ Φ, gens i ℓ Φ → Ω' i ℓ Φ :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => iOneAt_symm) gens_iu

/-- **A test of the generators is a test of `Ω'_i`** (`A^⊥ ⊆ A^⊥⊥⊥`). -/
theorem test_of_gensTest {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : ineg (· = ℓ) (gens i ℓ) a) : ineg (· = ℓ) (Ω' i ℓ) a :=
  ⟨h.1, fun _ hm => iOneAt_symm (hm.2 _ h)⟩

theorem negS_gensTest {i : Nat} {ℓ : StableSite} {t : Term signature} (ht : OneVar t)
    (hu : Unif t (dot (idxTerm i) X)) : ineg (· = ℓ) (gens i ℓ) (negS ℓ t) := by
  refine ⟨oneStar_iu false ℓ ht.1, fun ψ hψ => ?_⟩
  rcases hψ with rfl | rfl
  · exact iOneAt_symm ((reloc_iff ht oneVar_X).mpr (unif_X_right t))
  · exact iOneAt_symm ((reloc_iff ht (oneVar_idx i)).mpr hu)

/-- **Item 2, the one-ray tests**: for a payload `t` with the one variable `0`, `[−ℓ(t)]` is a test
of `Ω'_i` exactly when `t` unifies with `i·Y`. The generic generator accepts every `[−ℓ(t)]`; the
indexed one cuts the tests down, so `[−ℓ(j·U)]`, `j ≠ i`, is not a test. -/
theorem negS_test_iff {i : Nat} {ℓ : StableSite} {t : Term signature} (ht : OneVar t) :
    ineg (· = ℓ) (Ω' i ℓ) (negS ℓ t) ↔ Unif t (dot (idxTerm i) X) := by
  constructor
  · intro h
    exact (reloc_iff ht (oneVar_idx i)).mp (iOneAt_symm (h.2 _ (gens_mem _ (.inr rfl))))
  · exact fun hu => test_of_gensTest (negS_gensTest ht hu)

theorem test_idx_iff (i j : Nat) (ℓ : StableSite) :
    ineg (· = ℓ) (Ω' i ℓ) (negS ℓ (dot (idxTerm j) X)) ↔ j = i :=
  (negS_test_iff (oneVar_idx j)).trans (unif_idx_iff j i)

/-- `i·(j·X)`. -/
theorem oneVar_idx2 (i j : Nat) : OneVar (dot (idxTerm i) (dot (idxTerm j) X)) := by
  refine ⟨plainTerm_dot (plainTerm_idxTerm i) (plainTerm_idxX j),
    ⟨⟨1, by decide⟩, (oneVar_idx j).2.1⟩, fun x hx => ?_⟩
  obtain ⟨⟨k, hk⟩, h⟩ := hx
  match k, hk, h with
  | 0, _, h => exact absurd h (hasVar_idxTerm x i)
  | 1, _, h => exact (oneVar_idx j).2.2 x h

/-- **Not every `[+ℓ(s)]` with `s` unifying with `i·Y` is in `Ω'_i`**: `[+ℓ(i·(1·X))]` fails the
test `[−ℓ(i·(0·X))]`, whose payload is an instance of `i·Y`. A member's positive payload must
unify with every test payload. -/
theorem not_mem_instance (i : Nat) (ℓ : StableSite) :
    ¬ Ω' i ℓ (posS ℓ (dot (idxTerm i) (dot (idxTerm 1) X))) := by
  intro h
  have ht : ineg (· = ℓ) (gens i ℓ) (negS ℓ (dot (idxTerm i) (dot (idxTerm 0) X))) :=
    negS_gensTest (oneVar_idx2 i 0)
      ⟨fun x => .var x, fun _ => dot (idxTerm 0) X, by
        rw [subst_var_self, subst_dot, subst_idxTerm]; rfl⟩
  have hu := (reloc_iff (oneVar_idx2 i 0) (oneVar_idx2 i 1)).mp (h.2 _ ht)
  obtain ⟨α, β, e⟩ := hu
  rw [subst_dot, subst_dot, subst_idxTerm, subst_idxTerm, subst_dot, subst_dot, subst_idxTerm,
    subst_idxTerm] at e
  exact absurd (idxTerm_injective (dot_inj (dot_inj e).2).1) (by decide)

/-! ### A test with a second, positive ray -/

/-- `[−ℓ(i·U), +ℓ(j·U)]`: one star, a negative indexed ray and a positive one of another index. -/
def twoTest (ℓ : StableSite) (i j : Nat) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (ray false ℓ (dot (idxTerm i) X)) (ray true ℓ (dot (idxTerm j) X))]

theorem binary_shape (a b c d : Term signature) :
    ∀ k, (RawConstellation.ofList [binaryStar a b] k).map Sigma.fst =
      (RawConstellation.ofList [binaryStar c d] k).map Sigma.fst
  | 0 => rfl
  | _ + 1 => by simp [RawConstellation.ofList]

theorem twoTest_rayRef {ℓ : StableSite} {i j k p : Nat} {x : Term signature}
    (h : (twoTest ℓ i j).rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = ray false ℓ (dot (idxTerm i) X)) ∨
      (p = 1 ∧ x = ray true ℓ (dot (idxTerm j) X))) := by
  obtain ⟨rfl, hp, rfl⟩ := LocatedOneClassSoundnessExamples.rayRef_single h
  have : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- `[+ℓ(s)] ⊎ [−ℓ(i·U), +ℓ(j·U)]`. -/
abbrev twoUnion (ℓ : StableSite) (s : Term signature) (i j : Nat) : RawConstellation signature :=
  (posS ℓ s).disjointUnion (twoTest ℓ i j)

theorem twoUnion_rayRef {ℓ : StableSite} {s : Term signature} {i j k p : Nat} {x : Term signature}
    (h : (twoUnion ℓ s i j).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true ℓ s) ∨ (k = 1 ∧ p = 0 ∧ x = ray false ℓ (dot (idxTerm i) X)) ∨
      (k = 1 ∧ p = 1 ∧ x = ray true ℓ (dot (idxTerm j) X)) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := twoTest_rayRef h
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · exact .inr (.inr ⟨by omega, rfl, rfl⟩)

/-- The one link of a generator and a one-link test: star `0` position `0` with star `1`
position `0`. -/
def oneLink (a b : Nat × Nat) : Prop := (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))

theorem twoUnion_dual_iff {ℓ : StableSite} {s : Term signature} {i j : Nat} (hij : i ≠ j)
    (hs : PlainTerm s) (hsi : Unif s (dot (idxTerm i) X)) {a b : Nat × Nat} {x y : Term signature}
    (ha : (twoUnion ℓ s i j).rayRef a.1 a.2 = some x)
    (hb : (twoUnion ℓ s i j).rayRef b.1 b.2 = some y) :
    Dual selectStable x y ↔ oneLink a b := by
  have hi := plainTerm_idxX i
  have hj := plainTerm_idxX j
  have hn : ¬ Unif (dot (idxTerm i) X) (dot (idxTerm j) X) := fun h => hij ((unif_idx_iff i j).mp h)
  have hn' : ¬ Unif (dot (idxTerm j) X) (dot (idxTerm i) X) := fun h => hn h.symm
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases twoUnion_rayRef ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases twoUnion_rayRef hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (first
      | rw [dual_ray_iff hs hs] | rw [dual_ray_iff hs hi] | rw [dual_ray_iff hs hj]
      | rw [dual_ray_iff hi hs] | rw [dual_ray_iff hi hi] | rw [dual_ray_iff hi hj]
      | rw [dual_ray_iff hj hs] | rw [dual_ray_iff hj hi] | rw [dual_ray_iff hj hj]) <;>
    simp [oneLink, hsi, hsi.symm, hn, hn']

theorem linkPattern_of {R R' : RawConstellation signature} {P : Nat × Nat → Nat × Nat → Prop}
    (hshape : ∀ k, (R k).map Sigma.fst = (R' k).map Sigma.fst)
    (hR : ∀ {a b : Nat × Nat} {x y : Term signature}, R.rayRef a.1 a.2 = some x →
      R.rayRef b.1 b.2 = some y → (Dual selectStable x y ↔ P a b))
    (hR' : ∀ {a b : Nat × Nat} {x y : Term signature}, R'.rayRef a.1 a.2 = some x →
      R'.rayRef b.1 b.2 = some y → (Dual selectStable x y ↔ P a b)) :
    R.LinkPattern R' selectStable selectStable where
  shape := hshape
  dual_iff r q r' q' hr hq := by
    rw [hR (a := (_, r.index.val)) (b := (_, q.index.val)) r.rayRef_eq q.rayRef_eq,
      hR' (a := (_, r'.index.val)) (b := (_, q'.index.val)) r'.rayRef_eq q'.rayRef_eq, hr, hq]

/-- **A test of the generators with a second, positive ray**: for `i ≠ j`, `[−ℓ(i·U), +ℓ(j·U)]` is
one class with `[+ℓ(X)]` and with `[+ℓ(i·Y)]`. Its positive ray is linked to nothing. The class
facts come from the previous experiment's `[+ℓ(i·Y)] ⊎ T_ij`, which has the same links. -/
theorem twoTest_gensTest {ℓ : StableSite} {i j : Nat} (hij : i ≠ j) :
    ineg (· = ℓ) (gens i ℓ) (twoTest ℓ i j) := by
  -- the proxy: the previous experiment's `[+ℓ(i·Y)] ⊎ T_ij`
  have hP := iOneAt_gen_test (ℓ := ℓ) hij
  have hlocIdx : indexedLocations.LocatedAt (fun p => p.1 = ℓ) selectStable (genTest ℓ i j) :=
    Locations.locatedAt_iff_refs.mpr fun a v ha _ => by
      rcases genTest_rayRef ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨(ℓ, i), rfl, idxRay_at_indexed _ _ _⟩
      · exact ⟨(ℓ, i), rfl, idxRay_at_indexed _ _ _⟩
      · exact ⟨(ℓ, j), rfl, idxRay_at_indexed _ _ _⟩
  have hlink : (genTest ℓ i j).RenamingLinked selectStable := hlocIdx.renamingLinked
  obtain ⟨N, hN⟩ := hP.1.1.1
  have hone : (genTest ℓ i j).AtMostOnePartner selectStable := hP.1.1.2.1
  have hac := hone.dependencyAcyclic_of_singleClass hN hlink hP.2
  have hreach := ((hone.singleClass_iff hN hlink hac).mp hP.2).2
  have hPdual : ∀ {a b : Nat × Nat} {x y : Term signature}, (genTest ℓ i j).rayRef a.1 a.2 = some x →
      (genTest ℓ i j).rayRef b.1 b.2 = some y → (Dual selectStable x y ↔ oneLink a b) := by
    intro a b x y ha hb
    constructor
    · intro hd
      exact genTest_dual hij ha hb hd
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨_, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ := genTest_rayRef ha <;> try cases h
        obtain ⟨h, -⟩ | ⟨_, rfl⟩ | ⟨h, -⟩ := genTest_rayRef hb <;> try cases h
        exact (idxRay_dual_iff ℓ i i).mpr rfl
      · obtain ⟨h, -⟩ | ⟨_, rfl⟩ | ⟨h, -⟩ := genTest_rayRef ha <;> try cases h
        obtain ⟨_, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ := genTest_rayRef hb <;> try cases h
        exact ((idxRay_dual_iff ℓ i i).mpr rfl).symm
  have one : ∀ {s : Term signature}, OneVar s → Unif s (dot (idxTerm i) X) →
      IOneAt (· = ℓ) (posS ℓ s) (twoTest ℓ i j) := by
    intro s hs hsi
    have hp : (twoUnion ℓ s i j).LinkPattern (genTest ℓ i j) selectStable selectStable :=
      linkPattern_of (shape_disjointUnion (unary_shape _ _) (binary_shape _ _ _ _))
        (twoUnion_dual_iff hij hs.1 hsi) hPdual
    have hN' := supportBelow_of_shape hp.shape hN
    have hone' : (twoUnion ℓ s i j).AtMostOnePartner selectStable :=
      atMostOnePartner_of_linkPattern hp hone
    have hac' := DependencyAcyclic.of_linkPattern hp hac
    have hU : (twoUnion ℓ s i j).OneVariable := fun r => by
      rcases twoUnion_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
      · exact ray_oneVar hs
      · exact ray_oneVar (oneVar_idx i)
      · exact ray_oneVar (oneVar_idx j)
    obtain ⟨α, β, e⟩ := hsi.const hs (oneVar_idx i)
    let κ : Nat → Term signature := fun k => if k = 0 then α else β
    have hκ : (twoUnion ℓ s i j).LinksSolvedBy selectStable κ := by
      intro k k' r q hd
      have hl := (twoUnion_dual_iff hij hs.1 hsi (a := (k, r.index.val)) (b := (k', q.index.val))
        r.rayRef_eq q.rayRef_eq).mp hd
      rcases twoUnion_rayRef r.rayRef_eq with ⟨hk, hri, hrv⟩ | ⟨hk, hri, hrv⟩ | ⟨hk, hri, hrv⟩ <;>
        rcases twoUnion_rayRef q.rayRef_eq with ⟨hk', hqi, hqv⟩ | ⟨hk', hqi, hqv⟩ |
          ⟨hk', hqi, hqv⟩ <;>
        subst hk hk' <;> rw [hri, hqi] at hl <;> (try simp [oneLink] at hl) <;> rw [hrv, hqv]
      · rw [subst_underlying_ray _ _ _ hs.1, subst_underlying_ray _ _ _ (plainTerm_idxX i)]
        show Term.app _ (fun _ => Term.subst (fun _ => α) s) = Term.app _ (fun _ => Term.subst _ _)
        rw [e]; rfl
      · rw [subst_underlying_ray _ _ _ hs.1, subst_underlying_ray _ _ _ (plainTerm_idxX i)]
        show Term.app _ (fun _ => Term.subst _ _) = Term.app _ (fun _ => Term.subst (fun _ => α) s)
        rw [e]; rfl
    have hfin := finiteClasses_of_acyclic hN' hone' hU hκ hac'
    refine ⟨⟨⟨⟨N, hN'⟩, hone', hfin⟩, instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩, ?_⟩
    · rcases twoUnion_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨_, rfl, ray_instanceAt _ _ hs.1⟩
      · exact ⟨_, rfl, ray_instanceAt _ _ (plainTerm_idxX i)⟩
      · exact ⟨_, rfl, ray_instanceAt _ _ (plainTerm_idxX j)⟩
    · exact (singleClass_iff hN' hone' hU hκ hac').mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' =>
        (hreach ⟨o.val, RawConstellation.occurs_of_shape hp.shape o.property⟩
          ⟨o'.val, RawConstellation.occurs_of_shape hp.shape o'.property⟩).of_linkPattern hp.symm⟩
  refine ⟨⟨(linear_single_of_noDual one_star_occ rfl fun a c x y ha hc hd => ?_).1,
    instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := twoTest_rayRef ha <;>
      obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := twoTest_rayRef hc
    · exact not_dual_same_sign (plainTerm_idxX i) (plainTerm_idxX i) hd
    · exact hij ((unif_idx_iff i j).mp ((dual_ray_iff (plainTerm_idxX i) (plainTerm_idxX j)).mp
        hd).2.2)
    · exact hij ((unif_idx_iff j i).mp ((dual_ray_iff (plainTerm_idxX j) (plainTerm_idxX i)).mp
        hd).2.2).symm
    · exact not_dual_same_sign (plainTerm_idxX j) (plainTerm_idxX j) hd
  · obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := twoTest_rayRef ha
    · exact ⟨ℓ, rfl, ray_instanceAt _ _ (plainTerm_idxX i)⟩
    · exact ⟨ℓ, rfl, ray_instanceAt _ _ (plainTerm_idxX j)⟩
  · rcases hψ with rfl | rfl
    · exact one oneVar_X (unif_X _)
    · exact one (oneVar_idx i) ⟨fun x => .var x, fun x => .var x, rfl⟩

/-- **So `[−ℓ(i·U), +ℓ(j·U)]`, `j ≠ i`, is a test of `Ω'_i`**: tests are not only one-ray stars. -/
theorem twoTest_mem {ℓ : StableSite} {i j : Nat} (hij : i ≠ j) :
    ineg (· = ℓ) (Ω' i ℓ) (twoTest ℓ i j) :=
  test_of_gensTest (twoTest_gensTest hij)

end Basis

/-! ## Items 2 and 3 at the axiom -/

section Axiom

variable {u v : SequentVertex}

theorem InstanceLocatedAt.mono {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ)
    {Φ : RawConstellation signature} (h : InstanceLocatedAt L Φ) : InstanceLocatedAt L' Φ :=
  fun r hr => let ⟨ℓ, hℓ, hat⟩ := h r hr; ⟨ℓ, hL ℓ hℓ, hat⟩

theorem IOneAt.of_equiv {L L' : StableSite → Prop} {X Y X' Y' : RawConstellation signature}
    (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y')) (hL : ∀ ℓ, L ℓ → L' ℓ)
    (h : IOneAt L X Y) : IOneAt L' X' Y' :=
  ⟨⟨((baseUniverse_linearConstellations selectStable).congr e).mp h.1.1,
      InstanceLocatedAt.mono hL (InstanceLocatedAt.of_presentationEquiv e h.1.2)⟩,
    RawConstellation.SingleClass.of_presentationEquiv e h.2⟩

/-- `(a ⊎ (b ⊎ ∅)) ⊎ W` presents `a ⊎ (W ⊎ b)`. -/
noncomputable def axiomEquiv (a b W : RawConstellation signature) :
    ((a.disjointUnion (b.disjointUnion (emptyConstellation signature))).disjointUnion W).PresentationEquiv
      (a.disjointUnion (W.disjointUnion b)) :=
  (((RawConstellation.PresentationEquiv.refl a).disjointUnion
      (RawConstellation.disjointUnion_empty_right b)).disjointUnion
      (RawConstellation.PresentationEquiv.refl W)).trans
    ((RawConstellation.disjointUnion_assoc a b W).trans
      ((RawConstellation.PresentationEquiv.refl a).disjointUnion
        (RawConstellation.disjointUnion_comm b W)))

/-- **The tests of `Xᵢ` at `u`**: `¬Ω'_i` at `u`'s address site. -/
def tests' (i : Nat) (u : SequentVertex) : PreBehaviour signature :=
  ineg (addressSite u) (Ω' i (.address u))

/-- **The tests of `Xⱼ^⊥` at `v`**: `¬¬Ω'_j` at `v`'s address site. -/
def testsNeg' (j : Nat) (v : SequentVertex) : PreBehaviour signature :=
  ineg (addressSite v) (ineg (addressSite v) (Ω' j (.address v)))

/-- **`⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v` over `Ω'`**, in the instance universe: `OneClassBasis.placed` for
`[(Xᵢ, u), (Xⱼ^⊥, v)]`, with `ineg` for `negOneAt`. `i = j` is the typed axiom. -/
def axiomPar' (i j : Nat) (u v : SequentVertex) : PreBehaviour signature :=
  ineg (placedSites [(.atom i, u), (.negAtom j, v)])
    ((tests' i u).pretensor ((testsNeg' j v).pretensor fun Φ => Φ = emptyConstellation signature))

theorem placed_of_union {i j : Nat} :
    ∀ ℓ, sitesUnion (addressSite u) (addressSite v) ℓ →
      placedSites [(.atom i, u), (.negAtom j, v)] ℓ :=
  fun _ h => h.elim (fun h => ⟨_, List.mem_cons_self, h⟩)
    (fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)

/-- **A generator at `v` is a test of `Xⱼ^⊥` at `v`.** -/
theorem gen_mem_testsNeg' {j : Nat} {s : Term signature}
    (hs : gens j (.address v) (posS (.address v) s)) : testsNeg' j v (posS (.address v) s) :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => iOneAt_symm) (fun _ h => h.1) _ (gens_mem _ hs)

/-- **Item 2, for the one-ray tests and the generators: the typed axiom passes.** For every
one-ray test `[−s_u(t)]` of `Xᵢ` at `u` (`t` with the one variable `0`), and each generator
`[+s_v(X)]`, `[+s_v(i·Y)]` of `Ω'_i` at `v`, the wire `W_{u,v}` is one class with
`[−s_u(t)] ⊎ ([+s_v(s)] ⊎ ∅)` in `𝒰ⁱ` at the axiom's sites. -/
theorem typed_passes_oneRay (huv : u ≠ v) {i : Nat} {t s : Term signature} (ht : OneVar t)
    (hta : tests' i u (negS (.address u) t)) (hs : s = X ∨ s = dot (idxTerm i) X) :
    IOneAt (placedSites [(.atom i, u), (.negAtom i, v)])
      ((negS (.address u) t).disjointUnion
        ((posS (.address v) s).disjointUnion (emptyConstellation signature))) (wire u v) := by
  have hti := (negS_test_iff ht).mp hta
  have h : IOneAt (sitesUnion (addressSite u) (addressSite v)) (negS (.address u) t)
      ((wire u v).disjointUnion (posS (.address v) s)) := by
    rcases hs with rfl | rfl
    · exact wire_iOneAt huv ht oneVar_X (unif_X_right t)
    · exact wire_iOneAt huv ht (oneVar_idx i) hti
  exact IOneAt.of_equiv (axiomEquiv _ _ _).symm placed_of_union h

/-- **Item 3: the mistyped pieces.** `[−s_u(i·U)]` is a test of `Xᵢ` at `u`, and `[+s_v(j·V)]` a
test of `Xⱼ^⊥` at `v` (it is a generator of `Ω'_j`). -/
theorem mistyped_pieces (i j : Nat) :
    tests' i u (negS (.address u) (dot (idxTerm i) X)) ∧
      testsNeg' j v (posS (.address v) (dot (idxTerm j) X)) :=
  ⟨(test_idx_iff i i _).mpr rfl, gen_mem_testsNeg' (.inr rfl)⟩

/-- **Item 3: the mistyped union has no correct saturated class**, for `i ≠ j`: both links
`+s_u(X)`–`−s_u(i·U)` and `−s_v(X)`–`+s_v(j·V)` exist, but no solution puts one term for the wire's
`X` that is an instance of `i·U` and of `j·V`. -/
theorem mistyped_no_class (huv : u ≠ v) {i j : Nat} (hij : i ≠ j)
    (D : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (wireUnion u v (dot (idxTerm i) X) (dot (idxTerm j) X))) selectStable) :
    False :=
  hij ((unif_idx_iff i j).mp (unif_of_class huv (plainTerm_idxX i) (plainTerm_idxX j) D))

/-- **The two links do exist pairwise**, and each ray has at most one partner: the mistyped union
is in the linear base (with zero classes, so finitely many) and located in `𝒰ⁱ_{u,v}`; only
`SingleClass` fails. -/
theorem mistyped_iu (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    IU (sitesUnion (addressSite u) (addressSite v))
        (wireUnion u v (dot (idxTerm i) X) (dot (idxTerm j) X)) ∧
      Dual selectStable (ray true (.address u) X) (ray false (.address u) (dot (idxTerm i) X)) ∧
      Dual selectStable (ray false (.address v) X) (ray true (.address v) (dot (idxTerm j) X)) ∧
      ¬ (wireUnion u v (dot (idxTerm i) X) (dot (idxTerm j) X)).SingleClass selectStable := by
  obtain ⟨N, hN, hone, -, -⟩ := proxy_facts huv
  have hp := wire_linkPattern huv (plainTerm_idxX i) (plainTerm_idxX j) plainTerm_X plainTerm_X
  refine ⟨⟨⟨⟨N, supportBelow_of_shape hp.shape hN⟩, atMostOnePartner_of_linkPattern hp hone,
      ⟨[], fun D => (mistyped_no_class huv hij D).elim⟩⟩,
      instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩,
    (dual_ray_iff plainTerm_X (plainTerm_idxX i)).mpr ⟨rfl, rfl, unif_X _⟩,
    (dual_ray_iff plainTerm_X (plainTerm_idxX j)).mpr ⟨rfl, rfl, unif_X _⟩,
    fun ⟨D, _⟩ => mistyped_no_class huv hij D⟩
  rcases wire_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨_, .inl rfl, ray_instanceAt _ _ (plainTerm_idxX i)⟩
  · exact ⟨_, .inl rfl, ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inr rfl, ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inr rfl, ray_instanceAt _ _ (plainTerm_idxX j)⟩

/-- **Item 3: the mistyped axiom `⊢ Xᵢ, Xⱼ^⊥` is rejected over `Ω'`**, for `i ≠ j` and `u ≠ v`: the
wire is not in `⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v`, failing the test `[−s_u(i·U)] ⊎ ([+s_v(j·V)] ⊎ ∅)`. -/
theorem mistyped_rejected (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    ¬ axiomPar' i j u v (wire u v) := by
  intro h
  obtain ⟨ha, hb⟩ := mistyped_pieces (u := u) (v := v) i j
  have hT := h.2 _ ⟨_, _, ha, ⟨_, _, hb, rfl, rfl⟩, rfl⟩
  obtain ⟨D, -⟩ := RawConstellation.SingleClass.of_presentationEquiv (axiomEquiv _ _ _) hT.2
  exact mistyped_no_class huv hij D

/-- **The typed generator pair is accepted**: with `i = j`, the same test is one class. -/
theorem typed_generator_passes (huv : u ≠ v) (i : Nat) :
    IOneAt (placedSites [(.atom i, u), (.negAtom i, v)])
      ((negS (.address u) (dot (idxTerm i) X)).disjointUnion
        ((posS (.address v) (dot (idxTerm i) X)).disjointUnion (emptyConstellation signature)))
      (wire u v) :=
  typed_passes_oneRay huv (oneVar_idx i) ((test_idx_iff i i _).mpr rfl) (.inr rfl)

end Axiom

end TranscendentalSyntax.MLL.ProbeV0

#print axioms TranscendentalSyntax.MLL.ProbeV0.singleClass_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.wire_iOneAt
#print axioms TranscendentalSyntax.MLL.ProbeV0.unif_of_class
#print axioms TranscendentalSyntax.MLL.ProbeV0.wire_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.reloc_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.transport_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.negS_test_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.test_idx_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.not_mem_instance
#print axioms TranscendentalSyntax.MLL.ProbeV0.twoTest_mem
#print axioms TranscendentalSyntax.MLL.ProbeV0.typed_passes_oneRay
#print axioms TranscendentalSyntax.MLL.ProbeV0.typed_generator_passes
#print axioms TranscendentalSyntax.MLL.ProbeV0.mistyped_pieces
#print axioms TranscendentalSyntax.MLL.ProbeV0.mistyped_no_class
#print axioms TranscendentalSyntax.MLL.ProbeV0.mistyped_iu
#print axioms TranscendentalSyntax.MLL.ProbeV0.mistyped_rejected
