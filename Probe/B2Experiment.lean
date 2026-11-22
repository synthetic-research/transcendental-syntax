import Calibration.AtomSeparationExamples
import Calibration.LocatedOneClassSoundnessExamples

/-!
Probe (experiment only, #58 C3, the atom-index study's (b2)): payload indices in a minimal
instance-based universe.

**The relaxation, and nothing else.** The library's `Locations.At` asks that a located ray be the
pattern `ℓ(X)` *renamed*. Here `InstanceAt ℓ r` asks that it be an *instance* `ℓ(t)` of the
pattern; `InstanceLocatedAt` is `Locations.LocatedAt` with `InstanceAt` for `At`. The universe `IU`,
the relation `IOneAt` and the negation `ineg` are the library's `UniverseAt … linearBase`, `OneAt`
and `negOneAt` with that one substitution. `Dual` (pairwise unifiability after renaming apart),
`AtMostOnePartner`, `LinearConstellations` and `SingleClass` are the library's, unchanged.

Index terms and `indexedLocations` are copied from the atom-index study's `AtomIndex.lean`;
`indexedLocations` serves only to obtain renaming links for `[+ℓ(i·Y)] ⊎ T_ij`, whose links are
between variants, so that the library's merge lemmas apply.

**Results.**
- Obligation 1 (`iOneAt_gen_test`, `test_mem_neg`, `test_generic_two_partners`,
  `generic_not_mem`): for `i ≠ j`, `T_ij = [−ℓ(i·U), −ℓ(j·V)]` is a test of `[+ℓ(i·Y)]`, and the
  generic `[+ℓ(X)]` (in `𝒰ⁱ_ℓ`, `generic_iu`) is not in `Ω_i = {[+ℓ(i·Y)]}^⊥⊥`.
- Obligation 2 (`wire_not_realised`, `not_iAxiomRealised`): the index-free wire
  `[+s_u(X), −s_v(X)]` is not in `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v` over `Ω`: against `T_ij ⊎ [+s_v(i·Y)]` its
  positive end has two partners.
- Variant (V0) (`test_not_mem_neg_augmented`): with `[+ℓ(X)]` added as a generator, `T_ij` is not
  a test. Nothing more about (V0) is proved here.

Counting classes, ray-injective execution, stable sites with instance payloads; not ES2022
Def 6.1 or Thm 6.14 as printed.
-/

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

#print axioms TranscendentalSyntax.MLL.ProbeB2.iu_of_universeAt
#print axioms TranscendentalSyntax.MLL.ProbeB2.idxRay_dual_iff
#print axioms TranscendentalSyntax.MLL.ProbeB2.iOneAt_gen_test
#print axioms TranscendentalSyntax.MLL.ProbeB2.test_mem_neg
#print axioms TranscendentalSyntax.MLL.ProbeB2.test_generic_two_partners
#print axioms TranscendentalSyntax.MLL.ProbeB2.generic_not_mem
#print axioms TranscendentalSyntax.MLL.ProbeB2.generic_iu
#print axioms TranscendentalSyntax.MLL.ProbeB2.test_not_mem_neg_augmented
#print axioms TranscendentalSyntax.MLL.ProbeB2.wire_not_realised
#print axioms TranscendentalSyntax.MLL.ProbeB2.not_iAxiomRealised
