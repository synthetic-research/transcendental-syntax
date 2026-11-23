import TranscendentalSyntax.LeafAdequacy

/-!
# Switching tests in the orthogonal, over a located basis of the linear base

The gate of #58's C3 programme after #306: a located analogue of ES2022 Lemma 6.8 (rendered
page 55), `Tests(⊢ Γ) ⊆ ⟦⊢ Γ⟧_Ω^{⊥fin}`: the switching tests of a sequent lie in the orthogonal of
its interpretation. This module is a reconstruction (#58's evidence label 6), on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites
(`stableLocations`, `selectStable`), in #292's linear base (`linearBase`: finite support, at most
one partner for each ray, finitely many correct saturated classes; the counting-classes reading),
over #302's located bases with #302's readings (`LocatedBasis`). It is not the sources' semantics,
and not an instance of a printed result.

**The source.** Lemma 6.8's proof is by induction on `⊢ Γ`. Its base case takes a sequent of
literals and simplifies the test "by fusion" to `Σᵢ [−t.p_{Aᵢ}(tᵢ), p_{Aᵢ}(X)]`, then shows each
star in `⟦Aᵢ⟧^⊥` by Lemma 6.6 (a member of a behaviour normalises), which is false as printed
(#286). The ⅋ case relocates the premises' tests under the new conclusion (a conjugation); the ⊗
case removes the premises' uncoloured roots and adds the ⊗ vertex's stars. Def 5.4 builds
`Test(⊢ Γ)^ϕ` from the syntax trees of `Γ` and a switching `ϕ` of their ⅋ vertices, with no star
for an atomic vertex.

**The readings, each named.**
- **The orthogonal** is #299's local negation at the sequent's own sites, `(Ω.sequent Γ).neg`,
  `negAt linearBase L ⟦⊢ Γ⟧` with `L` the address sites of the leaves of `Γ`: `T` is a test of
  `X` when `X ⊎ T` lies in `𝒰_L`, so is linear and located at `L`. On members of `𝒰_L` this is
  `⊥^fin` counting classes restricted to linear unions (#292's `orthogonalLinearAt_iff`); it is
  not `⊥^fin` on the unrestricted universe, nor `⊥^1` or `⊥^R`.
- **A switching** (`Switching`) is a function on sequent addresses, read at the ⅋ vertices only,
  `true` keeping the right premise as `ProofStructure.switching` has it; every switching of
  `ST(⊢ Γ)` is one.
- **The located test** (`testRoot`, `testRest`, `locatedTest`, `switchingTest`). Def 5.4's test,
  as the library builds it (`sequentTest`, with `q_w` for the vertex `w`), is moved to the address
  sites in three steps, which are a reading, not theorems here:
  1. its links at compound vertices (the `±c.q_w(g·X)` rays of the ⊗, ⅋ and conclusion stars)
     are fused, as the source's own base case does: one star for each component of the switched
     syntax forest. A ⊗ joins its premises' components; a ⅋ continues one premise's component
     and cuts the other off, as its own star;
  2. each leaf ray `−c.q_v(g·X)`, composed with Prop 5.7's adapter `[−t.p_v(t), +c.q_A(x)]`, is
     `−t.p_v(t)`, which #294's stable reading puts at the leaf's address site as `−s_v(X)`
     (`leafRay`), the site of the leaf's basis behaviour `Ω i v`;
  3. the uncoloured roots `q_{(k, ε)}(X)` (the source's `p_{Aᵢ}(X)`) are erased.
  So every ray of the test is `−s_v(X)` at a leaf `v`, and the test is a member of `𝒰_L` at the
  sequent's sites, with no star at a position site. **`locatedTest` is a new, reconstructed
  test, not a proved translation of ES2022 Def 5.4.** Step 1 fuses internal links, which is
  execution, not presentation: it can change the number and shape of the stars; step 2 is Prop
  5.7's adapter-mediated execution correspondence; step 3 is a separate claim that erasing the
  roots, which have no selected colour, changes no membership in the linear base. By hand, not in
  Lean, these steps relate `locatedTest` to the library's `sequentTest` through execution with
  adapters followed by equivalence under this pole; that correspondence is an open gate, so the
  theorems below are about `locatedTest`, not about the paper's tests. ES2022 Def 5.4 also assumes
  a sequent with distinct variables, which `Γ : List Formula` does not ask.
- **The atomic test condition** (`LocatedBasis.AtomicTests`, `LocatedBasis.AtomicTestCondition`):
  at each leaf `v`, the one-ray star `[−s_v(X)]` (`atomTest`) lies in the negation of the leaf's
  interpretation: in `(Ω i v)^⊥` for a leaf `Xᵢ`, and in `Ω i v` for a leaf `Xᵢ^⊥`
  (`atomicTests_atom_iff`, `atomicTests_negAtom_iff`). It is a condition on the basis: it is the
  source's base-case claim, which the source derives from Lemma 6.6, here assumed.

**The result** (`LocatedBasis.switchingTest_mem`, `LocatedBasis.switchingTest_mem_of_condition`).
For every located basis `Ω` of the linear base, sequent `⊢ Γ` and switching `ϕ`: if the atomic
test condition holds at the leaves of `Γ`, then `switchingTest Γ ϕ ∈ (Ω.sequent Γ).neg`, that is
`Test(⊢ Γ)^ϕ ∈ negAt linearBase (sites of ⊢ Γ) ⟦⊢ Γ⟧_Ω`. **The condition is necessary at a
one-literal sequent** (`LocatedBasis.switchingTest_atom_iff`,
`LocatedBasis.switchingTest_negAtom_iff`): there the lemma is the condition.

**The proof**, by induction on formulas rather than on the sequent, since #302's interpretation is
already at addresses (`w·l`, `w·r`): no relocation or conjugation of the premises is needed.
- A leaf is the atomic test condition, the test being `[−s_w(X)]` up to presentation
  (`locatedTest_leaf`). Lemma 6.6 is not used, nor any normalisation of members of behaviours.
- A ⅋'s test is the union of its premises' tests, whichever premise the switching keeps; it lies
  in `¬A ⊗ ¬B = ¬(A ⅋ B)` (#299's `negAt_parAt`), as a member of the pre-tensor. The same step
  gives the sequent from its conclusions (`conclusionsTest_mem`).
- A ⊗'s test joins its premises' root stars. Its orthogonal is that of the pre-tensor
  (`Locations.orthogonalIn_tensorIn_universeAt`, the tri-orthogonal law), and for `a ∈ ⟦A⟧`,
  `b ∈ ⟦B⟧` the union `(a ⊎ b) ⊎ T` is linear (`universeAt_joined`): `a` with `A`'s test and `b`
  with `B`'s are linear at apart sites, and joining two linear constellations through one star
  keeps them linear. No link crosses between the sides, and a closed walk changing side would leave
  a closed walk on one side through the joining star (#304's `DependencyAcyclic.of_sides`); each
  side is compared with its own constellation, the other side's rays erased (`eraseForeign`),
  along a map of references (`RefMap`). This is the source's "the rays coming from `A` are
  disjoint from the rays coming from `B`".

**The result is structural and blind to labels.** The test of a formula depends on its shape only
(`locatedTest_sameShape`, for #306's `SameShape`; even `Xᵢ` and `Xⱼ^⊥` have one test,
`locatedTest_atom_negAtom`), so the lemma says nothing about matching atoms, which belongs to
syntax (#58). It is not typed completeness, and it is the MLL+MIX reading: the tests check
acyclicity, not connectedness (the source's Thm 6.12 remark).

**Which bases** (`LocatedSwitchingTestsExamples`, `Calibration`). #303's `posBasis` fails the
condition at both polarities, so the lemma fails for it at `⊢ Xᵢ` and `⊢ Xᵢ^⊥`; #302's `top`
fails it at `⊢ Xᵢ`; the mirror of `posBasis`, no positive ray at each site, has it, so the lemma
holds over it for every sequent and switching. **Relation to connector adequacy** (#303, #306):
the two are independent. `posBasis` is adequate and fails the condition; the mirror basis has the
condition and is not adequate (its axiom does not hold the vehicle). By hand, with #303's
counting-pairs analysis at one site: for a basis with leaves of both polarities the condition is
`[−s(X)] ∈ Ω ∩ Ω^⊥`, the mirror of adequacy's `[+s(X)] ∈ Ω ∩ Ω^⊥`, and the self-dual one-ray
behaviour `{∅, [+s(X)], [−s(X)]}^⊥⊥` has both; that is not proved in Lean.

**What is not claimed.** Thm 6.7, Thm 6.11 (completeness), cut, the normalising bases, the typed
η bridge, the source's strict interpretations (Thm 6.14, Observation 6.15), and that a wrong
linking fails some switching test in this setting (Cor 4.32's analogue). The match of
`locatedTest` with the library's `sequentTest` is by hand. Nothing here is an instance of ES2022
Lemma 6.8 or another printed result.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Moving links along a map of references -/

section RefMap

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A map of references carrying the selected rays of `R` to rays of `R'`**: each selected ray
of `R` at `a` is the ray of `R'` at `f a`, in the star `g a.1`, and distinct selected references
go to distinct references. -/
structure RefMap (R R' : RawConstellation σ) (S : Bool → Nat → Prop) (f : Nat × Nat → Nat × Nat)
    (g : Nat → Nat) : Prop where
  ray : ∀ (a : Nat × Nat) (v : Term σ), R.rayRef a.1 a.2 = some v → HasSelectedColour S v →
    R'.rayRef (f a).1 (f a).2 = some v
  star : ∀ (a : Nat × Nat) (v : Term σ), R.rayRef a.1 a.2 = some v → HasSelectedColour S v →
    (f a).1 = g a.1
  inj : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v → HasSelectedColour S v →
    R.rayRef b.1 b.2 = some w → HasSelectedColour S w → f a = f b → a = b

namespace RefMap

variable {f : Nat × Nat → Nat × Nat} {g : Nat → Nat} (H : RefMap R R' S f g)
include H

/-- **At most one partner is reflected.** -/
theorem atMostOnePartner (h : R'.AtMostOnePartner S) : R.AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hw hw'
  exact H.inj b c w w' hb hw.2.1 hc hw'.2.1
    (h (f a) (f b) (f c) v w w' (H.ray a v ha hw.1) (H.ray b w hb hw.2.1) (H.ray c w' hc hw'.2.1)
      hw hw')

/-- **Acyclicity is reflected**: a closed walk of `R` goes to one of `R'`. -/
theorem dependencyAcyclic (h : DependencyAcyclic R' S) : DependencyAcyclic R S := by
  have hlink : ∀ d : DependencyDart R S, ∃ d' : DependencyDart R' S,
      d'.tailRef = f d.tailRef ∧ d'.headRef = f d.headRef := fun d => by
    obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
    exact DependencyDart.exists_of_linked (H.ray _ _ hv hd.1) (H.ray _ _ hw hd.2.1) hd
  have hst : ∀ d : DependencyDart R S, (f d.tailRef).1 = g d.tail ∧ (f d.headRef).1 = g d.head :=
    fun d => by
      obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
      exact ⟨H.star _ _ hv hd.1, H.star _ _ hw hd.2.1⟩
  have hinj : ∀ d e : DependencyDart R S, f d.tailRef = f e.headRef → d.tailRef = e.headRef :=
    fun d e h' => by
      obtain ⟨v, _, hv, _, hd⟩ := d.linkedRefs
      obtain ⟨_, w, _, hw, he⟩ := e.linkedRefs
      exact H.inj _ _ _ _ hv hd.1 hw he.2.1 h'
  have hinj' : ∀ d e : DependencyDart R S, f d.headRef = f e.tailRef → d.headRef = e.tailRef :=
    fun d e h' => (hinj e d h'.symm).symm
  have key : ∀ {t l : DependencyDart R S}, DependencyWalk t l → ∀ t' : DependencyDart R' S,
      t'.tailRef = f t.tailRef → t'.headRef = f t.headRef →
      ∃ l' : DependencyDart R' S, l'.headRef = f l.headRef ∧ DependencyWalk t' l' := by
    intro t l w
    induction w with
    | single => exact fun t' _ h₂ => ⟨t', h₂, .single _⟩
    | @cons t u l chain forward _ ih =>
        intro t' h₁ h₂
        obtain ⟨u', e₁, e₂⟩ := hlink u
        obtain ⟨l', hl, w'⟩ := ih u' e₁ e₂
        refine ⟨l', hl, .cons ?_ ?_ w'⟩
        · show u'.tailRef.1 = t'.headRef.1
          rw [e₁, h₂, (hst u).1, (hst t).2, chain]
        · rw [DependencyDart.reverses_iff, e₁, e₂, h₁, h₂]
          rintro ⟨k₁, k₂⟩
          exact forward (DependencyDart.reverses_iff.mpr ⟨hinj u t k₁, hinj' u t k₂⟩)
  intro t l w hcl
  obtain ⟨t', e₁, e₂⟩ := hlink t
  obtain ⟨l', hl, w'⟩ := key w t' e₁ e₂
  refine h t' l' w' ?_
  show l'.headRef.1 = t'.tailRef.1
  rw [hl, e₁, (hst l).2, (hst t).1, hcl]

/-- **Linearity is reflected**, for located constellations, `R` with bounded support. -/
theorem linearConstellations {Loc : Type} {Λ : Locations σ Loc} {L L' : Loc → Prop}
    (hl : Λ.LocatedAt L S R) (hl' : Λ.LocatedAt L' S R') {N : Nat} (hN : R.SupportBelow N)
    (h : LinearConstellations S R') : LinearConstellations S R := by
  obtain ⟨⟨N', hN'⟩, hone', hf'⟩ := h
  have hone : R.AtMostOnePartner S := H.atMostOnePartner hone'
  refine ⟨⟨N, hN⟩, hone, ?_⟩
  rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
    hl.renamingLinked]
  exact H.dependencyAcyclic
    ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN' hone'
      hl'.renamingLinked).mp hf')

end RefMap

end RefMap

/-- **Location, read on references.** -/
theorem Locations.locatedAt_iff_refs {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    {S : Bool → Nat → Prop} {Φ : RawConstellation σ} :
    Λ.LocatedAt L S Φ ↔ ∀ (a : Nat × Nat) (v : Term σ), Φ.rayRef a.1 a.2 = some v →
      HasSelectedColour S v → ∃ ℓ, L ℓ ∧ Λ.At ℓ v :=
  ⟨fun h a v ha hs => by
      obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
      exact h r hs,
    fun h _ r hs => h (_, r.index.val) r.value r.rayRef_eq hs⟩

/-- **A list of rays as a star.** -/
def listStar (l : List (Term σ)) : RawStar σ := ⟨l.length, fun i => l[i]⟩

/-- **The rays of a one-star constellation.** -/
theorem rayRef_ofList_listStar (l : List (Term σ)) (j t : Nat) :
    (RawConstellation.ofList [listStar l]).rayRef j t = if j = 0 then l[t]? else none := by
  cases j with
  | zero =>
      simp only [RawConstellation.rayRef, RawConstellation.ofList, listStar,
        List.getElem?_cons_zero, ↓reduceIte]
      by_cases h : t < l.length
      · simp [h]
      · simp [h]
  | succ j => simp [RawConstellation.rayRef, RawConstellation.ofList]

/-- **The rays of the constellation of one star** are those of the star, at the star `0`. -/
theorem RawConstellation.rayRef_ofList_singleton {s : RawStar σ} {k t : Nat} {x : Term σ}
    (h : (RawConstellation.ofList [s]).rayRef k t = some x) :
    k = 0 ∧ ∃ ht : t < s.1, s.2 ⟨t, ht⟩ = x := by
  unfold RawConstellation.rayRef RawConstellation.ofList at h
  rcases k with _ | k
  · by_cases ht : t < s.1
    · simp only [List.getElem?_cons_zero, ht, ↓reduceDIte, Option.some.injEq] at h
      exact ⟨rfl, ht, h⟩
    · simp [ht] at h
  · simp at h

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Joining two linear constellations through one star -/

section Joined

/-- **`(x ⊎ y) ⊎ [l]`**: two constellations and one star of rays `l`. -/
def joined (x y : RawConstellation signature) (l : List (Term signature)) :
    RawConstellation signature :=
  (x.disjointUnion y).disjointUnion (RawConstellation.ofList [listStar l])

theorem joined_apply (x y : RawConstellation signature) (l : List (Term signature)) (n : Nat) :
    joined x y l n = if n % 4 = 0 then x (n / 4) else if n % 4 = 2 then y (n / 4)
      else if n = 1 then some (listStar l) else none := by
  unfold joined RawConstellation.disjointUnion
  by_cases h0 : n % 4 = 0
  · have e1 : n % 2 = 0 := by omega
    have e2 : n / 2 % 2 = 0 := by omega
    have e3 : n / 2 / 2 = n / 4 := by omega
    simp [h0, e1, e2, e3]
  · by_cases h2 : n % 4 = 2
    · have e1 : n % 2 = 0 := by omega
      have e2 : ¬ n / 2 % 2 = 0 := by omega
      have e3 : n / 2 / 2 = n / 4 := by omega
      simp [h2, e1, e2, e3]
    · have e1 : ¬ n % 2 = 0 := by omega
      simp only [h0, h2, e1, ↓reduceIte, RawConstellation.ofList]
      by_cases h1 : n = 1
      · subst h1
        rfl
      · simp only [h1, ↓reduceIte]
        exact List.getElem?_eq_none (by simp; omega)

theorem rayRef_joined (x y : RawConstellation signature) (l : List (Term signature)) (n t : Nat) :
    (joined x y l).rayRef n t = if n % 4 = 0 then x.rayRef (n / 4) t
      else if n % 4 = 2 then y.rayRef (n / 4) t else if n = 1 then l[t]? else none := by
  unfold RawConstellation.rayRef
  rw [joined_apply]
  by_cases h0 : n % 4 = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h2 : n % 4 = 2
    · simp [h2]
    · by_cases h1 : n = 1
      · subst h1
        by_cases h : t < l.length
        · simp [h, listStar]
        · simp [h, listStar]
      · simp [h0, h2, h1]

theorem rayRef_empty (j t : Nat) : (emptyConstellation signature).rayRef j t = none := by
  simp [RawConstellation.rayRef, emptyConstellation]

/-- **The references of the first side**: `x`'s stars, and the first `k` rays of the joining
star. -/
def SideOne (k : Nat) (a : Nat × Nat) : Prop := a.1 % 4 = 0 ∨ (a.1 = 1 ∧ a.2 < k)

/-- **The references of the second side**: `y`'s stars, and the joining star's rays from `k`. -/
def SideTwo (k : Nat) (a : Nat × Nat) : Prop := a.1 % 4 = 2 ∨ (a.1 = 1 ∧ k ≤ a.2)

/-- **A reference of the joining star moved back by `k` positions.** -/
def shiftRef (k : Nat) (a : Nat × Nat) : Nat × Nat := if a.1 = 1 then (1, a.2 - k) else a

variable {x y : RawConstellation signature} {l₁ l₂ : List (Term signature)}

theorem rayRef_joined_one {a : Nat × Nat} (h : SideOne l₁.length a) :
    (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 =
      (joined x (emptyConstellation signature) l₁).rayRef a.1 a.2 := by
  rw [rayRef_joined, rayRef_joined]
  rcases h with h | ⟨h1, h2⟩
  · simp only [h, ↓reduceIte]
  · rw [h1]
    simp only [show ¬ 1 % 4 = 0 by omega, show ¬ 1 % 4 = 2 by omega, ↓reduceIte]
    exact List.getElem?_append_left h2

theorem rayRef_joined_two {a : Nat × Nat} (h : SideTwo l₁.length a) :
    (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 =
      (joined (emptyConstellation signature) y l₂).rayRef (shiftRef l₁.length a).1
        (shiftRef l₁.length a).2 := by
  rcases h with h | ⟨h1, h2⟩
  · have hne : a.1 ≠ 1 := by omega
    simp only [shiftRef, hne, ↓reduceIte]
    rw [rayRef_joined, rayRef_joined]
    simp only [h, show ¬ 2 = 0 by omega, ↓reduceIte]
  · simp only [shiftRef, h1, ↓reduceIte]
    rw [rayRef_joined, rayRef_joined]
    simp only [show ¬ 1 % 4 = 0 by omega, show ¬ 1 % 4 = 2 by omega, ↓reduceIte]
    exact List.getElem?_append_right h2

theorem side_of_rayRef {a : Nat × Nat} {v : Term signature}
    (h : (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 = some v) :
    SideOne l₁.length a ∨ SideTwo l₁.length a := by
  rw [rayRef_joined] at h
  by_cases h0 : a.1 % 4 = 0
  · exact .inl (.inl h0)
  · by_cases h2 : a.1 % 4 = 2
    · exact .inr (.inl h2)
    · by_cases h1 : a.1 = 1
      · by_cases hk : a.2 < l₁.length
        · exact .inl (.inr ⟨h1, hk⟩)
        · exact .inr (.inr ⟨h1, by omega⟩)
      · simp [h0, h2, h1] at h

theorem shiftRef_inj {k : Nat} {a b : Nat × Nat} (ha : SideTwo k a) (hb : SideTwo k b)
    (h : shiftRef k a = shiftRef k b) : a = b := by
  unfold shiftRef at h
  rcases ha with ha | ⟨ha1, ha2⟩ <;> rcases hb with hb | ⟨hb1, hb2⟩
  · simpa [show a.1 ≠ 1 by omega, show b.1 ≠ 1 by omega] using h
  · simp only [show a.1 ≠ 1 by omega, hb1, ↓reduceIte] at h
    exact absurd (congrArg Prod.fst h) (by omega)
  · simp only [show b.1 ≠ 1 by omega, ha1, ↓reduceIte] at h
    exact absurd (congrArg Prod.fst h) (by omega)
  · simp only [ha1, hb1, ↓reduceIte, Prod.mk.injEq, true_and] at h
    exact Prod.ext (ha1.trans hb1.symm) (by omega)

theorem shiftRef_fst (k : Nat) (a : Nat × Nat) : (shiftRef k a).1 = a.1 := by
  unfold shiftRef
  split <;> simp_all

/-! ### Erasing the other side -/

/-- **A selected ray at a site of `M` is kept.** -/
theorem eraseForeign_of_at {M : StableSite → Prop} {ℓ : StableSite} (hM : M ℓ) {v : Term signature}
    (hs : HasSelectedColour selectStable v) (hat : stableLocations.At ℓ v) :
    eraseForeign M v = v := by
  rcases eraseForeign_cases (M := M) v with h | ⟨-, -, ℓ', hℓ', hat'⟩
  · exact h.1
  · exact absurd (at_unique hs hat hat' ▸ hM) hℓ'

/-- **A selected ray after erasing is a kept ray, at sites of `M` only.** -/
theorem eraseForeign_selected {M : StableSite → Prop} {u : Term signature}
    (hs : HasSelectedColour selectStable (eraseForeign M u)) :
    eraseForeign M u = u ∧ ∀ ℓ, stableLocations.At ℓ u → M ℓ := by
  rcases eraseForeign_cases (M := M) u with ⟨h, hn⟩ | ⟨h, -⟩
  · rw [h] at hs
    exact ⟨h, fun ℓ hat => Classical.byContradiction fun hM => hn ⟨hs, ℓ, hM, hat⟩⟩
  · rw [h] at hs
    exact absurd hs (not_selected_var 0)

/-- **A traversal whose two rays are rays of `Φ'` at the same references** is a traversal of `Φ'`
with the same ends and positions. -/
theorem DependencyDart.exists_same {A : Bool → Nat → Prop} {Φ Φ' : RawConstellation signature}
    (t : DependencyDart Φ A)
    (h₁ : Φ'.rayRef t.link.source t.link.left.index.val = some t.link.left.value)
    (h₂ : Φ'.rayRef t.link.target t.link.right.index.val = some t.link.right.value) :
    ∃ t' : DependencyDart Φ' A, t.Same t' := by
  obtain ⟨r, hr, hrv⟩ := RawConstellation.exists_ray_of_rayRef h₁
  obtain ⟨s, hs, hsv⟩ := RawConstellation.exists_ray_of_rayRef h₂
  refine ⟨⟨⟨t.link.source, t.link.target, r, s, by rw [hrv, hsv]; exact t.link.dual⟩, t.reverse⟩,
    ?_⟩
  unfold DependencyDart.Same DependencyDart.tail DependencyDart.head DependencyDart.tailPosition
    DependencyDart.headPosition
  cases t.reverse <;> simp [hr, hs]

variable {L₁ L₂ : StableSite → Prop}

/-- **Joining two linear constellations through one star keeps them linear**: for `x` with the
rays `l₁` linear at `L₁`, and `y` with the rays `l₂` linear at `L₂`, apart, `x` and `y` with the one
star `l₁ ++ l₂` are linear at `L₁ ∪ L₂`. No link joins the two sides, and they share the joining
star only, so a closed walk would have a closed part on one side (`DependencyAcyclic.of_sides`). -/
theorem universeAt_joined (hL : Apart L₁ L₂)
    (h₁ : stableLocations.UniverseAt selectStable linearBase L₁
      (joined x (emptyConstellation signature) l₁))
    (h₂ : stableLocations.UniverseAt selectStable linearBase L₂
      (joined (emptyConstellation signature) y l₂)) :
    stableLocations.UniverseAt selectStable linearBase (sitesUnion L₁ L₂)
      (joined x y (l₁ ++ l₂)) := by
  have loc₁ := Locations.locatedAt_iff_refs.mp h₁.2
  have loc₂ := Locations.locatedAt_iff_refs.mp h₂.2
  -- where the rays of each side are
  have at₁ : ∀ (a : Nat × Nat) (v : Term signature),
      (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 = some v →
      HasSelectedColour selectStable v → SideOne l₁.length a → ∃ ℓ, L₁ ℓ ∧ stableLocations.At ℓ v :=
    fun a v ha hs h => loc₁ a v ((rayRef_joined_one h).symm.trans ha) hs
  have at₂ : ∀ (a : Nat × Nat) (v : Term signature),
      (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 = some v →
      HasSelectedColour selectStable v → SideTwo l₁.length a → ∃ ℓ, L₂ ℓ ∧ stableLocations.At ℓ v :=
    fun a v ha hs h => loc₂ _ v ((rayRef_joined_two h).symm.trans ha) hs
  have hloc : stableLocations.LocatedAt (sitesUnion L₁ L₂) selectStable (joined x y (l₁ ++ l₂)) :=
    Locations.locatedAt_iff_refs.mpr fun a v ha hs => by
      rcases side_of_rayRef ha with h | h
      · obtain ⟨ℓ, hℓ, hat⟩ := at₁ a v ha hs h
        exact ⟨ℓ, .inl hℓ, hat⟩
      · obtain ⟨ℓ, hℓ, hat⟩ := at₂ a v ha hs h
        exact ⟨ℓ, .inr hℓ, hat⟩
  have side₁ : ∀ (a : Nat × Nat) (v : Term signature) (ℓ : StableSite),
      (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 = some v → HasSelectedColour selectStable v → L₁ ℓ →
      stableLocations.At ℓ v → SideOne l₁.length a := fun a v ℓ ha hs hℓ hat => by
    rcases side_of_rayRef ha with h | h
    · exact h
    · obtain ⟨ℓ', hℓ', hat'⟩ := at₂ a v ha hs h
      exact absurd (at_unique hs hat hat' ▸ hℓ') (hL ℓ hℓ)
  have side₂ : ∀ (a : Nat × Nat) (v : Term signature) (ℓ : StableSite),
      (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 = some v → HasSelectedColour selectStable v → L₂ ℓ →
      stableLocations.At ℓ v → SideTwo l₁.length a := fun a v ℓ ha hs hℓ hat => by
    rcases side_of_rayRef ha with h | h
    · obtain ⟨ℓ', hℓ', hat'⟩ := at₁ a v ha hs h
      exact absurd hℓ (hL ℓ' hℓ' ∘ (at_unique hs hat' hat ▸ ·))
    · exact h
  -- bounded support
  obtain ⟨⟨N₁, hN₁⟩, hone₁, -⟩ := h₁.1
  obtain ⟨⟨N₂, hN₂⟩, hone₂, -⟩ := h₂.1
  have hN : (joined x y (l₁ ++ l₂)).SupportBelow (N₁ + N₂ + 2) := fun n hn => by
    have e := joined_apply x y (l₁ ++ l₂) n
    by_cases h0 : n % 4 = 0
    · have := hN₁ n (by rw [joined_apply]; rw [e] at hn; simpa [h0] using hn)
      omega
    · by_cases h2 : n % 4 = 2
      · have := hN₂ n (by rw [joined_apply]; rw [e] at hn; simpa [h0, h2] using hn)
        omega
      · by_cases h1 : n = 1
        · omega
        · rw [e] at hn
          simp [h0, h2, h1] at hn
  -- at most one partner
  rw [RawConstellation.atMostOnePartner_iff_refs] at hone₁ hone₂
  have hone : (joined x y (l₁ ++ l₂)).AtMostOnePartner selectStable := by
    rw [RawConstellation.atMostOnePartner_iff_refs]
    intro a b c v w w' ha hb hc hw hw'
    obtain ⟨ℓ, hℓ, hat⟩ := (Locations.locatedAt_iff_refs.mp hloc) a v ha hw.1
    have hatw := at_of_dual hloc hat hb hw
    have hatw' := at_of_dual hloc hat hc hw'
    rcases hℓ with hℓ | hℓ
    · have sa := side₁ a v ℓ ha hw.1 hℓ hat
      have sb := side₁ b w ℓ hb hw.2.1 hℓ hatw
      have sc := side₁ c w' ℓ hc hw'.2.1 hℓ hatw'
      exact hone₁ a b c v w w' ((rayRef_joined_one sa).symm.trans ha)
        ((rayRef_joined_one sb).symm.trans hb) ((rayRef_joined_one sc).symm.trans hc) hw hw'
    · have sa := side₂ a v ℓ ha hw.1 hℓ hat
      have sb := side₂ b w ℓ hb hw.2.1 hℓ hatw
      have sc := side₂ c w' ℓ hc hw'.2.1 hℓ hatw'
      exact shiftRef_inj sb sc (hone₁ |> fun _ => hone₂ _ _ _ v w w'
        ((rayRef_joined_two sa).symm.trans ha) ((rayRef_joined_two sb).symm.trans hb)
        ((rayRef_joined_two sc).symm.trans hc) hw hw')
  -- acyclicity, through the two sides with the other erased
  have acyc₁ :
      DependencyAcyclic ((joined x y (l₁ ++ l₂)).mapRays (eraseForeign L₁)) selectStable := by
    refine RefMap.dependencyAcyclic (f := id) (g := id) ⟨fun a v ha hs => ?_, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ h => h⟩ (Locations.LinearAt.dependencyAcyclic h₁)
    rw [RawConstellation.rayRef_mapRays] at ha
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨e, hM⟩ := eraseForeign_selected hs
    rw [e] at hs ⊢
    obtain ⟨ℓ, -, hat⟩ := (Locations.locatedAt_iff_refs.mp hloc) a u hu hs
    exact (rayRef_joined_one (side₁ a u ℓ hu hs (hM ℓ hat) hat)).symm.trans hu
  have acyc₂ :
      DependencyAcyclic ((joined x y (l₁ ++ l₂)).mapRays (eraseForeign L₂)) selectStable := by
    have kept : ∀ (a : Nat × Nat) (v : Term signature),
        ((joined x y (l₁ ++ l₂)).mapRays (eraseForeign L₂)).rayRef a.1 a.2 = some v →
        HasSelectedColour selectStable v →
          (joined x y (l₁ ++ l₂)).rayRef a.1 a.2 = some v ∧ SideTwo l₁.length a :=
      fun a v ha hs => by
        rw [RawConstellation.rayRef_mapRays] at ha
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨e, hM⟩ := eraseForeign_selected hs
        rw [e] at hs ⊢
        obtain ⟨ℓ, -, hat⟩ := (Locations.locatedAt_iff_refs.mp hloc) a u hu hs
        exact ⟨hu, side₂ a u ℓ hu hs (hM ℓ hat) hat⟩
    refine RefMap.dependencyAcyclic (f := shiftRef l₁.length) (g := id)
      ⟨fun a v ha hs => ?_, fun a _ _ _ => shiftRef_fst l₁.length a,
        fun a b v w ha hs hb hs' h => shiftRef_inj (kept a v ha hs).2 (kept b w hb hs').2 h⟩
      (Locations.LinearAt.dependencyAcyclic h₂)
    obtain ⟨hu, hs₂⟩ := kept a v ha hs
    exact (rayRef_joined_two hs₂).symm.trans hu
  have hacyc : DependencyAcyclic (joined x y (l₁ ++ l₂)) selectStable := by
    let P : DependencyDart (joined x y (l₁ ++ l₂)) selectStable → Prop := fun t =>
      ∃ ℓ, L₁ ℓ ∧ stableLocations.At ℓ t.link.left.value
    let P' : DependencyDart (joined x y (l₁ ++ l₂)) selectStable → Prop := fun t =>
      ∃ ℓ, L₂ ℓ ∧ stableLocations.At ℓ t.link.left.value
    have hside : ∀ t, P t ∨ P' t := fun t => by
      obtain ⟨ℓ, hℓ, hat⟩ := hloc t.link.left t.link.dual.1
      exact hℓ.elim (fun h => .inl ⟨ℓ, h, hat⟩) (fun h => .inr ⟨ℓ, h, hat⟩)
    have hends : ∀ (t : DependencyDart (joined x y (l₁ ++ l₂)) selectStable) (Z : Nat → Prop),
        Z t.link.source → Z t.link.target → Z t.tail ∧ Z t.head := fun t Z h₁ h₂ => by
      unfold DependencyDart.tail DependencyDart.head
      cases t.reverse <;> exact ⟨by simpa, by simpa⟩
    have hright : ∀ (t : DependencyDart (joined x y (l₁ ++ l₂)) selectStable) (ℓ : StableSite),
        stableLocations.At ℓ t.link.left.value → stableLocations.At ℓ t.link.right.value :=
      fun t ℓ hat => at_of_dual (b := (t.link.target, t.link.right.index.val)) hloc hat
        t.link.right.rayRef_eq t.link.dual
    have hZ : ∀ t, P t →
        (fun n => n % 4 = 0 ∨ n = 1) t.tail ∧ (fun n => n % 4 = 0 ∨ n = 1) t.head :=
      fun t ⟨ℓ, hℓ, hat⟩ => by
        have s₁ := side₁ (t.link.source, t.link.left.index.val) _ ℓ t.link.left.rayRef_eq
          t.link.dual.1 hℓ hat
        have s₂ := side₁ (t.link.target, t.link.right.index.val) _ ℓ t.link.right.rayRef_eq
          t.link.dual.2.1 hℓ (hright t ℓ hat)
        exact hends t (fun n => n % 4 = 0 ∨ n = 1) (s₁.elim Or.inl fun h => Or.inr h.1)
          (s₂.elim Or.inl fun h => Or.inr h.1)
    have hZ' : ∀ t, P' t →
        (fun n => n % 4 = 2 ∨ n = 1) t.tail ∧ (fun n => n % 4 = 2 ∨ n = 1) t.head :=
      fun t ⟨ℓ, hℓ, hat⟩ => by
        have s₁ := side₂ (t.link.source, t.link.left.index.val) _ ℓ t.link.left.rayRef_eq
          t.link.dual.1 hℓ hat
        have s₂ := side₂ (t.link.target, t.link.right.index.val) _ ℓ t.link.right.rayRef_eq
          t.link.dual.2.1 hℓ (hright t ℓ hat)
        exact hends t (fun n => n % 4 = 2 ∨ n = 1) (s₁.elim Or.inl fun h => Or.inr h.1)
          (s₂.elim Or.inl fun h => Or.inr h.1)
    have hm₁ : ∀ t, P t →
        ∃ t' : DependencyDart ((joined x y (l₁ ++ l₂)).mapRays (eraseForeign L₁)) selectStable,
        t.Same t' := fun t ⟨ℓ, hℓ, hat⟩ => by
      refine DependencyDart.exists_same t ?_ ?_ <;> rw [RawConstellation.rayRef_mapRays]
      · rw [t.link.left.rayRef_eq, Option.map_some, eraseForeign_of_at hℓ t.link.dual.1 hat]
      · rw [t.link.right.rayRef_eq, Option.map_some,
          eraseForeign_of_at hℓ t.link.dual.2.1 (hright t ℓ hat)]
    have hm₂ : ∀ t, P' t →
        ∃ t' : DependencyDart ((joined x y (l₁ ++ l₂)).mapRays (eraseForeign L₂)) selectStable,
        t.Same t' := fun t ⟨ℓ, hℓ, hat⟩ => by
      refine DependencyDart.exists_same t ?_ ?_ <;> rw [RawConstellation.rayRef_mapRays]
      · rw [t.link.left.rayRef_eq, Option.map_some, eraseForeign_of_at hℓ t.link.dual.1 hat]
      · rw [t.link.right.rayRef_eq, Option.map_some,
          eraseForeign_of_at hℓ t.link.dual.2.1 (hright t ℓ hat)]
    have hmeet : ∀ n m, (n % 4 = 0 ∨ n = 1) → (n % 4 = 2 ∨ n = 1) →
        ((joined x y (l₁ ++ l₂)) n).isSome →
        (m % 4 = 0 ∨ m = 1) → (m % 4 = 2 ∨ m = 1) → ((joined x y (l₁ ++ l₂)) m).isSome → n = m :=
      fun n m h₁ h₂ _ h₃ h₄ _ => by omega
    intro t l w
    rcases hside t with ht | ht
    · exact DependencyAcyclic.of_sides (Z := fun n => n % 4 = 0 ∨ n = 1)
        (Z' := fun n => n % 4 = 2 ∨ n = 1) hside hZ hZ' hmeet hm₁ hm₂ acyc₁ acyc₂ t l w ht
    · exact DependencyAcyclic.of_sides (P := P') (P' := P) (Z := fun n => n % 4 = 2 ∨ n = 1)
        (Z' := fun n => n % 4 = 0 ∨ n = 1) (fun t => (hside t).symm) hZ' hZ
        (fun n m h₁ h₂ hn h₃ h₄ hm => hmeet n m h₂ h₁ hn h₄ h₃ hm) hm₂ hm₁ acyc₂ acyc₁ t l w ht
  refine ⟨⟨⟨_, hN⟩, hone, ?_⟩, hloc⟩
  rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
    hloc.renamingLinked]
  exact hacyc

end Joined

/-! ## The located switching test -/

section Tests

/-- **A switching** of the par vertices of a sequent's syntax trees, read at their addresses:
`true` keeps the right premise, as `ProofStructure.switching` has it. Its values at other
addresses are not used. -/
abbrev Switching := SequentVertex → Bool

/-- **The test's ray at the leaf `w`**: `−s_w(X)`, at the address site of `w`. -/
abbrev leafRay (w : SequentVertex) : Term signature := stableRay false (.address w)

/-- **The rays of the star containing the root** of the located test of `A` at `w`: the leaves of
`A` that the switching keeps connected to the root. A tensor joins its premises' root stars; a
par keeps the premise its switching selects. -/
def testRoot (ϕ : Switching) : Formula → SequentVertex → List (Term signature)
  | .atom _, w => [leafRay w]
  | .negAtom _, w => [leafRay w]
  | .tensor a b, w => testRoot ϕ a (child w .left) ++ testRoot ϕ b (child w .right)
  | .par a b, w => if ϕ w then testRoot ϕ b (child w .right) else testRoot ϕ a (child w .left)

/-- **The root star of a located test has a ray**: a leaf the switching keeps. -/
theorem testRoot_ne_nil (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex), testRoot ϕ A w ≠ []
  | .atom _, _ => by simp [testRoot]
  | .negAtom _, _ => by simp [testRoot]
  | .tensor a _, w => by
      simp only [testRoot]
      exact fun h => testRoot_ne_nil ϕ a _ (List.append_eq_nil_iff.mp h).1
  | .par a b, w => by
      simp only [testRoot]
      split
      · exact testRoot_ne_nil ϕ b _
      · exact testRoot_ne_nil ϕ a _

/-- **The other stars of the located test** of `A` at `w`: one for each premise that a par's
switching cuts off, with that premise's own test. -/
def testRest (ϕ : Switching) : Formula → SequentVertex → RawConstellation signature
  | .atom _, _ => emptyConstellation signature
  | .negAtom _, _ => emptyConstellation signature
  | .tensor a b, w => (testRest ϕ a (child w .left)).disjointUnion (testRest ϕ b (child w .right))
  | .par a b, w =>
      if ϕ w then
        ((RawConstellation.ofList [listStar (testRoot ϕ a (child w .left))]).disjointUnion
          (testRest ϕ a (child w .left))).disjointUnion (testRest ϕ b (child w .right))
      else
        (testRest ϕ a (child w .left)).disjointUnion
          ((RawConstellation.ofList [listStar (testRoot ϕ b (child w .right))]).disjointUnion
            (testRest ϕ b (child w .right)))

/-- **The located switching test of `A` at `w`** (ES2022 Def 5.4's `Test(⊢ Γ)^ϕ` for one
formula, read at the address sites; see the module docstring): the root star, then the others.
Every ray is `−s_v(X)` at a leaf `v` of `A`; one star for each component of the switching graph. -/
def locatedTest (ϕ : Switching) (A : Formula) (w : SequentVertex) : RawConstellation signature :=
  (RawConstellation.ofList [listStar (testRoot ϕ A w)]).disjointUnion (testRest ϕ A w)

theorem locatedTest_tensor (ϕ : Switching) (a b : Formula) (w : SequentVertex) :
    locatedTest ϕ (.tensor a b) w =
      (RawConstellation.ofList
        [listStar (testRoot ϕ a (child w .left) ++ testRoot ϕ b (child w .right))]).disjointUnion
        ((testRest ϕ a (child w .left)).disjointUnion (testRest ϕ b (child w .right))) := rfl

theorem locatedTest_par_left {ϕ : Switching} (a b : Formula) {w : SequentVertex}
    (h : ϕ w = false) :
    locatedTest ϕ (.par a b) w =
      (RawConstellation.ofList [listStar (testRoot ϕ a (child w .left))]).disjointUnion
        ((testRest ϕ a (child w .left)).disjointUnion (locatedTest ϕ b (child w .right))) := by
  simp only [locatedTest, testRoot, testRest, h, Bool.false_eq_true, ↓reduceIte]

theorem locatedTest_par_right {ϕ : Switching} (a b : Formula) {w : SequentVertex}
    (h : ϕ w = true) :
    locatedTest ϕ (.par a b) w =
      (RawConstellation.ofList [listStar (testRoot ϕ b (child w .right))]).disjointUnion
        ((locatedTest ϕ a (child w .left)).disjointUnion (testRest ϕ b (child w .right))) := by
  simp only [locatedTest, testRoot, testRest, h, ↓reduceIte]

/-- **The test is blind to atom labels**: formulas of the same shape (#306's `SameShape`, the same
connectives and leaf polarities) have the same located tests, at every address and switching.
Even a positive and a negative leaf have the same test (`locatedTest_atom_negAtom`). -/
theorem testRoot_sameShape (ϕ : Switching) :
    ∀ {A B : Formula} (w : SequentVertex), LocatedBasis.SameShape A B →
      testRoot ϕ A w = testRoot ϕ B w
  | .atom _, .atom _, _, _ => rfl
  | .negAtom _, .negAtom _, _, _ => rfl
  | .tensor _ _, .tensor _ _, w, ⟨h₁, h₂⟩ => by
      simp only [testRoot, testRoot_sameShape ϕ (child w .left) h₁,
        testRoot_sameShape ϕ (child w .right) h₂]
  | .par _ _, .par _ _, w, ⟨h₁, h₂⟩ => by
      simp only [testRoot, testRoot_sameShape ϕ (child w .left) h₁,
        testRoot_sameShape ϕ (child w .right) h₂]

theorem testRest_sameShape (ϕ : Switching) :
    ∀ {A B : Formula} (w : SequentVertex), LocatedBasis.SameShape A B →
      testRest ϕ A w = testRest ϕ B w
  | .atom _, .atom _, _, _ => rfl
  | .negAtom _, .negAtom _, _, _ => rfl
  | .tensor _ _, .tensor _ _, w, ⟨h₁, h₂⟩ => by
      simp only [testRest, testRest_sameShape ϕ (child w .left) h₁,
        testRest_sameShape ϕ (child w .right) h₂]
  | .par _ _, .par _ _, w, ⟨h₁, h₂⟩ => by
      simp only [testRest, testRest_sameShape ϕ (child w .left) h₁,
        testRest_sameShape ϕ (child w .right) h₂, testRoot_sameShape ϕ (child w .left) h₁,
        testRoot_sameShape ϕ (child w .right) h₂]

theorem locatedTest_sameShape (ϕ : Switching) {A B : Formula} (w : SequentVertex)
    (h : LocatedBasis.SameShape A B) : locatedTest ϕ A w = locatedTest ϕ B w := by
  rw [locatedTest, locatedTest, testRoot_sameShape ϕ w h, testRest_sameShape ϕ w h]

theorem locatedTest_atom_negAtom (ϕ : Switching) (i j : Nat) (w : SequentVertex) :
    locatedTest ϕ (.atom i) w = locatedTest ϕ (.negAtom j) w := rfl

/-- **The atomic test** `[−s_w(X)]`: the one-ray star at the leaf `w`. -/
def atomTest (w : SequentVertex) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (leafRay w)]

theorem listStar_singleton (r : Term signature) : listStar [r] = unaryStar r := by
  unfold listStar unaryStar
  congr
  funext i
  match i with
  | ⟨0, _⟩ => rfl

/-- **The constellation of one star has its star at `0` only.** -/
theorem eq_zero_of_ofList_singleton_isSome {s : RawStar signature} (j : Nat)
    (h : (RawConstellation.ofList [s] j).isSome) : j = 0 := by
  unfold RawConstellation.ofList at h
  rcases j with _ | j
  · rfl
  · simp at h

/-- **The constellation of the one-ray star `[x]` has the ray `x` at `(0, 0)`, and no other.** -/
theorem rayRef_ofList_unaryStar {x v : Term signature} {k p : Nat}
    (h : (RawConstellation.ofList [unaryStar x]).rayRef k p = some v) : k = 0 ∧ p = 0 ∧ v = x := by
  obtain ⟨rfl, hp, rfl⟩ := RawConstellation.rayRef_ofList_singleton h
  have : p < 1 := hp
  obtain rfl : p = 0 := by omega
  exact ⟨rfl, rfl, rfl⟩

/-- **At a leaf, the located test is the atomic test**, up to presentation. -/
noncomputable def locatedTest_leaf (ϕ : Switching) {A : Formula} (w : SequentVertex)
    (h : testRoot ϕ A w = [leafRay w]) (h' : testRest ϕ A w = emptyConstellation signature) :
    (locatedTest ϕ A w).PresentationEquiv (atomTest w) := by
  unfold locatedTest atomTest
  rw [h, h', listStar_singleton]
  exact RawConstellation.disjointUnion_empty_right _

/-- **The tests of a list of conclusions**, each at `(k, ε)`, as `LocatedBasis.conclusions`
nests them. -/
def conclusionsTest (ϕ : Switching) : List (Formula × Nat) → RawConstellation signature
  | [] => emptyConstellation signature
  | (C, k) :: Γ => (locatedTest ϕ C (k, [])).disjointUnion (conclusionsTest ϕ Γ)

/-- **The located switching test of a sequent** `⊢ C₀, …, Cₙ₋₁`. -/
def switchingTest (Γ : List Formula) (ϕ : Switching) : RawConstellation signature :=
  conclusionsTest ϕ (LocatedBasis.indexed Γ 0)

end Tests

/-! ## The atomic test condition -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **The atomic test condition** for `A` at `w`: at each leaf `v` of `A`, the atomic test
`[−s_v(X)]` lies in the negation of the leaf's interpretation; for `Xᵢ` that is `(Ω i v)^⊥`, and
for `Xᵢ^⊥` it is `Ω i v` itself (`atomicTests_atom_iff`, `atomicTests_negAtom_iff`). -/
def AtomicTests : Formula → SequentVertex → Prop
  | .atom i, w => (Ω.interp (.atom i) w).neg.carrier (atomTest w)
  | .negAtom i, w => (Ω.interp (.negAtom i) w).neg.carrier (atomTest w)
  | .tensor a b, w => AtomicTests a (child w .left) ∧ AtomicTests b (child w .right)
  | .par a b, w => AtomicTests a (child w .left) ∧ AtomicTests b (child w .right)

theorem atomicTests_atom_iff (i : Nat) (w : SequentVertex) :
    Ω.AtomicTests (.atom i) w ↔
      negAt linearBase (addressSite w) (Ω.behaviour i w).carrier (atomTest w) := by
  show negAt linearBase (Ω.behaviour i w).sites (Ω.behaviour i w).carrier _ ↔ _
  rw [Ω.sites_eq]

theorem atomicTests_negAtom_iff (i : Nat) (w : SequentVertex) :
    Ω.AtomicTests (.negAtom i) w ↔ (Ω.behaviour i w).carrier (atomTest w) := by
  show (Ω.behaviour i w).neg.neg.carrier _ ↔ _
  rw [IndexedBehaviour.neg_neg baseUniverse_linearBase]

/-- **The atomic test condition on the basis**: at every address, `[−s_w(X)]` is a test of
`Ω i w` and a member of it. -/
def AtomicTestCondition : Prop :=
  ∀ i w, negAt linearBase (addressSite w) (Ω.behaviour i w).carrier (atomTest w) ∧
    (Ω.behaviour i w).carrier (atomTest w)

theorem atomicTests_of_condition (h : Ω.AtomicTestCondition) :
    ∀ (A : Formula) (w : SequentVertex), Ω.AtomicTests A w
  | .atom i, w => (Ω.atomicTests_atom_iff i w).mpr (h i w).1
  | .negAtom i, w => (Ω.atomicTests_negAtom_iff i w).mpr (h i w).2
  | .tensor a b, _ => ⟨atomicTests_of_condition h a _, atomicTests_of_condition h b _⟩
  | .par a b, _ => ⟨atomicTests_of_condition h a _, atomicTests_of_condition h b _⟩

/-! ## The theorem -/

/-- **Membership of a negation does not see presentations.** -/
theorem neg_congr (X : IndexedBehaviour linearBase) {T T' : RawConstellation signature}
    (e : T.PresentationEquiv T') : X.neg.carrier T ↔ X.neg.carrier T' :=
  (Locations.isPole_universeAt baseUniverse_linearBase X.sites).orthogonalIn_congr e

/-- **The located switching test of a formula lies in the negation of its interpretation** (an
analogue of ES2022 Lemma 6.8 for one formula), under the atomic test condition at its leaves. By
induction on `A`: a leaf is the condition; a par's test is the union of its premises' tests, which
lies in the tensor of their negations (#299's duality, `negAt_parAt`); a tensor's test joins its
premises' root stars, and passes every member `a ⊎ b` of the pre-tensor
(`universeAt_joined`). Lemma 6.6 is not used. -/
theorem locatedTest_mem (ϕ : Switching) :
    ∀ (A : Formula) (w : SequentVertex), Ω.AtomicTests A w →
      (Ω.interp A w).neg.carrier (locatedTest ϕ A w)
  | .atom i, w, h => (neg_congr _ (locatedTest_leaf ϕ (A := .atom i) w rfl rfl)).mpr h
  | .negAtom i, w, h => (neg_congr _ (locatedTest_leaf ϕ (A := .negAtom i) w rfl rfl)).mpr h
  | .tensor a b, w, ⟨ha, hb⟩ => by
      have iha := locatedTest_mem ϕ a _ ha
      have ihb := locatedTest_mem ϕ b _ hb
      rw [interp_tensor]
      have hL := Ω.interp_apart a b w
      show negAt linearBase (sitesUnion _ _) (tensorAt linearBase _ _ _ _) _
      unfold negAt tensorAt
      rw [Locations.orthogonalIn_tensorIn_universeAt baseUniverse_linearBase hL
        (fun _ => Or.inl) (fun _ => Or.inr) (Ω.interp a _).isBehaviour.subset
        (Ω.interp b _).isBehaviour.subset]
      -- each member `a' ⊎ b'` of the pre-tensor, with the test
      have key : ∀ a' b', (Ω.interp a (child w .left)).carrier a' →
          (Ω.interp b (child w .right)).carrier b' →
          stableLocations.UniverseAt selectStable linearBase (sitesUnion
            (Ω.interp a (child w .left)).sites (Ω.interp b (child w .right)).sites)
            ((a'.disjointUnion b').disjointUnion (locatedTest ϕ (.tensor a b) w)) := by
        intro a' b' ha' hb'
        have hP₁ := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
          (Ω.interp a (child w .left)).sites
        have hP₂ := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
          (Ω.interp b (child w .right)).sites
        have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
          (sitesUnion (Ω.interp a (child w .left)).sites (Ω.interp b (child w .right)).sites)
        let M₁ := RawConstellation.ofList [listStar (testRoot ϕ a (child w .left))]
        let M₂ := RawConstellation.ofList [listStar (testRoot ϕ b (child w .right))]
        let R₁ := testRest ϕ a (child w .left)
        let R₂ := testRest ϕ b (child w .right)
        have e₁ : (a'.disjointUnion (M₁.disjointUnion R₁)).PresentationEquiv
            (joined (a'.disjointUnion R₁) (emptyConstellation signature)
              (testRoot ϕ a (child w .left))) :=
          (((RawConstellation.PresentationEquiv.refl a').disjointUnion
            (RawConstellation.disjointUnion_comm M₁ R₁)).trans
            (RawConstellation.disjointUnion_assoc a' R₁ M₁).symm).trans
            ((RawConstellation.disjointUnion_empty_right _).symm.disjointUnion
              (RawConstellation.PresentationEquiv.refl M₁))
        have e₂ : (b'.disjointUnion (M₂.disjointUnion R₂)).PresentationEquiv
            (joined (emptyConstellation signature) (b'.disjointUnion R₂)
              (testRoot ϕ b (child w .right))) :=
          (((RawConstellation.PresentationEquiv.refl b').disjointUnion
            (RawConstellation.disjointUnion_comm M₂ R₂)).trans
            (RawConstellation.disjointUnion_assoc b' R₂ M₂).symm).trans
            ((RawConstellation.disjointUnion_empty_left _).symm.disjointUnion
              (RawConstellation.PresentationEquiv.refl M₂))
        have h₁ := (hP₁.congr e₁).mp (iha.2 a' ha')
        have h₂ := (hP₂.congr e₂).mp (ihb.2 b' hb')
        have hj := universeAt_joined hL h₁ h₂
        let M := RawConstellation.ofList
          [listStar (testRoot ϕ a (child w .left) ++ testRoot ϕ b (child w .right))]
        have e : (joined (a'.disjointUnion R₁) (b'.disjointUnion R₂)
            (testRoot ϕ a (child w .left) ++ testRoot ϕ b (child w .right))).PresentationEquiv
            ((a'.disjointUnion b').disjointUnion (M.disjointUnion (R₁.disjointUnion R₂))) :=
          (((ProofStructure.medial a' R₁ b' R₂).disjointUnion
            (RawConstellation.PresentationEquiv.refl M)).trans
            (RawConstellation.disjointUnion_assoc _ _ M)).trans
            ((RawConstellation.PresentationEquiv.refl _).disjointUnion
              (RawConstellation.disjointUnion_comm _ M))
        exact (hP.congr e).mp hj
      have he : (Ω.interp a (child w .left)).carrier (emptyConstellation signature) :=
        IndexedBehaviour.empty_mem baseUniverse_linearBase _
      have he' : (Ω.interp b (child w .right)).carrier (emptyConstellation signature) :=
        IndexedBehaviour.empty_mem baseUniverse_linearBase _
      refine ⟨?_, ?_⟩
      · have e : (((emptyConstellation signature).disjointUnion
            (emptyConstellation signature)).disjointUnion
            (locatedTest ϕ (.tensor a b) w)).PresentationEquiv (locatedTest ϕ (.tensor a b) w) :=
          ((RawConstellation.disjointUnion_empty_right _).disjointUnion
            (RawConstellation.PresentationEquiv.refl _)).trans
            (RawConstellation.disjointUnion_empty_left _)
        exact ((Locations.isPole_universeAt baseUniverse_linearBase _).congr e).mp
          (key _ _ he he')
      · rintro _ ⟨a', b', ha', hb', rfl⟩
        exact key a' b' ha' hb'
  | .par a b, w, ⟨ha, hb⟩ => by
      have iha := locatedTest_mem ϕ a _ ha
      have ihb := locatedTest_mem ϕ b _ hb
      rw [interp_par]
      have hL := Ω.interp_apart a b w
      show negAt linearBase (sitesUnion _ _) (parAt linearBase _ _ _ _) _
      rw [negAt_parAt baseUniverse_linearBase]
      have hmem := Locations.pretensor_subset_tensorIn_universeAt baseUniverse_linearBase hL
        (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h.1) (fun _ h => h.1) _
        ⟨_, _, iha, ihb, rfl⟩
      have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
        (sitesUnion (Ω.interp a (child w .left)).sites (Ω.interp b (child w .right)).sites)
      cases hϕ : ϕ w with
      | false =>
          rw [locatedTest_par_left a b hϕ]
          exact (hP.orthogonalIn_congr (RawConstellation.disjointUnion_assoc _ _ _)).mp hmem
      | true =>
          rw [locatedTest_par_right a b hϕ]
          refine (hP.orthogonalIn_congr ?_).mp hmem
          exact ((RawConstellation.disjointUnion_assoc _ _ _).symm.trans
            ((RawConstellation.disjointUnion_comm _ _).disjointUnion
              (RawConstellation.PresentationEquiv.refl _))).trans
            (RawConstellation.disjointUnion_assoc _ _ _)

/-- **The located switching test of conclusions lies in the negation of their interpretation.** -/
theorem conclusionsTest_mem (ϕ : Switching) :
    ∀ (Γ : List (Formula × Nat)) (h : (Γ.map Prod.snd).Nodup),
      (∀ c ∈ Γ, Ω.AtomicTests c.1 (c.2, [])) →
      (Ω.conclusions Γ h).neg.carrier (conclusionsTest ϕ Γ)
  | [], _, _ => IndexedBehaviour.empty_mem baseUniverse_linearBase _
  | (C, k) :: Γ, h, hA => by
      rw [conclusions_cons]
      show negAt linearBase (sitesUnion _ _) (parAt linearBase _ _ _ _) _
      rw [negAt_parAt baseUniverse_linearBase]
      exact Locations.pretensor_subset_tensorIn_universeAt baseUniverse_linearBase
        (Ω.apart_conclusions _ (List.nodup_cons.mp h).1) (fun _ => Or.inl) (fun _ => Or.inr)
        (fun _ h => h.1) (fun _ h => h.1) _
        ⟨_, _, Ω.locatedTest_mem ϕ C (k, []) (hA (C, k) List.mem_cons_self),
          conclusionsTest_mem ϕ Γ _ fun c hc => hA c (List.mem_cons_of_mem _ hc), rfl⟩

/-- **A located analogue of ES2022 Lemma 6.8**: for a located basis `Ω` of the linear base, a
sequent `⊢ Γ` and a switching `ϕ`, if the atomic test condition holds at the leaves of `Γ`, the
located switching test lies in the negation of `⟦⊢ Γ⟧`, taken at the sequent's own sites:
`Test(⊢ Γ)^ϕ ∈ ⟦⊢ Γ⟧^⊥`. Counting classes; see the module docstring for the readings. -/
theorem switchingTest_mem (Γ : List Formula) (ϕ : Switching)
    (h : ∀ c ∈ indexed Γ 0, Ω.AtomicTests c.1 (c.2, [])) :
    (Ω.sequent Γ).neg.carrier (switchingTest Γ ϕ) :=
  Ω.conclusionsTest_mem ϕ _ _ h

/-- **For a basis with the atomic test condition**, every switching test of every sequent lies in
the negation of its interpretation. -/
theorem switchingTest_mem_of_condition (h : Ω.AtomicTestCondition) (Γ : List Formula)
    (ϕ : Switching) : (Ω.sequent Γ).neg.carrier (switchingTest Γ ϕ) :=
  Ω.switchingTest_mem Γ ϕ fun c _ => Ω.atomicTests_of_condition h c.1 _

/-- **At a one-literal sequent the condition is necessary**: the test of `⊢ Xᵢ` (or `⊢ Xᵢ^⊥`) lies
in the negation of its interpretation exactly when the atomic test condition holds there. -/
theorem switchingTest_literal_iff (ϕ : Switching) {C : Formula}
    (hC : testRoot ϕ C (0, []) = [leafRay (0, [])])
    (hC' : testRest ϕ C (0, []) = emptyConstellation signature)
    (hA : Ω.AtomicTests C (0, []) ↔ (Ω.interp C (0, [])).neg.carrier (atomTest (0, []))) :
    (Ω.sequent [C]).neg.carrier (switchingTest [C] ϕ) ↔ Ω.AtomicTests C (0, []) := by
  rw [sequent_singleton, hA]
  exact neg_congr _ ((RawConstellation.disjointUnion_empty_right _).trans
    (locatedTest_leaf ϕ (0, []) hC hC'))

theorem switchingTest_atom_iff (ϕ : Switching) (i : Nat) :
    (Ω.sequent [.atom i]).neg.carrier (switchingTest [.atom i] ϕ) ↔
      Ω.AtomicTests (.atom i) (0, []) :=
  Ω.switchingTest_literal_iff ϕ rfl rfl Iff.rfl

theorem switchingTest_negAtom_iff (ϕ : Switching) (i : Nat) :
    (Ω.sequent [.negAtom i]).neg.carrier (switchingTest [.negAtom i] ϕ) ↔
      Ω.AtomicTests (.negAtom i) (0, []) :=
  Ω.switchingTest_literal_iff ϕ rfl rfl Iff.rfl

end LocatedBasis

end TranscendentalSyntax.MLL
