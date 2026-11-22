import Probe.V0Objective

/-!
# Probe (experiment only, #58 C3): the typed linking against every compound test in `𝒰ᵒ`

For `Γ = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` and the typed vehicle `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)]`,
`osequent Γ typedV` holds in the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`):
the vehicle is one class with **every** admissible compound test.

The route:
1. **Tree gluing** (`acyclic_of_tree`, `tree_singleClass`): a ranking in which every link changes
   the rank by one and every star has at most one linked position towards lower ranks gives
   acyclicity (not only paths); with one substitution per star solving the links
   (`LinksSolvedByS`), at most one partner per ray, and a root reaching every star, one class.
2. **Shapes** (`tensor_test_shape`, `par_test_shape`): a test of `X₀ ⊗ X₁` is one star with exactly
   one `−u₀(t₀)` and one `−u₁(t₁)`, jointly solvable against `(0·Y, 1·Y)`; a test of
   `X₀^⊥ ⅋ X₁^⊥` has at most one `+v₀(s₀)` and one `+v₁(s₁)`, in different stars, every star
   holding one, and each `sᵢ` unifies with `i·g` for any ground `g`.
3. **Joint solvability** by grounding: the tensor star's joint solution is made ground, and the
   par test is checked against the ground tensor test `[−v₀(0·g₀), −v₁(1·g₁)]`.
4. **The combination** (`typed_osequent`).

Counting classes, the library's ray-injective execution, stable sites, `𝒰ᵒ` (selected rays with
plain payloads plus uncoloured padding: narrower than ES2022's objective fragment after Def 2.2).
A reconstruction (#58's label 6), not ES2022 Def 6.1 or Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Tree

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C
  LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## Tree gluing -/

section Tree

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **A set of stars closed under links contains everything its members reach.** -/
theorem reach_closed (S : Nat → Prop) (hS : ∀ a b, Φ.LinkedRefs B a b → S a.1 → S b.1)
    {o o' : Nat} (h : Φ.LinkReach B o o') (ho : S o) : S o' := by
  induction h with
  | refl => exact ho
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact hS (_, r.index.val) (_, s.index.val) ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ ih

/-- **One class and a star-scoped solution give connectivity.** -/
theorem allReach {N : Nat} (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : LinksSolvedByS Φ B κ) (hsc : Φ.SingleClass B) :
    ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val :=
  ((singleClass_iffS hN hone hκ (acyclic_of_singleClassS hN hone hκ hsc)).mp hsc).2

/-- A step towards a lower rank. -/
def DownStep (ρ : Nat → Nat) (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (i j : Nat) :
    Prop :=
  ∃ p q, Φ.LinkedRefs B (i, p) (j, q) ∧ ρ j < ρ i

/-- Reaching a star by steps towards lower ranks (an ancestor, or the star itself). -/
inductive DownReach (ρ : Nat → Nat) (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    Nat → Nat → Prop
  | refl (i : Nat) : DownReach ρ Φ B i i
  | step {i j k : Nat} : DownStep ρ Φ B i j → DownReach ρ Φ B j k → DownReach ρ Φ B i k

variable {ρ : Nat → Nat}

theorem DownReach.le {i j : Nat} (h : DownReach ρ Φ B i j) : ρ j ≤ ρ i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih => obtain ⟨-, -, -, hl⟩ := hs; omega

theorem DownReach.snoc {i j k : Nat} (h : DownReach ρ Φ B i j) (hs : DownStep ρ Φ B j k) :
    DownReach ρ Φ B i k := by
  induction h with
  | refl => exact .step hs (.refl _)
  | step h1 _ ih => exact .step h1 (ih hs)

/-- **Graded acyclicity for trees.** If every link changes the rank `ρ` by one, and each star has
at most one linked position towards lower ranks (its *parent* link), then the dependency graph is
acyclic. No bound on the links towards higher ranks: stars may branch. -/
theorem acyclic_of_tree (hone : Φ.AtMostOnePartner B)
    (hstep : ∀ i p j q, Φ.LinkedRefs B (i, p) (j, q) → ρ j = ρ i + 1 ∨ ρ i = ρ j + 1)
    (hdown : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') → Φ.LinkedRefs B (i, q) (k, q') →
      ρ j < ρ i → ρ k < ρ i → p = q) :
    DependencyAcyclic Φ B := by
  have huniq : ∀ a b c, Φ.LinkedRefs B a b → Φ.LinkedRefs B a c → b = c := fun a b c hb hc => by
    obtain ⟨v, w, hv, hw, hd⟩ := hb
    obtain ⟨v', w', hv', hw', hd'⟩ := hc
    rw [hv] at hv'
    cases hv'
    exact RawConstellation.atMostOnePartner_iff_refs.mp hone a b c v w w' hv hw hw' hd hd'
  -- the parent is unique
  have dfun : ∀ {i j j'}, DownStep ρ Φ B i j → DownStep ρ Φ B i j' → j = j' := by
    rintro i j j' ⟨p, q, h, hl⟩ ⟨p', q', h', hl'⟩
    have e := hdown _ _ _ _ _ _ _ h h' hl hl'
    subst e
    exact congrArg Prod.fst (huniq _ _ _ h h')
  -- the ancestor at a given rank is unique
  have anc : ∀ {i j j'}, DownReach ρ Φ B i j → DownReach ρ Φ B i j' → ρ j = ρ j' → j = j' := by
    intro i j j' h
    induction h generalizing j' with
    | refl i =>
        intro h' hr
        cases h' with
        | refl => rfl
        | step hs rest => obtain ⟨-, -, -, hl⟩ := hs; have := rest.le; omega
    | step hs rest ih =>
        intro h' hr
        cases h' with
        | refl => obtain ⟨-, -, -, hl⟩ := hs; have := rest.le; omega
        | step hs' rest' =>
            obtain rfl := dfun hs hs'
            exact ih rest' hr
  have dir : ∀ t : DependencyDart Φ B, ρ t.tail < ρ t.head ∨ ρ t.head < ρ t.tail := fun t => by
    rcases hstep _ _ _ _ (dart_linked t) with h | h <;> omega
  have upStep : ∀ t : DependencyDart Φ B, ρ t.tail < ρ t.head → DownStep ρ Φ B t.head t.tail :=
    fun t h => ⟨_, _, LinkedRefs.symm (dart_linked t), h⟩
  have downStep : ∀ t : DependencyDart Φ B, ρ t.head < ρ t.tail → DownStep ρ Φ B t.tail t.head :=
    fun t h => ⟨_, _, dart_linked t, h⟩
  -- after going up, the next traversal goes up
  have noturn : ∀ t u : DependencyDart Φ B, u.tail = t.head → ¬ t.Reverses u →
      ρ t.tail < ρ t.head → ρ u.tail < ρ u.head := by
    intro t u chain fwd hup
    rcases dir u with h | h
    · exact h
    exfalso
    have lt := dart_linked t
    have lu := dart_linked u
    rw [chain] at lu h
    have hp := hdown _ _ _ _ _ _ _ lu (LinkedRefs.symm lt) h hup
    rw [hp] at lu
    have e := huniq _ _ _ lu (LinkedRefs.symm lt)
    simp only [Prod.mk.injEq] at e
    exact fwd ⟨chain, hp, e.1, e.2⟩
  have upwalk : ∀ t l : DependencyDart Φ B, DependencyWalk t l → ρ t.tail < ρ t.head →
      DownReach ρ Φ B l.head t.head ∧ ρ l.tail < ρ l.head := by
    intro t l w
    induction w with
    | single t => exact fun h => ⟨.refl _, h⟩
    | @cons t u l chain forward rest ih =>
        intro h
        have hu := noturn t u chain forward h
        obtain ⟨hr, hl⟩ := ih hu
        refine ⟨hr.snoc ?_, hl⟩
        rw [← chain]
        exact upStep u hu
  have main : ∀ t l : DependencyDart Φ B, DependencyWalk t l → ρ t.head < ρ t.tail →
      ¬ DownReach ρ Φ B l.head t.tail := by
    intro t l w
    induction w with
    | single t => intro h hr; have := hr.le; omega
    | @cons t u l chain forward rest ih =>
        intro h hr
        rcases dir u with hu | hu
        · obtain ⟨hr', -⟩ := upwalk u l rest hu
          have e1 := hstep _ _ _ _ (dart_linked u)
          have e2 := hstep _ _ _ _ (dart_linked t)
          rw [chain] at e1 hu
          have hs : u.head = t.tail := anc hr' hr (by omega)
          have lt := dart_linked t
          have lu := dart_linked u
          rw [chain, hs] at lu
          have hp := hdown _ _ _ _ _ _ _ (LinkedRefs.symm lu) lt (by rw [hs] at hu; omega) h
          rw [hp] at lu
          have e := huniq _ _ _ lt (LinkedRefs.symm lu)
          simp only [Prod.mk.injEq] at e
          exact forward ⟨chain, e.2.symm, hs, hp⟩
        · exact ih hu (by rw [chain]; exact hr.snoc (downStep t h))
  intro t l w hcl
  rcases dir t with h | h
  · obtain ⟨hr, -⟩ := upwalk t l w h
    have := hr.le
    rw [hcl] at this
    omega
  · exact main t l w h (hcl ▸ .refl _)

/-- **The tree gluing theorem.** One substitution per star solving the links, at most one partner
per ray, an acyclic dependency graph (for instance by `acyclic_of_tree`), and a star reaching every
star: exactly one correct saturated class, and finitely many. -/
theorem tree_singleClass {N : Nat} (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : LinksSolvedByS Φ B κ) (hac : DependencyAcyclic Φ B) {o : Nat}
    (ho : (Φ o).isSome) (hreach : ∀ o' : Φ.Occurrence, Φ.LinkReach B o o'.val) :
    Φ.SingleClass B ∧ Φ.FiniteClasses B :=
  ⟨(singleClass_iffS hN hone hκ hac).mpr ⟨⟨⟨o, ho⟩⟩, fun a b => (hreach a).symm.trans (hreach b)⟩,
    finiteClasses_of_acyclicS hN hone hκ hac⟩

/-- **Extraction: a class gives one substitution at a star, solving every link of it.** With at
most one partner per ray and every star reaching `o`, a correct saturated ray-injective diagram has
a vertex at `o`; its solution, scopes forgotten, is `α`, and each link of `o` is solved by `α` and
the solution at the partner's vertex. Several variables per ray are allowed (no `OneVariable`). -/
theorem star_solution (hone : Φ.AtMostOnePartner B)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) {o : Nat}
    (hreach : ∀ o' : Φ.Occurrence, Φ.LinkReach B o'.val o) :
    ∃ α : Nat → Term σ, ∀ p x j q y, Φ.rayRef o p = some x → Φ.rayRef j q = some y →
      Dual B x y → ∃ β : Nat → Term σ,
        Term.subst α (Term.underlying x) = Term.subst β (Term.underlying y) := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  obtain ⟨w, hw⟩ := PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩)
  refine ⟨fun z => ScopedTerm.forget (θ w z), fun p x j q y hx hy hd => ?_⟩
  rw [← hw] at hx
  obtain ⟨w', -, e⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx hy hd
  exact ⟨_, e⟩

end Tree

/-! ## Terms: plain parts and ground terms -/

section Terms

/-- **The plain part of a term**: coloured subterms replaced by `X`. -/
def strip : Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args => .app (.plain f) (fun i => strip (args i))
  | .app (.colour _ _ _) _ => X

theorem strip_plain : ∀ t : Term signature, PlainTerm (strip t)
  | .var x => .var x
  | .app (.plain f) args => .app f _ (fun i => strip_plain (args i))
  | .app (.colour _ _ _) _ => plainTerm_X

theorem strip_subst {t : Term signature} (ht : PlainTerm t) (α : Nat → Term signature) :
    strip (Term.subst α t) = Term.subst (fun x => strip (α x)) t := by
  induction ht with
  | var x => rfl
  | app f args _ ih =>
      change Term.app (.plain f) (fun i => strip (Term.subst α (args i))) =
        Term.app (.plain f) (fun i => Term.subst _ (args i))
      exact congrArg _ (funext ih)

/-- **A ground term**: every substitution leaves it unchanged. -/
def Ground (g : Term signature) : Prop := ∀ θ : Nat → Term signature, Term.subst θ g = g

theorem ground_const {c : Term signature} (hc : Ground c) (t : Term signature) :
    Ground (Term.subst (fun _ => c) t) := fun θ => by
  rw [SourceDualDescent.subst_subst]
  exact congrArg (fun f => Term.subst f t) (funext fun _ => hc θ)

theorem ground_idx (i : Nat) {g : Term signature} (hg : Ground g) : Ground (dot (idxTerm i) g) :=
  fun θ => by rw [subst_dot, subst_idxTerm, hg]

theorem subst_idx (θ : Nat → Term signature) (i : Nat) :
    Term.subst θ (dot (idxTerm i) X) = dot (idxTerm i) (θ 0) := by
  rw [subst_dot, subst_idxTerm]; rfl

theorem plain_idx (i : Nat) {g : Term signature} (hg : PlainTerm g) : PlainTerm (dot (idxTerm i) g) :=
  plainTerm_dot (plainTerm_idxTerm i) hg

/-- **Equal underlying rays have equal substituted payloads.** -/
theorem payload_eq {α β : Nat → Term signature} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s)
    (h : Term.subst α (Term.underlying (ray b ℓ t)) = Term.subst β (Term.underlying (ray b' ℓ' s))) :
    Term.subst α t = Term.subst β s := by
  rw [subst_underlying_ray _ _ _ ht, subst_underlying_ray _ _ _ hs] at h
  injection h with hh ha
  injection hh with hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ
  exact congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩

theorem unif_var (n : Nat) (s : Term signature) : Unif (.var n) s :=
  ⟨fun _ => s, fun x => .var x, by rw [subst_var_self]; rfl⟩

theorem loc_ray {L : StableSite → Prop} {Φ : RawConstellation signature} (h : OLocated L Φ)
    {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hx : Φ.rayRef k p = some (ray b ℓ t)) : PlainTerm t ∧ L ℓ := by
  rcases h _ _ _ hx with ⟨b', ℓ', t', hℓ, ht, he⟩ | hp
  · obtain ⟨-, rfl, rfl⟩ := ray_inj he; exact ⟨ht, hℓ⟩
  · exact absurd hp ray_not_plain

theorem dual_pn {ℓ : StableSite} {w t : Term signature} (hw : PlainTerm w) (ht : PlainTerm t)
    (hu : Unif w t) : Dual selectStable (ray true ℓ w) (ray false ℓ t) :=
  (dual_ray_iff hw ht).mpr ⟨rfl, rfl, hu⟩

end Terms

/-! ## Tests of `X₀ ⊗ X₁`: one star with one `−u₀(t₀)` and one `−u₁(t₁)` -/

section TensorSide

variable {ℓ₀ ℓ₁ : StableSite} {w₀ w₁ : Term signature} {A : RawConstellation signature}

abbrev L2 (ℓ₀ ℓ₁ : StableSite) : StableSite → Prop := fun ℓ => ℓ = ℓ₀ ∨ ℓ = ℓ₁

/-- `[+ℓ₀(w₀)] ⊎ [+ℓ₁(w₁)] ⊎ A`: a candidate test `A` against a pair of one-ray members. -/
abbrev hU (ℓ₀ ℓ₁ : StableSite) (w₀ w₁ : Term signature) (A : RawConstellation signature) :
    RawConstellation signature :=
  (posPair ℓ₀ ℓ₁ w₀ w₁).disjointUnion A

theorem hU_ref {n p : Nat} {x : Term signature} (h : (hU ℓ₀ ℓ₁ w₀ w₁ A).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = ray true ℓ₀ w₀) ∨ (n = 2 ∧ p = 0 ∧ x = ray true ℓ₁ w₁) ∨
      (n % 2 = 1 ∧ A.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    rcases posPair_rayRef h with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hn, ↓reduceIte] at h
    exact .inr (.inr ⟨by omega, h⟩)

theorem hU_ref0 : (hU ℓ₀ ℓ₁ w₀ w₁ A).rayRef 0 0 = some (ray true ℓ₀ w₀) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem hU_ref2 : (hU ℓ₀ ℓ₁ w₀ w₁ A).rayRef 2 0 = some (ray true ℓ₁ w₁) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem hU_refA (k p : Nat) : (hU ℓ₀ ℓ₁ w₀ w₁ A).rayRef (2 * k + 1) p = A.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem hU_occ {n : Nat} (h : ((hU ℓ₀ ℓ₁ w₀ w₁ A) n).isSome) :
    n = 0 ∨ n = 2 ∨ (n % 2 = 1 ∧ (A (n / 2)).isSome) := by
  change (((posS ℓ₀ w₀).disjointUnion (posS ℓ₁ w₁)).disjointUnion A n).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
    · simp only [hm, ↓reduceIte] at h
      have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hn, ↓reduceIte] at h
    exact .inr (.inr ⟨by omega, h⟩)

theorem hU_occ0 : ((hU ℓ₀ ℓ₁ w₀ w₁ A) 0).isSome := rfl

theorem hU_occ2 : ((hU ℓ₀ ℓ₁ w₀ w₁ A) 2).isSome := rfl

theorem hU_occA {k : Nat} (h : (A k).isSome) : ((hU ℓ₀ ℓ₁ w₀ w₁ A) (2 * k + 1)).isSome := by
  change (((posPair ℓ₀ ℓ₁ w₀ w₁).disjointUnion A) (2 * k + 1)).isSome = true
  unfold RawConstellation.disjointUnion
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  exact h

theorem hU_loc (hw₀ : PlainTerm w₀) (hw₁ : PlainTerm w₁) (hA : OLocated (L2 ℓ₀ ℓ₁) A) :
    OLocated (L2 ℓ₀ ℓ₁) (hU ℓ₀ ℓ₁ w₀ w₁ A) := fun n p x hx => by
  rcases hU_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, hx⟩
  · exact .inl ⟨_, _, _, .inl rfl, hw₀, rfl⟩
  · exact .inl ⟨_, _, _, .inr rfl, hw₁, rfl⟩
  · exact hA _ _ _ hx

/-- **What the generic members `[+ℓᵢ(X)]` force**: at most one negative ray at each site, and no
positive ray at the same site unifying with it. -/
structure PreT (A : RawConstellation signature) (ℓ₀ ℓ₁ : StableSite) : Prop where
  loc : OLocated (L2 ℓ₀ ℓ₁) A
  uniq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    A.rayRef k p = some (ray false ℓ t) → A.rayRef k' p' = some (ray false ℓ t') →
      (k, p) = (k', p')
  free : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
    A.rayRef k p = some (ray false ℓ t) → A.rayRef k' p' = some (ray true ℓ s) → ¬ Unif t s

theorem preT_of (hA : OLocated (L2 ℓ₀ ℓ₁) A)
    (hone : (hU ℓ₀ ℓ₁ X X A).AtMostOnePartner selectStable) : PreT A ℓ₀ ℓ₁ := by
  have refs := RawConstellation.atMostOnePartner_iff_refs.mp hone
  have gen : ∀ {ℓ}, L2 ℓ₀ ℓ₁ ℓ → ∃ g, g % 2 = 0 ∧
      (hU ℓ₀ ℓ₁ X X A).rayRef g 0 = some (ray true ℓ X) := by
    rintro ℓ (rfl | rfl)
    · exact ⟨0, rfl, hU_ref0⟩
    · exact ⟨2, rfl, hU_ref2⟩
  refine ⟨hA, fun {ℓ k p k' p' t t'} h h' => ?_, fun {ℓ k p k' p' t s} h h' hu => ?_⟩
  · obtain ⟨ht, hℓ⟩ := loc_ray hA h
    obtain ⟨ht', -⟩ := loc_ray hA h'
    obtain ⟨g, -, hg⟩ := gen hℓ
    have e := refs (g, 0) (2 * k + 1, p) (2 * k' + 1, p') _ _ _ hg (by rw [hU_refA]; exact h)
      (by rw [hU_refA]; exact h') (dual_pn plainTerm_X ht (unif_X t))
      (dual_pn plainTerm_X ht' (unif_X t'))
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · obtain ⟨ht, hℓ⟩ := loc_ray hA h
    obtain ⟨hs, -⟩ := loc_ray hA h'
    obtain ⟨g, hg2, hg⟩ := gen hℓ
    have e := refs (2 * k + 1, p) (g, 0) (2 * k' + 1, p') _ _ _ (by rw [hU_refA]; exact h) hg
      (by rw [hU_refA]; exact h') (dual_pn plainTerm_X ht (unif_X t)).symm
      ((dual_ray_iff ht hs).mpr ⟨rfl, rfl, hu⟩)
    simp only [Prod.mk.injEq] at e
    omega

/-- **The links of `[+ℓ₀(w₀)] ⊎ [+ℓ₁(w₁)] ⊎ A`**: a member's ray with a negative ray of `A` at
its site. -/
theorem linksH (hT : PreT A ℓ₀ ℓ₁) (hw₀ : PlainTerm w₀) (hw₁ : PlainTerm w₁) {a b : Nat × Nat}
    (h : (hU ℓ₀ ℓ₁ w₀ w₁ A).LinkedRefs selectStable a b) :
    ∃ k p t, (A.rayRef k p = some (ray false ℓ₀ t) ∧ Unif w₀ t ∧
        ((a = (0, 0) ∧ b = (2 * k + 1, p)) ∨ (a = (2 * k + 1, p) ∧ b = (0, 0)))) ∨
      (A.rayRef k p = some (ray false ℓ₁ t) ∧ Unif w₁ t ∧
        ((a = (2, 0) ∧ b = (2 * k + 1, p)) ∨ (a = (2 * k + 1, p) ∧ b = (2, 0)))) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  have hloc := hU_loc hw₀ hw₁ hT.loc
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, hu⟩ := dual_obj (hloc _ _ _ hx) (hloc _ _ _ hy) hd
  rcases hU_ref hx with ⟨ha1, ha2, he⟩ | ⟨ha1, ha2, he⟩ | ⟨ha, hx'⟩ <;>
    rcases hU_ref hy with ⟨hb1, hb2, he'⟩ | ⟨hb1, hb2, he'⟩ | ⟨hb, hy'⟩
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := ray_inj he
    exact ⟨_, _, _, .inl ⟨hy', hu, .inl ⟨Prod.ext ha1 ha2, Prod.ext (by omega) rfl⟩⟩⟩
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := ray_inj he
    exact ⟨_, _, _, .inr ⟨hy', hu, .inl ⟨Prod.ext ha1 ha2, Prod.ext (by omega) rfl⟩⟩⟩
  · obtain ⟨hc, rfl, rfl⟩ := ray_inj he'
    cases c
    · exact ⟨_, _, _, .inl ⟨hx', hu.symm, .inr ⟨Prod.ext (by omega) rfl, Prod.ext hb1 hb2⟩⟩⟩
    · exact absurd hc (by decide)
  · obtain ⟨hc, rfl, rfl⟩ := ray_inj he'
    cases c
    · exact ⟨_, _, _, .inr ⟨hx', hu.symm, .inr ⟨Prod.ext (by omega) rfl, Prod.ext hb1 hb2⟩⟩⟩
    · exact absurd hc (by decide)
  · cases c
    · exact absurd hu (hT.free hx' hy')
    · exact absurd hu.symm (hT.free hy' hx')

/-- **The shape of a tensor test**: one star `k`, its one negative ray at `ℓ₀` (`−ℓ₀(t₀)`) and at
`ℓ₁` (`−ℓ₁(t₁)`), plus `PreT`. -/
structure TSide (A : RawConstellation signature) (ℓ₀ ℓ₁ : StableSite) (k p₀ p₁ : Nat)
    (t₀ t₁ : Term signature) : Prop extends PreT A ℓ₀ ℓ₁ where
  occ : ∀ k', (A k').isSome → k' = k
  ref₀ : A.rayRef k p₀ = some (ray false ℓ₀ t₀)
  ref₁ : A.rayRef k p₁ = some (ray false ℓ₁ t₁)

theorem payload_unique {Φ : RawConstellation signature} {b : Bool} {ℓ : StableSite}
    (uniq : ∀ {k p k' p' : Nat} {t t' : Term signature},
      Φ.rayRef k p = some (ray b ℓ t) → Φ.rayRef k' p' = some (ray b ℓ t') → (k, p) = (k', p')) :
    ∃ T, ∀ k p t, Φ.rayRef k p = some (ray b ℓ t) → t = T := by
  by_cases hex : ∃ k p t, Φ.rayRef k p = some (ray b ℓ t)
  · obtain ⟨k, p, t, h⟩ := hex
    refine ⟨t, fun k' p' t' h' => ?_⟩
    have e := uniq h' h
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2, h] at h'
    exact (ray_inj (Option.some.inj h')).2.2.symm
  · exact ⟨X, fun k p t h => absurd ⟨k, p, t, h⟩ hex⟩

/-- **The shape of `A` from its orthogonality to `[+ℓ₀(X)] ⊎ [+ℓ₁(X)]`.** -/
theorem tside_of (hA : OLocated (L2 ℓ₀ ℓ₁) A) {N : Nat}
    (hN : (hU ℓ₀ ℓ₁ X X A).SupportBelow N)
    (hone : (hU ℓ₀ ℓ₁ X X A).AtMostOnePartner selectStable)
    (hsc : (hU ℓ₀ ℓ₁ X X A).SingleClass selectStable) :
    ∃ k p₀ p₁ t₀ t₁, TSide A ℓ₀ ℓ₁ k p₀ p₁ t₀ t₁ := by
  have hT := preT_of hA hone
  have links := fun {a b} => linksH (a := a) (b := b) hT plainTerm_X plainTerm_X
  obtain ⟨T₀, hT₀⟩ := payload_unique (Φ := A) (ℓ := ℓ₀) hT.uniq
  obtain ⟨T₁, hT₁⟩ := payload_unique (Φ := A) (ℓ := ℓ₁) hT.uniq
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then fun _ => T₀ else if n = 2 then fun _ => T₁ else Term.var
  have k0 : κ 0 = fun _ => T₀ := rfl
  have k2 : κ 2 = fun _ => T₁ := rfl
  have kA : ∀ k, κ (2 * k + 1) = Term.var := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega, ↓reduceIte]
  have hκ : LinksSolvedByS (hU ℓ₀ ℓ₁ X X A) selectStable κ := by
    intro i j r r' hd
    obtain ⟨k, p, t, (⟨hr, -, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨hr, -, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)⟩ :=
      linksH (a := (i, r.index.val)) (b := (j, r'.index.val)) hT plainTerm_X plainTerm_X
        ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩
    all_goals have ht := (loc_ray hA hr).1
    all_goals have hr' := (hU_refA (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (w₀ := X) (w₁ := X) k p).trans hr
    · rw [val_of r h1 hU_ref0, val_of r' h2 hr']
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht, k0, kA,
        subst_var_self, hT₀ _ _ _ hr]
      rfl
    · rw [val_of r h1 hr', val_of r' h2 hU_ref0]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht, k0, kA,
        subst_var_self, hT₀ _ _ _ hr]
      rfl
    · rw [val_of r h1 hU_ref2, val_of r' h2 hr']
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht, k2, kA,
        subst_var_self, hT₁ _ _ _ hr]
      rfl
    · rw [val_of r h1 hr', val_of r' h2 hU_ref2]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht, k2, kA,
        subst_var_self, hT₁ _ _ _ hr]
      rfl
  have hr := allReach hN hone hκ hsc
  -- the negative ray at each site exists
  have ex : ∀ (g g' : Nat) (ℓ : StableSite), ((hU ℓ₀ ℓ₁ X X A) g).isSome →
      ((hU ℓ₀ ℓ₁ X X A) g').isSome → g ≠ g' → (g = 0 ∧ ℓ = ℓ₀ ∨ g = 2 ∧ ℓ = ℓ₁) →
      ∃ k p t, A.rayRef k p = some (ray false ℓ t) := by
    intro g g' ℓ hg hg' hne hgl
    refine Classical.byContradiction fun hex => hne ?_
    refine (reach_closed (fun n => n = g) (fun a b hab ha => ?_) (hr ⟨g, hg⟩ ⟨g', hg'⟩) rfl).symm
    obtain ⟨k, p, t, (⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    all_goals simp only at ha
    all_goals first | omega | skip
    · rcases hgl with ⟨-, rfl⟩ | ⟨h2, -⟩
      · exact absurd ⟨k, p, t, h⟩ hex
      · omega
    · rcases hgl with ⟨h2, -⟩ | ⟨-, rfl⟩
      · omega
      · exact absurd ⟨k, p, t, h⟩ hex
  obtain ⟨k₀, p₀, t₀, h₀⟩ := ex 0 2 ℓ₀ hU_occ0 hU_occ2 (by decide) (.inl ⟨rfl, rfl⟩)
  obtain ⟨k₁, p₁, t₁, h₁⟩ := ex 2 0 ℓ₁ hU_occ2 hU_occ0 (by decide) (.inr ⟨rfl, rfl⟩)
  -- one star holds both
  have hk : k₁ = k₀ := by
    refine Classical.byContradiction fun hne => ?_
    have := reach_closed (fun n => n = 0 ∨ n = 2 * k₀ + 1) (fun a b hab ha => ?_)
      (hr ⟨0, hU_occ0⟩ ⟨2, hU_occ2⟩) (.inl rfl)
    · simp only at this; omega
    obtain ⟨k, p, t, (⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    · have e := hT.uniq h h₀; simp only [Prod.mk.injEq] at e; exact .inr (by simp only; omega)
    · exact .inl rfl
    · simp only at ha; omega
    · simp only at ha
      have e := hT.uniq h h₁; simp only [Prod.mk.injEq] at e; omega
  subst hk
  refine ⟨k₁, p₀, p₁, t₀, t₁, ⟨hT, fun k' hk' => ?_, h₀, h₁⟩⟩
  have := reach_closed (fun n => n = 0 ∨ n = 2 ∨ n = 2 * k₁ + 1) (fun a b hab ha => ?_)
    (hr ⟨0, hU_occ0⟩ ⟨2 * k' + 1, hU_occA hk'⟩) (.inl rfl)
  · simp only at this; omega
  obtain ⟨k, p, t, (⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
    links hab
  · have e := hT.uniq h h₀; simp only [Prod.mk.injEq] at e; exact .inr (.inr (by simp only; omega))
  · exact .inl rfl
  · have e := hT.uniq h h₁; simp only [Prod.mk.injEq] at e; exact .inr (.inr (by simp only; omega))
  · exact .inr (.inl rfl)

theorem tside_neg {k p₀ p₁ : Nat} {t₀ t₁ : Term signature} (hT : TSide A ℓ₀ ℓ₁ k p₀ p₁ t₀ t₁)
    {k' p : Nat} {t : Term signature} :
    (A.rayRef k' p = some (ray false ℓ₀ t) → k' = k ∧ p = p₀ ∧ t = t₀) ∧
      (A.rayRef k' p = some (ray false ℓ₁ t) → k' = k ∧ p = p₁ ∧ t = t₁) := by
  constructor
  · intro h
    have e := hT.uniq h hT.ref₀
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hT.ref₀] at h
    exact ⟨rfl, rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  · intro h
    have e := hT.uniq h hT.ref₁
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hT.ref₁] at h
    exact ⟨rfl, rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩

/-- **Joint solvability of a tensor test against a pair of one-ray members** `[+ℓ₀(w₀)]`,
`[+ℓ₁(w₁)]`: one substitution `α` on the test's star solves both links. The extraction
(`star_solution`) needs the two links to exist; each is forced by the one-class condition. -/
theorem tside_joint {k p₀ p₁ : Nat} {t₀ t₁ : Term signature} (hT : TSide A ℓ₀ ℓ₁ k p₀ p₁ t₀ t₁)
    (hw₀ : PlainTerm w₀) (hw₁ : PlainTerm w₁) {N : Nat}
    (hN : (hU ℓ₀ ℓ₁ w₀ w₁ A).SupportBelow N)
    (hone : (hU ℓ₀ ℓ₁ w₀ w₁ A).AtMostOnePartner selectStable)
    (hsc : (hU ℓ₀ ℓ₁ w₀ w₁ A).SingleClass selectStable) :
    ∃ α β₀ β₁ : Nat → Term signature,
      Term.subst α t₀ = Term.subst β₀ w₀ ∧ Term.subst α t₁ = Term.subst β₁ w₁ := by
  have links := fun {a b} => linksH (a := a) (b := b) hT.toPreT hw₀ hw₁
  have ht₀ := (loc_ray hT.loc hT.ref₀).1
  have ht₁ := (loc_ray hT.loc hT.ref₁).1
  have hA0 := (hU_refA (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (w₀ := w₀) (w₁ := w₁) k p₀).trans hT.ref₀
  have hA1 := (hU_refA (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (w₀ := w₀) (w₁ := w₁) k p₁).trans hT.ref₁
  have hoA := hU_occA (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (w₀ := w₀) (w₁ := w₁)
    (RawConstellation.isSome_of_rayRef hT.ref₀)
  -- each link exists
  have aux : ∀ (wb tb : Term signature), ∃ α β : Nat → Term signature, Unif wb tb →
      Term.subst α wb = Term.subst β tb := fun wb tb => by
    by_cases h : Unif wb tb
    · obtain ⟨α, β, e⟩ := h; exact ⟨α, β, fun _ => e⟩
    · exact ⟨Term.var, Term.var, fun h' => absurd h' h⟩
  have u₀ : Unif w₀ t₀ := by
    refine Classical.byContradiction fun hu => ?_
    obtain ⟨α', β', e'⟩ := aux w₁ t₁
    let κ : Nat → Nat → Term signature := fun n => if n = 2 then α' else β'
    have hκ : LinksSolvedByS (hU ℓ₀ ℓ₁ w₀ w₁ A) selectStable κ := by
      intro i j r r' hd
      obtain ⟨k', p, t, (⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)⟩ :=
        linksH (a := (i, r.index.val)) (b := (j, r'.index.val)) hT.toPreT hw₀ hw₁
          ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).1 hr; exact absurd hu' hu
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).1 hr; exact absurd hu' hu
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).2 hr
        rw [val_of r h1 hU_ref2, val_of r' h2 hA1]
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hw₁, subst_underlying_ray _ _ _ ht₁]
        simp only [κ, show 2 * k' + 1 ≠ 2 by omega, ↓reduceIte, e' hu']
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).2 hr
        rw [val_of r h1 hA1, val_of r' h2 hU_ref2]
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hw₁, subst_underlying_ray _ _ _ ht₁]
        simp only [κ, show 2 * k' + 1 ≠ 2 by omega, ↓reduceIte, e' hu']
    have hr := allReach hN hone hκ hsc
    have := reach_closed (fun n => n = 0) (fun a b hab ha => ?_) (hr ⟨0, hU_occ0⟩ ⟨_, hoA⟩) rfl
    · simp only at this; omega
    obtain ⟨k', p, t, (⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    all_goals simp only at ha
    all_goals first | omega | skip
    obtain ⟨-, -, rfl⟩ := (tside_neg hT).1 hr
    exact absurd hu' hu
  have u₁ : Unif w₁ t₁ := by
    refine Classical.byContradiction fun hu => ?_
    obtain ⟨α', β', e'⟩ := aux w₀ t₀
    let κ : Nat → Nat → Term signature := fun n => if n = 0 then α' else β'
    have hκ : LinksSolvedByS (hU ℓ₀ ℓ₁ w₀ w₁ A) selectStable κ := by
      intro i j r r' hd
      obtain ⟨k', p, t, (⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)⟩ :=
        linksH (a := (i, r.index.val)) (b := (j, r'.index.val)) hT.toPreT hw₀ hw₁
          ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).1 hr
        rw [val_of r h1 hU_ref0, val_of r' h2 hA0]
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hw₀, subst_underlying_ray _ _ _ ht₀]
        simp only [κ, show 2 * k' + 1 ≠ 0 by omega, ↓reduceIte, e' hu']
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).1 hr
        rw [val_of r h1 hA0, val_of r' h2 hU_ref0]
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hw₀, subst_underlying_ray _ _ _ ht₀]
        simp only [κ, show 2 * k' + 1 ≠ 0 by omega, ↓reduceIte, e' hu']
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).2 hr; exact absurd hu' hu
      · obtain ⟨rfl, rfl, rfl⟩ := (tside_neg hT).2 hr; exact absurd hu' hu
    have hr := allReach hN hone hκ hsc
    have := reach_closed (fun n => n = 2) (fun a b hab ha => ?_) (hr ⟨2, hU_occ2⟩ ⟨_, hoA⟩) rfl
    · simp only at this; omega
    obtain ⟨k', p, t, (⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    all_goals simp only at ha
    all_goals first | omega | skip
    obtain ⟨-, -, rfl⟩ := (tside_neg hT).2 hr
    exact absurd hu' hu
  -- every star reaches the test's star
  have hreach : ∀ o : (hU ℓ₀ ℓ₁ w₀ w₁ A).Occurrence,
      (hU ℓ₀ ℓ₁ w₀ w₁ A).LinkReach selectStable o.val (2 * k + 1) := fun o => by
    rcases hU_occ o.property with h | h | ⟨h1, h2⟩
    · rw [h]; exact .single (RawConstellation.linked_of_rayRef (a := (0, 0)) (b := (2 * k + 1, p₀))
        hU_ref0 hA0 (dual_pn hw₀ ht₀ u₀))
    · rw [h]; exact .single (RawConstellation.linked_of_rayRef (a := (2, 0)) (b := (2 * k + 1, p₁))
        hU_ref2 hA1 (dual_pn hw₁ ht₁ u₁))
    · have := hT.occ _ h2
      rw [show o.val = 2 * k + 1 by omega]
      exact .refl
  obtain ⟨D, -⟩ := hsc
  obtain ⟨α, hα⟩ := star_solution hone D hreach
  obtain ⟨β₀, e₀⟩ := hα p₀ _ 0 0 _ hA0 hU_ref0 (dual_pn hw₀ ht₀ u₀).symm
  obtain ⟨β₁, e₁⟩ := hα p₁ _ 2 0 _ hA1 hU_ref2 (dual_pn hw₁ ht₁ u₁).symm
  exact ⟨α, β₀, β₁, payload_eq ht₀ hw₀ e₀, payload_eq ht₁ hw₁ e₁⟩

theorem posPair_OU {ℓ₀ ℓ₁ : StableSite} {w₀ w₁ : Term signature} (hw₀ : PlainTerm w₀)
    (hw₁ : PlainTerm w₁) : OU (L2 ℓ₀ ℓ₁) (posPair ℓ₀ ℓ₁ w₀ w₁) := by
  have hN : (posPair ℓ₀ ℓ₁ w₀ w₁).SupportBelow 2 := fun n hn => by
    change ((posS _ _).disjointUnion (posS _ _) n).isSome = true at hn
    unfold RawConstellation.disjointUnion at hn
    by_cases hk : n % 2 = 0
    · simp only [hk, ↓reduceIte] at hn
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    · simp only [hk, ↓reduceIte] at hn
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
  · rcases posPair_rayRef hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases posPair_rayRef hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact not_dual_same_sign (by assumption) (by assumption)
  · rcases posPair_rayRef hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, .inl rfl, hw₀, rfl⟩
    · exact .inl ⟨_, _, _, .inr rfl, hw₁, rfl⟩

/-- **Tests of `X₀ ⊗ X₁` at `r₀` in `𝒰ᵒ` (necessary shape).** A test is one star with exactly one
negative ray `−u₀(t₀)` at `u₀` and one `−u₁(t₁)` at `u₁`; its positive rays at `uᵢ` do not unify
with `tᵢ`; the rest is padding. One substitution on the star solves `t₀ ≤ 0·Y`, `t₁ ≤ 1·Y` jointly.
From the members `[+u₀(X)] ⊎ [+u₁(X)]` and `[+u₀(0·Y)] ⊎ [+u₁(1·Y)]` of `Ωᵒ_0 ⊙ Ωᵒ_1`. -/
theorem tensor_test_shape {A : RawConstellation signature}
    (h : oitests (.tensor (.atom 0) (.atom 1)) r₀ A) :
    ∃ k p₀ p₁ t₀ t₁, TSide A (.address lu₀) (.address lu₁) k p₀ p₁ t₀ t₁ ∧
      ∃ α β₀ β₁ : Nat → Term signature, Term.subst α t₀ = Term.subst β₀ (dot (idxTerm 0) X) ∧
        Term.subst α t₁ = Term.subst β₁ (dot (idxTerm 1) X) := by
  have orth : ∀ {w₀ w₁ : Term signature}, (w₀ = X ∨ w₀ = dot (idxTerm 0) X) →
      (w₁ = X ∨ w₁ = dot (idxTerm 1) X) →
      OOneAt (formulaSites (.tensor (.atom 0) (.atom 1)) r₀) (posPair (.address lu₀) (.address lu₁) w₀ w₁) A := by
    intro w₀ w₁ h₀ h₁
    have p₀ : PlainTerm w₀ := by rcases h₀ with rfl | rfl; exact plainTerm_X; exact plainTerm_idxX 0
    have p₁ : PlainTerm w₁ := by rcases h₁ with rfl | rfl; exact plainTerm_X; exact plainTerm_idxX 1
    refine h.2 _ (mem_biorthO ((posPair_OU p₀ p₁).of_equiv (fun _ h => h)
      (RawConstellation.PresentationEquiv.refl _)) ⟨_, _, gens_memO _ ?_, gens_memO _ ?_, rfl⟩)
    · rcases h₀ with rfl | rfl; exact .inl rfl; exact .inr rfl
    · rcases h₁ with rfl | rfl; exact .inl rfl; exact .inr rfl
  have hA : OLocated (L2 (.address lu₀) (.address lu₁)) A := h.1.2.mono fun _ h => h
  have hX := orth (.inl rfl) (.inl rfl)
  obtain ⟨k, p₀, p₁, t₀, t₁, hT⟩ :=
    tside_of hA hX.1.1.1.choose_spec hX.1.1.2.1 hX.2
  have hI := orth (.inr rfl) (.inr rfl)
  exact ⟨k, p₀, p₁, t₀, t₁, hT, tside_joint hT (plainTerm_idxX 0) (plainTerm_idxX 1)
    hI.1.1.1.choose_spec hI.1.1.2.1 hI.2⟩

end TensorSide

/-! ## Tests of `X₀^⊥ ⅋ X₁^⊥`: at most one `+v₀(s₀)` and one `+v₁(s₁)`, in different stars -/

section ParSide

variable {ℓ₀ ℓ₁ : StableSite} {q₀ q₁ : Term signature} {P : RawConstellation signature}

/-- `[−ℓ₀(q₀), −ℓ₁(q₁)] ⊎ P`: a one-star tensor test against a candidate `P`. -/
abbrev kU (ℓ₀ ℓ₁ : StableSite) (q₀ q₁ : Term signature) (P : RawConstellation signature) :
    RawConstellation signature :=
  (mid false ℓ₀ q₀ false ℓ₁ q₁).disjointUnion P

theorem kU_ref {n p : Nat} {x : Term signature} (h : (kU ℓ₀ ℓ₁ q₀ q₁ P).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = ray false ℓ₀ q₀) ∨ (n = 0 ∧ p = 1 ∧ x = ray false ℓ₁ q₁) ∨
      (n % 2 = 1 ∧ P.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hn, ↓reduceIte] at h
    exact .inr (.inr ⟨by omega, h⟩)

theorem kU_ref0 : (kU ℓ₀ ℓ₁ q₀ q₁ P).rayRef 0 0 = some (ray false ℓ₀ q₀) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem kU_ref1 : (kU ℓ₀ ℓ₁ q₀ q₁ P).rayRef 0 1 = some (ray false ℓ₁ q₁) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem kU_refP (k p : Nat) : (kU ℓ₀ ℓ₁ q₀ q₁ P).rayRef (2 * k + 1) p = P.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem kU_occ {n : Nat} (h : ((kU ℓ₀ ℓ₁ q₀ q₁ P) n).isSome) :
    n = 0 ∨ (n % 2 = 1 ∧ (P (n / 2)).isSome) := by
  change ((mid false ℓ₀ q₀ false ℓ₁ q₁).disjointUnion P n).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hn, ↓reduceIte] at h
    exact .inr ⟨by omega, h⟩

theorem kU_occ0 : ((kU ℓ₀ ℓ₁ q₀ q₁ P) 0).isSome := rfl

theorem kU_occP {k : Nat} (h : (P k).isSome) : ((kU ℓ₀ ℓ₁ q₀ q₁ P) (2 * k + 1)).isSome := by
  change (((mid false ℓ₀ q₀ false ℓ₁ q₁).disjointUnion P) (2 * k + 1)).isSome = true
  unfold RawConstellation.disjointUnion
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  exact h

theorem kU_loc (hq₀ : PlainTerm q₀) (hq₁ : PlainTerm q₁) (hP : OLocated (L2 ℓ₀ ℓ₁) P) :
    OLocated (L2 ℓ₀ ℓ₁) (kU ℓ₀ ℓ₁ q₀ q₁ P) := fun n p x hx => by
  rcases kU_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, hx⟩
  · exact .inl ⟨_, _, _, .inl rfl, hq₀, rfl⟩
  · exact .inl ⟨_, _, _, .inr rfl, hq₁, rfl⟩
  · exact hP _ _ _ hx

/-- **What the generic test `[−ℓ₀(X), −ℓ₁(Y)]` forces**: at most one positive ray at each site, and
no negative ray at the same site unifying with it. -/
structure PreP (P : RawConstellation signature) (ℓ₀ ℓ₁ : StableSite) : Prop where
  loc : OLocated (L2 ℓ₀ ℓ₁) P
  uniq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {s s' : Term signature},
    P.rayRef k p = some (ray true ℓ s) → P.rayRef k' p' = some (ray true ℓ s') →
      (k, p) = (k', p')
  free : ∀ {ℓ : StableSite} {k p k' p' : Nat} {s z : Term signature},
    P.rayRef k p = some (ray true ℓ s) → P.rayRef k' p' = some (ray false ℓ z) → ¬ Unif s z

/-- The second variable `Y`. -/
abbrev Yv : Term signature := .var 1

theorem preP_of (hP : OLocated (L2 ℓ₀ ℓ₁) P)
    (hone : (kU ℓ₀ ℓ₁ X Yv P).AtMostOnePartner selectStable) : PreP P ℓ₀ ℓ₁ := by
  have refs := RawConstellation.atMostOnePartner_iff_refs.mp hone
  have gen : ∀ {ℓ}, L2 ℓ₀ ℓ₁ ℓ → ∃ g q, (kU ℓ₀ ℓ₁ X Yv P).rayRef 0 g = some (ray false ℓ q) ∧
      PlainTerm q ∧ ∀ s, Unif q s := by
    rintro ℓ (rfl | rfl)
    · exact ⟨0, X, kU_ref0, plainTerm_X, unif_X⟩
    · exact ⟨1, Yv, kU_ref1, .var 1, unif_var 1⟩
  refine ⟨hP, fun {ℓ k p k' p' s s'} h h' => ?_, fun {ℓ k p k' p' s z} h h' hu => ?_⟩
  · obtain ⟨hs, hℓ⟩ := loc_ray hP h
    obtain ⟨hs', -⟩ := loc_ray hP h'
    obtain ⟨g, q, hg, hq, hu⟩ := gen hℓ
    have e := refs (0, g) (2 * k + 1, p) (2 * k' + 1, p') _ _ _ hg (by rw [kU_refP]; exact h)
      (by rw [kU_refP]; exact h') (dual_pn hs hq (hu s).symm).symm (dual_pn hs' hq (hu s').symm).symm
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · obtain ⟨hs, hℓ⟩ := loc_ray hP h
    obtain ⟨hz, -⟩ := loc_ray hP h'
    obtain ⟨g, q, hg, hq, hq'⟩ := gen hℓ
    have e := refs (2 * k + 1, p) (0, g) (2 * k' + 1, p') _ _ _ (by rw [kU_refP]; exact h) hg
      (by rw [kU_refP]; exact h') (dual_pn hs hq (hq' s).symm) (dual_pn hs hz hu)
    simp only [Prod.mk.injEq] at e
    omega

/-- **The links of `[−ℓ₀(q₀), −ℓ₁(q₁)] ⊎ P`**: a test ray with a positive ray of `P` at its
site. -/
theorem linksK (hT : PreP P ℓ₀ ℓ₁) (hq₀ : PlainTerm q₀) (hq₁ : PlainTerm q₁) {a b : Nat × Nat}
    (h : (kU ℓ₀ ℓ₁ q₀ q₁ P).LinkedRefs selectStable a b) :
    ∃ k p s, (P.rayRef k p = some (ray true ℓ₀ s) ∧ Unif q₀ s ∧
        ((a = (0, 0) ∧ b = (2 * k + 1, p)) ∨ (a = (2 * k + 1, p) ∧ b = (0, 0)))) ∨
      (P.rayRef k p = some (ray true ℓ₁ s) ∧ Unif q₁ s ∧
        ((a = (0, 1) ∧ b = (2 * k + 1, p)) ∨ (a = (2 * k + 1, p) ∧ b = (0, 1)))) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  have hloc := kU_loc hq₀ hq₁ hT.loc
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, hu⟩ := dual_obj (hloc _ _ _ hx) (hloc _ _ _ hy) hd
  rcases kU_ref hx with ⟨ha1, ha2, he⟩ | ⟨ha1, ha2, he⟩ | ⟨ha, hx'⟩ <;>
    rcases kU_ref hy with ⟨hb1, hb2, he'⟩ | ⟨hb1, hb2, he'⟩ | ⟨hb, hy'⟩
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := ray_inj he
    exact ⟨_, _, _, .inl ⟨hy', hu, .inl ⟨Prod.ext ha1 ha2, Prod.ext (by omega) rfl⟩⟩⟩
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, -, -⟩ := ray_inj he; exact absurd (ray_inj he').1 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := ray_inj he
    exact ⟨_, _, _, .inr ⟨hy', hu, .inl ⟨Prod.ext ha1 ha2, Prod.ext (by omega) rfl⟩⟩⟩
  · obtain ⟨hc, rfl, rfl⟩ := ray_inj he'
    cases c
    · exact absurd hc (by decide)
    · exact ⟨_, _, _, .inl ⟨hx', hu.symm, .inr ⟨Prod.ext (by omega) rfl, Prod.ext hb1 hb2⟩⟩⟩
  · obtain ⟨hc, rfl, rfl⟩ := ray_inj he'
    cases c
    · exact absurd hc (by decide)
    · exact ⟨_, _, _, .inr ⟨hx', hu.symm, .inr ⟨Prod.ext (by omega) rfl, Prod.ext hb1 hb2⟩⟩⟩
  · cases c
    · exact absurd hu.symm (hT.free hy' hx')
    · exact absurd hu (hT.free hx' hy')

/-- **The shape of a par test**: `PreP`, every star holds a positive ray at `ℓ₀` or at `ℓ₁`, and
no star holds both. A star may be missing: `P` may have no positive ray at `ℓ₀`, or none at all. -/
structure PSide (P : RawConstellation signature) (ℓ₀ ℓ₁ : StableSite) : Prop
    extends PreP P ℓ₀ ℓ₁ where
  cover : ∀ k, (P k).isSome → (∃ p s, P.rayRef k p = some (ray true ℓ₀ s)) ∨
    (∃ p s, P.rayRef k p = some (ray true ℓ₁ s))
  split : ∀ {k p p' : Nat} {s s' : Term signature}, P.rayRef k p = some (ray true ℓ₀ s) →
    P.rayRef k p' = some (ray true ℓ₁ s') → False

theorem pside_of (hP : OLocated (L2 ℓ₀ ℓ₁) P) {N : Nat} (hN : (kU ℓ₀ ℓ₁ X Yv P).SupportBelow N)
    (hone : (kU ℓ₀ ℓ₁ X Yv P).AtMostOnePartner selectStable)
    (hsc : (kU ℓ₀ ℓ₁ X Yv P).SingleClass selectStable) : PSide P ℓ₀ ℓ₁ := by
  have hT := preP_of hP hone
  have links := fun {a b} => linksK (a := a) (b := b) hT plainTerm_X (.var 1)
  obtain ⟨S₀, hS₀⟩ := payload_unique (Φ := P) (b := true) (ℓ := ℓ₀) hT.uniq
  obtain ⟨S₁, hS₁⟩ := payload_unique (Φ := P) (b := true) (ℓ := ℓ₁) hT.uniq
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then (fun x => if x = 0 then S₀ else S₁) else Term.var
  have kP : ∀ k, κ (2 * k + 1) = Term.var := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, ↓reduceIte]
  have hκ : LinksSolvedByS (kU ℓ₀ ℓ₁ X Yv P) selectStable κ := by
    intro i j r r' hd
    obtain ⟨k, p, t, (⟨hr, -, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨hr, -, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)⟩ :=
      linksK (a := (i, r.index.val)) (b := (j, r'.index.val)) hT plainTerm_X (.var 1)
        ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩
    all_goals have ht := (loc_ray hP hr).1
    all_goals have hr' := (kU_refP (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := X) (q₁ := Yv) k p).trans hr
    · rw [val_of r h1 kU_ref0, val_of r' h2 hr']
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht, kP,
        subst_var_self, hS₀ _ _ _ hr]
      rfl
    · rw [val_of r h1 hr', val_of r' h2 kU_ref0]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ ht, kP,
        subst_var_self, hS₀ _ _ _ hr]
      rfl
    · rw [val_of r h1 kU_ref1, val_of r' h2 hr']
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ (.var 1), subst_underlying_ray _ _ _ ht, kP,
        subst_var_self, hS₁ _ _ _ hr]
      rfl
    · rw [val_of r h1 hr', val_of r' h2 kU_ref1]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ (.var 1), subst_underlying_ray _ _ _ ht, kP,
        subst_var_self, hS₁ _ _ _ hr]
      rfl
  have hr := allReach hN hone hκ hsc
  have hac := acyclic_of_singleClassS hN hone hκ hsc
  refine ⟨hT, fun k hk => ?_, fun {k p p' s s'} h h' => ?_⟩
  · have := reach_closed (fun n => n = 0 ∨ (n % 2 = 1 ∧
        ((∃ p s, P.rayRef (n / 2) p = some (ray true ℓ₀ s)) ∨
          (∃ p s, P.rayRef (n / 2) p = some (ray true ℓ₁ s)))))
      (fun a b hab ha => ?_) (hr ⟨0, kU_occ0⟩ ⟨_, kU_occP hk⟩) (.inl rfl)
    · simp only at this
      rcases this with h | ⟨-, h⟩
      · omega
      · rwa [show (2 * k + 1) / 2 = k by omega] at h
    obtain ⟨k', p, t, (⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨h, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    · refine .inr ⟨by simp only; omega, .inl ⟨p, t, ?_⟩⟩
      simp only [show (2 * k' + 1) / 2 = k' by omega]; exact h
    · exact .inl rfl
    · refine .inr ⟨by simp only; omega, .inr ⟨p, t, ?_⟩⟩
      simp only [show (2 * k' + 1) / 2 = k' by omega]; exact h
    · exact .inl rfl
  · -- both rays in one star close a cycle through the test star
    have hs := (loc_ray hP h).1
    have hs' := (loc_ray hP h').1
    obtain ⟨r1, i1, v1⟩ := RawConstellation.exists_ray_of_rayRef
      (kU_ref0 (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := X) (q₁ := Yv) (P := P))
    obtain ⟨r2, i2, v2⟩ := RawConstellation.exists_ray_of_rayRef
      ((kU_refP (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := X) (q₁ := Yv) k p).trans h)
    obtain ⟨r3, i3, v3⟩ := RawConstellation.exists_ray_of_rayRef
      (kU_ref1 (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := X) (q₁ := Yv) (P := P))
    obtain ⟨r4, i4, v4⟩ := RawConstellation.exists_ray_of_rayRef
      ((kU_refP (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := X) (q₁ := Yv) k p').trans h')
    let e1 : DependencyEdge (kU ℓ₀ ℓ₁ X Yv P) selectStable :=
      ⟨0, 2 * k + 1, r1, r2, by rw [v1, v2]; exact (dual_pn hs plainTerm_X (unif_X s).symm).symm⟩
    let e2 : DependencyEdge (kU ℓ₀ ℓ₁ X Yv P) selectStable :=
      ⟨0, 2 * k + 1, r3, r4, by rw [v3, v4]; exact (dual_pn hs' (.var 1) (unif_var 1 s').symm).symm⟩
    let t : DependencyDart (kU ℓ₀ ℓ₁ X Yv P) selectStable := ⟨e1, false⟩
    let u : DependencyDart (kU ℓ₀ ℓ₁ X Yv P) selectStable := ⟨e2, true⟩
    have w : DependencyWalk t u := .cons rfl (fun hrev => by
      have := hrev.2.2.2
      change r3.index.val = r1.index.val at this
      omega) (.single u)
    exact hac t u w rfl

/-- **Each positive ray of a par test unifies with the matching ray of a test star it passes.** -/
theorem pside_unif (hT : PSide P ℓ₀ ℓ₁) (hq₀ : PlainTerm q₀) (hq₁ : PlainTerm q₁) {N : Nat}
    (hN : (kU ℓ₀ ℓ₁ q₀ q₁ P).SupportBelow N)
    (hone : (kU ℓ₀ ℓ₁ q₀ q₁ P).AtMostOnePartner selectStable)
    (hsc : (kU ℓ₀ ℓ₁ q₀ q₁ P).SingleClass selectStable) :
    (∀ k p s, P.rayRef k p = some (ray true ℓ₀ s) → Unif q₀ s) ∧
      (∀ k p s, P.rayRef k p = some (ray true ℓ₁ s) → Unif q₁ s) := by
  have links := fun {a b} => linksK (a := a) (b := b) hT.toPreP hq₀ hq₁
  have pos : ∀ {ℓ k p k' p' s s'}, P.rayRef k p = some (ray true ℓ s) →
      P.rayRef k' p' = some (ray true ℓ s') → k = k' ∧ p = p' ∧ s = s' := fun h h' => by
    have e := hT.uniq h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h] at h'
    exact ⟨rfl, rfl, (ray_inj (Option.some.inj h')).2.2⟩
  have aux : ∀ (ℓ : StableSite) (q : Term signature), ∃ α β : Nat → Term signature,
      ∀ k p s, P.rayRef k p = some (ray true ℓ s) → Unif q s →
        Term.subst α q = Term.subst β s := fun ℓ q => by
    by_cases hex : ∃ k p s, P.rayRef k p = some (ray true ℓ s) ∧ Unif q s
    · obtain ⟨k, p, s, h, α, β, e⟩ := hex
      exact ⟨α, β, fun k' p' s' h' _ => by obtain ⟨-, -, rfl⟩ := pos h h'; exact e⟩
    · exact ⟨Term.var, Term.var, fun k p s h hu => absurd ⟨k, p, s, h, hu⟩ hex⟩
  constructor
  · intro k₀ p₀ s₀ h₀
    refine Classical.byContradiction fun hu => ?_
    obtain ⟨α, β, e⟩ := aux ℓ₁ q₁
    let κ : Nat → Nat → Term signature := fun n => if n = 0 then α else β
    have hκ : LinksSolvedByS (kU ℓ₀ ℓ₁ q₀ q₁ P) selectStable κ := by
      intro i j r r' hd
      obtain ⟨k, p, t, (⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)⟩ :=
        linksK (a := (i, r.index.val)) (b := (j, r'.index.val)) hT.toPreP hq₀ hq₁
          ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩
      · obtain ⟨-, -, rfl⟩ := pos h₀ hr; exact absurd hu' hu
      · obtain ⟨-, -, rfl⟩ := pos h₀ hr; exact absurd hu' hu
      all_goals have ht := (loc_ray hT.loc hr).1
      all_goals have hr' := (kU_refP (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := q₀) (q₁ := q₁) k p).trans hr
      · rw [val_of r h1 kU_ref1, val_of r' h2 hr']
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hq₁, subst_underlying_ray _ _ _ ht]
        simp only [κ, show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, e _ _ _ hr hu']
      · rw [val_of r h1 hr', val_of r' h2 kU_ref1]
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hq₁, subst_underlying_ray _ _ _ ht]
        simp only [κ, show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, e _ _ _ hr hu']
    have hr := allReach hN hone hκ hsc
    have := reach_closed (fun n => n = 2 * k₀ + 1) (fun a b hab ha => ?_)
      (hr ⟨_, kU_occP (RawConstellation.isSome_of_rayRef h₀)⟩ ⟨0, kU_occ0⟩) rfl
    · simp only at this; omega
    obtain ⟨k, p, t, (⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    all_goals simp only at ha
    all_goals first | omega | skip
    · obtain ⟨-, -, rfl⟩ := pos h₀ hr; exact absurd hu' hu
    · obtain rfl : k = k₀ := by omega
      exact (hT.split h₀ hr).elim
  · intro k₁ p₁ s₁ h₁
    refine Classical.byContradiction fun hu => ?_
    obtain ⟨α, β, e⟩ := aux ℓ₀ q₀
    let κ : Nat → Nat → Term signature := fun n => if n = 0 then α else β
    have hκ : LinksSolvedByS (kU ℓ₀ ℓ₁ q₀ q₁ P) selectStable κ := by
      intro i j r r' hd
      obtain ⟨k, p, t, (⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨hr, hu', (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)⟩ :=
        linksK (a := (i, r.index.val)) (b := (j, r'.index.val)) hT.toPreP hq₀ hq₁
          ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩
      rotate_left 2
      · obtain ⟨-, -, rfl⟩ := pos h₁ hr; exact absurd hu' hu
      · obtain ⟨-, -, rfl⟩ := pos h₁ hr; exact absurd hu' hu
      all_goals have ht := (loc_ray hT.loc hr).1
      all_goals have hr' := (kU_refP (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (q₀ := q₀) (q₁ := q₁) k p).trans hr
      · rw [val_of r h1 kU_ref0, val_of r' h2 hr']
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hq₀, subst_underlying_ray _ _ _ ht]
        simp only [κ, show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, e _ _ _ hr hu']
      · rw [val_of r h1 hr', val_of r' h2 kU_ref0]
        obtain ⟨rfl, -⟩ := Prod.mk.inj h1
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        rw [subst_underlying_ray _ _ _ hq₀, subst_underlying_ray _ _ _ ht]
        simp only [κ, show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, e _ _ _ hr hu']
    have hr := allReach hN hone hκ hsc
    have := reach_closed (fun n => n = 2 * k₁ + 1) (fun a b hab ha => ?_)
      (hr ⟨_, kU_occP (RawConstellation.isSome_of_rayRef h₁)⟩ ⟨0, kU_occ0⟩) rfl
    · simp only at this; omega
    obtain ⟨k, p, t, (⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, hu', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ :=
      links hab
    all_goals simp only at ha
    all_goals first | omega | skip
    · obtain rfl : k = k₁ := by omega
      exact (hT.split hr h₁).elim
    · obtain ⟨-, -, rfl⟩ := pos h₁ hr; exact absurd hu' hu

end ParSide

/-! ## One-star tests at the par's sites, and the shape of a par test -/

section ParTests

theorem lv_ne : StableSite.address lv₀ ≠ .address lv₁ := by decide

/-- **A one-star tensor test at `v₀, v₁`.** `[−v₀(q₀), −v₁(q₁)]` is in `⟦X₀^⊥ ⅋ X₁^⊥⟧ᵒ`'s
negation-side, i.e. in `ointerp (X₀^⊥ ⅋ X₁^⊥) r₁ = ¬(¬¬Ωᵒ_0 ⊙ ¬¬Ωᵒ_1)^⊥⊥`, whenever its two
payloads can be solved jointly against any two members' special payloads (`member_side`'s
property). The proof is `glue_oneClass`, as in `hT_O`. -/
theorem vtest {q₀ q₁ : Term signature} (hq₀ : PlainTerm q₀) (hq₁ : PlainTerm q₁)
    (hsol : ∀ s₀ s₁ : Term signature, PlainTerm s₀ → PlainTerm s₁ →
      (∀ t, PlainTerm t → Unif t (dot (idxTerm 0) X) → Unif t s₀) →
      (∀ t, PlainTerm t → Unif t (dot (idxTerm 1) X) → Unif t s₁) →
      ∃ α μ β : Nat → Term signature,
        Term.subst α s₀ = Term.subst μ q₀ ∧ Term.subst μ q₁ = Term.subst β s₁) :
    ointerp (.par (.negAtom 0) (.negAtom 1)) r₁
      (mid false (.address lv₀) q₀ false (.address lv₁) q₁) := by
  let Q := mid false (.address lv₀) q₀ false (.address lv₁) q₁
  have hQOU : OU (formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁) Q := by
    have hN : Q.SupportBelow 1 := fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
      all_goals
        exact mid_dual (c₁ := false) (c₂ := false) lv_ne hq₀ hq₁
          (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
      · exact .inl ⟨_, _, _, .inl rfl, hq₀, rfl⟩
      · exact .inl ⟨_, _, _, .inr rfl, hq₁, rfl⟩
  have core : oneg (formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁)
      ((oneg (addressSite lv₀) (ointerp (.negAtom 0) lv₀)).pretensor
        (oneg (addressSite lv₁) (ointerp (.negAtom 1) lv₁))) Q := by
    refine ⟨hQOU, ?_⟩
    rintro _ ⟨m₀, m₁, h₀, h₁, rfl⟩
    obtain ⟨s₀, r₀', hS₀, -, hu₀⟩ := member_side h₀
    obtain ⟨s₁, r₁', hS₁, hn₁, hu₁⟩ := member_side h₁
    obtain ⟨α, μ, β, e₁, e₂⟩ := hsol s₀ s₁ hS₀.plain hS₁.plain hu₀ hu₁
    have hglue := glue_oneClass (c₁ := false) (c₂ := false) hS₀ hS₁ hn₁ lv_ne hq₀ hq₁
      h₀.1.1.1.choose_spec h₁.1.1.1.choose_spec ⟨e₁, e₂⟩
    exact OOneAt.of_equiv (X := m₀) (Y := Q.disjointUnion m₁)
      ((RawConstellation.disjointUnion_assoc m₀ m₁ Q).trans
        ((RawConstellation.PresentationEquiv.refl m₀).disjointUnion
          (RawConstellation.disjointUnion_comm m₁ Q))).symm (fun _ h => h) hglue
  exact ⟨hQOU, fun M hM => (hM.2 Q core).symm⟩

/-- **Tests of `X₀^⊥ ⅋ X₁^⊥` at `r₁` in `𝒰ᵒ` (necessary shape).** A test has at most one positive
ray at each of `v₀`, `v₁`, in different stars, every star holding one; no negative ray at `vᵢ`
unifies with the positive one. Each positive payload `sᵢ` unifies with `i·gᵢ` for all ground plain
`g₀`, `g₁`. From the one-star tests `[−v₀(X), −v₁(Y)]` and `[−v₀(0·g₀), −v₁(1·g₁)]` (`vtest`). -/
theorem par_test_shape {P : RawConstellation signature}
    (h : oitests (.par (.negAtom 0) (.negAtom 1)) r₁ P) :
    PSide P (.address lv₀) (.address lv₁) ∧
      ∀ g₀ g₁ : Term signature, Ground g₀ → Ground g₁ → PlainTerm g₀ → PlainTerm g₁ →
        (∀ k p s, P.rayRef k p = some (ray true (.address lv₀) s) →
          Unif (dot (idxTerm 0) g₀) s) ∧
        (∀ k p s, P.rayRef k p = some (ray true (.address lv₁) s) →
          Unif (dot (idxTerm 1) g₁) s) := by
  have hP : OLocated (L2 (.address lv₀) (.address lv₁)) P := h.1.2.mono fun _ h => h
  have h₁ := h.2 _ (vtest plainTerm_X (.var 1) (q₁ := Yv) fun s₀ s₁ _ _ _ _ =>
    ⟨Term.var, fun n => if n = 0 then s₀ else s₁, Term.var,
      by rw [subst_var_self]; rfl, by rw [subst_var_self]; rfl⟩)
  have hS := pside_of hP h₁.1.1.1.choose_spec h₁.1.1.2.1 h₁.2
  refine ⟨hS, fun g₀ g₁ gg₀ gg₁ pg₀ pg₁ => ?_⟩
  have hg : ∀ (i : Nat) {g : Term signature}, Ground g → ∀ s,
      (∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s) → PlainTerm g →
      ∃ β, Term.subst β s = dot (idxTerm i) g := fun i g gg s hs pg => by
    obtain ⟨a, b, e⟩ := hs _ (plain_idx i pg)
      ⟨Term.var, fun _ => g, by rw [ground_idx i gg, subst_idx]⟩
    exact ⟨b, by rw [← e, ground_idx i gg]⟩
  have h₂ := h.2 _ (vtest (plain_idx 0 pg₀) (plain_idx 1 pg₁) fun s₀ s₁ _ _ hu₀ hu₁ => by
    obtain ⟨b₀, e₀⟩ := hg 0 gg₀ s₀ hu₀ pg₀
    obtain ⟨b₁, e₁⟩ := hg 1 gg₁ s₁ hu₁ pg₁
    exact ⟨b₀, Term.var, b₁, by rw [e₀, ground_idx 0 gg₀], by rw [e₁, ground_idx 1 gg₁]⟩)
  exact pside_unif hS (plain_idx 0 pg₀) (plain_idx 1 pg₁) h₂.1.1.1.choose_spec h₂.1.1.2.1 h₂.2

end ParTests

/-! ## The typed vehicle against a compound test -/

section Final

abbrev u₀ : StableSite := .address lu₀
abbrev u₁ : StableSite := .address lu₁
abbrev v₀ : StableSite := .address lv₀
abbrev v₁ : StableSite := .address lv₁

theorem typedV_ref {k p : Nat} {x : Term signature} (h : typedV.rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true u₀ X) ∨ (k = 0 ∧ p = 1 ∧ x = ray false v₀ X) ∨
      (k = 1 ∧ p = 0 ∧ x = ray true u₁ X) ∨ (k = 1 ∧ p = 1 ∧ x = ray false v₁ X) := by
  match k, p, h with
  | 0, 0, h => exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
  | 0, 1, h => exact .inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
  | 1, 0, h => exact .inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 1, 1, h => exact .inr (.inr (.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 0, _ + 2, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle,
      oneLinkStar, binaryStar] at h; omega
  | 1, _ + 2, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle,
      oneLinkStar, binaryStar] at h; omega
  | _ + 2, _, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle] at h

theorem typedV_support : typedV.SupportBelow 2 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega

variable {A P : RawConstellation signature}

abbrev gU (A P : RawConstellation signature) : RawConstellation signature :=
  typedV.disjointUnion (A.disjointUnion P)

theorem gU_ref {n p : Nat} {x : Term signature} (h : (gU A P).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = ray true u₀ X) ∨ (n = 0 ∧ p = 1 ∧ x = ray false v₀ X) ∨
      (n = 2 ∧ p = 0 ∧ x = ray true u₁ X) ∨ (n = 2 ∧ p = 1 ∧ x = ray false v₁ X) ∨
      (n % 4 = 1 ∧ A.rayRef (n / 4) p = some x) ∨ (n % 4 = 3 ∧ P.rayRef (n / 4) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    rcases typedV_ref h with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨by omega, rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨by omega, rfl, rfl⟩)))
  · simp only [hn, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩))))
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩))))

theorem gU_refW00 : (gU A P).rayRef 0 0 = some (ray true u₀ X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem gU_refW01 : (gU A P).rayRef 0 1 = some (ray false v₀ X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem gU_refW10 : (gU A P).rayRef 2 0 = some (ray true u₁ X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem gU_refW11 : (gU A P).rayRef 2 1 = some (ray false v₁ X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem gU_refA (k p : Nat) : (gU A P).rayRef (4 * k + 1) p = A.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (4 * k + 1) % 2 = 1 by omega, show (4 * k + 1) / 2 = 2 * k by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]

theorem gU_refP (k p : Nat) : (gU A P).rayRef (4 * k + 3) p = P.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (4 * k + 3) % 2 = 1 by omega, show (4 * k + 3) / 2 = 2 * k + 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]

theorem gU_occ {n : Nat} (h : ((gU A P) n).isSome) :
    n = 0 ∨ n = 2 ∨ (n % 4 = 1 ∧ (A (n / 4)).isSome) ∨ (n % 4 = 3 ∧ (P (n / 4)).isSome) := by
  change ((typedV.disjointUnion (A.disjointUnion P)) n).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hn, ↓reduceIte] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩))
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩))

theorem gU_occ0 : ((gU A P) 0).isSome := rfl
theorem gU_occ2 : ((gU A P) 2).isSome := rfl

/-- The links of the typed union, negative end first: `−u₀(t₀)`–`+u₀(X)`, `−u₁(t₁)`–`+u₁(X)`,
`−v₀(X)`–`+v₀(s₀)` and `−v₁(X)`–`+v₁(s₁)` (the last two when the par test has those rays). -/
def GL (P : RawConstellation signature) (k p₀ p₁ : Nat) (a b : Nat × Nat) : Prop :=
  (a = (4 * k + 1, p₀) ∧ b = (0, 0)) ∨ (a = (4 * k + 1, p₁) ∧ b = (2, 0)) ∨
    (a = (0, 1) ∧ ∃ k' q s, b = (4 * k' + 3, q) ∧ P.rayRef k' q = some (ray true v₀ s)) ∨
    (a = (2, 1) ∧ ∃ k' q s, b = (4 * k' + 3, q) ∧ P.rayRef k' q = some (ray true v₁ s))

theorem uv_apart {ℓ : StableSite} (h : L2 u₀ u₁ ℓ) (h' : L2 v₀ v₁ ℓ) : False := by
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)

theorem link_core {k p₀ p₁ : Nat} {t₀ t₁ : Term signature} (hT : TSide A u₀ u₁ k p₀ p₁ t₀ t₁)
    (hS : PSide P v₀ v₁) {a b : Nat × Nat} {ℓ : StableSite} {t s : Term signature}
    (ha : (gU A P).rayRef a.1 a.2 = some (ray false ℓ t))
    (hb : (gU A P).rayRef b.1 b.2 = some (ray true ℓ s)) (hu : Unif t s) : GL P k p₀ p₁ a b := by
  rcases gU_ref ha with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, ha'⟩ |
      ⟨h1, ha'⟩ <;>
    rcases gU_ref hb with ⟨h3, h4, he'⟩ | ⟨h3, h4, he'⟩ | ⟨h3, h4, he'⟩ | ⟨h3, h4, he'⟩ | ⟨h3, hb'⟩ |
      ⟨h3, hb'⟩
  all_goals first
    | exact absurd (ray_inj he).1 (by decide)
    | exact absurd (ray_inj he').1 (by decide)
    | skip
  -- W-negative at `vᵢ` against W-positive at `uⱼ`
  all_goals first
    | exact absurd ((ray_inj he).2.1.symm.trans (ray_inj he').2.1) (by decide)
    | skip
  · obtain ⟨-, rfl, -⟩ := ray_inj he
    exact (uv_apart (loc_ray hT.loc hb').2 (.inl rfl)).elim
  · obtain ⟨-, rfl, -⟩ := ray_inj he
    exact .inr (.inr (.inl ⟨Prod.ext h1 h2, b.1 / 4, b.2, s, Prod.ext (by omega) rfl, hb'⟩))
  · obtain ⟨-, rfl, -⟩ := ray_inj he
    exact (uv_apart (loc_ray hT.loc hb').2 (.inr rfl)).elim
  · obtain ⟨-, rfl, -⟩ := ray_inj he
    exact .inr (.inr (.inr ⟨Prod.ext h1 h2, b.1 / 4, b.2, s, Prod.ext (by omega) rfl, hb'⟩))
  · obtain ⟨-, rfl, -⟩ := ray_inj he'
    obtain ⟨e1, e2, -⟩ := (tside_neg hT).1 ha'
    exact .inl ⟨Prod.ext (by omega) e2, Prod.ext h3 h4⟩
  · obtain ⟨-, rfl, -⟩ := ray_inj he'
    obtain ⟨e1, e2, -⟩ := (tside_neg hT).2 ha'
    exact .inr (.inl ⟨Prod.ext (by omega) e2, Prod.ext h3 h4⟩)
  · exact absurd hu (hT.free ha' hb')
  · exact (uv_apart (loc_ray hT.loc ha').2 (loc_ray hS.loc hb').2).elim
  · obtain ⟨-, rfl, -⟩ := ray_inj he'
    exact (uv_apart (.inl rfl) (loc_ray hS.loc ha').2).elim
  · obtain ⟨-, rfl, -⟩ := ray_inj he'
    exact (uv_apart (.inr rfl) (loc_ray hS.loc ha').2).elim
  · exact (uv_apart (loc_ray hT.loc hb').2 (loc_ray hS.loc ha').2).elim
  · exact absurd hu.symm (hS.free hb' ha')

theorem pv_ne {P : RawConstellation signature} {k q k' q' : Nat} {s s' : Term signature}
    (h : P.rayRef k q = some (ray true v₀ s)) (h' : P.rayRef k' q' = some (ray true v₁ s'))
    (hk : k = k') (hq : q = q') : False := by
  subst hk hq
  rw [h] at h'
  exact absurd (ray_inj (Option.some.inj h')).2.1 (by decide)

/-- **At most one partner** in the typed union. -/
theorem gl_partner {k p₀ p₁ : Nat} (hp : p₀ ≠ p₁) (hS : PSide P v₀ v₁) {a b c : Nat × Nat}
    (H : GL P k p₀ p₁ a b ∨ GL P k p₀ p₁ b a) (H' : GL P k p₀ p₁ a c ∨ GL P k p₀ p₁ c a) :
    b = c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  rcases H with H | H <;> rcases H' with H' | H' <;>
    rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, k₁, q₁, s₁, h2, h₁⟩ | ⟨h1, k₁, q₁, s₁, h2, h₁⟩ <;>
    rcases H' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, k₂, q₂, s₂, h4, h₂⟩ | ⟨h3, k₂, q₂, s₂, h4, h₂⟩
  all_goals simp only [Prod.mk.injEq] at h1 h2 h3 h4 ⊢
  all_goals first
    | exact ⟨by omega, by omega⟩
    | (have e := hS.uniq h₁ h₂; simp only [Prod.mk.injEq] at e; exact ⟨by omega, by omega⟩)
    | (exact (pv_ne h₁ h₂ (by omega) (by omega)).elim)
    | (exact (pv_ne h₂ h₁ (by omega) (by omega)).elim)

/-- The ranks: the tensor test's star `0`, the wires `1`, the par test's stars `2`. -/
def ρG (n : Nat) : Nat := if n % 4 = 1 then 0 else if n % 4 = 3 then 2 else 1

theorem ρ0 : ρG 0 = 1 := rfl
theorem ρ2 : ρG 2 = 1 := rfl
theorem ρA (k : Nat) : ρG (4 * k + 1) = 0 := by
  simp only [ρG, show (4 * k + 1) % 4 = 1 by omega, ↓reduceIte]
theorem ρP (k : Nat) : ρG (4 * k + 3) = 2 := by
  simp only [ρG, show (4 * k + 3) % 4 = 3 by omega, show ¬ (3 = 1) by omega, ↓reduceIte]

theorem gl_step {k p₀ p₁ : Nat} {a b : Nat × Nat} (H : GL P k p₀ p₁ a b) :
    ρG b.1 = ρG a.1 + 1 ∨ ρG a.1 = ρG b.1 + 1 := by
  rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, k', q, s, rfl, -⟩ | ⟨rfl, k', q, s, rfl, -⟩ <;>
    dsimp only <;> simp only [ρ0, ρ2, ρA, ρP] <;> exact .inl trivial

/-- **One parent link per star**: the links of a star towards lower ranks leave by one position. -/
theorem gl_down {k p₀ p₁ : Nat} (hp : p₀ ≠ p₁) (hS : PSide P v₀ v₁) {i p q : Nat} {b c : Nat × Nat}
    (H : GL P k p₀ p₁ (i, p) b ∨ GL P k p₀ p₁ b (i, p))
    (H' : GL P k p₀ p₁ (i, q) c ∨ GL P k p₀ p₁ c (i, q))
    (hb : ρG b.1 < ρG i) (hc : ρG c.1 < ρG i) : p = q := by
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only at hb hc
  rcases H with H | H <;> rcases H' with H' | H' <;>
    rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, k₁, q₁, s₁, h2, h₁⟩ | ⟨h1, k₁, q₁, s₁, h2, h₁⟩ <;>
    rcases H' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, k₂, q₂, s₂, h4, h₂⟩ | ⟨h3, k₂, q₂, s₂, h4, h₂⟩
  all_goals simp only [Prod.mk.injEq] at h1 h2 h3 h4
  all_goals obtain ⟨rfl, rfl⟩ := h1
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := h2)
    | skip
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := h4)
    | (obtain ⟨rfl, rfl⟩ := h3)
    | skip
  all_goals simp only [ρ0, ρ2, ρA, ρP] at hb hc
  all_goals first
    | omega
    | (have e := hS.uniq h₁ h₂; simp only [Prod.mk.injEq] at e; omega)
    | (exact (pv_ne h₁ h₂ (by omega) (by omega)).elim)
    | (exact (pv_ne h₂ h₁ (by omega) (by omega)).elim)
    | (exact (hS.split h₁ (by obtain ⟨e1, rfl⟩ := h4; rw [show k₂ = k₁ by omega] at h₂; exact h₂)).elim)
    | (exact (hS.split h₂ (by obtain ⟨e1, rfl⟩ := h2; rw [show k₁ = k₂ by omega] at h₁; exact h₁)).elim)
    | (exact (hS.split (by obtain ⟨e1, rfl⟩ := h4; rw [show k₂ = k₁ by omega] at h₂; exact h₂) h₁).elim)
    | (exact (hS.split h₁ (by obtain ⟨e1, rfl⟩ := h2; rw [show k₂ = k₁ by omega] at h₂; exact h₂)).elim)

/-- **The gluing at the sequent.** The typed vehicle with a tensor test `A` (shape `TSide`, jointly
solvable against `(0·Y, 1·Y)`) and a par test `P` (shape `PSide`, unifying with every ground
`i·gᵢ`) is in `𝒰ᵒ` at the sequent's sites, with exactly one class. The joint solution: the tensor
star's solution made plain (`strip`) and ground, the wires take `0·g₀` and `1·g₁`, and the par
test's two stars their own substitutions. The tree is `a — W₀ — p₀`, `a — W₁ — p₁` (ranks 0/1/2,
`acyclic_of_tree`); `p₀`, `p₁` may be missing. -/
theorem typed_glue (hA : OU (formulaSites (.tensor (.atom 0) (.atom 1)) r₀) A)
    (hP : OU (formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁) P)
    {k p₀ p₁ : Nat} {t₀ t₁ : Term signature} (hT : TSide A u₀ u₁ k p₀ p₁ t₀ t₁)
    {α β₀' β₁' : Nat → Term signature} (hj₀ : Term.subst α t₀ = Term.subst β₀' (dot (idxTerm 0) X))
    (hj₁ : Term.subst α t₁ = Term.subst β₁' (dot (idxTerm 1) X)) (hS : PSide P v₀ v₁)
    (hPu : ∀ g₀ g₁ : Term signature, Ground g₀ → Ground g₁ → PlainTerm g₀ → PlainTerm g₁ →
      (∀ k p s, P.rayRef k p = some (ray true v₀ s) → Unif (dot (idxTerm 0) g₀) s) ∧
      (∀ k p s, P.rayRef k p = some (ray true v₁ s) → Unif (dot (idxTerm 1) g₁) s)) :
    OOneAt (placedSites (rootPlacement Γc 0)) typedV (A.disjointUnion P) := by
  have ht₀ := (loc_ray hT.loc hT.ref₀).1
  have ht₁ := (loc_ray hT.loc hT.ref₁).1
  have hp : p₀ ≠ p₁ := fun e => by
    have := hT.ref₁
    rw [← e, hT.ref₀] at this
    exact absurd (ray_inj (Option.some.inj this)).2.1 (by decide)
  -- the tensor star's solution, made plain and ground
  let c : Term signature := idxTerm 0
  have gc : Ground c := fun θ => subst_idxTerm θ 0
  let α' : Nat → Term signature := fun x => Term.subst (fun _ => c) (strip (α x))
  have key : ∀ (i : Nat) (t : Term signature) (β : Nat → Term signature), PlainTerm t →
      Term.subst α t = Term.subst β (dot (idxTerm i) X) →
      Term.subst α' t = dot (idxTerm i) (Term.subst (fun _ => c) (strip (β 0))) := by
    intro i t β ht e
    have : Term.subst α' t = Term.subst (fun _ => c) (strip (Term.subst α t)) := by
      rw [strip_subst ht, SourceDualDescent.subst_subst]
    rw [this, e, strip_subst (plainTerm_idxX i), subst_idx, subst_dot, subst_idxTerm]
  let g₀ : Term signature := Term.subst (fun _ => c) (strip (β₀' 0))
  let g₁ : Term signature := Term.subst (fun _ => c) (strip (β₁' 0))
  have hα₀ : Term.subst α' t₀ = dot (idxTerm 0) g₀ := key 0 t₀ β₀' ht₀ hj₀
  have hα₁ : Term.subst α' t₁ = dot (idxTerm 1) g₁ := key 1 t₁ β₁' ht₁ hj₁
  have pg : ∀ β : Nat → Term signature, PlainTerm (Term.subst (fun _ => c) (strip (β 0))) :=
    fun β => PlainTerm.subst_closed (strip_plain _) _ fun _ => plainTerm_idxTerm 0
  obtain ⟨hu₀, hu₁⟩ := hPu g₀ g₁ (ground_const gc _) (ground_const gc _) (pg β₀') (pg β₁')
  -- the par test's two stars
  have pβ : ∀ (i : Nat) (ℓ : StableSite) (g : Term signature), Ground (dot (idxTerm i) g) →
      (∀ k p s, P.rayRef k p = some (ray true ℓ s) → Unif (dot (idxTerm i) g) s) →
      ∃ β : Nat → Term signature, ∀ k q s, P.rayRef k q = some (ray true ℓ s) →
        Term.subst β s = dot (idxTerm i) g := by
    intro i ℓ g gg hu
    by_cases hex : ∃ k q s, P.rayRef k q = some (ray true ℓ s)
    · obtain ⟨k, q, s, h⟩ := hex
      obtain ⟨a, b, e⟩ := hu k q s h
      refine ⟨b, fun k' q' s' h' => ?_⟩
      have e' := hS.uniq h' h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      rw [h] at h'
      obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h')
      rw [← e, gg]
    · exact ⟨Term.var, fun k q s h => absurd ⟨k, q, s, h⟩ hex⟩
  obtain ⟨β₀, hβ₀⟩ := pβ 0 v₀ g₀ (ground_idx 0 (ground_const gc _)) hu₀
  obtain ⟨β₁, hβ₁⟩ := pβ 1 v₁ g₁ (ground_idx 1 (ground_const gc _)) hu₁
  -- the union
  let L := placedSites (rootPlacement Γc 0)
  have mt : ∀ ℓ, formulaSites (.tensor (.atom 0) (.atom 1)) r₀ ℓ → L ℓ :=
    fun ℓ h => ⟨_, List.mem_cons_self, h⟩
  have mp : ∀ ℓ, formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁ ℓ → L ℓ :=
    fun ℓ h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  have hloc : OLocated L (gU A P) := fun n q x hx => by
    rcases gU_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
    · exact .inl ⟨_, _, _, mt _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, mp _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, mt _ (.inr rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, mp _ (.inr rfl), plainTerm_X, rfl⟩
    · exact (hA.2 _ _ _ hx).mono mt
    · exact (hP.2 _ _ _ hx).mono mp
  have links : ∀ {a b : Nat × Nat}, (gU A P).LinkedRefs selectStable a b →
      GL P k p₀ p₁ a b ∨ GL P k p₀ p₁ b a := by
    intro a b h
    obtain ⟨x, y, hx, hy, hd⟩ := h
    obtain ⟨cc, ℓ, t, s, -, -, -, -, rfl, rfl, hu⟩ :=
      dual_obj (hloc _ _ _ hx) (hloc _ _ _ hy) hd
    cases cc
    · exact .inl (link_core hT hS hx hy hu)
    · exact .inr (link_core hT hS hy hx hu.symm)
  have hN : (gU A P).SupportBelow _ :=
    typedV_support.disjointUnion (hA.1.1.choose_spec.disjointUnion hP.1.1.choose_spec)
  have hone : (gU A P).AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' =>
      gl_partner hp hS (links ⟨_, _, ha, hb, hd⟩) (links ⟨_, _, ha, hc, hd'⟩)
  have hA0 := (gU_refA (A := A) (P := P) k p₀).trans hT.ref₀
  have hA1 := (gU_refA (A := A) (P := P) k p₁).trans hT.ref₁
  -- one substitution per star
  open Classical in
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then fun _ => dot (idxTerm 0) g₀ else if n = 2 then fun _ => dot (idxTerm 1) g₁
    else if n % 4 = 1 then α'
    else if (∃ q s, P.rayRef (n / 4) q = some (ray true v₀ s)) then β₀ else β₁
  have κ0 : κ 0 = fun _ => dot (idxTerm 0) g₀ := by simp only [κ, ↓reduceIte]
  have κ2 : κ 2 = fun _ => dot (idxTerm 1) g₁ := by simp only [κ, ↓reduceIte]; rfl
  have κA : κ (4 * k + 1) = α' := by
    simp only [κ, show 4 * k + 1 ≠ 0 by omega, show 4 * k + 1 ≠ 2 by omega,
      show (4 * k + 1) % 4 = 1 by omega, ↓reduceIte]
  have κP0 : ∀ {k' q s}, P.rayRef k' q = some (ray true v₀ s) → κ (4 * k' + 3) = β₀ := by
    intro k' q s h
    simp only [κ, show 4 * k' + 3 ≠ 0 by omega, show 4 * k' + 3 ≠ 2 by omega,
      show ¬ (4 * k' + 3) % 4 = 1 by omega, show (4 * k' + 3) / 4 = k' by omega, ↓reduceIte]
    have hc : ∃ q s, P.rayRef k' q = some (ray true v₀ s) := ⟨q, s, h⟩
    simp only [hc, ↓reduceIte]
  have κP1 : ∀ {k' q s}, P.rayRef k' q = some (ray true v₁ s) → κ (4 * k' + 3) = β₁ := by
    intro k' q s h
    simp only [κ, show 4 * k' + 3 ≠ 0 by omega, show 4 * k' + 3 ≠ 2 by omega,
      show ¬ (4 * k' + 3) % 4 = 1 by omega, show (4 * k' + 3) / 4 = k' by omega, ↓reduceIte]
    have hc : ¬ ∃ q s, P.rayRef k' q = some (ray true v₀ s) := fun ⟨_, _, h'⟩ => hS.split h' h
    simp only [hc, ↓reduceIte]
  have hκ : LinksSolvedByS (gU A P) selectStable κ := by
    intro i j r r' hd
    rcases links (a := (i, r.index.val)) (b := (j, r'.index.val))
        ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩ with H | H <;>
      rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, k', q, s, h2, h⟩ | ⟨h1, k', q, s, h2, h⟩
    · rw [val_of r h1 hA0, val_of r' h2 gU_refW00]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ ht₀, subst_underlying_ray _ _ _ plainTerm_X, κA, κ0, hα₀]; rfl
    · rw [val_of r h1 hA1, val_of r' h2 gU_refW10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ ht₁, subst_underlying_ray _ _ _ plainTerm_X, κA, κ2, hα₁]; rfl
    · have hs := (loc_ray hS.loc h).1
      rw [val_of r h1 gU_refW01, val_of r' h2 ((gU_refP k' q).trans h)]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hs, κ0, κP0 h,
        hβ₀ _ _ _ h]; rfl
    · have hs := (loc_ray hS.loc h).1
      rw [val_of r h1 gU_refW11, val_of r' h2 ((gU_refP k' q).trans h)]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hs, κ2, κP1 h,
        hβ₁ _ _ _ h]; rfl
    · rw [val_of r' h1 hA0, val_of r h2 gU_refW00]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ ht₀, subst_underlying_ray _ _ _ plainTerm_X, κA, κ0, hα₀]; rfl
    · rw [val_of r' h1 hA1, val_of r h2 gU_refW10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ ht₁, subst_underlying_ray _ _ _ plainTerm_X, κA, κ2, hα₁]; rfl
    · have hs := (loc_ray hS.loc h).1
      rw [val_of r' h1 gU_refW01, val_of r h2 ((gU_refP k' q).trans h)]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hs, κ0, κP0 h,
        hβ₀ _ _ _ h]; rfl
    · have hs := (loc_ray hS.loc h).1
      rw [val_of r' h1 gU_refW11, val_of r h2 ((gU_refP k' q).trans h)]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1; obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hs, κ2, κP1 h,
        hβ₁ _ _ _ h]; rfl
  -- a tree: ranks 0 (tensor star), 1 (wires), 2 (par stars), one parent link per star
  have hac : DependencyAcyclic (gU A P) selectStable :=
    acyclic_of_tree (ρ := ρG) hone
      (fun i p j q h => (links h).elim (fun H => gl_step H) (fun H => (gl_step H).symm))
      (fun i p q j p' k' q' h h' hl hl' => gl_down hp hS (links h) (links h') hl hl')
  -- the tensor star reaches every star
  have l0 : (gU A P).Linked selectStable (4 * k + 1) 0 :=
    RawConstellation.linked_of_rayRef (a := (4 * k + 1, p₀)) (b := (0, 0)) hA0 gU_refW00
      (dual_pn plainTerm_X ht₀ (unif_X t₀)).symm
  have l2 : (gU A P).Linked selectStable (4 * k + 1) 2 :=
    RawConstellation.linked_of_rayRef (a := (4 * k + 1, p₁)) (b := (2, 0)) hA1 gU_refW10
      (dual_pn plainTerm_X ht₁ (unif_X t₁)).symm
  have hreach : ∀ o : (gU A P).Occurrence, (gU A P).LinkReach selectStable (4 * k + 1) o.val :=
    fun o => by
      rcases gU_occ o.property with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h]; exact .single l0
      · rw [h]; exact .single l2
      · have := hT.occ _ h2
        rw [show o.val = 4 * k + 1 by omega]
        exact .refl
      · have ho : o.val = 4 * (o.val / 4) + 3 := by omega
        rcases hS.cover _ h2 with ⟨q, s, hq⟩ | ⟨q, s, hq⟩
        · have hs := (loc_ray hS.loc hq).1
          refine (RawConstellation.LinkReach.single l0).tail ?_
          rw [ho]
          exact RawConstellation.linked_of_rayRef (a := (0, 1)) (b := (4 * (o.val / 4) + 3, q))
            gU_refW01 ((gU_refP _ q).trans hq) (dual_pn hs plainTerm_X (unif_X s).symm).symm
        · have hs := (loc_ray hS.loc hq).1
          refine (RawConstellation.LinkReach.single l2).tail ?_
          rw [ho]
          exact RawConstellation.linked_of_rayRef (a := (2, 1)) (b := (4 * (o.val / 4) + 3, q))
            gU_refW11 ((gU_refP _ q).trans hq) (dual_pn hs plainTerm_X (unif_X s).symm).symm
  obtain ⟨hsc, hfin⟩ := tree_singleClass hN hone hκ hac (RawConstellation.isSome_of_rayRef hA0)
    hreach
  exact ⟨⟨⟨⟨_, hN⟩, hone, hfin⟩, hloc⟩, hsc⟩

theorem typedV_OU : OU (placedSites (rootPlacement Γc 0)) typedV := by
  refine ⟨(noLinks_facts typedV_support fun a b x y hx hy hd => ?_).1, fun k p x hx => ?_⟩
  · rcases typedV_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases typedV_ref hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      obtain ⟨h1, h2, -⟩ := (dual_ray_iff plainTerm_X plainTerm_X).mp hd <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · have mt : ∀ ℓ, formulaSites (.tensor (.atom 0) (.atom 1)) r₀ ℓ →
        placedSites (rootPlacement Γc 0) ℓ := fun ℓ h => ⟨_, List.mem_cons_self, h⟩
    have mp : ∀ ℓ, formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁ ℓ →
        placedSites (rootPlacement Γc 0) ℓ :=
      fun ℓ h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    rcases typedV_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, mt _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, mp _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, mt _ (.inr rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, mp _ (.inr rfl), plainTerm_X, rfl⟩

/-- **Universal compound soundness for one sequent, in `𝒰ᵒ`.** For `Γ = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`,
the typed vehicle `[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)]` is in `⟦⊢ Γ⟧ᵒ` (`osequent`): it is one
class with **every** test `A ⊎ (P ⊎ ∅)`, `A` any test of `X₀ ⊗ X₁` at `r₀` and `P` any test of
`X₀^⊥ ⅋ X₁^⊥` at `r₁`, all in the reconstructed objective-instance universe `𝒰ᵒ`. Counting classes,
the library's ray-injective execution, stable sites; a reconstruction, not ES2022 Thm 6.14. -/
theorem typed_osequent : osequent Γc typedV := by
  refine ⟨typedV_OU, ?_⟩
  rintro _ ⟨A, _, hA, ⟨P, _, hP, rfl, rfl⟩, rfl⟩
  obtain ⟨k, p₀, p₁, t₀, t₁, hT, α, β₀, β₁, hj₀, hj₁⟩ := tensor_test_shape hA
  obtain ⟨hS, hPu⟩ := par_test_shape hP
  exact (typed_glue hA.1 hP.1 hT hj₀ hj₁ hS hPu).of_equiv
    ((RawConstellation.disjointUnion_comm typedV (A.disjointUnion P)).trans
      (((RawConstellation.PresentationEquiv.refl A).disjointUnion
          (RawConstellation.disjointUnion_empty_right P).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl typedV))) fun _ h => h

end Final

end TranscendentalSyntax.MLL.ProbeV0Tree

#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.typed_osequent
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.typed_glue
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.acyclic_of_tree
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.tree_singleClass
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.star_solution
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.tensor_test_shape
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.tside_joint
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.par_test_shape
#print axioms TranscendentalSyntax.MLL.ProbeV0Tree.vtest
