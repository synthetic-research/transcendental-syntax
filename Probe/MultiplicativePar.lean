import Probe.AdmissibleCategory
import Probe.BlockAssociativity

/-!
# Probe (research only, #58 C3): merging two formulas into a par (M0)

Track M, stage M0: the semantic `⅋`-rule of the localised stellar model, and its form for the tests.
The setting is `Probe/BlockAssociativity.lean` (the interpretation of an apart placement is the
iterated local par of any bracketing, under `hMGU`) and relocations (`Moves`).

**At the children** (`placed_par_cons`, `placed_par_middle`). For an apart placement with `C ⅋ D` at
`w`, the two premises at the children of `w`, in its place, have the same members:

`placed ((C, child w .left) :: (D, child w .right) :: Θ) = placed ((C ⅋ D, w) :: Θ)`,

an equality of pre-behaviours, for every context, empty or not, and in any position. No relocation
is needed: the leaf sites of `C ⅋ D` at `w` are those of `C` and `D` at the children
(`placedSites_par`). The two placements have bracketings whose iterated pars are the same by
definition, as `⟦C ⅋ D⟧_w` is the local par of the interpretations at the children. The children's
placement is apart exactly when the merged one is (`placedApart_children_iff`).

**At any apart addresses** (`image_placed_par`, `image_placed_par_last`, `placed_par_iff`). A
relocation that puts `C` and `D` at the children of `w`, and the context `Θ` at `Θ'`, sends the
interpretation of `⊢ C, D, Θ` onto that of `⊢ C ⅋ D, Θ'`. There is one for all apart placements
(`exists_moves_children`), and the constellation it gives, for a member, does not depend on the
choice (`merge_independent`). So the semantic `⅋`-rule is invertible:
`placed ((C ⅋ D, w) :: Θ') (ρ.relocate Φ) ↔ placed ((C, u) :: (D, v) :: Θ) Φ`.

**For the tests.** The closures of the tests of the two placements, which are the negations of their
interpretations, are equal, at the children (`neg_placed_par_cons`), and correspond under the
relocation (`image_neg_placed_par`). A test of `⊢ C, D, Θ` at the children is a test of
`⊢ C ⅋ D, Θ`, up to presentation (`exists_placedTests_par`); the converse holds for the closures
only, a test of `C ⅋ D` being in the closure of the unions of a test of `C` and a test of `D`
(`tests_par_eq_tensor`).

**Two formulas, with no most general unifiers** (`placed_pair`, `interp_par_eq_placed`,
`tests_tensor_eq_placed`). `⟦⊢ C, D⟧` at two apart addresses is the local par, as at the roots
(`sequent_two`). So the tests of `C ⊗ D` at `w` are the members of `⊢ C^⊥, D^⊥` at the children of
`w`.

`hMGU` is used for the merge beside a context, through the block decomposition, and nowhere else.
Not claimed: anything for behaviours that are not interpretations of formulas (on which closure does
not extend, `LocalisedStellar.Associativity`). Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.BlockFacts (Bracketing placedSites_singleton placed_singleton)
open LocalisedStellar.FrozenCutRelocation (Moves relocate_congr_located apart_comm)
open ProbeBlockDecomposition (placed_eq_iterPar exists_bracketing)
open ProbeFrozenCut (placed_perm placedApart_perm placedApart_of_snd_sublist exists_moves)

/-! ## The two children of an address -/

section Children

variable {C D E : Formula} {w u : SequentVertex} {Γ Δ Θ : Placement}

/-- **A subtree apart from an address is apart from its children.** -/
theorem apart_child {b : Branch} (h : MLL.Apart (Below w) (Below u)) :
    MLL.Apart (Below (child w b)) (Below u) := fun ℓ h₁ h₂ => h ℓ (below_of_child h₁) h₂

/-- **The children of an address of an apart placement, in its place, make an apart placement.** -/
theorem placedApart_children (h : PlacedApart ((E, w) :: Θ)) :
    PlacedApart ((C, child w .left) :: (D, child w .right) :: Θ) := by
  refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_, h.tail⟩⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_children w
    · exact apart_child (h.head d hd)
  · exact apart_child (h.head d hd)

/-- **And conversely**: a placement apart from the two children of an address is apart from the
address. -/
theorem apart_of_children (hl : MLL.Apart (Below (child w .left)) (Below u))
    (hr : MLL.Apart (Below (child w .right)) (Below u)) : MLL.Apart (Below w) (Below u) := by
  rintro ℓ ⟨π, rfl⟩ ⟨π', e⟩
  have e' := StableSite.address.inj e
  obtain ⟨hi, hr'⟩ : w.1 = u.1 ∧ w.2 ++ π = u.2 ++ π' := Prod.mk.inj e'
  rcases List.append_eq_append_iff.mp hr' with ⟨as, h₁, h₂⟩ | ⟨bs, h₁, h₂⟩
  · -- `u` is at or below `w`
    cases as with
    | nil =>
        -- `u` is `w`
        refine hl (.address ((child w .left).1, (child w .left).2)) ⟨[], by simp⟩
          ⟨[.left], ?_⟩
        simp only [child, hi, h₁, List.append_nil]
    | cons b as =>
        have hb : Below (child w b) (.address u) := ⟨as, by
          simp only [child, List.append_assoc, List.cons_append, List.nil_append, hi]
          exact congrArg StableSite.address (Prod.ext rfl h₁)⟩
        cases b with
        | left => exact hl _ hb (below_self u)
        | right => exact hr _ hb (below_self u)
  · -- `w` is at or below `u`
    refine hl (.address (child w .left)) (below_self _) ⟨bs ++ [.left], ?_⟩
    simp only [child, hi, h₁, List.append_assoc]

theorem placedApart_children_iff :
    PlacedApart ((C, child w .left) :: (D, child w .right) :: Θ) ↔ PlacedApart ((E, w) :: Θ) := by
  refine ⟨fun h => List.pairwise_cons.mpr ⟨fun d hd => ?_, h.tail.tail⟩, placedApart_children⟩
  exact apart_of_children (h.head d (List.mem_cons_of_mem _ hd)) (h.tail.head d hd)

/-- **The sites of a connective's premises at the children are the formula's**, for a par. -/
theorem placedSites_par :
    placedSites ((C, child w .left) :: (D, child w .right) :: Θ) =
      placedSites ((.par C D, w) :: Θ) := by
  rw [placedSites_cons, placedSites_cons, placedSites_cons]
  exact funext fun _ => propext or_assoc.symm

/-- **And for a tensor.** -/
theorem placedSites_tensor :
    placedSites ((C, child w .left) :: (D, child w .right) :: Θ) =
      placedSites ((.tensor C D, w) :: Θ) := by
  rw [placedSites_cons, placedSites_cons, placedSites_cons]
  exact funext fun _ => propext or_assoc.symm

end Children

/-! ## Two formulas: the local par (no most general unifiers) -/

section Pair

variable {C D : Formula} {u v w : SequentVertex}

/-- **The interpretation of two formulas at apart addresses is their local par**, an equality of
pre-behaviours, as at the roots (`sequent_two`): by `A^⊥⊥⊥ = A^⊥` in `𝒰ᵒ`. -/
theorem placed_pair (h : MLL.Apart (Below u) (Below v)) :
    placed [(C, u), (D, v)] =
      par (formulaSites C u) (formulaSites D v) (interp C u) (interp D v) := by
  have hap : MLL.Apart (formulaSites C u) (formulaSites D v) := fun ℓ h₁ h₂ =>
    h ℓ (formulaSites_below _ _ h₁) (formulaSites_below _ _ h₂)
  have tri : par (formulaSites C u) (formulaSites D v) (interp C u) (interp D v) =
      neg (sitesUnion (formulaSites C u) (formulaSites D v))
        ((tests C u).pretensor (tests D v)) :=
    PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm)
      fun _ ⟨_, _, h₁, h₂, e⟩ => e ▸ Universe.union hap h₁.1 h₂.1
  have hsites : ∀ ℓ, placedSites [(C, u), (D, v)] ℓ ↔
      sitesUnion (formulaSites C u) (formulaSites D v) ℓ := fun ℓ => by
    rw [placedSites_cons, placedSites_singleton]
  rw [tri]
  funext Φ
  apply propext
  constructor
  · intro hΦ
    refine ⟨hΦ.1.of_equiv (fun ℓ => (hsites ℓ).mp) (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, t₂, h₁, h₂, rfl⟩
    exact (hΦ.2 _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂)).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mp
  · intro hΦ
    refine ⟨hΦ.1.of_equiv (fun ℓ => (hsites ℓ).mpr)
      (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩
    exact (hΦ.2 _ ⟨t₁, t₂, h₁, h₂, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mpr

/-- **A par is the two-formula sequent of its premises, at the children.** -/
theorem interp_par_eq_placed :
    interp (.par C D) w = placed [(C, child w .left), (D, child w .right)] :=
  (placed_pair (apart_children w)).symm

/-- **The tests of a tensor are the members of the two-formula sequent of the duals of its premises,
at the children**: `⟦C ⊗ D⟧_w^⊥ = ⟦⊢ C^⊥, D^⊥⟧`. -/
theorem tests_tensor_eq_placed :
    tests (.tensor C D) w = placed [(C.dual, child w .left), (D.dual, child w .right)] := by
  rw [← interp_dual]
  exact interp_par_eq_placed

/-- **The tests of a par are the tensor of the tests of its premises**: the closure, at the
formula's sites, of the unions of a test of `C` and a test of `D`. -/
theorem tests_par_eq_tensor :
    tests (.par C D) w = tensor (formulaSites C (child w .left)) (formulaSites D (child w .right))
      (tests C (child w .left)) (tests D (child w .right)) := by
  rw [← interp_dual, ← interp_dual, ← interp_dual]
  show tensor (formulaSites C.dual _) (formulaSites D.dual _) _ _ = _
  rw [formulaSites_dual, formulaSites_dual]

end Pair

/-! ## Merging two formulas into a par, at the children -/

section Merge

variable {C D : Formula} {w : SequentVertex} {Γ Δ Θ Θ' : Placement}

/-- **The interpretation does not depend on the order of a placement**, as an equality. -/
theorem placed_eq_of_perm (p : Θ.Perm Θ') : placed Θ = placed Θ' :=
  funext fun _ => propext ⟨placed_perm p, placed_perm p.symm⟩

theorem placedSites_eq_of_perm (p : Θ.Perm Θ') : placedSites Θ = placedSites Θ' :=
  funext fun ℓ => propext (SitePartition.placedSites_perm p ℓ)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **M0, at the head**: two formulas at the children of an address, with any context, have the
members of their par at the address. The block decomposition, for the bracketing that groups the
two: its iterated par is by definition that of the bracketing with the par at a leaf. -/
theorem placed_par_cons (hap : PlacedApart ((.par C D, w) :: Θ)) :
    placed ((C, child w .left) :: (D, child w .right) :: Θ) = placed ((.par C D, w) :: Θ) := by
  by_cases hne : Θ = []
  · subst hne
    rw [placed_pair (apart_children w), placed_singleton]
    rfl
  · obtain ⟨b, rfl⟩ := exists_bracketing hne
    have e₁ := placed_eq_iterPar hMGU
      (.node (.node (.leaf C (child w .left)) (.leaf D (child w .right))) b)
      (placedApart_children hap)
    have e₂ := placed_eq_iterPar hMGU (.node (.leaf (.par C D) w) b) hap
    exact e₁.trans e₂.symm

include hMGU in
/-- **M0, in any position.** -/
theorem placed_par_middle (hap : PlacedApart (Γ ++ (.par C D, w) :: Δ)) :
    placed (Γ ++ (C, child w .left) :: (D, child w .right) :: Δ) =
      placed (Γ ++ (.par C D, w) :: Δ) := by
  have p₁ : (Γ ++ (C, child w .left) :: (D, child w .right) :: Δ).Perm
      ((C, child w .left) :: (D, child w .right) :: (Γ ++ Δ)) :=
    List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  have p₂ : (Γ ++ (Formula.par C D, w) :: Δ).Perm ((Formula.par C D, w) :: (Γ ++ Δ)) :=
    List.perm_middle
  rw [placed_eq_of_perm p₁, placed_eq_of_perm p₂]
  exact placed_par_cons hMGU (placedApart_perm p₂ hap)

include hMGU in
/-- **M0 for the closures of the tests**: the tests of the two placements have one closure, the
negation of the interpretation, at the same sites. -/
theorem neg_placed_par_cons (hap : PlacedApart ((.par C D, w) :: Θ)) :
    neg (placedSites ((C, child w .left) :: (D, child w .right) :: Θ))
        (placed ((C, child w .left) :: (D, child w .right) :: Θ)) =
      neg (placedSites ((.par C D, w) :: Θ)) (placed ((.par C D, w) :: Θ)) := by
  rw [placed_par_cons hMGU hap, placedSites_par]

/-- **A test of the two formulas, with its context, is a test of their par**, up to presentation;
no most general unifiers are used. The converse holds for the closures only
(`neg_placed_par_cons`). -/
theorem exists_placedTests_par {T : RawConstellation signature}
    (hT : placedTests ((C, child w .left) :: (D, child w .right) :: Θ) T) :
    ∃ T', placedTests ((.par C D, w) :: Θ) T' ∧ Nonempty (T.PresentationEquiv T') := by
  obtain ⟨t₁, _, h₁, ⟨t₂, t, h₂, ht, rfl⟩, rfl⟩ := hT
  have hU : Universe (sitesUnion (formulaSites C (child w .left))
      (formulaSites D (child w .right))) (t₁.disjointUnion t₂) :=
    Universe.union (formulaSites_apart C D w) h₁.1 h₂.1
  have h₁₂ : tests (.par C D) w (t₁.disjointUnion t₂) := by
    rw [tests_par_eq_tensor]
    exact mem_neg_neg hU ⟨t₁, t₂, h₁, h₂, rfl⟩
  exact ⟨_, ⟨_, t, h₁₂, ht, rfl⟩, ⟨(RawConstellation.disjointUnion_assoc t₁ t₂ t).symm⟩⟩

end Merge

/-! ## Merging two formulas at any addresses -/

section Anywhere

variable {C D : Formula} {u v w : SequentVertex} {Γ Δ Θ Θ' : Placement}
  {ρ ρ' : SiteRelocation} {Φ : RawConstellation signature}

/-- **There is a relocation that puts two formulas at the children of an address**, and the context
anywhere, for apart placements. -/
theorem exists_moves_children (hΘ : PlacedApart ((C, u) :: (D, v) :: Θ))
    (hΘ' : PlacedApart ((.par C D, w) :: Θ')) (h : Θ.map Prod.fst = Θ'.map Prod.fst) :
    ∃ ρ : SiteRelocation, Moves ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ') :=
  exists_moves (by simp only [List.map_cons, h]) hΘ (placedApart_children hΘ')

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **M0, at any apart addresses**: a relocation that puts `C` and `D` at the children of `w`, and
the context `Θ` at `Θ'`, sends the interpretation of `⊢ C, D, Θ` onto that of `⊢ C ⅋ D, Θ'`. -/
theorem image_placed_par (h : Moves ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΘ' : PlacedApart ((.par C D, w) :: Θ')) :
    PreBehaviour.image ρ.relocate (placed ((C, u) :: (D, v) :: Θ)) =
      placed ((.par C D, w) :: Θ') := by
  rw [h.image_placed, placed_par_cons hMGU hΘ']

include hMGU in
/-- **The same with the two formulas last.** -/
theorem image_placed_par_last (h : Moves ρ (Γ ++ [(C, u), (D, v)])
      (Δ ++ [(C, child w .left), (D, child w .right)]))
    (hΔ : PlacedApart (Δ ++ [(.par C D, w)])) :
    PreBehaviour.image ρ.relocate (placed (Γ ++ [(C, u), (D, v)])) =
      placed (Δ ++ [(.par C D, w)]) := by
  rw [h.image_placed, placed_par_middle hMGU (Δ := []) hΔ]

include hMGU in
/-- **The semantic `⅋`-rule, which is invertible**: `Φ` is a member of `⊢ C, D, Θ` exactly when,
relocated, it is a member of `⊢ C ⅋ D, Θ'`. -/
theorem placed_par_iff (h : Moves ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΘ' : PlacedApart ((.par C D, w) :: Θ')) :
    placed ((.par C D, w) :: Θ') (ρ.relocate Φ) ↔ placed ((C, u) :: (D, v) :: Θ) Φ := by
  rw [← placed_par_cons hMGU hΘ']
  exact h.placed_iff

/-- **The closures of the tests of two moved placements.** -/
theorem image_neg_placed (h : Moves ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (neg (placedSites Θ) (placed Θ)) =
      neg (placedSites Θ') (placed Θ') := by
  rw [← image_neg (placedSites Θ) (fun Φ hΦ => SitePrefixed.of_objective hΦ.1.2.objective),
    h.imageSites, h.image_placed]

include hMGU in
/-- **M0 for the closures of the tests, at any apart addresses.** -/
theorem image_neg_placed_par (h : Moves ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΘ' : PlacedApart ((.par C D, w) :: Θ')) :
    PreBehaviour.image ρ.relocate (neg (placedSites ((C, u) :: (D, v) :: Θ))
        (placed ((C, u) :: (D, v) :: Θ))) =
      neg (placedSites ((.par C D, w) :: Θ')) (placed ((.par C D, w) :: Θ')) := by
  rw [image_neg_placed h, neg_placed_par_cons hMGU hΘ']

/-- **The merged constellation does not depend on the relocation**, for a member. -/
theorem merge_independent
    (h : Moves ρ ((C, u) :: (D, v) :: Θ) ((C, child w .left) :: (D, child w .right) :: Θ'))
    (h' : Moves ρ' ((C, u) :: (D, v) :: Θ) ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΦ : placed ((C, u) :: (D, v) :: Θ) Φ) : ρ.relocate Φ = ρ'.relocate Φ := by
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h)
      ((C, u) :: (D, v) :: Θ) ((C, u) :: (D, v) :: Θ) := Moves.of_fixed fun _ _ _ => rfl
  refine relocate_congr_located hΦ.1.2 fun ℓ hℓ => ?_
  have e := hid.map_eq h' h ℓ hℓ
  rw [hid.map_fixed ℓ hℓ] at e
  exact e.symm

end Anywhere

end TranscendentalSyntax.MLL.ProbeMultiplicative
