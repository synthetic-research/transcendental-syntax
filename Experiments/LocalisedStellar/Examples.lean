import Experiments.LocalisedStellar.Representation
import Experiments.LocalisedStellar.TestFrames
import Experiments.LocalisedStellar.Interface
import Experiments.LocalisedStellar.FormulaInterfaces

/-!
# The localised stellar model: examples

Concrete facts that exercise the definitions and lemmas of the localised stellar model ((V0) in
#58, C3), with no metatheory of their own. The model is an experimental alternative (role X), so
its examples live in `Experiments` beside it: `Calibration` calibrates the published sources, and
does not import experimental modules.

- **The basis, item 7.** The two generators are members of `Ωᵒ_i(ℓ)` (`generators_mem_basis`).
  The one-ray tests discriminate atoms: `[−ℓ(i·X)]` is a test of `Ωᵒ_i(ℓ)`, and for `i ≠ j`
  `[−ℓ(j·X)]` is not, since against the generator `[+ℓ(i·X)]` nothing is linked and the union is
  two classes (`index_test`, `other_index_not_test`).
- **`∅` at a negative literal, items 8 and 9.** `∅` is a member of `⟦Xᵢ^⊥⟧ᵒ_w` and a test of
  `⟦Xᵢ⟧ᵒ_w` (`empty_mem_negAtom`, `empty_mem_tests_atom`), and so a member of `⟦⊢ Xᵢ^⊥⟧ᵒ`
  (`empty_mem_sequent_negAtom`). `⊢ Xᵢ^⊥` is not provable, so this member is no proof's vehicle:
  membership is not provability (`LocalisedStellar.Core`'s scope).
- **Site rays only, H4.** A ray with a plain head over a site ray, `ℓ°(+ℓ(l·X))`, is neither a site
  ray nor padding (`ghostRay_not_located`), so its one-ray constellation lies in no universe of
  the model (`ghost_not_universe`). The library's `siteStar b ℓ` is `oneRay b ℓ X`
  (`siteStar_eq_oneRay`).
- **The selection, item 3.** With the site colours, `[+ℓ(X)]` and `[−ℓ(X)]` are orthogonal
  (`pair_orthogonal`). With no colour selected, nothing is linked and their union is not one class
  (`pair_not_singleClass_noColour`): the hypothesis `SelectsSites` of the item cannot be dropped.
- **Item 10.** In `⊢ X₀^⊥, X₀`, the pair from the leaf of `X₀^⊥` to that of `X₀` is reversed by the
  canonical orientation (`vehicle_reversed`), and the vehicle is not an equivalent presentation of
  the polarised vehicle of the pair as given (`vehicle_not_unoriented`).
- **Test frames** (`LocalisedStellar.TestFrames`). A one-ray constellation `[±ℓ(t)]`, `t` plain, is
  a vehicle side at `ℓ` (`oneRay_vehicleSide`). Every test of `Ωᵒ_i(ℓ)` is a test side at `ℓ`
  (`test_testSide`): the generator `[+ℓ(X)]` is a vehicle side whose payload unifies with every
  payload, so at most one partner per ray against it forces the test side
  (`testSide_of_atMostOnePartner`). The ground plain part of a site ray is `r`: the plain part
  replaces a coloured term whole (`groundPlainPart_siteRay`).
- **Interaction interfaces** (`LocalisedStellar.Interface`). The `⊗` step on the atoms' interfaces
  gives `⟦Xᵢ ⊗ Xⱼ^⊥⟧ᵒ_w` an interface at its sites, for any signs with the leaf signs, whose
  witnesses are the unions of one-ray members of the two atoms (`interface_tensor_atoms`). So
  every test of `⟦Xᵢ ⊗ Xⱼ^⊥⟧ᵒ_w` is a test side, pairwise unifiable and jointly solvable against
  every such union (`tensor_atoms_test`).
- **The `⅋` step** (`LocalisedStellar.FormulaInterfaces`). The `⅋` step on the atoms' interfaces
  gives `⟦Xᵢ ⅋ Xⱼ^⊥⟧ᵒ_w` an interface at its sites, for any signs with the leaf signs, whose
  witnesses are the joins of one-ray members of the two atoms at their one star, which is present
  (`interface_par_atoms`). So every test of `⟦Xᵢ ⅋ Xⱼ^⊥⟧ᵒ_w` is a test side, pairwise unifiable and
  jointly solvable against the join of any members `[+u(s)]` and `[−v(t)]` of the two atoms, one
  star with both rays (`par_atoms_test`).

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

/-! ## The basis -/

/-- **The generators are members of the basis.** -/
theorem generators_mem_basis (i : Nat) (ℓ : StableSite) :
    basis i ℓ (oneRay true ℓ X) ∧ basis i ℓ (oneRay true ℓ (dot (indexTerm i) X)) :=
  ⟨generators_mem _ (.inl rfl), generators_mem _ (.inr rfl)⟩

/-- **`[−ℓ(i·X)]` is a test of `Ωᵒ_i(ℓ)`.** -/
theorem index_test (i : Nat) (ℓ : StableSite) :
    neg (· = ℓ) (basis i ℓ) (oneRay false ℓ (dot (indexTerm i) X)) :=
  oneRay_test (plainTerm_indexX i) ⟨fun x => .var x, fun x => .var x, rfl⟩

/-- **`[−ℓ(j·X)]` is not a test of `Ωᵒ_i(ℓ)` for `i ≠ j`**: against the generator `[+ℓ(i·X)]` the
union has no link, so its two stars are two classes. -/
theorem other_index_not_test {i j : Nat} (hij : i ≠ j) (ℓ : StableSite) :
    ¬ neg (· = ℓ) (basis i ℓ) (oneRay false ℓ (dot (indexTerm j) X)) := by
  intro h
  have hg := h.2 _ (generators_mem (i := i) _ (.inr rfl))
  let P := (oneRay true ℓ (dot (indexTerm i) X)).disjointUnion
    (oneRay false ℓ (dot (indexTerm j) X))
  have hN : P.SupportBelow 2 := fun n hn => by
    rcases isSome_oneRay_union hn with h | ⟨h1, h2⟩
    · omega
    · have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
  have hnd : ∀ (a b : Nat × Nat) (x y : Term signature), P.rayRef a.1 a.2 = some x →
      P.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y := by
    intro a b x y hx hy hd
    rcases rayRef_oneRay_pair (c := true) hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases rayRef_oneRay_pair (c := true) hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · simpa using ((dual_siteRay_iff (plainTerm_indexX i) (plainTerm_indexX i)).mp hd).1
    · exact hij ((unifiable_index_iff i j).mp
        ((dual_siteRay_iff (plainTerm_indexX i) (plainTerm_indexX j)).mp hd).2.2)
    · exact hij ((unifiable_index_iff i j).mp
        ((dual_siteRay_iff (plainTerm_indexX j) (plainTerm_indexX i)).mp hd).2.2.symm)
    · simpa using ((dual_siteRay_iff (plainTerm_indexX j) (plainTerm_indexX j)).mp hd).1
  have := ((RawConstellation.singleClass_iff_of_noLink hnd hN).mp hg.2).2 ⟨0, rfl⟩ ⟨1, rfl⟩
  simp at this

/-! ## `∅` at a negative literal -/

/-- **`∅` is a member of `⟦Xᵢ^⊥⟧ᵒ_w`.** -/
theorem empty_mem_negAtom (i : Nat) (w : SequentVertex) :
    interp (.negAtom i) w (emptyConstellation signature) :=
  empty_test

/-- **`∅` is a test of `⟦Xᵢ⟧ᵒ_w`.** -/
theorem empty_mem_tests_atom (i : Nat) (w : SequentVertex) :
    tests (.atom i) w (emptyConstellation signature) :=
  empty_test

/-- **`∅` is a member of `⟦⊢ Xᵢ^⊥⟧ᵒ`**: every test of `Xᵢ^⊥` is orthogonal to `∅`, a member of
`⟦Xᵢ^⊥⟧ᵒ`. -/
theorem empty_mem_sequent_negAtom (i : Nat) :
    sequent [.negAtom i] (emptyConstellation signature) := by
  refine ⟨empty_universe _, ?_⟩
  rintro _ ⟨b, _, hb, rfl, rfl⟩
  have h := hb.2 _ (empty_mem_negAtom i (0, []))
  refine Orthogonal.of_equiv (X := emptyConstellation signature) (Y := b) ?_ ?_ h
  · exact (RawConstellation.disjointUnion_comm _ _).trans
      ((RawConstellation.disjointUnion_empty_right b).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _))
  · exact fun ℓ hℓ => ⟨_, List.mem_cons_self, hℓ⟩

/-! ## Site rays only -/

/-- **The ray `ℓ°(+ℓ(l·X))`**: the plain symbol of the site `ℓ` at the head, the site ray
`+ℓ(l·X)` as its argument. -/
def ghostRay (ℓ : StableSite) : Term signature :=
  .app (.plain ℓ.colour) (fun _ => siteRay true ℓ (dot (branchTerm .left) X))

/-- **It is neither a site ray nor padding.** -/
theorem ghostRay_not_located (L : StableSite → Prop) (ℓ : StableSite) :
    ¬ LocatedRay L (ghostRay ℓ) := by
  rintro (⟨b, ℓ', t, -, -, he⟩ | hp)
  · unfold ghostRay siteRay colouredBy at he
    injection he with hh
    injection hh
  · unfold ghostRay at hp
    cases hp with
    | app f args hargs => exact siteRay_not_plain (hargs ⟨0, arity_site ℓ⟩)

/-- **So its one-star constellation lies in no universe of the model.** -/
theorem ghost_not_universe (L : StableSite → Prop) (ℓ : StableSite) :
    ¬ Universe L (RawConstellation.ofList [unaryStar (ghostRay ℓ)]) :=
  fun h => ghostRay_not_located L ℓ (h.2 0 0 (ghostRay ℓ) rfl)

/-- **The library's site star is a one-ray constellation**, with payload `X`. -/
theorem siteStar_eq_oneRay (b : Bool) (ℓ : StableSite) : siteStar b ℓ = oneRay b ℓ X := rfl

/-! ## The selection -/

/-- **With the site colours, `[+ℓ(X)]` and `[−ℓ(X)]` are orthogonal.** -/
theorem pair_orthogonal (ℓ : StableSite) : Orthogonal (· = ℓ) (oneRay true ℓ X) (oneRay false ℓ X) :=
  orthogonal_pair (c := true) plainTerm_X plainTerm_X (unifiable_X X)

/-- **With no colour selected, their union is not one class**: nothing is linked, and its two
stars are two classes. So `SelectsSites` cannot be dropped from item 3. -/
theorem pair_not_singleClass_noColour (ℓ : StableSite) :
    ¬ ((oneRay true ℓ X).disjointUnion (oneRay false ℓ X)).SingleClass fun _ _ => False := by
  intro h
  have hN : ((oneRay true ℓ X).disjointUnion (oneRay false ℓ X)).SupportBelow 2 := fun n hn => by
    rcases isSome_oneRay_union hn with h | ⟨h1, h2⟩
    · omega
    · have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
  have hnd : ∀ (a b : Nat × Nat) (x y : Term signature),
      ((oneRay true ℓ X).disjointUnion (oneRay false ℓ X)).rayRef a.1 a.2 = some x →
      ((oneRay true ℓ X).disjointUnion (oneRay false ℓ X)).rayRef b.1 b.2 = some y →
      ¬ Dual (fun _ _ => False) x y := by
    intro a b x y hx hy hd
    rcases rayRef_oneRay_pair (c := true) hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact (hasSelectedColour_colouredBy_iff plainTerm_X).mp hd.1
  have := ((RawConstellation.singleClass_iff_of_noLink hnd hN).mp h).2 ⟨0, rfl⟩ ⟨1, rfl⟩
  simp at this

/-- **The empty selection does not select the site colours.** -/
theorem not_selectsSites_noColour : ¬ SelectsSites fun _ _ => False :=
  fun h => h true (.address (0, []))

/-! ## The canonical orientation -/

/-- **In `⊢ X₀^⊥, X₀` the canonical orientation reverses the pair** from the leaf of `X₀^⊥`. -/
theorem vehicle_reversed :
    vehicle [.negAtom 0, .atom 0] [((0, []), (1, []))] =
      oneLinkingVehicle [((1, []), (0, []))] := by
  unfold vehicle
  rfl

/-- **The vehicle is not the polarised vehicle of the pair as given**, up to presentation. -/
theorem vehicle_not_unoriented :
    ¬ (vehicle [.negAtom 0, .atom 0] [((0, []), (1, []))]).PresentationEquivalent
      (oneLinkingVehicle [((0, []), (1, []))]) := by
  rw [vehicle_reversed]
  exact oneLinkingVehicle_not_swap (by decide)

/-! ## Test frames -/

/-- **`[±ℓ(t)]` is a vehicle side at `ℓ`**, for its own sign, `t` plain. -/
theorem oneRay_vehicleSide {b : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    VehicleSide (oneRay b ℓ t) (· = ℓ) fun _ => b :=
  ⟨fun h => by
    obtain ⟨-, -, rfl⟩ := oneRay_rayRef h
    exact ⟨ℓ, t, rfl, ht, rfl⟩,
  fun h h' => by
    obtain ⟨rfl, rfl, -⟩ := oneRay_rayRef h
    obtain ⟨rfl, rfl, -⟩ := oneRay_rayRef h'
    rfl⟩

/-- **Every test of `Ωᵒ_i(ℓ)` is a test side at `ℓ`**, for the positive sign: against the generator
`[+ℓ(X)]`, whose payload unifies with every payload, it has at most one partner per ray. -/
theorem test_testSide {i : Nat} {ℓ : StableSite} {τ : RawConstellation signature}
    (h : neg (· = ℓ) (basis i ℓ) τ) : TestSide τ (· = ℓ) fun _ => true :=
  testSide_of_atMostOnePartner (oneRay_vehicleSide plainTerm_X)
    (fun _ hℓ => by subst hℓ; exact ⟨0, 0, X, rfl, unifiable_X⟩) h.1.2
    (h.2 _ (generators_mem _ (.inl rfl))).1.1.2.1

/-- **The ground plain part of a site ray is `r`**: the plain part replaces a coloured term
whole. -/
theorem groundPlainPart_siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) :
    groundPlainPart (siteRay b ℓ t) = indexTerm 0 := rfl

/-! ## Interaction interfaces -/

/-- **The `⊗` step on two atoms**: `⟦Xᵢ ⊗ Xⱼ^⊥⟧ᵒ_w` has an interface at its sites, for any signs
with the leaf signs, whose witnesses are the unions of the atoms' one-ray members. -/
theorem interface_tensor_atoms (i j : Nat) (w : SequentVertex) {σ : StableSite → Bool}
    (hσ : HasLeafSigns σ (.tensor (.atom i) (.negAtom j)) w) :
    Interface (interp (.tensor (.atom i) (.negAtom j)) w)
      (formulaSites (.tensor (.atom i) (.negAtom j)) w) σ
      (TensorWitness
        (AtomWitness (interp (.atom i) (child w .left)) true (.address (child w .left)))
        (AtomWitness (interp (.negAtom j) (child w .right)) false (.address (child w .right)))) :=
  Interface.tensor (interface_atom i _ hσ.1) (interface_negAtom j _ hσ.2)
    (formulaSites_apart _ _ w)

/-- **The tests of `⟦Xᵢ ⊗ Xⱼ^⊥⟧ᵒ_w`**: each is a test side at the formula's sites and, against
every union `[+u(s)] ⊎ [−v(t)]` of members of the two atoms, pairwise unifiable and jointly
solvable (`Interface.test_facts` on `interface_tensor_atoms`). -/
theorem tensor_atoms_test {i j : Nat} {w : SequentVertex} {σ : StableSite → Bool}
    (hσ : HasLeafSigns σ (.tensor (.atom i) (.negAtom j)) w) {T : RawConstellation signature}
    (hT : tests (.tensor (.atom i) (.negAtom j)) w T) {s t : Term signature} (hs : PlainTerm s)
    (ht : PlainTerm t)
    (ms : interp (.atom i) (child w .left) (oneRay true (.address (child w .left)) s))
    (mt : interp (.negAtom j) (child w .right) (oneRay false (.address (child w .right)) t)) :
    TestSide T (formulaSites (.tensor (.atom i) (.negAtom j)) w) σ ∧
      PairwiseUnifiable ((oneRay true (.address (child w .left)) s).disjointUnion
        (oneRay false (.address (child w .right)) t)) T σ ∧
      JointlySolvable ((oneRay true (.address (child w .left)) s).disjointUnion
        (oneRay false (.address (child w .right)) t)) T σ := by
  obtain ⟨h₁, -, h₃⟩ := (interface_tensor_atoms i j w hσ).test_facts hT
  exact ⟨h₁, h₃ ⟨_, _, _, _, ⟨rfl, s, hs, ms, rfl⟩, ⟨rfl, t, ht, mt, rfl⟩, rfl, rfl⟩⟩

/-! ## The `⅋` step -/

/-- **The `⅋` step on two atoms**: `⟦Xᵢ ⅋ Xⱼ^⊥⟧ᵒ_w` has an interface at its sites, for any signs
with the leaf signs, whose witnesses are the joins of the atoms' one-ray members at their one
star. -/
theorem interface_par_atoms (i j : Nat) (w : SequentVertex) {σ : StableSite → Bool}
    (hσ : HasLeafSigns σ (.par (.atom i) (.negAtom j)) w) :
    Interface (interp (.par (.atom i) (.negAtom j)) w)
      (formulaSites (.par (.atom i) (.negAtom j)) w) σ
      (ParWitness
        (AtomWitness (interp (.atom i) (child w .left)) true (.address (child w .left)))
        (AtomWitness (interp (.negAtom j) (child w .right)) false (.address (child w .right)))) :=
  Interface.par (interface_atom i _ hσ.1) (interface_negAtom j _ hσ.2)
    (formulaSites_apart _ _ w) ⟨_, rfl⟩ ⟨_, rfl⟩

/-- **The tests of `⟦Xᵢ ⅋ Xⱼ^⊥⟧ᵒ_w`**: each is a test side at the formula's sites and, against the
join of members `[+u(s)]` and `[−v(t)]` of the two atoms at their one star, pairwise unifiable and
jointly solvable (`Interface.test_facts` on `interface_par_atoms`). -/
theorem par_atoms_test {i j : Nat} {w : SequentVertex} {σ : StableSite → Bool}
    (hσ : HasLeafSigns σ (.par (.atom i) (.negAtom j)) w) {T : RawConstellation signature}
    (hT : tests (.par (.atom i) (.negAtom j)) w T) {s t : Term signature} (hs : PlainTerm s)
    (ht : PlainTerm t)
    (ms : interp (.atom i) (child w .left) (oneRay true (.address (child w .left)) s))
    (mt : interp (.negAtom j) (child w .right) (oneRay false (.address (child w .right)) t)) :
    TestSide T (formulaSites (.par (.atom i) (.negAtom j)) w) σ ∧
      PairwiseUnifiable (joinedUnion (oneRay true (.address (child w .left)) s) 0
        (oneRay false (.address (child w .right)) t) 0) T σ ∧
      JointlySolvable (joinedUnion (oneRay true (.address (child w .left)) s) 0
        (oneRay false (.address (child w .right)) t) 0) T σ := by
  obtain ⟨h₁, -, h₃⟩ := (interface_par_atoms i j w hσ).test_facts hT
  exact ⟨h₁, h₃ ⟨_, _, _, _, 0, 0, ⟨rfl, s, hs, ms, rfl⟩, ⟨rfl, t, ht, mt, rfl⟩, rfl, rfl, rfl,
    rfl⟩⟩

end TranscendentalSyntax.MLL.LocalisedStellarExamples
