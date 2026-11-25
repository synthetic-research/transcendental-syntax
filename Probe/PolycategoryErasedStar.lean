import Probe.PolycategoryVarClasses
import Probe.PolycategoryKernelStar

/-!
# Probe (research only, #58 C3): the sign-tested arrows up to `~E`, and degree `0` (track D)

Track D. Every result is [Lean] unless labelled otherwise.

**The equalities**, from the finest:
- *equivalence of presentations* (`PresentationEquivalent`): a bijection of the stars and, for each
  star, of its rays, with one renaming of its variables;
- *`~ps`* (`PlainSiteEquivalent`): equivalence of presentations once the sites of the plain rays are
  forgotten. It is the equality of the framework: `Hom K Γ` is the `~ps`-classes of the arrows of
  `K` over the root placement of `Γ`;
- *`~E`* (`SameErased`): `~ps` once the plain rays are erased.

**Target 1: the sign-tested arrows up to `~E` are a `∗`-polycategory with units.**
- `HomE Γ` is the sign-tested `Hom (signTestedOver_closed hMGU) Γ`, divided by `~E` (`eSetoid`; well
  defined as `~ps` implies `~E`, `SameErased.of_plainSite`).
- The operations are those of the `~ps`-classes, passed to the classes: the action `homActE`
  (`sameErased_named`), the composition `homCompE` (`sameErased_compRep`), and the identities
  `homIdentE`, the canonical identity at the roots.
- `erasedArrows_rightStarUnits`: Shulman's Definition 7.2 for `X = {0} × N`, as transcribed, with
  the identities. Every axiom, the unit laws included, is an equality of `~E`-classes, transferred
  along the quotient map from `signTestedArrows_rightStarUnits` (equalities of `~ps`-classes).
- The quotient is proper (`clsE_not_injective`): over `⊢ Xᵢ, Xᵢ^⊥` the axiom vehicle and the padded
  vehicle are one class up to `~E` and two up to `~ps`.

**Target 2: degree `0` is the definable arrows.**
- `inclE`: the definable arrows up to `~ps` into the sign-tested arrows up to `~E`, P7's `inclQ`
  followed by the quotient map.
- It is injective over every list (`inclE_injective`): a wire-shaped constellation has no plain ray,
  so erasing them changes nothing (`erasePlain_of_wireShaped`, an equality of constellations), and
  on wire-shaped constellations `~E` is `~ps` (`plainSite_of_sameErased`).
- It is surjective over every list of defect `0` (`inclE_surjective`, from
  `signTestedOver_degree_zero_iff`), and the definable hom-sets over other lists are empty
  (`listDefect_of_definable`).
- It commutes with the action, the composition and the identities (`inclE_act`, `inclE_comp`,
  `inclE_ident`): on representatives both sides are the same constellation.
- `degreeZeroIso`: an isomorphism of `∗`-polycategories with units on the same objects (track P's
  `StarIsoUnits`), from the definable arrows up to `~ps` onto `HomE0`, the `~E`-classes over the
  lists of defect `0` (empty over the others), with the operations restricted. `HomE0` satisfies the
  laws with units (`degreeZero_rightStarUnits`).
- Not up to `~ps` (`inclQ_not_surjective`): over `⊢ Xᵢ, Xᵢ^⊥` the definable arrows up to `~ps` miss
  the `~ps`-class of the padded vehicle, a sign-tested arrow of degree `0`.

**Target 3: the correct linkings.**
- `linkingToErased`: a correct linking of `⊢ Γ`, up to the orientation and order of its pairs
  (`CorrectLinkings Γ`), to the `~E`-class of its vehicle: P7's `vehicleQ`, then `inclE`. It is a
  bijection over every list of defect `0` (`linkingToErased_bijective`).
- The composition is that of the composed linkings, with the cut entries first
  (`linkingToErased_comp`): for correct linkings `L₁` of `⊢ A, Γ` and `L₂` of `⊢ A^⊥, Δ`, and a
  composed linking `L`, the composite of their classes is the class of `L`, read over the equal list
  by the action of `ListIso.ofEq`. On representatives the composite presents the vehicle of `L`
  (`compRep_presents_composed`, from track P's `wiredCut_presents_composed`).
- The identity is the class of the linking of the η-expanded derivation (`linkingToErased_eta`).
- [hand] With the cut entries elsewhere, (2.7) reduces the composite to this one, for the arrows
  permuted to put the cut entries first. Not stated: composed linkings have the cut entries first.

`hMGU` is an argument wherever a composite or a vehicle is: the classes, the operations, and every
statement about them. Scope: the localised stellar model of `Experiments/LocalisedStellar`,
unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeErasedStar

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open ProbeDerivations (WireShaped)
open ProbeResidual (erasePlain)
open ProbeMultiplicative

/-! ## Wire-shaped constellations have no plain ray -/

section Wires

/-- **Erasing the plain rays of a wire-shaped constellation changes nothing**, as an equality of
constellations: its rays are site rays. -/
theorem erasePlain_of_wireShaped {Φ : RawConstellation signature} (h : WireShaped Φ) :
    erasePlain Φ = Φ := by
  funext k
  show (Φ k).map _ = Φ k
  cases hk : Φ k with
  | none => rfl
  | some s =>
      obtain ⟨b, ℓ, ℓ', x, rfl⟩ := h k s hk
      have h₀ : ¬ PlainTerm (siteRay b ℓ (.var x) : Term signature) := siteRay_not_plain
      have h₁ : ¬ PlainTerm (siteRay (!b) ℓ' (.var x) : Term signature) := siteRay_not_plain
      rw [← ProbeMultiplicative.listStar_pair]
      simp only [Option.map_some, ProbeResidual.ofFn_listStar, List.filter_cons, List.filter_nil,
        h₀, h₁, decide_true, not_false_eq_true, ite_true]

/-- **On wire-shaped constellations `~E` is `~ps`.** -/
theorem plainSite_of_sameErased {Φ Φ' : RawConstellation signature} (h : WireShaped Φ)
    (h' : WireShaped Φ') (e : SameErased Φ Φ') : PlainSiteEquivalent Φ Φ' := by
  have e' : PlainSiteEquivalent (erasePlain Φ) (erasePlain Φ') := e
  rwa [erasePlain_of_wireShaped h, erasePlain_of_wireShaped h'] at e'

end Wires

/-! ## Target 1: the sign-tested arrows up to `~E` -/

section Erased

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula} {f g : RawConstellation signature}

/-- **`~E` on the `~ps`-classes of the sign-tested arrows**: well defined, as `~ps` implies `~E`. -/
def ERel (Γ : List Formula) :
    Hom (signTestedOver_closed hMGU) Γ → Hom (signTestedOver_closed hMGU) Γ → Prop :=
  Quotient.lift₂ (fun f g => SameErased f.1 g.1) fun _ _ _ _ e₁ e₂ =>
    propext ⟨fun h => ((SameErased.of_plainSite e₁).symm.trans h).trans
        (SameErased.of_plainSite e₂),
      fun h => ((SameErased.of_plainSite e₁).trans h).trans (SameErased.of_plainSite e₂).symm⟩

theorem eRel_equivalence (Γ : List Formula) : Equivalence (ERel hMGU Γ) where
  refl a := Quotient.inductionOn a fun f => SameErased.refl f.1
  symm {a b} := Quotient.inductionOn₂ a b fun _ _ h => SameErased.symm h
  trans {a b c} := Quotient.inductionOn₃ a b c fun _ _ _ h h' => SameErased.trans h h'

/-- **The setoid of `~E`**, on the sign-tested hom-set. -/
def eSetoid (Γ : List Formula) : Setoid (Hom (signTestedOver_closed hMGU) Γ) :=
  ⟨ERel hMGU Γ, eRel_equivalence hMGU Γ⟩

/-- **The sign-tested arrows over the root placement of `Γ`, up to `~E`.** -/
def HomE (Γ : List Formula) : Type := Quotient (eSetoid hMGU Γ)

/-- **The `~E`-class of a `~ps`-class.** -/
def clsE (a : Hom (signTestedOver_closed hMGU) Γ) : HomE hMGU Γ := Quotient.mk (eSetoid hMGU Γ) a

/-- **Two sign-tested arrows have one `~E`-class exactly when they are `~E`.** -/
theorem clsE_cls_eq_iff (hf : SignTestedOver (rootPlacement Γ 0) f)
    (hg : SignTestedOver (rootPlacement Γ 0) g) :
    clsE hMGU ((signTestedOver_closed hMGU).laws.cls hf) =
        clsE hMGU ((signTestedOver_closed hMGU).laws.cls hg) ↔ SameErased f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[elab_as_elim]
theorem homE_ind {P : HomE hMGU Γ → Prop}
    (h : ∀ f (hf : SignTestedOver (rootPlacement Γ 0) f),
      P (clsE hMGU ((signTestedOver_closed hMGU).laws.cls hf)))
    (a : HomE hMGU Γ) : P a :=
  Quotient.ind (fun b => (signTestedOver_closed hMGU).laws.arrows_ind
    (P := fun b => P (clsE hMGU b)) h b) a

/-- **`~E` is a congruence for the action**: a naming is a relocation (`sameErased_named`). -/
theorem eRel_homAct (σ : ListIso Γ Γ') {a b : Hom (signTestedOver_closed hMGU) Γ}
    (e : ERel hMGU Γ a b) :
    ERel hMGU Γ' (homAct (signTestedOver_closed hMGU) σ a)
      (homAct (signTestedOver_closed hMGU) σ b) := by
  revert e
  refine (signTestedOver_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (signTestedOver_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  exact sameErased_named

/-- **And for the composition**: the composite on representatives (`sameErased_compRep`). -/
theorem eRel_homComp (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {b b' : Hom (signTestedOver_closed hMGU) (Ψ₁ ++ A.dual :: Ψ₂)}
    {a a' : Hom (signTestedOver_closed hMGU) (Δ₁ ++ A :: Δ₂)}
    (eb : ERel hMGU _ b b') (ea : ERel hMGU _ a a') :
    ERel hMGU _ (homComp (signTestedOver_closed hMGU) A b a)
      (homComp (signTestedOver_closed hMGU) A b' a') := by
  revert eb ea
  refine (signTestedOver_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  refine (signTestedOver_closed hMGU).laws.arrows_ind (fun g' hg' => ?_) b'
  refine (signTestedOver_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (signTestedOver_closed hMGU).laws.arrows_ind (fun f' hf' => ?_) a'
  exact fun eg ef => sameErased_compRep hMGU eg ef

/-- **The action, up to `~E`.** -/
noncomputable def homActE (σ : ListIso Γ Γ') : HomE hMGU Γ → HomE hMGU Γ' :=
  Quotient.lift (fun a => clsE hMGU (homAct (signTestedOver_closed hMGU) σ a)) fun _ _ e =>
    Quotient.sound (eRel_homAct hMGU σ e)

/-- **The composition, up to `~E`**: the wired cut after naming, on representatives. -/
noncomputable def homCompE (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    HomE hMGU (Ψ₁ ++ A.dual :: Ψ₂) → HomE hMGU (Δ₁ ++ A :: Δ₂) →
      HomE hMGU (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun b a => clsE hMGU (homComp (signTestedOver_closed hMGU) A b a))
    fun _ _ _ _ eb ea => Quotient.sound (eRel_homComp hMGU A eb ea)

/-- **The identities, up to `~E`**: the canonical identity `etaWires A` at the roots. -/
noncomputable def homIdentE (A : Formula) : HomE hMGU [A, A.dual] :=
  clsE hMGU (homIdent (signTestedOver_closed hMGU) etaWires_roots_signTested A)

/-- **Target 1: the sign-tested arrows up to `~E` satisfy Shulman's Definition 7.2 for
`X = {0} × N`, with the identities**, each axiom an equality of `~E`-classes. -/
theorem erasedArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual (HomE hMGU) (homActE hMGU) (homCompE hMGU)
      (homIdentE hMGU) where
  toRightStarPolycategory := (signTestedArrows_rightStar hMGU).of_surjective (clsE hMGU)
    (fun b => Quotient.exists_rep b) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
  unit_left := fun A _ _ a => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    exact congrArg (clsE hMGU) ((signTestedArrows_rightStarUnits hMGU).unit_left A a)
  unit_right := fun A _ _ a => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    exact congrArg (clsE hMGU) ((signTestedArrows_rightStarUnits hMGU).unit_right A a)

theorem homActE_ofEq (h : Γ = Γ') (hf : SignTestedOver (rootPlacement Γ 0) f) :
    homActE hMGU (ListIso.ofEq h) (clsE hMGU ((signTestedOver_closed hMGU).laws.cls hf)) =
      clsE hMGU ((signTestedOver_closed hMGU).laws.cls
        (show SignTestedOver (rootPlacement Γ' 0) f by rw [← h]; exact hf)) :=
  congrArg (clsE hMGU) (homAct_ofEq (K := signTestedOver_closed hMGU) h hf)

/-- **The quotient is proper**: over `⊢ Xᵢ, Xᵢ^⊥`, the axiom vehicle and the padded vehicle
`[+0(X), −1(X), t]` have one `~E`-class (`sameErased_paddedVehicle`) and two `~ps`-classes, as the
padded vehicle is `~ps` to no definable arrow (`paddedVehicle_signTestedOver`). -/
theorem clsE_not_injective (i : Nat) :
    ¬ Function.Injective (clsE hMGU (Γ := [.atom i, .negAtom i])) := by
  intro hi
  obtain ⟨hp, -, hn⟩ := paddedVehicle_signTestedOver i (plainTerm_indexTerm 0)
  have hw := signTestedOver_of_definable (axiomVehicle_definable i)
  have e : (signTestedOver_closed hMGU).laws.cls hp = (signTestedOver_closed hMGU).laws.cls hw :=
    hi (Quotient.sound (sameErased_paddedVehicle (plainTerm_indexTerm 0)).symm)
  exact hn _ (((signTestedOver_closed hMGU).laws.cls_eq_iff _ _).mp e) (axiomVehicle_definable i)

end Erased

/-! ## Target 2: degree `0` -/

section DegreeZero

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula}

/-- **The definable arrows up to `~ps`, in the sign-tested arrows up to `~E`**: P7's inclusion
`inclQ`, then the quotient map. -/
noncomputable def inclE (a : Hom (isDefinableArrow_closed hMGU) Γ) : HomE hMGU Γ :=
  clsE hMGU (inclQ (isDefinableArrow_closed hMGU).laws (signTestedOver_closed hMGU).laws
    signTestedOver_of_definable a)

/-- **Injective over every list**: on definable arrows, which are wire-shaped, `~E` is `~ps`. -/
theorem inclE_injective : Function.Injective (inclE hMGU (Γ := Γ)) := by
  intro a b
  refine (isDefinableArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (isDefinableArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  intro h
  exact (isDefinableArrow_closed hMGU).laws.cls_eq hf hg
    (plainSite_of_sameErased hf.wires hg.wires ((clsE_cls_eq_iff hMGU _ _).mp h))

/-- **A definable hom-set is over a list of defect `0`**: a definable arrow is sign-tested, of
degree `0` (`signTestedOver_degree_zero_iff`). -/
theorem listDefect_of_definable (a : Hom (isDefinableArrow_closed hMGU) Γ) : listDefect Γ = 0 := by
  obtain ⟨⟨f, hf⟩, -⟩ := Quotient.exists_rep a
  rw [← degree_rootPlacement Γ 0]
  exact ((signTestedOver_degree_zero_iff (Θ := rootPlacement Γ 0) (Φ := f)).mpr
    ⟨rootPlacement_apart Γ 0, f, hf, SameErased.refl f⟩).2

/-- **Surjective over every list of defect `0`**: a sign-tested arrow of degree `0` is `~E` to a
definable arrow (`signTestedOver_degree_zero_iff`). -/
theorem inclE_surjective (hd : listDefect Γ = 0) : Function.Surjective (inclE hMGU (Γ := Γ)) := by
  intro b
  refine homE_ind hMGU (fun f hf => ?_) b
  have h₀ : degree (rootPlacement Γ 0) = 0 := by rw [degree_rootPlacement]; exact hd
  obtain ⟨-, Φ', hd', e⟩ := signTestedOver_degree_zero_iff.mp ⟨hf, h₀⟩
  exact ⟨(isDefinableArrow_closed hMGU).laws.cls hd', Quotient.sound e.symm⟩

/-- **Target 2: a bijection over every list of defect `0`.** -/
theorem inclE_bijective (hd : listDefect Γ = 0) :
    Function.Injective (inclE hMGU (Γ := Γ)) ∧ Function.Surjective (inclE hMGU (Γ := Γ)) :=
  ⟨inclE_injective hMGU, inclE_surjective hMGU hd⟩

/-- **It commutes with the action**, **the composition** and **the identities**: on
representatives both sides are the same constellation. -/
theorem inclE_act (σ : ListIso Γ Γ') (a : Hom (isDefinableArrow_closed hMGU) Γ) :
    inclE hMGU (homAct (isDefinableArrow_closed hMGU) σ a) = homActE hMGU σ (inclE hMGU a) :=
  (isDefinableArrow_closed hMGU).laws.arrows_ind (fun _ _ => rfl) a

theorem inclE_comp (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (b : Hom (isDefinableArrow_closed hMGU) (Ψ₁ ++ A.dual :: Ψ₂))
    (a : Hom (isDefinableArrow_closed hMGU) (Δ₁ ++ A :: Δ₂)) :
    inclE hMGU (homComp (isDefinableArrow_closed hMGU) A b a) =
      homCompE hMGU A (inclE hMGU b) (inclE hMGU a) :=
  (isDefinableArrow_closed hMGU).laws.arrows_ind (fun _ _ =>
    (isDefinableArrow_closed hMGU).laws.arrows_ind (fun _ _ => rfl) a) b

theorem inclE_ident (A : Formula) :
    inclE hMGU (homIdent (isDefinableArrow_closed hMGU) etaWires_roots_definable A) =
      homIdentE hMGU A := rfl

/-- **The degree-`0` part**: the `~E`-classes over a list of defect `0`, and none over the
others. -/
def HomE0 (Γ : List Formula) : Type := {_a : HomE hMGU Γ // listDefect Γ = 0}

/-- **Its operations**, those of `HomE`: the degrees of the lists are kept by the action
(`listDefect_listIso`), added by the composition (`listDefect_homComp`), and `0` for the
identities (`listDefect_ident`). -/
noncomputable def homActE0 (σ : ListIso Γ Γ') (a : HomE0 hMGU Γ) : HomE0 hMGU Γ' :=
  ⟨homActE hMGU σ a.1, (listDefect_listIso σ).symm.trans a.2⟩

noncomputable def homCompE0 (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (b : HomE0 hMGU (Ψ₁ ++ A.dual :: Ψ₂)) (a : HomE0 hMGU (Δ₁ ++ A :: Δ₂)) :
    HomE0 hMGU (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  ⟨homCompE hMGU A b.1 a.1, by
    have e := listDefect_homComp A Ψ₁ Ψ₂ Δ₁ Δ₂
    have ha := a.2
    have hb := b.2
    omega⟩

noncomputable def homIdentE0 (A : Formula) : HomE0 hMGU [A, A.dual] :=
  ⟨homIdentE hMGU A, listDefect_ident A⟩

/-- **Target 2, as an isomorphism**: the definable arrows up to `~ps` and the degree-`0` part of the
sign-tested arrows up to `~E` are isomorphic `∗`-polycategories with units, on the same objects,
by `inclE`. -/
noncomputable def degreeZeroIso :
    StarIsoUnits Formula.dual (Hom (isDefinableArrow_closed hMGU)) (HomE0 hMGU)
      (homAct (isDefinableArrow_closed hMGU)) (homActE0 hMGU)
      (homComp (isDefinableArrow_closed hMGU)) (homCompE0 hMGU)
      (homIdent (isDefinableArrow_closed hMGU) etaWires_roots_definable) (homIdentE0 hMGU) where
  toFun a := ⟨inclE hMGU a, listDefect_of_definable hMGU a⟩
  invFun b := Classical.choose (inclE_surjective hMGU b.2 b.1)
  left_inv a := inclE_injective hMGU
    (Classical.choose_spec (inclE_surjective hMGU (listDefect_of_definable hMGU a) (inclE hMGU a)))
  right_inv b := Subtype.ext (Classical.choose_spec (inclE_surjective hMGU b.2 b.1))
  map_act := fun σ a => Subtype.ext (inclE_act hMGU σ a)
  map_comp := fun A _ _ _ _ b a => Subtype.ext (inclE_comp hMGU A b a)
  map_ident := fun A => Subtype.ext (inclE_ident hMGU A)

/-- **The degree-`0` part satisfies the laws with units**, transferred along the isomorphism from
the definable arrows (`definableArrows_rightStarUnits`). -/
theorem degreeZero_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual (HomE0 hMGU) (homActE0 hMGU) (homCompE0 hMGU)
      (homIdentE0 hMGU) where
  toRightStarPolycategory :=
    (definableArrows_rightStarUnits hMGU).toRightStarPolycategory.of_surjective
      (degreeZeroIso hMGU).toFun (fun b => ⟨_, (degreeZeroIso hMGU).right_inv b⟩)
      (fun σ a => ((degreeZeroIso hMGU).map_act σ a).symm)
      (fun A _ _ _ _ g f => ((degreeZeroIso hMGU).map_comp A g f).symm)
  unit_left := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (degreeZeroIso hMGU).toFun a = b := ⟨_, (degreeZeroIso hMGU).right_inv b⟩
    have e := congrArg (degreeZeroIso hMGU).toFun
      ((definableArrows_rightStarUnits hMGU).unit_left A a)
    rwa [(degreeZeroIso hMGU).map_comp, (degreeZeroIso hMGU).map_act,
      (degreeZeroIso hMGU).map_ident] at e
  unit_right := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (degreeZeroIso hMGU).toFun a = b := ⟨_, (degreeZeroIso hMGU).right_inv b⟩
    have e := congrArg (degreeZeroIso hMGU).toFun
      ((definableArrows_rightStarUnits hMGU).unit_right A a)
    rwa [(degreeZeroIso hMGU).map_comp, (degreeZeroIso hMGU).map_act,
      (degreeZeroIso hMGU).map_ident] at e

/-- **Not up to `~ps`**: over `⊢ Xᵢ, Xᵢ^⊥`, of defect `0`, the definable arrows up to `~ps` miss
the `~ps`-class of the padded vehicle, a sign-tested arrow (`paddedVehicle_signTestedOver`). -/
theorem inclQ_not_surjective (i : Nat) :
    ¬ Function.Surjective (inclQ (Θ := rootPlacement [.atom i, .negAtom i] 0)
      (isDefinableArrow_closed hMGU).laws (signTestedOver_closed hMGU).laws
      signTestedOver_of_definable) := by
  intro hs
  obtain ⟨hp, -, hn⟩ := paddedVehicle_signTestedOver i (plainTerm_indexTerm 0)
  obtain ⟨a, ha⟩ := hs ((signTestedOver_closed hMGU).laws.cls hp)
  revert ha
  refine (isDefinableArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  intro ha
  exact hn f (((signTestedOver_closed hMGU).laws.cls_eq_iff _ _).mp ha).symm hf

end DegreeZero

/-! ## Target 3: the correct linkings -/

section Linkings

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Δ : List Formula} {A : Formula} {L L₁ L₂ : Links}

/-- **A correct linking, up to the orientation and order of its pairs, to the `~E`-class of its
vehicle**: P7's `vehicleQ`, then `inclE`. -/
noncomputable def linkingToErased (a : CorrectLinkings Γ) : HomE hMGU Γ :=
  inclE hMGU (vehicleQ hMGU a)

theorem linkingToErased_mk (hL : IsCorrectLinking Γ L) :
    linkingToErased hMGU (Quotient.mk (linkingSetoid Γ) ⟨L, hL⟩) =
      clsE hMGU ((signTestedOver_closed hMGU).laws.cls
        (signTestedOver_of_definable (vehicle_isDefinableArrow hMGU hL))) := rfl

/-- **Target 3: a bijection over every list of defect `0`**, with `vehicleQ_injective` and
`vehicleQ_surjective`. -/
theorem linkingToErased_bijective (hd : listDefect Γ = 0) :
    Function.Injective (linkingToErased hMGU (Γ := Γ)) ∧
      Function.Surjective (linkingToErased hMGU (Γ := Γ)) := by
  refine ⟨fun a b h => vehicleQ_injective hMGU (inclE_injective hMGU h), fun b => ?_⟩
  obtain ⟨a, rfl⟩ := inclE_surjective hMGU hd b
  obtain ⟨c, rfl⟩ := vehicleQ_surjective hMGU a
  exact ⟨c, rfl⟩

theorem moves_congr {ρ : SiteRelocation} {Θ₁ Θ₂ Θ₁' Θ₂' : Placement} (h : Moves ρ Θ₁ Θ₂)
    (e₁ : Θ₁ = Θ₁') (e₂ : Θ₂ = Θ₂') : Moves ρ Θ₁' Θ₂' :=
  e₁ ▸ e₂ ▸ h

/-- **The namings of a composite with the cut entries first are the placements of the cut.** -/
theorem rootsAt_leftNames_cut (A : Formula) (Γ Δ : List Formula) :
    rootsAt (leftNames A [] Δ [] Γ) = cutLeft Γ Δ A := by
  simp [leftNames, cutIdx, rootsAt, cutLeft, rootPlacement_eq_rootsAt]

theorem rootsAt_rightNames_cut (A : Formula) (Γ Δ : List Formula) :
    rootsAt (rightNames A [] Δ [] Γ) = cutRight Γ Δ A := by
  simp [rightNames, cutIdx, rootsAt, cutRight, rootPlacement_eq_rootsAt]

/-- **The composite of two vehicles presents the vehicle of a composed linking**, with the cut
entries first: track P's `wiredCut_presents_composed`, at the namings of `compRep`. -/
theorem compRep_presents_composed (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) (h : IsComposedLinking Γ Δ A L₁ L₂ L) :
    (compRep hMGU A [] Δ [] Γ (vehicle (A.dual :: Δ) L₂)
      (vehicle (A :: Γ) L₁)).PresentationEquivalent (vehicle (Γ ++ Δ) L) := by
  have m₁ : Moves (moveRel (rootsAt ((leftNames A [] Δ [] Γ).map Prod.fst).zipIdx)
      (rootsAt (leftNames A [] Δ [] Γ))) (rootPlacement (A :: Γ) 0) (cutLeft Γ Δ A) :=
    moves_congr (named_moves' (Γ := A :: Γ) (map_fst_leftNames A [] Δ [] Γ)
      (leftNames_nodup A [] Δ [] Γ)) (rootPlacement_eq_rootsAt _ _).symm
      (rootsAt_leftNames_cut A Γ Δ)
  have m₂ : Moves (moveRel (rootsAt ((rightNames A [] Δ [] Γ).map Prod.fst).zipIdx)
      (rootsAt (rightNames A [] Δ [] Γ))) (rootPlacement (A.dual :: Δ) 0) (cutRight Γ Δ A) :=
    moves_congr (named_moves' (Γ := A.dual :: Δ) (map_fst_rightNames A [] Δ [] Γ)
      (rightNames_nodup A [] Δ [] Γ)) (rootPlacement_eq_rootsAt _ _).symm
      (rootsAt_rightNames_cut A Γ Δ)
  have e := wiredCut_presents_composed hMGU h₁ h₂ h
    ⟨RawConstellation.PresentationEquiv.refl _⟩ ⟨RawConstellation.PresentationEquiv.refl _⟩ m₁ m₂
  have hc : cutIdx [] Γ [] Δ = Γ.length + Δ.length := by simp [cutIdx]
  rw [compRep_eq, hc]
  exact e

/-- **Target 3: the composition is that of the composed linkings**, with the cut entries first:
the composite of the classes of `L₂` and `L₁` is the class of a composed linking `L`, read over the
equal list. -/
theorem linkingToErased_comp (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) (h : IsComposedLinking Γ Δ A L₁ L₂ L) :
    homCompE hMGU A (Ψ₁ := []) (Δ₁ := [])
        (linkingToErased hMGU (Quotient.mk (linkingSetoid _) ⟨L₂, h₂⟩))
        (linkingToErased hMGU (Quotient.mk (linkingSetoid _) ⟨L₁, h₁⟩)) =
      homActE hMGU (ListIso.ofEq (by simp))
        (linkingToErased hMGU (Quotient.mk (linkingSetoid _)
          ⟨L, IsComposedLinking.isCorrectLinking hMGU h₁ h₂ h⟩)) := by
  rw [linkingToErased_mk, linkingToErased_mk, linkingToErased_mk, homActE_ofEq]
  exact Quotient.sound (SameErased.of_equivalent (compRep_presents_composed hMGU h₁ h₂ h))

/-- **The linking of the η-expanded derivation is correct.** -/
theorem etaLinking_correct (A : Formula) :
    IsCorrectLinking [A, A.dual] (Derivation.etaExpansion A).linking :=
  isCorrectLinking_of_derivation (Derivation.etaExpansion A) (Derivation.etaExpansion_mixFree A)
    (Derivation.etaExpansion A).isLinking (LinkEquiv.refl _)

/-- **The identity is the class of the η-expanded linking** (`etaWires_eq_vehicle`). -/
theorem linkingToErased_eta (A : Formula) :
    linkingToErased hMGU (Quotient.mk (linkingSetoid _) ⟨_, etaLinking_correct A⟩) =
      homIdentE hMGU A := by
  rw [linkingToErased_mk]
  refine Quotient.sound ?_
  show SameErased (vehicle [A, A.dual] (Derivation.etaExpansion A).linking)
    (etaWires A (0, []) (1, []))
  rw [← etaWires_eq_vehicle]
  exact SameErased.refl _

end Linkings

end TranscendentalSyntax.MLL.ProbeErasedStar
