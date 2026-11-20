import TranscendentalSyntax.AssembledStablePair
import TranscendentalSyntax.LocatedBasis
import TranscendentalSyntax.SequentTestClasses

/-!
# The polarity flip of located constellations, and flip-closed bases

A gate of #58's C3 programme, set by #312's review (sections 3 and 5): the polarity flip that
#312's by-hand analysis blames for the failure of a denotational cut, made an operation. A
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at #294's stable sites (`stableLocations`, `selectStable`), in #292's
linear base (`linearBase`: finite support, at most one partner for each ray, finitely many
correct saturated classes, the counting-classes reading). Neither ES2022 nor the thesis defines
this operation; it is a tool of the reconstruction.

**The flip** (`flipRay`, `flipAt`, `flip`). `flipAt M` negates the polarity of every ray whose head
colour is the colour of a site of `M`, and keeps everything else (arguments, variables, other
heads); `flip` is `flipAt` at every site, so it negates every selected ray. The flip at `M` is used
for the transport of a premise through a cut, which flips the interface only
(`LocatedDenotationalCut.transport_atomic`).

**What is proved** (Lean), for every `M`:
- **an involution** (`flipRay_flipRay`, `flipAt_flipAt`), commuting with unions (`flipAt_disjointUnion`);
- **it keeps links**: two rays are dual for the site colours exactly when their flips are
  (`dual_flipRay_iff`), for any terms, since a link joins two rays of one site; a constellation
  and its flip correspond link for link (#205's `LinkCorrespondence`, `linkCorrespondence_flipAt`),
  with the same colour-erased terms;
- **at most one partner, finitely many classes, acyclicity, the linear base and location** are
  kept, both ways (`atMostOnePartner_flipAt_iff`, `finiteClasses_flipAt_iff`,
  `dependencyAcyclic_flipAt_iff`, `linearBase_flipAt_iff`, `locatedAt_flipAt_iff`), so `𝒰_L` is
  kept (`universeAt_flipAt_iff`) and the flip transports `𝒰_L` with `O_L` onto itself
  (`PreBehaviour.Transport`, `transport_flipAt`);
- **it commutes with the connectives**: `flip(A^⊥) = (flip A)^⊥` at every `L`, for every
  pre-behaviour (`image_flipAt_negAt`), and likewise the indexed tensor and par
  (`image_flipAt_tensorAt`, `image_flipAt_parAt`), as sets of constellations.

**Flip-closed bases** (`FlipClosed`, `LocatedBasis.FlipClosed`). A pre-behaviour is flip-closed
when it holds the flip of each member; a located basis when every `Ω i w` is. Over a flip-closed
basis the interpretation of every formula, at every address, and of every sequent is flip-closed
(`LocatedBasis.interp_flipClosed`, `LocatedBasis.sequent_flipClosed`). `oneRayBasis` is
flip-closed and `posBasis` is not (`LocatedDenotationalCutExamples`).

**What is not claimed.** No statement about execution beyond the link correspondence: the flip of
free rays changes entries, so it is not #205's recolouring, and `Ex(flip R)` against `flip(Ex R)`
is not stated in general. Nothing about the normalising bases. Not ES2022's semantics, and not an
instance of a printed result.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The flip of a ray -/

section Rays

variable (M : StableSite → Prop)

open Classical in
/-- **The polarity at a colour after the flip at `M`**: negated when the colour is the colour of
a site of `M`, kept otherwise. -/
noncomputable def flipPolarity (f : Nat) (b : Bool) : Bool :=
  if ∃ ℓ : StableSite, M ℓ ∧ ℓ.colour = f then !b else b

/-- **The flip of a ray at the sites of `M`**: the polarity of a head colour of a site of `M`
negated; arguments, variables and every other head kept. -/
noncomputable def flipRay : Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args => .app (.plain f) args
  | .app (.colour b f hf) args => .app (.colour (flipPolarity M f b) f hf) args

variable {M}

theorem flipPolarity_flipPolarity (f : Nat) (b : Bool) :
    flipPolarity M f (flipPolarity M f b) = b := by
  unfold flipPolarity
  split <;> simp

theorem flipPolarity_not (f : Nat) (b : Bool) : flipPolarity M f (!b) = !flipPolarity M f b := by
  unfold flipPolarity
  split <;> rfl

open Classical in
theorem flipPolarity_of_mem {ℓ : StableSite} (h : M ℓ) (b : Bool) :
    flipPolarity M ℓ.colour b = !b :=
  ite_eq_left_iff.mpr fun h' => absurd ⟨ℓ, h, rfl⟩ h'

open Classical in
theorem flipPolarity_of_not_mem {ℓ : StableSite} (h : ¬ M ℓ) (b : Bool) :
    flipPolarity M ℓ.colour b = b :=
  ite_eq_right_iff.mpr fun ⟨_, h', e⟩ => absurd (StableSite.colour_injective e ▸ h') h

/-- **The flip is an involution.** -/
theorem flipRay_flipRay : ∀ t : Term signature, flipRay M (flipRay M t) = t
  | .var _ => rfl
  | .app (.plain _) _ => rfl
  | .app (.colour b f _) _ => by
      show Term.app (.colour (flipPolarity M f (flipPolarity M f b)) f _) _ = _
      rw [flipPolarity_flipPolarity]

theorem flipRay_injective {t u : Term signature} (h : flipRay M t = flipRay M u) : t = u := by
  rw [← flipRay_flipRay (M := M) t, h, flipRay_flipRay]

theorem flipRay_colouredBy (f : Nat) (hf : signature.colourable f) (b : Bool) (u : Term signature) :
    flipRay M (colouredBy f hf b u) = colouredBy f hf (flipPolarity M f b) u :=
  rfl

/-- **The ray at a site of `M` changes sign.** -/
theorem flipRay_stableRay_of_mem {ℓ : StableSite} (h : M ℓ) (b : Bool) :
    flipRay M (stableRay b ℓ) = stableRay (!b) ℓ := by
  show colouredBy _ _ (flipPolarity M ℓ.colour b) _ = _
  rw [flipPolarity_of_mem h]
  rfl

/-- **The ray at a site outside `M` is kept.** -/
theorem flipRay_stableRay_of_not_mem {ℓ : StableSite} (h : ¬ M ℓ) (b : Bool) :
    flipRay M (stableRay b ℓ) = stableRay b ℓ := by
  show colouredBy _ _ (flipPolarity M ℓ.colour b) _ = _
  rw [flipPolarity_of_not_mem h]
  rfl

/-- **The flip does not see colour erasure.** -/
theorem underlying_flipRay : ∀ t : Term signature, Term.underlying (flipRay M t) = Term.underlying t
  | .var _ => rfl
  | .app (.plain _) _ => rfl
  | .app (.colour _ _ _) _ => rfl

/-- **Nor the site colours**, which have both polarities. -/
theorem hasSelectedColour_flipRay :
    ∀ t : Term signature, HasSelectedColour selectStable (flipRay M t) ↔
      HasSelectedColour selectStable t
  | .var _ => Iff.rfl
  | .app (.plain _) _ => Iff.rfl
  | .app (.colour _ _ _) _ => Iff.rfl

/-- The flip commutes with renaming variables. -/
theorem flipRay_rename (g : Nat → Nat) :
    ∀ t : Term signature, flipRay M (Term.rename g t) = Term.rename g (flipRay M t)
  | .var _ => rfl
  | .app (.plain _) _ => rfl
  | .app (.colour _ _ _) _ => rfl

/-- And with substitution, at an application. -/
theorem flipRay_subst_app (θ : Nat → Term signature) (h : Head signature)
    (args : Fin h.arity → Term signature) :
    flipRay M (Term.subst θ (.app h args)) = Term.subst θ (flipRay M (.app h args)) := by
  cases h <;> rfl

/-- And with the opposite. -/
theorem flipRay_opposite : ∀ t : Term signature,
    flipRay M (Term.opposite t) = Term.opposite (flipRay M t)
  | .var _ => rfl
  | .app (.plain _) _ => rfl
  | .app (.colour b f _) _ => by
      show Term.app (.colour (flipPolarity M f (!b)) f _) _ =
        Term.app (.colour (!flipPolarity M f b) f _) _
      rw [flipPolarity_not]
      rfl

private theorem isApp_of_selected {t : Term signature} (h : HasSelectedColour selectStable t) :
    ∃ (hd : Head signature) (args : Fin hd.arity → Term signature), t = .app hd args := by
  cases t with
  | var _ => exact h.elim
  | app hd args => exact ⟨hd, args, rfl⟩

/-- **Two rays are linked exactly when their flips are**, for the site colours: a link joins two
rays of one site, which change sign together. -/
theorem dual_flipRay_iff {r s : Term signature} :
    Dual selectStable (flipRay M r) (flipRay M s) ↔ Dual selectStable r s := by
  unfold Dual
  rw [hasSelectedColour_flipRay, hasSelectedColour_flipRay]
  refine and_congr_right fun hr => and_congr_right fun hs => ?_
  obtain ⟨h, args, rfl⟩ := isApp_of_selected hr
  obtain ⟨h', args', rfl⟩ := isApp_of_selected hs
  refine exists_congr fun θ => ?_
  rw [← flipRay_rename, ← flipRay_rename, ← flipRay_opposite]
  obtain ⟨k, ak, ek⟩ : ∃ (k : Head signature) (ak : Fin k.arity → Term signature),
      Term.rename (fun x => 2 * x) (Term.app h args) = .app k ak := ⟨_, _, rfl⟩
  obtain ⟨k', ak', ek'⟩ : ∃ (k' : Head signature) (ak' : Fin k'.arity → Term signature),
      Term.opposite (Term.rename (fun x => 2 * x + 1) (Term.app h' args')) = .app k' ak' := by
    cases h' <;> exact ⟨_, _, rfl⟩
  rw [ek, ek', ← flipRay_subst_app, ← flipRay_subst_app]
  exact ⟨fun e => flipRay_injective e, fun e => by rw [e]⟩

/-- **A ray and its flip are at the same location.** -/
theorem at_flipRay_iff {ℓ : StableSite} {r : Term signature} :
    stableLocations.At ℓ (flipRay M r) ↔ stableLocations.At ℓ r := by
  unfold Locations.At
  rw [underlying_flipRay]

end Rays

/-! ## The flip of a constellation -/

section Constellations

variable (M : StableSite → Prop)

/-- **The flip of a constellation at the sites of `M`**: every ray flipped. -/
noncomputable abbrev flipAt (Φ : RawConstellation signature) : RawConstellation signature :=
  Φ.mapRays (flipRay M)

/-- **The flip**: every ray of a site colour changes sign. -/
noncomputable abbrev flip (Φ : RawConstellation signature) : RawConstellation signature :=
  flipAt (fun _ => True) Φ

variable {M} {Φ Ψ : RawConstellation signature}

theorem flipAt_disjointUnion (Φ Ψ : RawConstellation signature) :
    flipAt M (Φ.disjointUnion Ψ) = (flipAt M Φ).disjointUnion (flipAt M Ψ) :=
  RawConstellation.mapRays_disjointUnion _ _ _

/-- **The flip of a constellation is an involution.** -/
theorem flipAt_flipAt (Φ : RawConstellation signature) : flipAt M (flipAt M Φ) = Φ :=
  funext fun i => by
    unfold flipAt RawConstellation.mapRays
    cases Φ i with
    | none => rfl
    | some s => simp [RawStar.mapRays, flipRay_flipRay]

theorem flipAt_injective {Φ Ψ : RawConstellation signature} (h : flipAt M Φ = flipAt M Ψ) :
    Φ = Ψ := by
  rw [← flipAt_flipAt (M := M) Φ, h, flipAt_flipAt]

theorem flipAt_empty : flipAt M (emptyConstellation signature) = emptyConstellation signature :=
  rfl

/-- **A constellation and its flip correspond link for link** (#205), for the site colours: the
same stars, the same links, the same colour-erased terms. -/
theorem linkCorrespondence_flipAt (Φ : RawConstellation signature) :
    Φ.LinkCorrespondence (flipAt M Φ) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact dual_flipRay_iff.symm
  solutions r s r' s' hr hs _ := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact SameLinkSolutions.of_underlying (underlying_flipRay _).symm (underlying_flipRay _).symm

/-- **At most one partner is kept.** -/
theorem atMostOnePartner_flipAt_iff :
    (flipAt M Φ).AtMostOnePartner selectStable ↔ Φ.AtMostOnePartner selectStable :=
  ⟨fun h => by
    have h' : (flipAt M (flipAt M Φ)).AtMostOnePartner selectStable :=
      (linkCorrespondence_flipAt (M := M) (flipAt M Φ)).atMostOnePartner h
    rwa [flipAt_flipAt] at h',
    (linkCorrespondence_flipAt Φ).atMostOnePartner⟩

/-- **So are finitely many classes**: the classes correspond (#205). -/
theorem finiteClasses_flipAt_iff :
    (flipAt M Φ).FiniteClasses selectStable ↔ Φ.FiniteClasses selectStable :=
  ⟨fun h => by
    have h' : (flipAt M (flipAt M Φ)).FiniteClasses selectStable :=
      (linkCorrespondence_flipAt (M := M) (flipAt M Φ)).finiteClasses h
    rwa [flipAt_flipAt] at h',
    (linkCorrespondence_flipAt Φ).finiteClasses⟩

/-- **And acyclicity.** -/
theorem dependencyAcyclic_flipAt_iff :
    DependencyAcyclic (flipAt M Φ) selectStable ↔ DependencyAcyclic Φ selectStable :=
  (DependencyAcyclic.linkCorrespondence_iff (linkCorrespondence_flipAt Φ)).symm

/-- **The flip keeps the linear base**: finite support, at most one partner, finitely many
classes. -/
theorem linearBase_flipAt_iff : linearBase (flipAt M Φ) ↔ linearBase Φ :=
  ⟨fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN⟩,
      atMostOnePartner_flipAt_iff.mp hone, finiteClasses_flipAt_iff.mp hf⟩,
    fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays hN⟩, atMostOnePartner_flipAt_iff.mpr hone,
      finiteClasses_flipAt_iff.mpr hf⟩⟩

/-- **And the location.** -/
theorem locatedAt_flipAt_iff {L : StableSite → Prop} :
    stableLocations.LocatedAt L selectStable (flipAt M Φ) ↔
      stableLocations.LocatedAt L selectStable Φ := by
  constructor
  · intro h i r hr
    let r' : IndexedRay (flipAt M Φ) i := r.across fun j => RawConstellation.mapRays_shape _ Φ j
    have hv : r'.value = flipRay M r.value := RawConstellation.mapRays_value r' r rfl
    obtain ⟨ℓ, hℓ, hat⟩ := h r' (by rw [hv, hasSelectedColour_flipRay]; exact hr)
    rw [hv, at_flipRay_iff] at hat
    exact ⟨ℓ, hℓ, hat⟩
  · intro h i r hr
    obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
    rw [hv, hasSelectedColour_flipRay] at hr
    obtain ⟨ℓ, hℓ, hat⟩ := h r₀ hr
    exact ⟨ℓ, hℓ, by rw [hv, at_flipRay_iff]; exact hat⟩

/-- **So the flip keeps `𝒰_L`**, the linear universe at `L`. -/
theorem universeAt_flipAt_iff {L : StableSite → Prop} :
    stableLocations.UniverseAt selectStable linearBase L (flipAt M Φ) ↔
      stableLocations.UniverseAt selectStable linearBase L Φ :=
  and_congr linearBase_flipAt_iff locatedAt_flipAt_iff

/-- **The flip transports `𝒰_L` onto itself**, with `O_L`, on every constellation. -/
theorem transport_flipAt (L : StableSite → Prop) :
    PreBehaviour.Transport (flipAt M) (fun _ => True)
      (stableLocations.UniverseAt selectStable linearBase L)
      (stableLocations.OrthogonalAt selectStable linearBase L)
      (stableLocations.UniverseAt selectStable linearBase L)
      (stableLocations.OrthogonalAt selectStable linearBase L) where
  domain _ _ := trivial
  maps _ h := universeAt_flipAt_iff.mpr h
  onto Φ' h := ⟨flipAt M Φ', universeAt_flipAt_iff.mpr h, flipAt_flipAt Φ'⟩
  rel_iff Φ Ψ _ _ := by
    show stableLocations.UniverseAt selectStable linearBase L
        ((flipAt M Φ).disjointUnion (flipAt M Ψ)) ↔ _
    rw [← flipAt_disjointUnion]
    exact universeAt_flipAt_iff

end Constellations

/-! ## The flip and the connectives -/

section Connectives

variable {M : StableSite → Prop} {L L₁ L₂ : StableSite → Prop} {A B : PreBehaviour signature}

/-- **The flip of an orthogonal is the orthogonal of the flip**: `flip(A^⊥) = (flip A)^⊥`, at
any `L`, for any pre-behaviour. -/
theorem image_flipAt_negAt :
    PreBehaviour.image (flipAt M) (negAt linearBase L A) =
      negAt linearBase L (PreBehaviour.image (flipAt M) A) :=
  ((transport_flipAt L).orthogonalIn_image fun _ _ => trivial).symm

/-- **And of a tensor.** -/
theorem image_flipAt_tensorAt :
    PreBehaviour.image (flipAt M) (tensorAt linearBase L₁ L₂ A B) =
      tensorAt linearBase L₁ L₂ (PreBehaviour.image (flipAt M) A)
        (PreBehaviour.image (flipAt M) B) :=
  ((transport_flipAt _).tensorIn_image flipAt_disjointUnion (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) fun _ _ => trivial).symm

/-- **And of a par.** -/
theorem image_flipAt_parAt :
    PreBehaviour.image (flipAt M) (parAt linearBase L₁ L₂ A B) =
      parAt linearBase L₁ L₂ (PreBehaviour.image (flipAt M) A)
        (PreBehaviour.image (flipAt M) B) := by
  rw [parAt_eq, parAt_eq, image_flipAt_negAt, image_flipAt_tensorAt, image_flipAt_negAt,
    image_flipAt_negAt]

/-- **A pre-behaviour closed under the flip at `M`.** -/
def FlipClosed (M : StableSite → Prop) (A : PreBehaviour signature) : Prop :=
  ∀ Φ, A Φ → A (flipAt M Φ)

/-- **Closed under the flip, it is its own image.** -/
theorem FlipClosed.image_eq (h : FlipClosed M A) : PreBehaviour.image (flipAt M) A = A :=
  funext fun Φ => propext ⟨fun ⟨Ψ, hΨ, e⟩ => e ▸ h Ψ hΨ,
    fun hΦ => ⟨flipAt M Φ, h Φ hΦ, flipAt_flipAt Φ⟩⟩

/-- **And conversely.** -/
theorem FlipClosed.of_image_eq (h : PreBehaviour.image (flipAt M) A = A) : FlipClosed M A :=
  fun Φ hΦ => h ▸ ⟨Φ, hΦ, rfl⟩

theorem FlipClosed.negAt (h : FlipClosed M A) : FlipClosed M (negAt linearBase L A) :=
  FlipClosed.of_image_eq (by rw [image_flipAt_negAt, h.image_eq])

theorem FlipClosed.tensorAt (hA : FlipClosed M A) (hB : FlipClosed M B) :
    FlipClosed M (tensorAt linearBase L₁ L₂ A B) :=
  FlipClosed.of_image_eq (by rw [image_flipAt_tensorAt, hA.image_eq, hB.image_eq])

theorem FlipClosed.parAt (hA : FlipClosed M A) (hB : FlipClosed M B) :
    FlipClosed M (parAt linearBase L₁ L₂ A B) :=
  FlipClosed.of_image_eq (by rw [image_flipAt_parAt, hA.image_eq, hB.image_eq])

end Connectives

/-! ## Flip-closed bases -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **A flip-closed basis**: every `Ω i w` is closed under the flip. -/
def FlipClosed : Prop := ∀ i w, MLL.FlipClosed (fun _ => True) (Ω.behaviour i w).carrier

variable {Ω}

/-- **Over a flip-closed basis every formula's interpretation is closed under the flip**, at
every address: by induction, through the negation, tensor and par. -/
theorem interp_flipClosed (h : Ω.FlipClosed) :
    ∀ (A : Formula) (w : SequentVertex), MLL.FlipClosed (fun _ => True) (Ω.interp A w).carrier
  | .atom i, w => h i w
  | .negAtom i, w => (h i w).negAt
  | .tensor a b, _ => (interp_flipClosed h a _).tensorAt (interp_flipClosed h b _)
  | .par a b, _ => (interp_flipClosed h a _).parAt (interp_flipClosed h b _)

/-- **And every sequent's.** -/
theorem conclusions_flipClosed (h : Ω.FlipClosed) :
    ∀ (Γ : List (Formula × Nat)) (hΓ : (Γ.map Prod.snd).Nodup),
      MLL.FlipClosed (fun _ => True) (Ω.conclusions Γ hΓ).carrier
  | [], _ => fun _ hΦ => universeAt_flipAt_iff.mpr hΦ
  | (C, k) :: Γ, hΓ => by
      rw [Ω.conclusions_cons]
      exact (interp_flipClosed h C _).parAt (conclusions_flipClosed h Γ _)

theorem sequent_flipClosed (h : Ω.FlipClosed) (Γ : List Formula) :
    MLL.FlipClosed (fun _ => True) (Ω.sequent Γ).carrier :=
  conclusions_flipClosed h _ _

end LocatedBasis

end TranscendentalSyntax.MLL
