import Experiments.LocalisedStellar.CorrectLinkings

/-!
# The localised stellar model: the definable arrows up to the equality, and the correct linkings

The classes of the arrows of the model over a placement, for all arrows, the admissible ones and the
definable ones (`ArrowsQ`, `AdmissibleArrowsQ`, `DefinableArrowsQ`, the quotients of
`LocalisedStellar.CyclicOperadLaws`), and how the smaller classes are in the larger ones, in the
localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

- *Inclusions* (`inclQ`): the arrows of a smaller class in a larger one, up to the same equality:
  injective (`inclQ_injective`), and it respects composition and identities (`inclQ_compQ`,
  `inclQ_identQ`).
- *The definable arrows in the admissible ones* (`definableInclQ`): the classes of the definable
  arrows are those of the wire-shaped admissible arrows (`definableInclQ_injective`,
  `mem_definableInclQ_iff`).
- *The correct linkings* (`CorrectLinkings`: up to the orientation and order of their pairs,
  `linkingSetoid`). The vehicle of a correct linking (`vehicleQ`) is a bijection from
  `CorrectLinkings` to the classes of definable arrows over the root placement
  (`vehicleQ_injective`, `vehicleQ_surjective`).

**What it does not say.** The classes are those of `PlainSiteEquivalent`; nothing is said of
isomorphisms of categories or of polycategories, or of other quotients. A bijection at each sequent.
The cut is interpreted by the wired cut, whose cuts freeze what the saturated classes leave;
freezing is the model's operation, not ES2022's. The closest precedent is Girard's explicit forms
(Transcendental syntax I, revised 2016, §2.4), which replace residual colours by uncoloured
duplicates: there for the residues of all correct diagrams, with one duplicate for each colour, here
only for what the saturated classes leave, with the site kept and the sign dropped. With them Girard
states the Church–Rosser property for several cuts and anticipates the compositionality of cut
(§4.2). The model realises that programme locally: it is neither the explicit-form construction nor
ES2022's semantics, and it is not a proof of the result that Eng and Seiller state and omit (a
∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CorrectLinkings`, `LocalisedStellar.ArrowOperad` and
`LocalisedStellar.CyclicOperadLaws`, through their theorems.

**Changes from the research proofs.** The model's parts of the probe
`Probe/PolycategoryQuotient.lean`, of branch `research/c3-v0-multiplicative` (unchanged at b24fe55),
for these statements: `hMGU` is explicit and first, where the probe has it implicit in the classes.
The relations with renamings and exchange (`inclQ_renameQ`, `inclQ_permQ`) are not here: the
abstract laws are in `LocalisedStellar.CyclicOperadLaws`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

section Model

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The arrows of the model over a placement**, up to `PlainSiteEquivalent`. -/
abbrev ArrowsQ (Θ : Placement) : Type := (arrow_laws hMGU).Arrows Θ

/-- **The admissible arrows.** -/
abbrev AdmissibleArrowsQ (Θ : Placement) : Type := (admissible_arrow_laws hMGU).Arrows Θ

/-- **The definable arrows.** -/
abbrev DefinableArrowsQ (Θ : Placement) : Type := (definable_arrow_laws hMGU).Arrows Θ

variable {Over Over' : Placement → RawConstellation signature → Prop}
  (L : CyclicOperadLaws (arrowData hMGU Over)) (L' : CyclicOperadLaws (arrowData hMGU Over'))
  (hs : ∀ {Θ : Placement} {Φ : RawConstellation signature}, Over Θ Φ → Over' Θ Φ)
  {A : Formula} {w v : SequentVertex} {Γ Δ Θ Θ' : Placement} {ρ : SiteRelocation}

/-- **The arrows of a smaller class, in a larger one.** -/
noncomputable def inclQ : L.Arrows Θ → L'.Arrows Θ :=
  Quotient.lift (fun f => L'.cls (hs f.2)) fun _ _ e => L'.cls_eq _ _ e

/-- **It is injective**: the two have the same equality. -/
theorem inclQ_injective {a b : L.Arrows Θ}
    (h : inclQ hMGU L L' hs a = inclQ hMGU L L' hs b) : a = b := by
  revert h
  refine L.arrows_ind (fun f hf => ?_) a
  refine L.arrows_ind (fun g hg => ?_) b
  exact fun h => L.cls_eq _ _ ((L'.cls_eq_iff (hs hf) (hs hg)).mp h)

/-- **With composition.** -/
theorem inclQ_compQ
    (hap : (arrowData hMGU Over).Disjoint ((A, w) :: (A.dual, v) :: (Γ ++ Δ)))
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((A.dual, v) :: Δ)) :
    inclQ hMGU L L' hs (L.compQ hap a b) =
      L'.compQ hap (inclQ hMGU L L' hs a) (inclQ hMGU L L' hs b) :=
  L.arrows_ind (fun _ _ => L.arrows_ind (fun _ _ => rfl) b) a

/-- **With the identities**, when the two classes have them. -/
theorem inclQ_identQ {ident : Formula → SequentVertex → SequentVertex → RawConstellation signature}
    (U : CyclicOperadUnitLaws (arrowData hMGU Over) ident)
    (U' : CyclicOperadUnitLaws (arrowData hMGU Over') ident) {x y : SequentVertex}
    (hxy : Apart (Below x) (Below y)) :
    inclQ hMGU U.toCyclicOperadLaws U'.toCyclicOperadLaws hs (U.identQ (A := A) hxy) =
      U'.identQ (A := A) hxy := rfl

end Model

/-! ## The definable arrows in the admissible ones, and the correct linkings -/

section Definable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Θ : Placement} {Γ : List Formula} {f : RawConstellation signature}

/-- **The definable arrows, in the admissible ones.** -/
noncomputable def definableInclQ : DefinableArrowsQ hMGU Θ → AdmissibleArrowsQ hMGU Θ :=
  inclQ hMGU (definable_arrow_laws hMGU).toCyclicOperadLaws
    (admissible_arrow_laws hMGU).toCyclicOperadLaws fun h => h.admissible

/-- **It is injective.** With `inclQ_compQ` and `inclQ_identQ` the definable arrows are closed under
the composition and the identities of the admissible ones. -/
theorem definableInclQ_injective {a b : DefinableArrowsQ hMGU Θ}
    (h : definableInclQ hMGU a = definableInclQ hMGU b) : a = b :=
  inclQ_injective hMGU _ _ _ h

/-- **Its image** is the classes of the wire-shaped arrows. -/
theorem mem_definableInclQ_iff (hf : IsAdmissibleArrow Θ f) :
    (∃ a : DefinableArrowsQ hMGU Θ,
        definableInclQ hMGU a = (admissible_arrow_laws hMGU).cls hf) ↔ WireShaped f := by
  constructor
  · rintro ⟨a, ha⟩
    revert ha
    refine (definable_arrow_laws hMGU).arrows_ind (fun g hg => ?_) a
    intro h
    have e : PlainSiteEquivalent g f :=
      ((admissible_arrow_laws hMGU).cls_eq_iff hg.admissible hf).mp h
    exact (wireShaped_plainSite e).mp hg.wires
  · exact fun hw => ⟨(definable_arrow_laws hMGU).cls ⟨hf, hw⟩, rfl⟩

/-- **Linkings up to the orientation and order of their pairs.** -/
def linkingSetoid (Γ : List Formula) : Setoid {L : Links // IsCorrectLinking Γ L} where
  r L L' := LinkEquiv L.1 L'.1
  iseqv := ⟨fun L => LinkEquiv.refl L.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The correct linkings of `⊢ Γ`, up to the orientation and order of their pairs.** -/
def CorrectLinkings (Γ : List Formula) : Type := Quotient (linkingSetoid Γ)

/-- **The vehicle of a correct linking, as a definable arrow.** -/
noncomputable def vehicleQ : CorrectLinkings Γ → DefinableArrowsQ hMGU (rootPlacement Γ 0) :=
  Quotient.lift (fun L => (definable_arrow_laws hMGU).cls (vehicle_isDefinableArrow hMGU L.2))
    fun L L' h => (definable_arrow_laws hMGU).cls_eq _ _
      ((vehicle_plainSiteEquivalent_iff L.2 L'.2).mpr h)

/-- **It is injective.** -/
theorem vehicleQ_injective {a b : CorrectLinkings Γ} (h : vehicleQ hMGU a = vehicleQ hMGU b) :
    a = b := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep (s := linkingSetoid Γ) a
  obtain ⟨L', rfl⟩ := Quotient.exists_rep (s := linkingSetoid Γ) b
  exact Quotient.sound ((vehicle_plainSiteEquivalent_iff L.2 L'.2).mp
    (((definable_arrow_laws hMGU).cls_eq_iff _ _).mp h))

/-- **And surjective**: the definable arrows over the root placement of `Γ`, up to the equality, are
the correct linkings of `⊢ Γ`, up to the orientation and order of their pairs. -/
theorem vehicleQ_surjective (a : DefinableArrowsQ hMGU (rootPlacement Γ 0)) :
    ∃ b : CorrectLinkings Γ, vehicleQ hMGU b = a := by
  refine (definable_arrow_laws hMGU).arrows_ind (fun g hg => ?_) a
  obtain ⟨L, hL, e⟩ := exists_correctLinking hMGU hg
  exact ⟨Quotient.mk (linkingSetoid Γ) ⟨L, hL⟩, (definable_arrow_laws hMGU).cls_eq _ _
    (PlainSiteEquivalent.of_equivalent e).symm⟩

end Definable

end TranscendentalSyntax.MLL.LocalisedStellar
