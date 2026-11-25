import Probe.PolycategoryRepresentation
import Probe.PolycategoryErasedStar

/-!
# Probe (research only, #58 C3): the G-nets up to `~E` as a `∗`-polycategory (track D)

Track D. Every result is [Lean]. It transports Theorem A1 (`Probe/PolycategoryRepresentation.lean`,
track C) along track D's `HomE` (`Probe/PolycategoryErasedStar.lean`).

**The G-nets up to `~E`** (`NetE Γ`): the G-nets on the root placement of `Γ` (`GNet`), two being
equal when their stars are `~E`; on G-nets that is `~ps` (`GNet.sameErased_iff`). The operations:
- the composition `compN`: on representatives, the G-net (`GNet.ofSignTested`) of P8's composite
  `compRep` of the stars, the wired cut after naming. It is built as `GNet.comp` is, the G-net of
  the wired cut, on the named stars; `GNet.comp` itself asks the cut entries first in its
  placements, which P8's namings need not have, so it is not applied verbatim;
- the identities `identN`: `GNet.ident`, the G-net of the canonical identity;
- the action `actN`: the G-net of the named stars.

**The transport** (`gnetIso`, track P's `StarIsoUnits`): `N ↦ cls N.stars` into `HomE`, with
inverse `GNet.ofSignTested`, as in `gnet_represents`. It is bijective with its inverse given, and
commutes with the action, the composition and the identities, each an equality of `~E`-classes:
the composition and the action by `GNet.ofSignTested_sameErased` (as `GNet.comp_sameErased`), the
identities by `GNet.ident_sameErased`. So the G-nets up to `~E` satisfy Shulman's Definition 7.2
for `X = {0} × N` with units (`gnetArrows_rightStarUnits`, transferred from
`erasedArrows_rightStarUnits`).

**Not here** (stated exactly in the report): the coverage of the cut interface by G-nets, and the
combinatorial fusion as a G-net `~ps` `GNet.comp`.

`hMGU` where a composite is. Scope: the localised stellar model of `Experiments/LocalisedStellar`,
unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeGNetStar

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeMultiplicative
open ProbeErasedStar (HomE clsE homActE homCompE homIdentE erasedArrows_rightStarUnits homE_ind)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula}

/-- **A G-net on a root placement is a sign-tested arrow there.** -/
theorem GNet.over (N : GNet (rootPlacement Γ 0)) : SignTestedOver (rootPlacement Γ 0) N.stars :=
  ⟨rootPlacement_apart Γ 0, N.signTested (rootPlacement_apart Γ 0)⟩

/-- **`~E` on the G-nets of a root placement.** -/
def gnetSetoid (Γ : List Formula) : Setoid (GNet (rootPlacement Γ 0)) where
  r N N' := SameErased N.stars N'.stars
  iseqv := ⟨fun N => SameErased.refl N.stars, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The G-nets on the root placement of `Γ`, up to `~E`.** -/
def NetE (Γ : List Formula) : Type := Quotient (gnetSetoid Γ)

/-- **The action**: the G-net of the named stars. -/
noncomputable def actN (σ : ListIso Γ Γ') : NetE Γ → NetE Γ' :=
  Quotient.lift (fun N => Quotient.mk (gnetSetoid Γ') (GNet.ofSignTested (rootPlacement_apart Γ' 0)
      ((signTestedOver_closed hMGU).act_mem σ (GNet.over N)).2))
    fun _ _ e => Quotient.sound (((GNet.ofSignTested_sameErased _ _).trans
      (sameErased_named e)).trans (GNet.ofSignTested_sameErased _ _).symm)

/-- **The composition**: the G-net of P8's composite of the stars, the wired cut after naming. -/
noncomputable def compN (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    NetE (Ψ₁ ++ A.dual :: Ψ₂) → NetE (Δ₁ ++ A :: Δ₂) → NetE (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun N₂ N₁ => Quotient.mk (gnetSetoid _)
      (GNet.ofSignTested (rootPlacement_apart _ 0)
        (compRep_mem (signTestedOver_closed hMGU) (GNet.over N₂) (GNet.over N₁)).2))
    fun _ _ _ _ e₂ e₁ => Quotient.sound (((GNet.ofSignTested_sameErased _ _).trans
      (sameErased_compRep hMGU e₂ e₁)).trans (GNet.ofSignTested_sameErased _ _).symm)

/-- **The identities**: `GNet.ident`. -/
noncomputable def identN (A : Formula) : NetE [A, A.dual] :=
  Quotient.mk (gnetSetoid _) (GNet.ident A)

/-- **The map into `HomE`**: `N ↦ cls N.stars`. -/
noncomputable def netToHom : NetE Γ → HomE hMGU Γ :=
  Quotient.lift (fun N => clsE hMGU ((signTestedOver_closed hMGU).laws.cls (GNet.over N)))
    fun _ _ e => Quotient.sound e

/-- **Its inverse on representatives**: `GNet.ofSignTested`. -/
noncomputable def homToNetRep : Hom (signTestedOver_closed hMGU) Γ → NetE Γ :=
  Quotient.lift (fun f => Quotient.mk (gnetSetoid Γ)
      (GNet.ofSignTested (rootPlacement_apart Γ 0) f.2.2))
    fun f g e => Quotient.sound (((GNet.ofSignTested_sameErased _ f.2.2).trans
      (SameErased.of_plainSite e)).trans (GNet.ofSignTested_sameErased _ g.2.2).symm)

/-- **The inverse**, on `~E`-classes. -/
noncomputable def homToNet : HomE hMGU Γ → NetE Γ :=
  Quotient.lift (homToNetRep hMGU) fun a b =>
    Quotient.inductionOn₂ (motive := fun a b => ProbeErasedStar.ERel hMGU Γ a b →
      homToNetRep hMGU a = homToNetRep hMGU b) a b fun f g e =>
        Quotient.sound (((GNet.ofSignTested_sameErased _ f.2.2).trans e).trans
          (GNet.ofSignTested_sameErased _ g.2.2).symm)

/-- **The transport of Theorem A1**: the G-nets up to `~E`, with `GNet.comp` after naming and
`GNet.ident`, and the sign-tested arrows up to `~E` are isomorphic `∗`-polycategories with units,
on the same objects. -/
noncomputable def gnetIso :
    StarIsoUnits Formula.dual NetE (HomE hMGU) (actN hMGU) (homActE hMGU) (compN hMGU)
      (homCompE hMGU) identN (homIdentE hMGU) where
  toFun := netToHom hMGU
  invFun := homToNet hMGU
  left_inv := fun a => Quotient.inductionOn a fun _ =>
    Quotient.sound (GNet.ofSignTested_sameErased _ _)
  right_inv := fun b => homE_ind hMGU (fun _ hf =>
    Quotient.sound (GNet.ofSignTested_sameErased hf.1 hf.2)) b
  map_act := fun σ a => Quotient.inductionOn a fun N =>
    Quotient.sound (GNet.ofSignTested_sameErased (rootPlacement_apart _ 0)
      ((signTestedOver_closed hMGU).act_mem σ (GNet.over N)).2)
  map_comp := fun _ _ _ _ _ b a => Quotient.inductionOn₂ b a fun N₂ N₁ =>
    Quotient.sound (GNet.ofSignTested_sameErased (rootPlacement_apart _ 0)
      (compRep_mem (signTestedOver_closed hMGU) (GNet.over N₂) (GNet.over N₁)).2)
  map_ident := fun A => Quotient.sound (GNet.ident_sameErased A)

/-- **The G-nets up to `~E` satisfy Shulman's Definition 7.2 for `X = {0} × N` with the
identities**, transferred from `erasedArrows_rightStarUnits` along the inverse. -/
theorem gnetArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual NetE (actN hMGU) (compN hMGU) identN where
  toRightStarPolycategory :=
    (erasedArrows_rightStarUnits hMGU).toRightStarPolycategory.of_surjective
      (gnetIso hMGU).invFun (fun b => ⟨_, (gnetIso hMGU).left_inv b⟩)
      (fun σ a => ((gnetIso hMGU).inv_act σ a).symm)
      (fun A _ _ _ _ g f => ((gnetIso hMGU).inv_comp A g f).symm)
  unit_left := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (gnetIso hMGU).invFun a = b := ⟨_, (gnetIso hMGU).left_inv b⟩
    have e := congrArg (gnetIso hMGU).invFun ((erasedArrows_rightStarUnits hMGU).unit_left A a)
    rwa [(gnetIso hMGU).inv_comp, (gnetIso hMGU).inv_act, (gnetIso hMGU).inv_ident] at e
  unit_right := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (gnetIso hMGU).invFun a = b := ⟨_, (gnetIso hMGU).left_inv b⟩
    have e := congrArg (gnetIso hMGU).invFun ((erasedArrows_rightStarUnits hMGU).unit_right A a)
    rwa [(gnetIso hMGU).inv_comp, (gnetIso hMGU).inv_act, (gnetIso hMGU).inv_ident] at e

end TranscendentalSyntax.MLL.ProbeGNetStar
