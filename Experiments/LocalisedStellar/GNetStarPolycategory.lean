import Experiments.LocalisedStellar.ErasedArrowClasses
import Experiments.LocalisedStellar.GNets

/-!
# The localised stellar model: the G-nets up to `~E` as a `∗`-polycategory with units

**The G-nets up to `~E`** (`NetE Γ`): the G-nets on the root placement of `Γ` (`GNet`), two being
equal when their stars are `~E` (`gnetSetoid`); on G-nets that is `~ps`
(`GNet.erasedEquivalent_iff`). Every G-net on a root placement is a sign-tested arrow there
(`GNet.over`).

**The operations**, each on representatives, read back as a G-net (`GNet.ofSignTested`):
- the action `netActE`: the G-net of the named stars;
- the composition `netCompE`: the G-net of the composite of the stars (`repComp`), the wired cut
  after naming. It is built as `GNet.comp` is, the G-net of the wired cut, on the named stars;
  `GNet.comp` itself asks the cut entries first in its placements, which the namings need not
  have, so it is not applied verbatim;
- the identities `netIdentE`: `GNet.ident`, the G-net of the canonical identity.

Only the composition executes: it is a wired cut. The action performs no cut: it names and
relocates the stars, and reads them back as a G-net through the erasure of plain rays
(`GNet.ofSignTested`). It takes `hMGU` only through the closed-class interface: the membership it
uses, `ClosedClass.act_mem`, is that of the closed class `isSignTestedArrow_closed hMGU`. Both are
the operations of the sign-tested arrows up to `~E` (`LocalisedStellar.ErasedArrowClasses`),
carried to G-nets.

**The operational counterpart of static composition.** Composition of G-nets is defined statically,
by fusion of blocks, on the G-nets up to presentation (`NetP`, `netCompP`, `netActP` and
`netIdentP`, `LocalisedStellar.GNetStaticComposition`). The operations here are its execution: on
G-nets presentation equivalence is `~E`, so `NetE` and `NetP` are the same G-nets with provably
equal equalities (`GNet.presentationEquivalent_iff_erasedEquivalent`, static), and through this
identification `netCompE`, `netActE` and `netIdentE` are `netCompP`, `netActP` and `netIdentP`
(`netCompP_eq_netCompE`, `netActP_eq_netActE`, `netIdentP_eq_netIdentE`, `netIsoPE`, in
`LocalisedStellar.CompositionAgreement`). `gnetIso` is the stellar reading of that structure, and
`gnetArrows_rightStarUnits` its laws through execution; `netP_rightStarUnits` proves them
statically.

**Stellar interpretation: the representation theorem, as an isomorphism** (`gnetIso`, a
`StarIsoUnits`): `N ↦ cls N.stars` into `HomE hMGU` (`netToHom`), with inverse `GNet.ofSignTested`
(`homToNetRep`, `homToNet`), as in `gnet_represents`. It is bijective, with its inverse given, and
it commutes with the action, the composition and the identities, each an equality of `~E`-classes.
So the G-nets up to `~E` satisfy Shulman's Definition 7.2 for `X = {0} × N`, as recorded in
`LocalisedStellar.StarPolycategoryLaws`, with units (`gnetArrows_rightStarUnits`, transferred along
the inverse from `erasedArrows_rightStarUnits`).

`hMGU` is an argument wherever a composite or the closed class of sign-tested arrows is: the
composition, the action (through `ClosedClass.act_mem` only), the maps to and from `HomE`, the
isomorphism and the laws. It is the first explicit argument.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7163480839). Each law of the isomorphism holds on representatives,
by `GNet.ofSignTested_erasedEquivalent`, and for the identities by `GNet.ident_erasedEquivalent`;
the laws of the G-nets come from those of `HomE` through the inverse (`StarIsoUnits.inv_act`,
`StarIsoUnits.inv_comp`, `StarIsoUnits.inv_ident`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNets`, `LocalisedStellar.ErasedArrowClasses`,
`LocalisedStellar.GradedStarPolycategory`, `LocalisedStellar.ArrowStarPolycategory` and
`LocalisedStellar.StarPolycategoryLaws`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGNetStar.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, unchanged
but for these:
- the names: `actN`, `compN` and `identN` are `netActE`, `netCompE` and `netIdentE`, as `main`'s
  `homActE`, `homCompE` and `homIdentE` (on `main` the suffix `N` names the normalisation kernel);
  `SignTestedOver` is `IsSignTestedArrow`, `SameErased` is `ErasedEquivalent`, and the probes'
  names of `main`'s lemmas are `main`'s (`repComp_mem`, `erasedEquivalent_named`,
  `erasedEquivalent_repComp`); the namespace is the model's, not the probe's `ProbeGNetStar`;
- `main`'s `Hom`, `ClosedClass.act_mem` and `repComp_mem` take `hMGU` as their first explicit
  argument, where the probe's have it implicit;
- two docstrings no longer name research steps.
`StarIsoUnits.inv_act`, `StarIsoUnits.inv_comp` and `StarIsoUnits.inv_ident`, with
`StarIsoUnits.toFun_injective`, of the probe `Probe/PolycategoryKernelStar.lean`, are in
`LocalisedStellar.StarPolycategoryLaws`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. Every equality
here is of `~E`-classes. Not claimed: Shulman's Theorem 7.9, coherence or freeness. The
composition of G-nets defined without execution, `netCompP` on `NetP`, is in
`LocalisedStellar.GNetStaticComposition` (promotion package 8, PR 8E).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula}

/-- **A G-net on a root placement is a sign-tested arrow there.** -/
theorem GNet.over (N : GNet (rootPlacement Γ 0)) : IsSignTestedArrow (rootPlacement Γ 0) N.stars :=
  ⟨rootPlacement_apart Γ 0, N.signTested (rootPlacement_apart Γ 0)⟩

/-- **`~E` on the G-nets of a root placement.** -/
def gnetSetoid (Γ : List Formula) : Setoid (GNet (rootPlacement Γ 0)) where
  r N N' := ErasedEquivalent N.stars N'.stars
  iseqv := ⟨fun N => ErasedEquivalent.refl N.stars, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The G-nets on the root placement of `Γ`, up to `~E`**: the G-nets of `NetP`, with `~E` in
place of presentation equivalence, which is the same relation on G-nets
(`GNet.presentationEquivalent_iff_erasedEquivalent`, static). -/
def NetE (Γ : List Formula) : Type := Quotient (gnetSetoid Γ)

/-- **The action**: the G-net of the named stars, the operational counterpart of `netActP`
(`netActP_eq_netActE`). -/
noncomputable def netActE (σ : ListIso Γ Γ') : NetE Γ → NetE Γ' :=
  Quotient.lift (fun N => Quotient.mk (gnetSetoid Γ') (GNet.ofSignTested (rootPlacement_apart Γ' 0)
      (ClosedClass.act_mem hMGU (isSignTestedArrow_closed hMGU) σ (GNet.over N)).2))
    fun _ _ e => Quotient.sound (((GNet.ofSignTested_erasedEquivalent _ _).trans
      (erasedEquivalent_named e)).trans (GNet.ofSignTested_erasedEquivalent _ _).symm)

/-- **The composition by execution**: the G-net of the composite of the stars (`repComp`), the
wired cut after naming. It is the operational counterpart of static composition, `netCompP`: the two
agree under the static identification of `NetP` with `NetE` (`netCompP_eq_netCompE`, `netIsoPE`). -/
noncomputable def netCompE (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    NetE (Ψ₁ ++ A.dual :: Ψ₂) → NetE (Δ₁ ++ A :: Δ₂) → NetE (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun N₂ N₁ => Quotient.mk (gnetSetoid _)
      (GNet.ofSignTested (rootPlacement_apart _ 0)
        (repComp_mem hMGU (isSignTestedArrow_closed hMGU) (GNet.over N₂) (GNet.over N₁)).2))
    fun _ _ _ _ e₂ e₁ => Quotient.sound (((GNet.ofSignTested_erasedEquivalent _ _).trans
      (erasedEquivalent_repComp hMGU e₂ e₁)).trans (GNet.ofSignTested_erasedEquivalent _ _).symm)

/-- **The identities**: `GNet.ident`, the static identities `netIdentP` up to `~E`
(`netIdentP_eq_netIdentE`). -/
noncomputable def netIdentE (A : Formula) : NetE [A, A.dual] :=
  Quotient.mk (gnetSetoid _) (GNet.ident A)

/-- **The map into `HomE`**: `N ↦ cls N.stars`. -/
noncomputable def netToHom : NetE Γ → HomE hMGU Γ :=
  Quotient.lift (fun N => clsE hMGU ((isSignTestedArrow_closed hMGU).laws.cls (GNet.over N)))
    fun _ _ e => Quotient.sound e

/-- **Its inverse on representatives**: `GNet.ofSignTested`. -/
noncomputable def homToNetRep : Hom hMGU (isSignTestedArrow_closed hMGU) Γ → NetE Γ :=
  Quotient.lift (fun f => Quotient.mk (gnetSetoid Γ)
      (GNet.ofSignTested (rootPlacement_apart Γ 0) f.2.2))
    fun f g e => Quotient.sound (((GNet.ofSignTested_erasedEquivalent _ f.2.2).trans
      (ErasedEquivalent.of_plainSite e)).trans (GNet.ofSignTested_erasedEquivalent _ g.2.2).symm)

/-- **The inverse**, on `~E`-classes. -/
noncomputable def homToNet : HomE hMGU Γ → NetE Γ :=
  Quotient.lift (homToNetRep hMGU) fun a b =>
    Quotient.inductionOn₂ (motive := fun a b => ERel hMGU Γ a b →
      homToNetRep hMGU a = homToNetRep hMGU b) a b fun f g e =>
        Quotient.sound (((GNet.ofSignTested_erasedEquivalent _ f.2.2).trans e).trans
          (GNet.ofSignTested_erasedEquivalent _ g.2.2).symm)

/-- **The representation theorem, transported**: the G-nets up to `~E`, with `GNet.comp` after
naming and `GNet.ident`, and the sign-tested arrows up to `~E` are isomorphic `∗`-polycategories
with units, on the same objects. Composed with `netIsoPE` and `derivIsoS`, it is the stellar reading
of the static isomorphism of the G-derivations (`derivHomIsoS`). -/
noncomputable def gnetIso :
    StarIsoUnits Formula.dual NetE (HomE hMGU) (netActE hMGU) (homActE hMGU) (netCompE hMGU)
      (homCompE hMGU) netIdentE (homIdentE hMGU) where
  toFun := netToHom hMGU
  invFun := homToNet hMGU
  left_inv := fun a => Quotient.inductionOn a fun _ =>
    Quotient.sound (GNet.ofSignTested_erasedEquivalent _ _)
  right_inv := fun b => homE_ind hMGU (fun _ hf =>
    Quotient.sound (GNet.ofSignTested_erasedEquivalent hf.1 hf.2)) b
  map_act := fun σ a => Quotient.inductionOn a fun N =>
    Quotient.sound (GNet.ofSignTested_erasedEquivalent (rootPlacement_apart _ 0)
      (ClosedClass.act_mem hMGU (isSignTestedArrow_closed hMGU) σ (GNet.over N)).2)
  map_comp := fun _ _ _ _ _ b a => Quotient.inductionOn₂ b a fun N₂ N₁ =>
    Quotient.sound (GNet.ofSignTested_erasedEquivalent (rootPlacement_apart _ 0)
      (repComp_mem hMGU (isSignTestedArrow_closed hMGU) (GNet.over N₂) (GNet.over N₁)).2)
  map_ident := fun A => Quotient.sound (GNet.ident_erasedEquivalent A)

/-- **The G-nets up to `~E` satisfy Shulman's Definition 7.2 for `X = {0} × N` with the
identities**, transferred from `erasedArrows_rightStarUnits` along the inverse. -/
theorem gnetArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual NetE (netActE hMGU) (netCompE hMGU) netIdentE where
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

end TranscendentalSyntax.MLL.LocalisedStellar
