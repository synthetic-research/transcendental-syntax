import Experiments.LocalisedStellar.VariableMembers

/-!
# The localised stellar model: correct G-nets, and the representation theorem

**A correct G-net on `Θ`** (`GNet`), defined statically: a constellation with no plain ray
(`GNet.erased`), one star per block, such that
- (a) every ray is a site ray of the members' sign at a leaf, at most one at each leaf, and every
  leaf is held: the stars partition the leaves (`VariableSide.side`, `VariableSide.cover`);
- (b) every payload is a variable (`VariableSide.vars`), and (d) every star holds a site
  (`VariableSide.holds`);
- (c) in each star, a variable stays on one atom and is positive at most once (`GNet.classes`);
- every star has a polar pair (`GNet.polar`);
- (e) the star partition is a tree with every union of witness partitions of the duals
  (`VariableSide.tree`).

These are conditions on a constellation and a placement: no execution, no derivation and no test.
**On G-nets, `~E` is `~ps`** (`GNet.erasedEquivalent_iff`), which for site rays with variables is
presentation equivalence: the order of the blocks, the order of the rays, and a renaming of each
block's variables.

**Stellar interpretation: the representation theorem** (A1 in #58; `gnet_represents`). For `Θ`
apart, the map `N ↦ N.stars`
- lands in the sign-tested arrows (`GNet.signTested`), by the characterisation
  `signTested_iff_variableSide_variableClasses`;
- is onto them up to `~E` (`GNet.ofSignTested`, `GNet.ofSignTested_erasedEquivalent`): the erased
  form of a sign-tested arrow is a G-net;
- is injective up to `~E` by definition.

It uses no derivation and no sequentialisation.

**Composition and identities.** `GNet.comp` is the G-net of the wired cut of two G-nets, which is
sign-tested by `signTested_wiredCut`; it is the wired cut up to `~E` (`GNet.comp_erasedEquivalent`).
The composition executes the cut. What the stars of the composite are, relationally, is in
`LocalisedStellar.GNetFusion`. `GNet.ident` is the G-net of the canonical identity, the η-expanded
axioms, up to `~E` (`GNet.ident_erasedEquivalent`).

`hMGU` is an argument only where the cut executes: `GNet.comp` and `GNet.comp_erasedEquivalent`. It
is the first explicit argument.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. G-nets are not in the sources: their conditions
are the model's (`VariableSide`, `VariableClasses`, `PolarConflict`).

**The proof** (#58 issuecomment-7163095869). The characterisation of the sign-tested members by
their variables (`LocalisedStellar.VariableMembers`), and the closure of the sign-tested members
under the wired cut (`LocalisedStellar.SignTestedCut`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.VariableMembers`, `LocalisedStellar.SignTestedCut`,
`LocalisedStellar.ErasureCongruence` and `LocalisedStellar.GradedStarPolycategory`, through their
theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryRepresentation.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5,
unchanged but for these:
- the names: `SameErased` is `ErasedEquivalent` (so `GNet.ofSignTested_sameErased`,
  `GNet.sameErased_iff`, `GNet.comp_sameErased` and `GNet.ident_sameErased` are
  `GNet.ofSignTested_erasedEquivalent`, `GNet.erasedEquivalent_iff`, `GNet.comp_erasedEquivalent`
  and `GNet.ident_erasedEquivalent`), `VarSide` and `VarClasses` are `VariableSide` and
  `VariableClasses`, and the probes' names of `main`'s lemmas are `main`'s
  (`signTested_iff_variableSide_variableClasses`, `signTested_wiredCut`,
  `isSignTestedArrow_of_definable`);
- `gnet_represents`' docstring no longer names the research notes' theorem; two lines are
  rewrapped.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The equalities
are `~E` for the representation, the composition and the identities, and `~ps` on G-nets. The
composition of G-nets defined without execution, static fusion, is in
`LocalisedStellar.GNetStaticComposition` (promotion package 8, PR 8E); the static fusion of the
blocks of two G-nets presents the stars of `GNet.comp`, at any apart placement
(`CompositionExecution.fuseBlocks_presents_comp`, PR 8H).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Correct G-nets, intrinsically -/

section Nets

/-- **A correct G-net on `Θ`**: a constellation with no plain ray, one star per block, satisfying
the conditions (a)–(e) of `VariableSide`, the variable classes (c) and a polar pair in every
star. -/
structure GNet (Θ : Placement) where
  /-- The stars: one per block, its rays at the block's leaves. -/
  stars : RawConstellation signature
  /-- No plain ray. -/
  erased : erasePlain stars = stars
  /-- (a), (b), (d), (e): a partition of the leaves into blocks of variables, a tree with the
  witness partitions of the duals. -/
  side : VariableSide Θ stars
  /-- (c): each variable on one atom, positive at most once. -/
  classes : VariableClasses Θ stars
  /-- A polar pair in every star. -/
  polar : PolarConflict stars

variable {Θ : Placement}

/-- **A G-net is a sign-tested arrow**, by the characterisation. -/
theorem GNet.signTested (hΘ : PlacedApart Θ) (N : GNet Θ) : SignTested Θ N.stars :=
  (signTested_iff_variableSide_variableClasses hΘ).mpr
    (by rw [N.erased]; exact ⟨N.side, N.classes, N.polar⟩)

/-- **The G-net of a sign-tested arrow**: its erased form. -/
noncomputable def GNet.ofSignTested (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : SignTested Θ Φ) : GNet Θ :=
  have hc := (signTested_iff_variableSide_variableClasses hΘ).mp h
  { stars := erasePlain Φ, erased := keepRays_idem _ Φ, side := hc.1, classes := hc.2.1,
    polar := hc.2.2 }

theorem GNet.ofSignTested_erasedEquivalent (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : SignTested Θ Φ) : ErasedEquivalent (GNet.ofSignTested hΘ h).stars Φ :=
  (erasedEquivalent_erasePlain Φ).symm

/-- **On G-nets, `~E` is `~ps`.** -/
theorem GNet.erasedEquivalent_iff (N N' : GNet Θ) :
    ErasedEquivalent N.stars N'.stars ↔ PlainSiteEquivalent N.stars N'.stars := by
  show PlainSiteEquivalent _ _ ↔ _
  rw [N.erased, N'.erased]

/-- **The representation theorem, statically**: for `Θ` apart, the G-nets up to `~E` are the
sign-tested arrows up to `~E`. Every G-net is sign-tested, every sign-tested arrow is `~E` a G-net,
and two G-nets are equal up to `~E` exactly when they are up to `~ps`. -/
theorem gnet_represents (hΘ : PlacedApart Θ) :
    (∀ N : GNet Θ, SignTested Θ N.stars) ∧
      (∀ Φ : RawConstellation signature, SignTested Θ Φ →
        ∃ N : GNet Θ, ErasedEquivalent N.stars Φ) ∧
        ∀ N N' : GNet Θ, ErasedEquivalent N.stars N'.stars ↔ PlainSiteEquivalent N.stars N'.stars :=
  ⟨GNet.signTested hΘ, fun _ h => ⟨GNet.ofSignTested hΘ h, GNet.ofSignTested_erasedEquivalent hΘ h⟩,
    GNet.erasedEquivalent_iff⟩

end Nets

/-! ## Composition and identities -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}

/-- **The fusion of two G-nets along `A`**: the G-net of their wired cut. -/
noncomputable def GNet.comp (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (N₁ : GNet ((A, w) :: Γ)) (N₂ : GNet ((A.dual, v) :: Δ)) : GNet (Γ ++ Δ) :=
  have h₁ := N₁.signTested (placedApart_cutLeft hap)
  have h₂ := N₂.signTested (placedApart_cutRight hap)
  GNet.ofSignTested hap.tail.tail (signTested_wiredCut hMGU hap h₁.1 h₂.1 h₁.2 h₂.2)

/-- **Composition is the wired cut**, up to `~E`. -/
theorem GNet.comp_erasedEquivalent (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (N₁ : GNet ((A, w) :: Γ)) (N₂ : GNet ((A.dual, v) :: Δ)) :
    ErasedEquivalent (GNet.comp hMGU hap N₁ N₂).stars
      (wiredCut hMGU A w v N₁.stars N₂.stars) := by
  unfold GNet.comp
  exact GNet.ofSignTested_erasedEquivalent _ _

/-- **The identity G-net of `A`**: the canonical identity at the roots, the η-expanded axioms. -/
noncomputable def GNet.ident (A : Formula) : GNet (rootPlacement [A, A.dual] 0) :=
  GNet.ofSignTested (rootPlacement_apart _ 0)
    (isSignTestedArrow_of_definable (etaWires_roots_definable A)).2

theorem GNet.ident_erasedEquivalent (A : Formula) :
    ErasedEquivalent (GNet.ident A).stars (etaWires A (0, []) (1, [])) :=
  GNet.ofSignTested_erasedEquivalent _ _

end Composition

end TranscendentalSyntax.MLL.LocalisedStellar
