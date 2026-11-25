import Probe.PolycategoryTensorRule
import Probe.PolycategoryVarClasses

/-!
# Probe (research only, #58 C3): Theorem A1, the representation theorem (P9 d′, step 14)

Track P. Every result is [Lean]. It uses the characterisation (track D's unconditional
`signTested_iff_varSide_varClasses`, merged from `research/c3-v0-profiles` at 2a1c06f) and closure
under the wired cut. It uses no sequentialisation and no derivation: nothing here mentions `GDeriv`,
nor any sequentialisation theorem.

**A correct G-net on `Θ`** (`GNet`), intrinsically: a constellation with no plain ray (`erased`),
one star per block, such that
- (a) every ray is a site ray of the members' sign at a leaf, at most one at each leaf, and every
  leaf is held: the stars partition the leaves (`VarSide.side`, `VarSide.cover`);
- (b) every payload is a variable (`VarSide.vars`), and (d) every star holds a site
  (`VarSide.holds`);
- (c) in each star, a variable stays on one atom and is positive at most once (`classes`);
- every star has a polar pair (`polar`);
- (e) the star partition is a tree with every union of witness partitions of the duals
  (`VarSide.tree`).

**The static bijection** (`gnet_represents`). For `Θ` apart, the map `N ↦ N.stars`:
- lands in the sign-tested arrows (`GNet.signTested`), by the characterisation;
- is onto them up to `~E` (`GNet.ofSignTested`, `GNet.ofSignTested_sameErased`): the erased form
  of a sign-tested arrow is a G-net;
- is injective up to `~E` by definition. On G-nets, `~E` is `~ps` (`GNet.sameErased_iff`), which
  for site rays with variables is presentation equivalence: block order, ray order and a renaming
  of each block's variables.

**Composition** (`GNet.comp`, `GNet.comp_sameErased`): the fusion of `N₁` and `N₂` along `A` is
the G-net of their wired cut, which is sign-tested by `wiredCut_signTest_general`. Its stars are the
fused blocks (`wiredCut_fusedBlocks`, up to presentation): the trees of blocks joined by the cut's
wires, each with the free rays of its blocks and the variables merged exactly along the cut links.

**Identities** (`GNet.ident`): the G-net of the canonical identity, the η-expanded axioms.

Equalities: `~E` (`SameErased`) for the bijection, composition and identities; presentation
equivalence for the stars of the fusion.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeResidual (erasePlain)

/-! ## Correct G-nets, intrinsically -/

section Nets

/-- **A correct G-net on `Θ`**: a constellation with no plain ray, one star per block, satisfying
the conditions (a)–(e) of `VarSide`, the variable classes (c) and a polar pair in every star. -/
structure GNet (Θ : Placement) where
  /-- The stars: one per block, its rays at the block's leaves. -/
  stars : RawConstellation signature
  /-- No plain ray. -/
  erased : erasePlain stars = stars
  /-- (a), (b), (d), (e): a partition of the leaves into blocks of variables, a tree with the
  witness partitions of the duals. -/
  side : VarSide Θ stars
  /-- (c): each variable on one atom, positive at most once. -/
  classes : VarClasses Θ stars
  /-- A polar pair in every star. -/
  polar : PolarConflict stars

variable {Θ : Placement}

/-- **A G-net is a sign-tested arrow**, by the characterisation. -/
theorem GNet.signTested (hΘ : PlacedApart Θ) (N : GNet Θ) : SignTested Θ N.stars :=
  (ProbeVarClasses.signTested_iff_varSide_varClasses hΘ).mpr
    (by rw [N.erased]; exact ⟨N.side, N.classes, N.polar⟩)

/-- **The G-net of a sign-tested arrow**: its erased form. -/
noncomputable def GNet.ofSignTested (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : SignTested Θ Φ) : GNet Θ :=
  have hc := (ProbeVarClasses.signTested_iff_varSide_varClasses hΘ).mp h
  { stars := erasePlain Φ, erased := keepRays_idem _ Φ, side := hc.1, classes := hc.2.1,
    polar := hc.2.2 }

theorem GNet.ofSignTested_sameErased (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : SignTested Θ Φ) : SameErased (GNet.ofSignTested hΘ h).stars Φ :=
  (sameErased_erasePlain Φ).symm

/-- **On G-nets, `~E` is `~ps`.** -/
theorem GNet.sameErased_iff (N N' : GNet Θ) :
    SameErased N.stars N'.stars ↔ PlainSiteEquivalent N.stars N'.stars := by
  show PlainSiteEquivalent _ _ ↔ _
  rw [N.erased, N'.erased]

/-- **Theorem A1, static**: for `Θ` apart, the G-nets up to `~E` are the sign-tested arrows up to
`~E`. Every G-net is sign-tested, every sign-tested arrow is `~E` a G-net, and two G-nets are equal
up to `~E` exactly when they are up to `~ps`. -/
theorem gnet_represents (hΘ : PlacedApart Θ) :
    (∀ N : GNet Θ, SignTested Θ N.stars) ∧
      (∀ Φ : RawConstellation signature, SignTested Θ Φ → ∃ N : GNet Θ, SameErased N.stars Φ) ∧
        ∀ N N' : GNet Θ, SameErased N.stars N'.stars ↔ PlainSiteEquivalent N.stars N'.stars :=
  ⟨GNet.signTested hΘ, fun _ h => ⟨GNet.ofSignTested hΘ h, GNet.ofSignTested_sameErased hΘ h⟩,
    GNet.sameErased_iff⟩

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
  GNet.ofSignTested hap.tail.tail (wiredCut_signTest_general hMGU hap h₁.1 h₂.1 h₁.2 h₂.2)

/-- **Composition is the wired cut**, up to `~E`. -/
theorem GNet.comp_sameErased (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (N₁ : GNet ((A, w) :: Γ)) (N₂ : GNet ((A.dual, v) :: Δ)) :
    SameErased (GNet.comp hMGU hap N₁ N₂).stars
      (ProbeFrozenCut.wiredCut hMGU A w v N₁.stars N₂.stars) := by
  unfold GNet.comp
  exact GNet.ofSignTested_sameErased _ _

/-- **The identity G-net of `A`**: the canonical identity at the roots, the η-expanded axioms. -/
noncomputable def GNet.ident (A : Formula) : GNet (rootPlacement [A, A.dual] 0) :=
  GNet.ofSignTested (rootPlacement_apart _ 0)
    (signTestedOver_of_definable (etaWires_roots_definable A)).2

theorem GNet.ident_sameErased (A : Formula) :
    SameErased (GNet.ident A).stars (CutWiring.etaWires A (0, []) (1, [])) :=
  GNet.ofSignTested_sameErased _ _

end Composition

end TranscendentalSyntax.MLL.ProbeMultiplicative
