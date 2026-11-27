import Experiments.LocalisedStellar.CompositionAgreement
import Experiments.LocalisedStellar.LinearCut

/-!
# The localised stellar model: composition on the linear G-nets

The linear G-nets up to presentation (`LinNetP`) are a sub-`∗`-polycategory with units of `NetP`
(`linP_rightStarUnits`): five entries, as restrictions of `NetP`'s.
1. **Well-definedness.** Linearity does not depend on the presentation (`linP`, well defined on
   `NetP`).
2. **Closure.** Static composition and relocation keep linearity (`linNet_fuse`, `linNet_act`).
   For composition this is the charge count of `LocalisedStellar.LinearCut` on the static fusion:
   its inputs are the blocks of the operands' cells named at their places in the composite, which
   are G-nets there (`exists_named_gnet`, whose proof uses `hMGU` to name the operands' arrows;
   nothing in the composite executes), and its classes have at most one positive entry by (c) for
   the static fusion, a G-net (`GNet.fuse`).
3. **Identities.** The identity's stars are wires, so linear (`linNet_identity`, through
   `linClasses_of_wireShaped`).
4. **Associativity and units** restrict: `Subtype.val` commutes with the operations, so every law
   of `netP_rightStarUnits` holds on `LinNetP`.
5. **Agreement with execution.** Linearity is also well defined on `NetE` (`linE`), the
   identification `NetP ≅ NetE` maps one to the other (`linE_netPToE`), and C = E restricts
   (`linCompP_eq_netCompE`).

**A limitation, kept.** Closure under static composition is proved with `hMGU` as a premise
(through `exists_named_gnet`), where `netCompP` needs none. So `linNet_fuse`, `linP_netCompP`,
`linCompP` and `linP_rightStarUnits` take `hMGU`, though nothing in the composite executes: the
charge count's lemmas (`entry_sign`, `entry_unique`, `cover_left`, `cover_right`, through
`blocks_nodup`, `mem_unique` and `endPartner_spec`) are stated for G-nets at the composite's place,
and naming the operands' cells there as G-nets goes through `isSignTestedArrow_closed hMGU`. A
static route would restate those lemmas for the moved blocks of the cells, from structural
hypotheses; it is not formalised. Relocation and the identities are static (`linNet_act`,
`linNet_identity`).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.LinearCut`, `LocalisedStellar.GNetStaticComposition`,
`LocalisedStellar.GNetCompositionLaws` and `LocalisedStellar.CompositionAgreement`, through their
definitions and theorems; item 1 [H3]: under `hMGU`, the naming of the operands' arrows
(`exists_named_gnet`) and the executed composite `netCompE`.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/LinearComposition.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for
these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- not ported, as no promoted result uses it: `linP_mk`;
- the imports: `LocalisedStellar.CompositionAgreement` and `LocalisedStellar.LinearCut`, both
  used, where the probe imported its `Probe.LinearCut` alone;
- the header is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open CompositionExecution
open GNetStaticComposition

open Classical

/-! ## Linear block nets -/

section Blocks

/-- **Block-level linearity gives linear classes**: the converse of `blocks_lin`. -/
theorem linClasses_of_blocks {bs : List Block}
    (h : ∀ (k p : Nat) (c : Bool × SequentVertex × Nat), entryAt bs k p = some c →
      ∃ p' c', entryAt bs k p' = some c' ∧ c'.1 = !c.1 ∧ c'.2.2 = c.2.2 ∧
        ∀ q c'', entryAt bs k q = some c'' → c''.2.2 = c.2.2 → q = p ∨ q = p') :
    LinClasses (blockNet bs) := by
  intro k p b ℓ z hr
  rw [blockNet_rayRef] at hr
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨rfl, rfl, ez⟩ := siteRay_inj he
  obtain ⟨p', c', hc', e₁, e₂, hu⟩ := h k p c hc
  refine ⟨p', .address c'.2.1, ?_, fun {q b' ℓ''} hq => ?_⟩
  · rw [blockNet_rayRef, hc']
    show some (siteRay c'.1 (.address c'.2.1) (.var c'.2.2)) = _
    rw [e₁, e₂, ← ez]
  · rw [blockNet_rayRef] at hq
    obtain ⟨c'', hc'', he''⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨-, -, ez''⟩ := siteRay_inj he''
    exact hu q c'' hc'' ((Term.var.inj ez'').trans (Term.var.inj ez).symm)

theorem entryAt_map_move (g : SequentVertex → SequentVertex) (bs : List Block) (k p : Nat) :
    entryAt (bs.map (Block.move g)) k p = (entryAt bs k p).map fun c => (c.1, g c.2.1, c.2.2) := by
  unfold entryAt Block.move
  rw [List.getElem?_map]
  cases bs[k]? with
  | none => rfl
  | some b =>
      simp only [Option.map_some, Option.bind_some]
      rw [List.getElem?_map]

/-- **Moving the addresses keeps linear classes**: linearity sees signs, variables and positions,
not sites. -/
theorem linClasses_blockNet_move {bs : List Block} (g : SequentVertex → SequentVertex)
    (h : LinClasses (blockNet bs)) : LinClasses (blockNet (bs.map (Block.move g))) := by
  refine linClasses_of_blocks fun k p c hc => ?_
  rw [entryAt_map_move] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨p', c', hc', e₁, e₂, hu⟩ := blocks_lin h hc₀
  refine ⟨p', (c'.1, g c'.2.1, c'.2.2), by rw [entryAt_map_move, hc']; rfl, e₁, e₂,
    fun q c'' hq hz => ?_⟩
  rw [entryAt_map_move] at hq
  obtain ⟨c₁, hc₁, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact hu q c₁ hc₁ hz

/-- **A wire-shaped constellation has linear classes**: each star is two rays of opposite signs
with one variable. -/
theorem linClasses_of_wireShaped {Φ : RawConstellation signature} (h : WireShaped Φ) :
    LinClasses Φ := by
  intro k p b ℓ z hr
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hr)
  obtain ⟨b₀, ℓ₀, ℓ₁, x, rfl⟩ := h k s hs
  have h₀ : Φ.rayRef k 0 = some (siteRay b₀ ℓ₀ (.var x)) := rayRef_binary_zero hs
  have h₁ : Φ.rayRef k 1 = some (siteRay (!b₀) ℓ₁ (.var x)) := rayRef_binary_one hs
  have uniq : ∀ {q : Nat} {y : Term signature}, Φ.rayRef k q = some y → q = 0 ∨ q = 1 :=
    fun hq => (rayRef_binary hs hq).elim (fun h => .inl h.1) (fun h => .inr h.1)
  rcases rayRef_binary hs hr with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · obtain ⟨rfl, rfl, ez⟩ := siteRay_inj e
    obtain rfl := Term.var.inj ez
    exact ⟨1, ℓ₁, h₁, fun hq => (uniq hq).elim .inl .inr⟩
  · obtain ⟨rfl, rfl, ez⟩ := siteRay_inj e
    obtain rfl := Term.var.inj ez
    refine ⟨0, ℓ₀, by rw [Bool.not_not]; exact h₀, fun hq => (uniq hq).elim .inr .inl⟩

end Blocks

/-! ## Entries 1–3: well-definedness, closure, identities -/

section NetP

/-- **Entry 1: linearity on `NetP`**, well defined since it does not see the presentation. -/
def linP {Γ : List Formula} (x : NetP Γ) : Prop :=
  Quotient.liftOn x (fun N => LinNet N) fun _ _ h =>
    propext ⟨fun hl => linNet_of_presentationEquivalent hl h,
      fun hl => linNet_of_presentationEquivalent hl (presentationEquivalent_symm h)⟩

/-- **The linear G-nets up to presentation.** -/
def LinNetP (Γ : List Formula) : Type := {x : NetP Γ // linP x}

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **Entry 2, static composition**: the static fusion of two linear G-nets is linear. The charge
count of `LocalisedStellar.LinearCut` applies to the named blocks of the operands' cells (G-nets
at the composite's place, by `exists_named_gnet`), and the at-most-one-positive premise is (c) for
the static fusion, `GNet.fuse hC N₂ N₁`. -/
theorem linNet_fuse (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0)} {N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)}
    (h₂ : LinNet N₂) (h₁ : LinNet N₁) : LinNet (GNet.fuse hC N₂ N₁) := by
  obtain ⟨L₁, e₁⟩ := exists_named_gnet hMGU N₁ (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
  obtain ⟨L₂, e₂⟩ := exists_named_gnet hMGU N₂ (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
  have hap := repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂
  have hc₁ : LinClasses (blockNet (N₁.cells.map toBlock)) :=
    LinClasses.of_presentationEquivalent h₁ (cells_presents N₁)
  have hc₂ : LinClasses (blockNet (N₂.cells.map toBlock)) :=
    LinClasses.of_presentationEquivalent h₂ (cells_presents N₂)
  have hl : LinClasses (blockNet
      ((N₁.cells.map toBlock).map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
        (N₂.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))) :=
    linClasses_blockNet_append (linClasses_blockNet_move _ hc₁) (linClasses_blockNet_move _ hc₂)
  have hvc : VariableClasses _ (GNet.fuse hC N₂ N₁).stars := (GNet.fuse hC N₂ N₁).classes
  have hpos : ∀ {k p p' : Nat} {c c' : Bool × SequentVertex × Nat},
      entryAt (GNet.fuseBlocks N₂ N₁) k p = some c →
        entryAt (GNet.fuseBlocks N₂ N₁) k p' = some c' → c.1 = true → c'.1 = true →
          c.2.2 = c'.2.2 → p = p' := by
    intro k p p' c c' hc hc' h1 h1' hz
    have hr : (GNet.fuse hC N₂ N₁).stars.rayRef k p =
        some (siteRay c.1 (.address c.2.1) (.var c.2.2)) := by
      rw [GNet.fuse_stars, blockNet_rayRef, hc]
      rfl
    have hr' : (GNet.fuse hC N₂ N₁).stars.rayRef k p' =
        some (siteRay c'.1 (.address c'.2.1) (.var c.2.2)) := by
      rw [GNet.fuse_stars, blockNet_rayRef, hc', hz]
      rfl
    exact (hvc hr hr').2 h1 h1'
  show LinClasses (blockNet (GNet.fuseBlocks N₂ N₁))
  exact linClasses_blockNet_of_balanced
    (fun _ hi n => fusion_count_balanced hap e₁ e₂ hl (isFusion_fuseBlocks _ _) hi n) hpos

/-- **Entry 2, relocation**: relocating a linear G-net along a list isomorphism keeps it linear. -/
theorem linNet_act (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    {N : GNet (rootPlacement Γ 0)} (h : LinNet N) : LinNet (GNet.act hA σ N) := by
  show LinClasses (blockNet ((N.cells.map toBlock).map (Block.move (permAddr σ.pos))))
  exact linClasses_blockNet_move _ (LinClasses.of_presentationEquivalent h (cells_presents N))

/-- **Entry 3: the identity G-net is linear**: its stars are the canonical identity's wires. -/
theorem linNet_identity (A : Formula) :
    LinNet (GDeriv.gnetStatic (identDeriv A) (identDeriv_cutFree A)) := by
  show LinClasses (identDeriv A).net
  rw [net_identDeriv]
  exact linClasses_of_wireShaped (etaWires_roots_definable A).wires

include hMGU in
theorem linP_netCompP (hC : FuseClosed) (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {x₂ : NetP (Ψ₁ ++ A.dual :: Ψ₂)} {x₁ : NetP (Δ₁ ++ A :: Δ₂)} (h₂ : linP x₂) (h₁ : linP x₁) :
    linP (netCompP hC A x₂ x₁) := by
  induction x₂ using NetP.ind with | h N₂ => ?_
  induction x₁ using NetP.ind with | h N₁ => ?_
  exact linNet_fuse hMGU hC h₂ h₁

theorem linP_netActP (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ') {x : NetP Γ}
    (h : linP x) : linP (netActP hA σ x) := by
  induction x using NetP.ind with | h N => ?_
  exact linNet_act hA σ h

theorem linP_netIdentP (A : Formula) : linP (netIdentP A) :=
  linNet_identity A

include hMGU in
/-- **Composition on the linear G-nets**, the restriction of `netCompP`. -/
noncomputable def linCompP (hC : FuseClosed) (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : LinNetP (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : LinNetP (Δ₁ ++ A :: Δ₂)) :
    LinNetP (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  ⟨netCompP hC A x₂.1 x₁.1, linP_netCompP hMGU hC A x₂.2 x₁.2⟩

/-- **Relocation on the linear G-nets**, the restriction of `netActP`. -/
noncomputable def linActP (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (x : LinNetP Γ) : LinNetP Γ' :=
  ⟨netActP hA σ x.1, linP_netActP hA σ x.2⟩

/-- **The identities of the linear G-nets**, those of `NetP`. -/
def linIdentP (A : Formula) : LinNetP [A, A.dual] :=
  ⟨netIdentP A, linP_netIdentP A⟩

include hMGU in
/-- **Entry 4: associativity and units restrict.** The linear G-nets up to presentation, with
the restricted operations, satisfy Shulman's Definition 7.2 with units, every law by the law of
`NetP` (`netP_rightStarUnits`) and `Subtype.ext`. -/
theorem linP_rightStarUnits (hC : FuseClosed) (hA : ActClosed) :
    RightStarPolycategoryUnits Formula.dual LinNetP (linActP hA) (linCompP hMGU hC) linIdentP := by
  have P := netP_rightStarUnits hC hA
  exact {
    dual_dual := Formula.dual_dual
    act_refl := fun f => Subtype.ext (P.act_refl f.1)
    act_trans := fun σ τ f => Subtype.ext (P.act_trans σ τ f.1)
    composites := fun A _ _ _ _ g f => Subtype.ext (P.composites A g.1 f.1)
    assoc_after := fun A B _ _ _ _ _ _ _ f g h => Subtype.ext (P.assoc_after A B f.1 g.1 h.1)
    assoc_before := fun A B _ _ _ _ _ _ _ f g h => Subtype.ext (P.assoc_before A B f.1 g.1 h.1)
    parallel_out_ba := fun A B _ _ _ _ _ _ _ f g h =>
      Subtype.ext (P.parallel_out_ba A B f.1 g.1 h.1)
    parallel_out_ab := fun A B _ _ _ _ _ _ _ f g h =>
      Subtype.ext (P.parallel_out_ab A B f.1 g.1 h.1)
    parallel_in_ab := fun A B _ _ _ _ _ _ _ f g h =>
      Subtype.ext (P.parallel_in_ab A B f.1 g.1 h.1)
    parallel_in_ba := fun A B _ _ _ _ _ _ _ f g h =>
      Subtype.ext (P.parallel_in_ba A B f.1 g.1 h.1)
    equivariance := fun A _ _ _ _ _ _ _ _ σ ρ hσ hρ f g =>
      Subtype.ext (P.equivariance A σ ρ hσ hρ f.1 g.1)
    unit_left := fun A _ _ f => Subtype.ext (P.unit_left A f.1)
    unit_right := fun A _ _ f => Subtype.ext (P.unit_right A f.1) }

end NetP

/-! ## Entry 5: agreement with execution -/

section NetE

/-- **Linearity on `NetE`**, well defined since `~E` keeps the erased form's classes. -/
def linE {Γ : List Formula} (x : NetE Γ) : Prop :=
  Quotient.liftOn x (fun N => LinNet N) fun N N' h => propext
    ⟨fun hl => by
      have hl' : LinClasses (erasePlain N.stars) := by rw [N.erased]; exact hl
      have h' : LinClasses (erasePlain N'.stars) := @LinClasses.of_erasedEquivalent _ _ hl' h
      rw [N'.erased] at h'
      exact @h',
     fun hl => by
      have hl' : LinClasses (erasePlain N'.stars) := by rw [N'.erased]; exact hl
      have h' : LinClasses (erasePlain N.stars) :=
        @LinClasses.of_erasedEquivalent _ _ hl' h.symm
      rw [N.erased] at h'
      exact @h'⟩

/-- **The identification `NetP ≅ NetE` maps linearity to linearity.** -/
theorem linE_netPToE {Γ : List Formula} (x : NetP Γ) : linE (netPToE x) ↔ linP x := by
  induction x using NetP.ind with | h N => exact Iff.rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Entry 5: C = E restricts to the linear sector**: through the identification, the static
composite of two linear G-nets is their executed composite, and it is linear in `NetE`. -/
theorem linCompP_eq_netCompE (hC : FuseClosed) (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : LinNetP (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : LinNetP (Δ₁ ++ A :: Δ₂)) :
    netPToE (linCompP hMGU hC A x₂ x₁).1 = netCompE hMGU A (netPToE x₂.1) (netPToE x₁.1) ∧
      linE (netCompE hMGU A (netPToE x₂.1) (netPToE x₁.1)) := by
  have e := netCompP_eq_netCompE hMGU hC A x₂.1 x₁.1
  refine ⟨e, ?_⟩
  rw [← e, linE_netPToE]
  exact (linCompP hMGU hC A x₂ x₁).2

end NetE

end TranscendentalSyntax.MLL.LocalisedStellar
