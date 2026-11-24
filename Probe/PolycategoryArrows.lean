import Probe.MultiplicativeCut
import Probe.AdmissibleCuts

/-!
# Probe (research only, #58 C3): arrows, and the laws of the cut in arbitrary contexts (P2)

Track P, stage P2. An **arrow** over an apart placement `Θ` (`IsArrow`) is a member of `placed Θ`.
Its *entries* are the formulas of `Θ`, at their addresses. It is an **admissible arrow**
(`IsAdmissibleArrow`) when it is admissible at each of its entries. Arrows are compared by
`PlainSiteEquivalent`. They are composed by the wired cut: `f`, over `(A, w), Γ`, and `g`, over
`(A^⊥, v), Δ`, have the composite `wiredCut A w v f g`, over `Γ, Δ`. All the addresses are apart.
With two entries these are the morphisms and the admissible morphisms
(`isMorphism_iff_isArrow`, `isAdmissible_iff_isAdmissibleArrow`).

The names of the laws are those of Curien and Obradović (arXiv 1602.07502, Definition 1 and
Lemma 1), whose cyclic operads have one colour and no negation. Here the colours are the formulas,
and an entry of colour `A` is composed with an entry of colour `A^⊥`.

**The laws for all arrows**, with any contexts, and the equality that each has:
- arrows and admissible arrows respect the equality (`IsArrow.congr`, `IsAdmissibleArrow.congr`),
  and so do composition (track A's `comp_congr`, with no hypothesis) and relocation;
- exchange (`IsArrow.perm`): the same constellation is an arrow over any permutation of the
  placement. The composite does not see the contexts at all;
- relocation is functorial, with **equality of constellations**: a relocation that keeps the entries
  keeps the arrow (`IsArrow.relocate_self`), two in a row are one (`IsArrow.relocate_relocate`), and
  the result depends on the new entries only (`IsArrow.relocate_congr`);
- closure (`IsArrow.comp`);
- (A1), sequential associativity (`comp_sequential`, track A's `wiredCut_assoc`), **up to
  presentation**;
- (CO), commutativity (`comp_comm`, track A's `wiredCut_swap`), **up to presentation**;
- (A2), parallel associativity (`comp_parallel`), **up to presentation**, from (A1) and (CO) as in
  Lemma 1;
- (EQ), equivariance (`comp_equivariant`), **up to `PlainSiteEquivalent`**: the relocations of `f`
  and of `g` may differ, and any relocation of the composite that moves the entries that are not cut
  as they do will do. A relocation of the cut addresses moves the sites of what is frozen there, so
  nothing stronger is stated. Independence of the cut addresses (`comp_independent`) is the case in
  which the entries that are not cut are kept.

**Admissibility of a composite** (`admissibleAt_wiredCut_left`, `admissibleAt_wiredCut_right`): at
an entry that is not cut the composite is admissible exactly when the arrow that has the entry is.
So the composite is an admissible arrow exactly when the two arrows are admissible at the entries
that are not cut (`isAdmissibleArrow_comp_iff`). Nothing is asked of the cut entries.

**The canonical identities.** That of `A`, with `A^⊥` at `x` and `A` at `y`, is `etaWires A^⊥ x y`,
an admissible arrow (`etaWires_isAdmissibleArrow`).
- (U1) and (U2) (`comp_identity`, `identity_comp`), **up to presentation**: an arrow over
  `(A, w), Γ` that is admissible **at the entry `(A, w)`**, cut there with the canonical identity of
  `A`, is the arrow with that entry relocated. Nothing is asked at the other entries. The converse
  holds (`comp_identity_iff`): the law holds for an arrow, up to `PlainSiteEquivalent`, if and only
  if it is admissible at that entry. So (U1) fails for arrows in general, and holds for the
  admissible ones;
- (U3) (`relocate_identity`), **equality of constellations**;
- `id_{x,y} = id_{y,x}`, with the dual colour (`etaWires_dual`), **equality of constellations**.

`hMGU` appears where a composite does. **Not claimed:** that an admissible arrow comes from a
derivation. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL
without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.CutWiring (etaWires wires etaWires_eq_ofPairs relocate_etaWires
  placed_etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves frozenCut_relocate_sites
  relocate_cutWires located_frozenCut relocate_fixed)
open ProbeFrozenCut (placed_perm placedApart_perm placedApart_of_snd_sublist IsMorphism IsAdmissible
  AdmissibleAt HasSiteRay admissibleAt_iff_leafSign admissibleAt_relocate admissibleAt_plainSite
  admissibleAt_etaWires_left admissibleAt_etaWires_right hasSiteRay_wiredCut_left
  hasSiteRay_wiredCut_right wiredCut wiredCut_mem wiredCut_assoc wiredCut_swap wiring placed_wiring
  exists_moves relocate_eq_of_moves relocate_congr_of_moves wiredCut_congr_equivalent)

/-! ## Arrows over a placement -/

section Arrows

variable {Θ Θ' Θ₁ : Placement} {Φ Φ' : RawConstellation signature} {ρ σ τ : SiteRelocation}

/-- **An arrow over an apart placement**: a member of its interpretation. The entries of the arrow
are the formulas of the placement, at their addresses. -/
structure IsArrow (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  apart : PlacedApart Θ
  mem : placed Θ Φ

/-- **An admissible arrow**: an arrow that is admissible at each of its entries. -/
structure IsAdmissibleArrow (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  arrow : IsArrow Θ Φ
  admissible : ∀ c ∈ Θ, AdmissibleAt c.1 c.2 Φ

/-- **A morphism is an arrow over two entries.** -/
theorem isMorphism_iff_isArrow {A B : Formula} {a b : SequentVertex} :
    IsMorphism A B a b Φ ↔ IsArrow [(A.dual, a), (B, b)] Φ :=
  ⟨fun h => ⟨h.apart, h.mem⟩, fun h => ⟨h.apart, h.mem⟩⟩

/-- **An admissible morphism is an admissible arrow over two entries.** -/
theorem isAdmissible_iff_isAdmissibleArrow {A B : Formula} {a b : SequentVertex} :
    IsAdmissible A B a b Φ ↔ IsAdmissibleArrow [(A.dual, a), (B, b)] Φ := by
  constructor
  · intro h
    refine ⟨isMorphism_iff_isArrow.mp h.morphism, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.input
    · rw [List.mem_singleton.mp hc]
      exact h.output
  · intro h
    exact ⟨isMorphism_iff_isArrow.mpr h.arrow, h.admissible _ List.mem_cons_self,
      h.admissible _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-! ### Equality, exchange and relocation -/

/-- **Being an arrow respects the equality.** -/
theorem IsArrow.congr (h : PlainSiteEquivalent Φ Φ') : IsArrow Θ Φ ↔ IsArrow Θ Φ' :=
  ⟨fun hf => ⟨hf.apart, h.placed_iff.mp hf.mem⟩, fun hf => ⟨hf.apart, h.placed_iff.mpr hf.mem⟩⟩

/-- **And so does being an admissible one.** -/
theorem IsAdmissibleArrow.congr (h : PlainSiteEquivalent Φ Φ') :
    IsAdmissibleArrow Θ Φ ↔ IsAdmissibleArrow Θ Φ' :=
  ⟨fun hf => ⟨(IsArrow.congr h).mp hf.arrow, fun c hc =>
      (admissibleAt_plainSite h).mp (hf.admissible c hc)⟩,
    fun hf => ⟨(IsArrow.congr h).mpr hf.arrow, fun c hc =>
      (admissibleAt_plainSite h).mpr (hf.admissible c hc)⟩⟩

/-- **Exchange**: an arrow does not see the order of its entries. -/
theorem IsArrow.perm (p : Θ.Perm Θ') (h : IsArrow Θ Φ) : IsArrow Θ' Φ :=
  ⟨placedApart_perm p h.apart, placed_perm p h.mem⟩

theorem IsAdmissibleArrow.perm (p : Θ.Perm Θ') (h : IsAdmissibleArrow Θ Φ) :
    IsAdmissibleArrow Θ' Φ :=
  ⟨h.arrow.perm p, fun c hc => h.admissible c (p.mem_iff.mpr hc)⟩

/-- **A relocation that moves the entries moves the arrows.** -/
theorem IsArrow.relocate (h : Moves ρ Θ Θ') (hf : IsArrow Θ Φ) : IsArrow Θ' (ρ.relocate Φ) :=
  ⟨h.placedApart hf.apart, h.placed_iff.mpr hf.mem⟩

/-- **Each entry of a moved placement comes from one of the same formula.** -/
theorem exists_entry_of_moves (h : Moves ρ Θ Θ') :
    ∀ c ∈ Θ', ∃ v, (c.1, v) ∈ Θ ∧ ρ.MovesBelow v c.2 := by
  induction h with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | cons C hw _ ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_, List.mem_cons_self, hw⟩
      · obtain ⟨v, hv, hm⟩ := ih c hc
        exact ⟨v, List.mem_cons_of_mem _ hv, hm⟩

/-- **And the admissible ones.** -/
theorem IsAdmissibleArrow.relocate (h : Moves ρ Θ Θ') (hf : IsAdmissibleArrow Θ Φ) :
    IsAdmissibleArrow Θ' (ρ.relocate Φ) := by
  refine ⟨hf.arrow.relocate h, fun c hc => ?_⟩
  obtain ⟨v, hv, hm⟩ := exists_entry_of_moves h c hc
  exact (admissibleAt_relocate hf.arrow.mem.1.2 hm).mpr (hf.admissible _ hv)

/-- **Identity**: a relocation that keeps the entries keeps the arrow, on the nose. -/
theorem IsArrow.relocate_self (h : Moves ρ Θ Θ) (hf : IsArrow Θ Φ) : ρ.relocate Φ = Φ :=
  relocate_fixed hf.mem.1.2 h.map_fixed

/-- **Composition**: two relocations, one after the other, are any one that moves the entries as
they do, on the nose. -/
theorem IsArrow.relocate_relocate (h : Moves ρ Θ Θ₁) (h₁ : Moves σ Θ₁ Θ') (h' : Moves τ Θ Θ')
    (hf : IsArrow Θ Φ) : σ.relocate (ρ.relocate Φ) = τ.relocate Φ :=
  relocate_eq_of_moves h h₁ h' hf.mem.1.2

/-- **Independence**: the relocated arrow depends on the new entries only, on the nose. -/
theorem IsArrow.relocate_congr (h : Moves ρ Θ Θ') (h' : Moves σ Θ Θ') (hf : IsArrow Θ Φ) :
    ρ.relocate Φ = σ.relocate Φ :=
  relocate_congr_of_moves h h' hf.mem.1.2

/-- **A moved placement has the same formulas.** -/
theorem map_fst_of_moves (h : Moves ρ Θ Θ') : Θ.map Prod.fst = Θ'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons C _ _ ih => simp only [List.map_cons, ih]

/-- **A relocation that moves an append moves its two parts.** -/
theorem moves_append_inv : ∀ {Γ Γ' Δ Δ' : Placement}, Moves ρ (Γ ++ Δ) (Γ' ++ Δ') →
    Γ.map Prod.fst = Γ'.map Prod.fst → Moves ρ Γ Γ' ∧ Moves ρ Δ Δ'
  | [], [], _, _, h, _ => ⟨.nil, h⟩
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | (C, w) :: Γ, (C', w') :: Γ', Δ, Δ', h, hl => by
      cases h with
      | cons _ hw t =>
          obtain ⟨h₁, h₂⟩ := moves_append_inv t (by
            simp only [List.map_cons, List.cons.injEq] at hl
            exact hl.2)
          exact ⟨.cons C hw h₁, h₂⟩

end Arrows

/-! ## Composition -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {w w₁ v v₁ u z : SequentVertex} {Γ Γ' Δ Δ' Λ : Placement}
  {f f' g g' h : RawConstellation signature} {ρ σ σ₁ σ₂ : SiteRelocation}

/-- **Composition of arrows**: for an arrow `f` over `(A, w), Γ` and an arrow `g` over
`(A^⊥, v), Δ`, all addresses apart, the wired cut is an arrow over `Γ, Δ`. -/
theorem IsArrow.comp (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    IsArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) :=
  ⟨hap.tail.tail, wiredCut_mem hMGU hap hf.mem hg.mem⟩

/-! ### Admissibility of the composite, entry by entry -/

/-- **At an entry of `f` that is not cut**, the composite is admissible exactly when `f` is. -/
theorem admissibleAt_wiredCut_left (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    {c : Formula × SequentVertex} (hc : c ∈ Γ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU A w v f g) ↔ AdmissibleAt c.1 c.2 f := by
  have key : ∀ ℓ, formulaSites c.1 c.2 ℓ → ∀ s,
      HasSiteRay (wiredCut hMGU A w v f g) s ℓ ↔ HasSiteRay f s ℓ := fun ℓ hℓ s =>
    hasSiteRay_wiredCut_left hMGU hap hf hg ⟨c, hc, hℓ⟩
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact ⟨fun h ℓ hℓ s => (key ℓ hℓ s).symm.trans (h ℓ hℓ s),
    fun h ℓ hℓ s => (key ℓ hℓ s).trans (h ℓ hℓ s)⟩

/-- **At an entry of `g` that is not cut**, the composite is admissible exactly when `g` is. -/
theorem admissibleAt_wiredCut_right (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    {c : Formula × SequentVertex} (hc : c ∈ Δ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU A w v f g) ↔ AdmissibleAt c.1 c.2 g := by
  have key : ∀ ℓ, formulaSites c.1 c.2 ℓ → ∀ s,
      HasSiteRay (wiredCut hMGU A w v f g) s ℓ ↔ HasSiteRay g s ℓ := fun ℓ hℓ s =>
    hasSiteRay_wiredCut_right hMGU hap hf hg ⟨c, hc, hℓ⟩
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact ⟨fun h ℓ hℓ s => (key ℓ hℓ s).symm.trans (h ℓ hℓ s),
    fun h ℓ hℓ s => (key ℓ hℓ s).trans (h ℓ hℓ s)⟩

/-- **The composite is an admissible arrow exactly when the two arrows are admissible at the entries
that are not cut.** Nothing is asked of the cut entries. -/
theorem isAdmissibleArrow_comp_iff (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    IsAdmissibleArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) ↔
      (∀ c ∈ Γ, AdmissibleAt c.1 c.2 f) ∧ ∀ c ∈ Δ, AdmissibleAt c.1 c.2 g := by
  constructor
  · intro h
    exact ⟨fun c hc => (admissibleAt_wiredCut_left hMGU hap hf.mem hg.mem hc).mp
        (h.admissible c (List.mem_append_left _ hc)),
      fun c hc => (admissibleAt_wiredCut_right hMGU hap hf.mem hg.mem hc).mp
        (h.admissible c (List.mem_append_right _ hc))⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨hf.comp hMGU hap hg, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (admissibleAt_wiredCut_left hMGU hap hf.mem hg.mem hc).mpr (h₁ c hc)
    · exact (admissibleAt_wiredCut_right hMGU hap hf.mem hg.mem hc).mpr (h₂ c hc)

/-- **Admissible arrows compose.** -/
theorem IsAdmissibleArrow.comp (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsAdmissibleArrow ((A, w) :: Γ) f) (hg : IsAdmissibleArrow ((A.dual, v) :: Δ) g) :
    IsAdmissibleArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) :=
  (isAdmissibleArrow_comp_iff hMGU hap hf.arrow hg.arrow).mpr
    ⟨fun c hc => hf.admissible c (List.mem_cons_of_mem _ hc),
      fun c hc => hg.admissible c (List.mem_cons_of_mem _ hc)⟩

/-! ### Associativity and symmetry -/

/-- **(A1), sequential associativity**, up to presentation: `f` is cut with `g` along `A`, and `g`
with `h` along `B`. Track A's `wiredCut_assoc`. -/
theorem comp_sequential
    (hap : PlacedApart ((A, w) :: (A, v) :: (B, u) :: (B, z) :: (Γ ++ (Δ ++ Λ))))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: (B, u) :: Δ) g)
    (hh : IsArrow ((B.dual, z) :: Λ) h) :
    (wiredCut hMGU B u z (wiredCut hMGU A w v f g) h).PresentationEquivalent
      (wiredCut hMGU A w v f (wiredCut hMGU B u z g h)) :=
  wiredCut_assoc hMGU hap hf.mem hg.mem hh.mem

/-- **(CO), commutativity**, up to presentation. Track A's `wiredCut_swap`. -/
theorem comp_comm (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    (wiredCut hMGU A w v f g).PresentationEquivalent (wiredCut hMGU A.dual v w g f) :=
  wiredCut_swap hMGU hap hf.mem hg.mem

/-- **(A2), parallel associativity**, up to presentation: `f` is cut with `g` along `A`, and with
`h` along `B`. From (A1) and (CO), as in Lemma 1 of the source. -/
theorem comp_parallel
    (hap : PlacedApart ((A, w) :: (A, v) :: (B, u) :: (B, z) :: (Γ ++ (Δ ++ Λ))))
    (hf : IsArrow ((A, w) :: (B, u) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g)
    (hh : IsArrow ((B.dual, z) :: Λ) h) :
    (wiredCut hMGU B u z (wiredCut hMGU A w v f g) h).PresentationEquivalent
      (wiredCut hMGU A w v (wiredCut hMGU B u z f h) g) := by
  -- the placements of the four cuts
  have hap₁ : PlacedApart ((A, w) :: (A, v) :: (((B, u) :: Γ) ++ Δ)) := by
    have h₁ : PlacedApart ((A, w) :: (A, v) :: (B, u) :: (Γ ++ Δ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
        (List.sublist_append_left _ _)))))
    exact h₁
  have hap₂ : PlacedApart ((A.dual, v) :: (A.dual, w) :: (B, u) :: (B, z) ::
      (Δ ++ (Γ ++ Λ))) := by
    have p : ((A, w) :: (A, v) :: (B, u) :: (B, z) :: (Γ ++ (Δ ++ Λ))).Perm
        ((A, v) :: (A, w) :: (B, u) :: (B, z) :: (Δ ++ (Γ ++ Λ))) := by
      refine (List.Perm.swap _ _ _).trans (((List.Perm.cons _ (.cons _ ?_)).cons _).cons _)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right Λ
    exact placedApart_of_snd_sublist (by
      simp only [List.map_cons, List.map_append]; exact List.Sublist.refl _)
      (placedApart_perm p hap)
  have hap₃ : PlacedApart ((B, u) :: (B, z) :: (((A, w) :: Γ) ++ Λ)) := by
    have h₁ : PlacedApart ((A, w) :: (B, u) :: (B, z) :: (Γ ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ ((List.Sublist.refl _).append
        (List.sublist_append_right _ _)))))
    exact placedApart_perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) h₁
  have hap₄ : PlacedApart ((A, w) :: (A, v) :: ((Γ ++ Λ) ++ Δ)) := by
    have h₁ : PlacedApart ((A, w) :: (A, v) :: (Γ ++ (Δ ++ Λ))) := by
      refine placedApart_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
    refine placedApart_perm (.cons _ (.cons _ ?_)) h₁
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left Γ
  -- the arrows in the order in which they are cut
  have hf' : placed ((A.dual.dual, w) :: (B, u) :: Γ) f := by
    rw [Formula.dual_dual]
    exact hf.mem
  have hf'' : placed ((B, u) :: (A, w) :: Γ) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  have hfh : placed ((A, w) :: (Γ ++ Λ)) (wiredCut hMGU B u z f h) :=
    wiredCut_mem hMGU (Γ := (A, w) :: Γ) hap₃ hf'' hh.mem
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := u) (b' := z)
    (wiredCut_swap hMGU hap₁ hf.mem hg.mem) ⟨RawConstellation.PresentationEquiv.refl h⟩
  obtain ⟨e₂⟩ := wiredCut_assoc hMGU hap₂ hg.mem hf' hh.mem
  obtain ⟨e₃⟩ := wiredCut_swap hMGU hap₄ hfh hg.mem
  exact ⟨(e₁.trans e₂).trans e₃.symm⟩

/-! ### Relocation of a composite -/

/-- **Naturality in one relocation**: for a relocation that moves the two cut addresses, the cut of
the relocated arrows, at the moved addresses, is the relocated cut, up to the sites of plain
rays. -/
theorem comp_relocate_single (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g) (hw : ρ.MovesBelow w w₁)
    (hv : ρ.MovesBelow v v₁) :
    PlainSiteEquivalent (wiredCut hMGU A w₁ v₁ (ρ.relocate f) (ρ.relocate g))
      (ρ.relocate (wiredCut hMGU A w v f g)) := by
  have hK : placed ((A.dual, w) :: [(A, v)]) (wiring A w v) := placed_wiring hap
  have h₁ : PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A w₁) (ρ.relocate f) (wiring A w₁ v₁))
      (ρ.relocate (frozenCut hMGU (formulaSites A w) f (wiring A w v))) := by
    have h := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A w) hf.1.2 hK.1.2
    rwa [SiteRelocation.imageSites_formulaSites A hw, relocate_cutWires A hw hv] at h
  have h₂ := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites A v)
    (located_frozenCut hMGU hf hK) hg.1.2
  rw [SiteRelocation.imageSites_formulaSites A hv] at h₂
  exact (PlainSiteEquivalent.frozenCut hMGU h₁ (PlainSiteEquivalent.refl _)).trans h₂

/-- **(EQ), equivariance**, up to the sites of plain rays: for relocations of `f` and of `g` that
may differ, and a relocation of the composite that moves the entries that are not cut as they do,
the cut of the relocated arrows is the relocated cut. The new addresses are apart. -/
theorem comp_equivariant (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hap' : PlacedApart ((A, w₁) :: (A, v₁) :: (Γ' ++ Δ'))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g) (h₁ : Moves σ₁ ((A, w) :: Γ) ((A, w₁) :: Γ'))
    (h₂ : Moves σ₂ ((A.dual, v) :: Δ) ((A.dual, v₁) :: Δ'))
    (hσ : Moves σ (Γ ++ Δ) (Γ' ++ Δ')) :
    PlainSiteEquivalent (wiredCut hMGU A w₁ v₁ (σ₁.relocate f) (σ₂.relocate g))
      (σ.relocate (wiredCut hMGU A w v f g)) := by
  have eΓ : Γ.map Prod.fst = Γ'.map Prod.fst := by
    have := map_fst_of_moves h₁
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  have eΔ : Δ.map Prod.fst = Δ'.map Prod.fst := by
    have := map_fst_of_moves h₂
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  -- one relocation of the whole configuration
  obtain ⟨ρ, hρ⟩ := exists_moves (by simp only [List.map_cons, List.map_append, eΓ, eΔ]) hap hap'
  cases hρ with
  | cons _ hw t =>
    cases t with
    | cons _ hv t =>
      obtain ⟨tΓ, tΔ⟩ := moves_append_inv t eΓ
      rw [hf.relocate_congr h₁ (.cons A hw tΓ), hg.relocate_congr h₂ (.cons A.dual hv tΔ),
        (hf.comp hMGU hap hg).relocate_congr hσ t]
      exact comp_relocate_single hMGU hap hf.mem hg.mem hw hv

/-- **Independence of the cut addresses**: the case of (EQ) in which the entries that are not cut
are kept. -/
theorem comp_independent (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hap' : PlacedApart ((A, w₁) :: (A, v₁) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g) (h₁ : Moves σ₁ ((A, w) :: Γ) ((A, w₁) :: Γ))
    (h₂ : Moves σ₂ ((A.dual, v) :: Δ) ((A.dual, v₁) :: Δ)) :
    PlainSiteEquivalent (wiredCut hMGU A w₁ v₁ (σ₁.relocate f) (σ₂.relocate g))
      (wiredCut hMGU A w v f g) := by
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) (Γ ++ Δ) (Γ ++ Δ) :=
    Moves.of_fixed fun _ _ _ => rfl
  have e := comp_equivariant hMGU hap hap' hf hg h₁ h₂ hid
  rwa [(hf.comp hMGU hap hg).relocate_self hid] at e

end Composition

/-! ## The canonical identities -/

section Units

/-- **The wires of `A^⊥` and those of `A`**, with the two ends exchanged, are the same links. -/
theorem wires_dual : ∀ (A : Formula) (x y : SequentVertex), wires A.dual x y = wires A y x
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor C D, x, y => by
      show wires C.dual (child x .left) (child y .left) ++
        wires D.dual (child x .right) (child y .right) = _
      rw [wires_dual C, wires_dual D]
      rfl
  | .par C D, x, y => by
      show wires C.dual (child x .left) (child y .left) ++
        wires D.dual (child x .right) (child y .right) = _
      rw [wires_dual C, wires_dual D]
      rfl

/-- **`id_{x,y} = id_{y,x}`, with the dual colour**: the canonical identity of `A`, with `A^⊥` at
`x` and `A` at `y`, is the canonical identity of `A^⊥`, with `A^⊥^⊥` at `y` and `A^⊥` at `x`. An
equality of constellations. -/
theorem etaWires_dual (A : Formula) (x y : SequentVertex) :
    etaWires A.dual x y = etaWires A.dual.dual y x := by
  rw [Formula.dual_dual, etaWires_eq_ofPairs, etaWires_eq_ofPairs, wires_dual]

variable {A : Formula} {x y x₁ y₁ : SequentVertex} {ρ : SiteRelocation}

/-- **The canonical identity is an admissible arrow** over `(A^⊥, x), (A, y)`, for apart
addresses. -/
theorem etaWires_isAdmissibleArrow (A : Formula) (hap : MLL.Apart (Below x) (Below y)) :
    IsAdmissibleArrow [(A.dual, x), (A, y)] (etaWires A.dual x y) := by
  refine ⟨⟨placedApart_pair hap, ?_⟩, fun c hc => ?_⟩
  · have h := placed_etaWires A.dual hap
    rwa [Formula.dual_dual] at h
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact admissibleAt_etaWires_left hap
    · rw [List.mem_singleton.mp hc]
      have h := admissibleAt_etaWires_right (C := A.dual) hap
      rwa [Formula.dual_dual] at h

/-- **(U3)**: a relocation that moves the two ends moves the canonical identity, on the nose. -/
theorem relocate_identity (h : Moves ρ [(A.dual, x), (A, y)] [(A.dual, x₁), (A, y₁)]) :
    ρ.relocate (etaWires A.dual x y) = etaWires A.dual x₁ y₁ := by
  cases h with
  | cons _ hx t =>
    cases t with
    | cons _ hy _ => exact relocate_etaWires A.dual hx hy

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {w : SequentVertex} {Γ : Placement} {f : RawConstellation signature}

/-- **(U1), the unit law**, up to presentation: an arrow over `(A, w), Γ` that is admissible at
`A`, cut with the canonical identity of `A`, is the arrow with that entry relocated from `w` to
`y`. Nothing is asked at the other entries. -/
theorem comp_identity (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
    (hf : IsArrow ((A, w) :: Γ) f) (hA : AdmissibleAt A w f)
    (hρ : Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    (wiredCut hMGU A w x f (etaWires A.dual x y)).PresentationEquivalent (ρ.relocate f) :=
  wiredCut_identity hMGU hap hf.mem hA hρ

/-- The placement of an arrow and of the canonical identity that it is cut with. -/
theorem identity_placedApart (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ)) :
    PlacedApart ((A, w) :: (A, x) :: (Γ ++ [(A, y)])) :=
  placedApart_perm (((List.perm_append_singleton (A, y) Γ).symm.cons _).cons _) hap

/-- **(U2)**, up to presentation: the same on the other side, from (U1) and (CO). -/
theorem identity_comp (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
    (hf : IsArrow ((A, w) :: Γ) f) (hA : AdmissibleAt A w f)
    (hρ : Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    (wiredCut hMGU A.dual x w (etaWires A.dual x y) f).PresentationEquivalent (ρ.relocate f) := by
  have hid := etaWires_isAdmissibleArrow A (hap.tail.head (A, y) List.mem_cons_self)
  obtain ⟨e₁⟩ := comp_comm hMGU (identity_placedApart hap) hf hid.arrow
  obtain ⟨e₂⟩ := comp_identity hMGU hap hf hA hρ
  exact ⟨e₁.symm.trans e₂⟩

/-- **The exact domain of the unit law**: an arrow over `(A, w), Γ`, cut with the canonical identity
of `A`, is the arrow with that entry relocated, if and only if it is admissible at that entry. -/
theorem comp_identity_iff (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
    (hf : IsArrow ((A, w) :: Γ) f) (hρ : Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    PlainSiteEquivalent (wiredCut hMGU A w x f (etaWires A.dual x y)) (ρ.relocate f) ↔
      AdmissibleAt A w f := by
  constructor
  · intro e
    have hid := etaWires_isAdmissibleArrow A (hap.tail.head (A, y) List.mem_cons_self)
    have h₁ := (admissibleAt_wiredCut_right hMGU (identity_placedApart hap) hf.mem hid.arrow.mem
      (c := (A, y)) List.mem_cons_self).mpr
        (hid.admissible (A, y) (List.mem_cons_of_mem _ List.mem_cons_self))
    have h₂ := (admissibleAt_plainSite e).mp h₁
    cases hρ with
    | cons _ hw _ => exact (admissibleAt_relocate hf.mem.1.2 hw).mp h₂
  · exact fun hA => PlainSiteEquivalent.of_equivalent (comp_identity hMGU hap hf hA hρ)

end Units

end TranscendentalSyntax.MLL.ProbeMultiplicative
