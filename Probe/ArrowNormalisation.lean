import Probe.PolycategoryArrows
import Probe.MultiplicativeRetraction

/-!
# Probe (research only, #58 C3): normalisation of arrows, in arbitrary contexts (F)

For the arrows of `Probe/PolycategoryArrows.lean`: the members of an apart placement `Θ`
(`IsArrow`), with their entries, the formulas of `Θ` at their addresses.

**`N` at an entry** (`normAt`). The arrow is cut at the entry with the canonical identity there, and
the entry is relocated back. The identity is at two root addresses, of the indices `n` (the *level*)
and `n + 1`, where `n` is above the indices of `Θ` (`IndexLt`). Up to the sites of plain rays the
addresses are immaterial: any apart addresses, and any relocation, give `N` at the entry, relocated
(`cutIdentity_same`), and so does any level (`normAt_level`).

**`N` at a list of entries** (`normList`), one after the other, and **`N` at all the entries**
(`norm`).

**The laws, for all arrows**, with the equality that each has. No admissibility is asked.
- (i) `N` at an entry is an arrow (`normAt_isArrow`), admissible at the entry
  (`admissibleAt_normAt`), and at the other entries it has the active rays that the arrow has, of
  each sign at each site (`hasSiteRay_normAt`), so it is admissible there exactly when the arrow is
  (`admissibleAt_normAt_iff`). It is idempotent, **up to presentation** (`normAt_idem`), and so are
  `normList` and `norm` (`normList_idem`, `norm_idem`).
- (ii) `N` at two distinct entries commute, **up to `PlainSiteEquivalent`** (`normAt_comm`): `N` at
  the one is a cut and a relocation, and `N` at the other goes through both, by parallel
  associativity (A2) and the naturality of the cut. So the order of a list of entries is immaterial
  (`normList_perm`). What is frozen at the interfaces is the same, but at other sites, so nothing
  stronger is stated.
- (iii) `N f` is an admissible arrow (`norm_isAdmissibleArrow`). `N` at an entry fixes exactly the
  arrows that are admissible there (`normAt_same_iff`), `N` at a list those that are admissible at
  its entries (`normList_same_iff`), and `N` the admissible arrows (`norm_same_iff`): the equality
  in the condition is `PlainSiteEquivalent`, and admissible arrows are fixed **up to presentation**
  (`normAt_equivalent`, `normList_equivalent`, `norm_equivalent`).
- (iv) `N` respects the equality of arrows, with no hypothesis (`normAt_congr`, `norm_congr`), and
  presentations (`normAt_congr_equivalent`, `normList_congr_equivalent`); it respects exchange
  (`norm_perm`) and relocation (`normAt_relocate`, `norm_relocate`), **up to
  `PlainSiteEquivalent`**.
- (v) `N` respects composition, **up to `PlainSiteEquivalent`** (`norm_wiredCut`). At an entry that
  is not cut, `N` goes inside the composite (`normAt_wiredCut_left`, `normAt_wiredCut_right`). At a
  cut entry, `N` does nothing inside the composite (`wiredCut_normAt_left`,
  `wiredCut_normAt_right`), by the naturality of the cut and the middle insertion in arbitrary
  contexts (`insert_identity_ctx`, **up to presentation**, for any constellation on the other side),
  which follows from track A's `frozenCut_wiring_wiring`.

`hMGU` is an argument of the composites. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeNormalisation

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves mapRays_equiv rename_ray
  apart_comm apart_of_index swap_keeps)
open LocalisedStellar.BlockFacts (swapReloc swapReloc_movesBelow freshIndex lt_freshIndex)
open ProbeFrozenCut ProbeMultiplicative

/-! ## `N` at an entry -/

section Definition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The indices of a placement are below `n`**, so that the root addresses `n` and `n + 1` are
fresh for it. -/
def IndexLt (n : Nat) (Θ : Placement) : Prop := ∀ c ∈ Θ, c.2.1 < n

/-- **`N` at an entry** `(C, w)`, through the root addresses `n` and `n + 1`: the arrow is cut there
with the canonical identity of `C`, with `C^⊥` at `n` and `C` at `n + 1`, and the entry is relocated
back, from `n + 1` to `w`. -/
noncomputable def normAt (n : Nat) (C : Formula) (w : SequentVertex)
    (f : RawConstellation signature) : RawConstellation signature :=
  (swapReloc (n + 1, []) w).relocate
    (wiredCut hMGU C w (n, []) f (etaWires C.dual (n, []) (n + 1, [])))

end Definition

section Entry

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n m : Nat} {C : Formula} {w w₁ x y : SequentVertex} {Γ Γ' Θ : Placement}
  {f f' : RawConstellation signature} {ρ σ τ : SiteRelocation}

theorem IndexLt.mono {Θ' : Placement} (h : IndexLt n Θ) (hs : ∀ c ∈ Θ', c ∈ Θ) : IndexLt n Θ' :=
  fun c hc => h c (hs c hc)

theorem indexLt_freshIndex (Θ : Placement) : IndexLt (freshIndex Θ) Θ := fun _ hc =>
  lt_freshIndex hc

/-- **Two fresh root addresses.** -/
theorem placedApart_fresh_two (D E : Formula) (hn : IndexLt n Θ) (h : PlacedApart Θ) :
    PlacedApart ((D, (n, [])) :: (E, (n + 1, [])) :: Θ) := by
  refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_, h⟩⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index (by show n ≠ n + 1; omega)
    · exact apart_of_index (by
        have := hn d hd
        show n ≠ d.2.1
        omega)
  · exact apart_of_index (by
      have := hn d hd
      show n + 1 ≠ d.2.1
      omega)

/-- **The addresses of `N` at an entry.** -/
theorem placedApart_normAt (hn : IndexLt n ((C, w) :: Γ)) (h : PlacedApart ((C, w) :: Γ)) :
    PlacedApart ((C, w) :: (C, (n, [])) :: (C, (n + 1, [])) :: Γ) :=
  placedApart_perm (List.perm_middle (l₁ := [(C, (n, [])), (C, (n + 1, []))]) (a := (C, w))
    (l₂ := Γ)) (placedApart_fresh_two C C hn h)

/-- **The entry, relocated back**, and the others kept. -/
theorem moves_back (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ)) :
    Moves (swapReloc y w) Γ Γ ∧ (swapReloc y w).MovesBelow y w := by
  have hwy : MLL.Apart (Below w) (Below y) :=
    hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨Moves.of_fixed fun c hc => swap_keeps ?_ ?_, swapReloc_movesBelow (apart_comm hwy)⟩
  · exact apart_comm (hap.tail.tail.head c hc)
  · exact apart_comm (hap.head c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))

theorem moves_back_append (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ)) :
    Moves (swapReloc y w) (Γ ++ [(C, y)]) (Γ ++ [(C, w)]) :=
  (moves_back hap).1.append (.cons C (moves_back hap).2 .nil)

/-- **A relocation of an entry, with the entry put last.** -/
theorem moves_rotate (h : Moves ρ ((C, w) :: Γ) ((C, w₁) :: Γ')) :
    Moves ρ (Γ ++ [(C, w)]) (Γ' ++ [(C, w₁)]) := by
  cases h with
  | cons _ hw t => exact t.append (.cons C hw .nil)

/-- **An arrow cut with a canonical identity at an entry** is an arrow, with the entry at the other
end of the identity. -/
theorem cutIdentity_isArrow (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hf : IsArrow ((C, w) :: Γ) f) :
    IsArrow (Γ ++ [(C, y)]) (wiredCut hMGU C w x f (etaWires C.dual x y)) :=
  hf.comp hMGU (identity_placedApart hap)
    (etaWires_isAdmissibleArrow C (hap.tail.head (C, y) List.mem_cons_self)).arrow

/-- **The choice of the addresses is immaterial**, up to the sites of plain rays: an arrow
relocated by `σ`, then cut with the canonical identity at any apart addresses, is `N` of the arrow
at the entry, relocated so that the entries go where `σ` and the identity put them. -/
theorem cutIdentity_same (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    (hap : PlacedApart ((C, w₁) :: (C, x) :: (C, y) :: Γ'))
    (hσ : Moves σ ((C, w) :: Γ) ((C, w₁) :: Γ')) (hτ : Moves τ ((C, w) :: Γ) ((C, y) :: Γ')) :
    PlainSiteEquivalent (wiredCut hMGU C w₁ x (σ.relocate f) (etaWires C.dual x y))
      (τ.relocate (normAt hMGU n C w f)) := by
  have hap₀ := placedApart_normAt hn hf.apart
  have hX := cutIdentity_isArrow hMGU hap₀ hf
  have hη : IsArrow [(C.dual, (n, [])), (C, (n + 1, []))]
      (etaWires C.dual (n, []) (n + 1, [])) :=
    (etaWires_isAdmissibleArrow C (hap₀.tail.head (C, (n + 1, [])) List.mem_cons_self)).arrow
  have hxy : PlacedApart [(C.dual, x), (C, y)] :=
    placedApart_pair (hap.tail.head (C, y) List.mem_cons_self)
  obtain ⟨σ₂, h₂⟩ := exists_moves (Θ := [(C.dual, (n, [])), (C, (n + 1, []))])
    (Θ' := [(C.dual, x), (C, y)]) rfl hη.apart hxy
  have hapY : PlacedApart (Γ' ++ [(C, y)]) :=
    placedApart_perm (List.perm_append_singleton (C, y) Γ').symm hap.tail.tail
  have hΓ : Γ.map Prod.fst = Γ'.map Prod.fst := by
    have := map_fst_of_moves hσ
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  obtain ⟨σ', h'⟩ := exists_moves (Θ := Γ ++ [(C, (n + 1, []))]) (Θ' := Γ' ++ [(C, y)])
    (by simp only [List.map_append, List.map_cons, List.map_nil, hΓ]) hX.apart hapY
  have e := comp_equivariant hMGU (identity_placedApart hap₀) (identity_placedApart hap) hf hη hσ
    h₂ h'
  rw [relocate_identity h₂] at e
  rwa [← hX.relocate_relocate (moves_back_append hap₀) (moves_rotate hτ) h'] at e

/-- **`N` at an entry is an arrow** over the same placement. -/
theorem normAt_isArrow (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    IsArrow ((C, w) :: Γ) (normAt hMGU n C w f) :=
  ((cutIdentity_isArrow hMGU (placedApart_normAt hn hf.apart) hf).relocate
    (moves_back_append (placedApart_normAt hn hf.apart))).perm (List.perm_append_singleton _ _)

/-- **(i) It is admissible at the entry**, for every arrow. -/
theorem admissibleAt_normAt (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    AdmissibleAt C w (normAt hMGU n C w f) := by
  have hap₀ := placedApart_normAt hn hf.apart
  have hX := cutIdentity_isArrow hMGU hap₀ hf
  have hid := etaWires_isAdmissibleArrow C (hap₀.tail.head (C, (n + 1, [])) List.mem_cons_self)
  exact (admissibleAt_relocate hX.mem.1.2 (moves_back hap₀).2).mpr
    ((admissibleAt_wiredCut_right hMGU (identity_placedApart hap₀) hf.mem hid.arrow.mem
      (c := (C, (n + 1, []))) List.mem_cons_self).mpr
      (hid.admissible (C, (n + 1, [])) (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- **(i) At the other entries it has the active rays that the arrow has**, of each sign at each
site. -/
theorem hasSiteRay_normAt (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    {c : Formula × SequentVertex} (hc : c ∈ Γ) {s : Bool} {ℓ : StableSite}
    (hℓ : formulaSites c.1 c.2 ℓ) :
    HasSiteRay (normAt hMGU n C w f) s ℓ ↔ HasSiteRay f s ℓ := by
  have hap₀ := placedApart_normAt hn hf.apart
  have hX := cutIdentity_isArrow hMGU hap₀ hf
  have hid := etaWires_isAdmissibleArrow C (hap₀.tail.head (C, (n + 1, [])) List.mem_cons_self)
  have hfix : (swapReloc ((n + 1, []) : SequentVertex) w).map ℓ = ℓ :=
    (moves_back hap₀).1.map_fixed ℓ ⟨c, hc, hℓ⟩
  have h₁ := hasSiteRay_relocate (s := s) (ℓ := ℓ) (swapReloc ((n + 1, []) : SequentVertex) w)
    hX.mem.1.2
  rw [hfix] at h₁
  exact h₁.trans (hasSiteRay_wiredCut_left hMGU (identity_placedApart hap₀) hf.mem hid.arrow.mem
    ⟨c, hc, hℓ⟩)

/-- **(i) So at the other entries it is admissible exactly when the arrow is.** -/
theorem admissibleAt_normAt_iff (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    {c : Formula × SequentVertex} (hc : c ∈ Γ) :
    AdmissibleAt c.1 c.2 (normAt hMGU n C w f) ↔ AdmissibleAt c.1 c.2 f := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact forall_congr' fun ℓ => forall_congr' fun hℓ => forall_congr' fun s => by
    rw [hasSiteRay_normAt hMGU hn hf hc hℓ]

/-- **An arrow admissible at the entry is fixed by `N` there**, up to presentation. -/
theorem normAt_equivalent (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    (hA : AdmissibleAt C w f) : (normAt hMGU n C w f).PresentationEquivalent f := by
  have hap₀ := placedApart_normAt hn hf.apart
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := (C, w) :: Γ) (Θ' := (C, (n + 1, [])) :: Γ) rfl hf.apart
    hap₀.tail.tail
  obtain ⟨e⟩ := comp_identity hMGU hap₀ hf hA hρ
  have e' := mapRays_equiv (g := (swapReloc ((n + 1, []) : SequentVertex) w).ray)
    (fun π t => rename_ray π.forward t) e
  have hback : Moves (swapReloc ((n + 1, []) : SequentVertex) w) ((C, (n + 1, [])) :: Γ)
      ((C, w) :: Γ) := .cons C (moves_back hap₀).2 (moves_back hap₀).1
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) ((C, w) :: Γ) ((C, w) :: Γ) :=
    Moves.of_fixed fun _ _ _ => rfl
  have hr : (swapReloc ((n + 1, []) : SequentVertex) w).relocate (ρ.relocate f) = f :=
    (hf.relocate_relocate hρ hback hid).trans (hf.relocate_self hid)
  have e'' : (normAt hMGU n C w f).PresentationEquiv
      ((swapReloc ((n + 1, []) : SequentVertex) w).relocate (ρ.relocate f)) := e'
  rw [hr] at e''
  exact ⟨e''⟩

/-- **(iii), at an entry: `N` fixes exactly the arrows that are admissible there.** -/
theorem normAt_same_iff (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    PlainSiteEquivalent (normAt hMGU n C w f) f ↔ AdmissibleAt C w f :=
  ⟨fun e => (admissibleAt_plainSite e).mp (admissibleAt_normAt hMGU hn hf),
    fun hA => PlainSiteEquivalent.of_equivalent (normAt_equivalent hMGU hn hf hA)⟩

/-- **(i) `N` at an entry is idempotent**, up to presentation, whatever the two levels. -/
theorem normAt_idem (hn : IndexLt n ((C, w) :: Γ)) (hm : IndexLt m ((C, w) :: Γ))
    (hf : IsArrow ((C, w) :: Γ) f) :
    (normAt hMGU n C w (normAt hMGU m C w f)).PresentationEquivalent (normAt hMGU m C w f) :=
  normAt_equivalent hMGU hn (normAt_isArrow hMGU hm hf) (admissibleAt_normAt hMGU hm hf)

/-- **(iv) `N` at an entry respects the equality of arrows**; nothing is asked. -/
theorem normAt_congr (h : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (normAt hMGU n C w f) (normAt hMGU n C w f') :=
  (comp_congr hMGU h (PlainSiteEquivalent.refl _)).relocate _

/-- **And presentations.** -/
theorem normAt_congr_equivalent (h : f.PresentationEquivalent f') :
    (normAt hMGU n C w f).PresentationEquivalent (normAt hMGU n C w f') := by
  obtain ⟨e⟩ := wiredCut_congr_equivalent hMGU (B := C) (b := w) (b' := (n, []))
    (g := etaWires C.dual (n, []) (n + 1, [])) h ⟨RawConstellation.PresentationEquiv.refl _⟩
  exact ⟨mapRays_equiv (g := (swapReloc ((n + 1, []) : SequentVertex) w).ray)
    (fun π t => rename_ray π.forward t) e⟩

/-- **(iv) `N` at an entry commutes with relocation**, up to the sites of plain rays, whatever the
two levels. -/
theorem normAt_relocate (hn : IndexLt n ((C, w) :: Γ)) (hm : IndexLt m ((C, w₁) :: Γ'))
    (hf : IsArrow ((C, w) :: Γ) f) (hρ : Moves ρ ((C, w) :: Γ) ((C, w₁) :: Γ')) :
    PlainSiteEquivalent (normAt hMGU m C w₁ (ρ.relocate f)) (ρ.relocate (normAt hMGU n C w f)) := by
  have hap := placedApart_normAt hm (hρ.placedApart hf.apart)
  have hΓ := map_fst_of_moves hρ
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := (C, w) :: Γ) (Θ' := (C, (m + 1, [])) :: Γ')
    (by simpa only [List.map_cons] using hΓ) hf.apart hap.tail.tail
  have e := (cutIdentity_same hMGU hn hf hap hρ hτ).relocate
    (swapReloc ((m + 1, []) : SequentVertex) w₁)
  have hback : Moves (swapReloc ((m + 1, []) : SequentVertex) w₁) ((C, (m + 1, [])) :: Γ')
      ((C, w₁) :: Γ') := .cons C (moves_back hap).2 (moves_back hap).1
  rw [(normAt_isArrow hMGU hn hf).relocate_relocate hτ hback hρ] at e
  exact e

/-- **The level is immaterial**, up to the sites of plain rays. -/
theorem normAt_level (hn : IndexLt n ((C, w) :: Γ)) (hm : IndexLt m ((C, w) :: Γ))
    (hf : IsArrow ((C, w) :: Γ) f) :
    PlainSiteEquivalent (normAt hMGU m C w f) (normAt hMGU n C w f) := by
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) ((C, w) :: Γ) ((C, w) :: Γ) :=
    Moves.of_fixed fun _ _ _ => rfl
  have e := normAt_relocate hMGU hn hm hf hid
  rwa [hf.relocate_self hid, (normAt_isArrow hMGU hn hf).relocate_self hid] at e

end Entry

/-! ## `N` at an entry, and composition -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n m : Nat} {A C D : Formula} {u v w : SequentVertex} {Γ Δ : Placement}
  {f g : RawConstellation signature}

/-- **The middle insertion, in arbitrary contexts**, up to presentation: for an arrow `f` over
`(B, b), Γ` and any constellation `g`, inserting the canonical identity of `B` between them changes
nothing, when the two outer interface addresses are kept. Nothing is asked of `f` besides
membership, and nothing at all of `g`. From track A's `frozenCut_wiring_wiring`. -/
theorem insert_identity_ctx {B : Formula} {b b₁ b₂ b' : SequentVertex}
    (hap : PlacedApart ((B, b) :: (B, b₁) :: (B, b₂) :: (B, b') :: Γ))
    (hf : IsArrow ((B, b) :: Γ) f) (g : RawConstellation signature) :
    (wiredCut hMGU B b₂ b' (wiredCut hMGU B b b₁ f (etaWires B.dual b₁ b₂))
      g).PresentationEquivalent (wiredCut hMGU B b b' f g) := by
  have hap₁ : PlacedApart ((B, b) :: (B, b₁) :: (B, b₂) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _)))))
  have hap₂ : PlacedApart ((B, b) :: (B, b₂) :: (B, b') :: Γ) :=
    hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  -- the identity is a wiring, and two wirings in a row are one
  obtain ⟨a₁⟩ := frozenCut_congr hMGU (L := formulaSites B b₁)
    (Φ := frozenCut hMGU (formulaSites B b) f (wiring B b b₁))
    ⟨RawConstellation.PresentationEquiv.refl _⟩ (canonicalIdentity_equivalent_wiring B b₁ b₂)
  obtain ⟨a₂⟩ := frozenCut_wiring_wiring hMGU hap₁ hf.mem
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := b₂) (b' := b') (g := g) (g' := g)
    ⟨a₁.trans a₂⟩ ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨e₂⟩ := frozenCut_congr hMGU (L := formulaSites B b') (Ψ := g)
    (frozenCut_wiring_wiring hMGU hap₂ hf.mem) ⟨RawConstellation.PresentationEquiv.refl _⟩
  exact ⟨e₁.trans e₂⟩

/-- **What the relocation back keeps**: a subtree apart from the entry's, of index below `n`. -/
theorem back_keeps {a : SequentVertex} (ha : a.1 < n) (hau : MLL.Apart (Below a) (Below u)) :
    (swapReloc ((n + 1, []) : SequentVertex) u).MovesBelow a a :=
  swap_keeps (apart_of_index (by show a.1 ≠ n + 1; omega)) hau

/-- **(v), at an entry of the first arrow that is not cut**: `N` there goes inside the composite, up
to the sites of plain rays. From (A2) and the naturality of the cut. -/
theorem normAt_wiredCut_left (hap : PlacedApart ((A, w) :: (A, v) :: (C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (A, v) :: (C, u) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: (C, u) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n C u (wiredCut hMGU A w v f g))
      (wiredCut hMGU A w v (normAt hMGU n C u f) g) := by
  -- the six addresses, the two fresh ones first
  have hfr := placedApart_fresh_two C C hn hap
  have hap₄ : PlacedApart ((A, w) :: (A, v) :: (C, u) :: (C, (n, [])) ::
      (Γ ++ (Δ ++ [(C, (n + 1, []))]))) := by
    refine placedApart_perm ?_ hfr
    rw [← List.append_assoc]
    refine ((List.perm_append_singleton (C, ((n + 1, []) : SequentVertex))
      ((A, w) :: (A, v) :: (C, u) :: (Γ ++ Δ))).symm.cons _).trans ?_
    exact (List.perm_middle (l₁ := [(A, w), (A, v), (C, u)])
      (a := (C, ((n, []) : SequentVertex)))).symm
  have hηa : MLL.Apart (Below ((n, []) : SequentVertex)) (Below ((n + 1, []) : SequentVertex)) :=
    apart_of_index (by show n ≠ n + 1; omega)
  have hη : IsArrow ((C.dual, (n, [])) :: [(C, (n + 1, []))])
      (etaWires C.dual (n, []) (n + 1, [])) := (etaWires_isAdmissibleArrow C hηa).arrow
  have e₁ := PlainSiteEquivalent.of_equivalent (comp_parallel hMGU hap₄ hf hg hη)
  -- `f`, cut with the identity
  have hf' : IsArrow ((C, u) :: (A, w) :: Γ) f := hf.perm (List.Perm.swap _ _ _)
  have hnf : IndexLt n ((C, u) :: (A, w) :: Γ) := hn.mono fun c hc => by
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inr (.inl h)))
  have hX : IsArrow ((A, w) :: (Γ ++ [(C, (n + 1, []))]))
      (wiredCut hMGU C u (n, []) f (etaWires C.dual (n, []) (n + 1, []))) :=
    cutIdentity_isArrow hMGU (placedApart_normAt hnf hf'.apart) hf'
  have hapX : PlacedApart ((A, w) :: (A, v) :: ((Γ ++ [(C, (n + 1, []))]) ++ Δ)) := by
    rw [List.append_assoc]
    exact placedApart_perm (List.perm_middle (l₁ := (A, w) :: (A, v) :: Γ)).symm
      (hfr.sublist (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _
        (List.Sublist.refl _)))))))
  -- the relocation back
  have hw : (swapReloc ((n + 1, []) : SequentVertex) u).MovesBelow w w :=
    back_keeps (hn (A, w) List.mem_cons_self)
      (hap.head (C, u) (List.mem_cons_of_mem _ List.mem_cons_self))
  have hv : (swapReloc ((n + 1, []) : SequentVertex) u).MovesBelow v v :=
    back_keeps (hn (A, v) (List.mem_cons_of_mem _ List.mem_cons_self))
      (hap.tail.head (C, u) List.mem_cons_self)
  have hΔ : Moves (swapReloc ((n + 1, []) : SequentVertex) u) ((A.dual, v) :: Δ)
      ((A.dual, v) :: Δ) := .cons _ hv (Moves.of_fixed fun c hc => by
    have hc' : c ∈ Γ ++ Δ := List.mem_append_right _ hc
    exact back_keeps (hn c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hc')))) (apart_comm (hap.tail.tail.head c hc')))
  have e₂ := comp_relocate_single hMGU hapX hX.mem hg.mem hw hv
  rw [hg.relocate_self hΔ] at e₂
  exact (e₁.relocate _).trans e₂.symm

/-- **(v), at an entry of the second arrow that is not cut.** From the first, by commutativity. -/
theorem normAt_wiredCut_right (hap : PlacedApart ((A, w) :: (A, v) :: (C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (A, v) :: (C, u) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: (C, u) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n C u (wiredCut hMGU A w v f g))
      (wiredCut hMGU A w v f (normAt hMGU n C u g)) := by
  have hf' : IsArrow ((A.dual.dual, w) :: Γ) f := by
    rw [Formula.dual_dual]
    exact hf
  have p : ((A, w) :: (A, v) :: (C, u) :: (Γ ++ Δ)).Perm
      ((A, v) :: (A, w) :: (C, u) :: (Δ ++ Γ)) :=
    (List.Perm.swap _ _ _).trans (((List.perm_append_comm.cons _).cons _).cons _)
  have hap' : PlacedApart ((A.dual, v) :: (A.dual, w) :: (C, u) :: (Δ ++ Γ)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _) (placedApart_perm p hap)
  have hn' : IndexLt n ((A.dual, v) :: (A.dual, w) :: (C, u) :: (Δ ++ Γ)) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | h | h | h
    · exact hn (A, v) (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hn (A, w) List.mem_cons_self
    · exact hn c (by simp [h])
    · exact hn c (by simp [h])
    · exact hn c (by simp [h])
  have hap₁ : PlacedApart ((A, w) :: (A, v) :: (Γ ++ ((C, u) :: Δ))) :=
    placedApart_perm (((List.perm_middle (l₁ := Γ) (a := (C, u)) (l₂ := Δ)).symm.cons _).cons _) hap
  -- commutativity before and after
  have e₁ := PlainSiteEquivalent.of_equivalent (comp_comm hMGU hap₁ hf hg)
  have e₂ := normAt_wiredCut_left hMGU hap' hn' hg hf'
  have hng : IndexLt n ((C, u) :: (A.dual, v) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | h
    · exact hn (C, u) (by simp)
    · exact hn (A, v) (by simp)
    · exact hn c (by simp [h])
  have hg' : IsArrow ((A.dual, v) :: (C, u) :: Δ) (normAt hMGU n C u g) :=
    (normAt_isArrow hMGU hng (hg.perm (List.Perm.swap _ _ _))).perm (List.Perm.swap _ _ _)
  have e₃ := PlainSiteEquivalent.of_equivalent (comp_comm hMGU hap₁ hf hg')
  exact ((normAt_congr hMGU e₁).trans e₂).trans e₃.symm

/-- **(v), at the cut entry of the first arrow**: `N` there does nothing inside the composite, up to
the sites of plain rays. By the naturality of the cut and the middle insertion. -/
theorem wiredCut_normAt_left (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (A, v) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g) :
    PlainSiteEquivalent (wiredCut hMGU A w v (normAt hMGU n A w f) g)
      (wiredCut hMGU A w v f g) := by
  have hfr := placedApart_fresh_two A A hn hap
  have hnf : IndexLt n ((A, w) :: Γ) := hn.mono fun c hc => by
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  have hX : IsArrow ((A, (n + 1, [])) :: Γ)
      (wiredCut hMGU A w (n, []) f (etaWires A.dual (n, []) (n + 1, []))) :=
    (cutIdentity_isArrow hMGU (placedApart_normAt hnf hf.apart) hf).perm
      (List.perm_append_singleton _ _)
  have hapX : PlacedApart ((A, (n + 1, [])) :: (A, v) :: (Γ ++ Δ)) :=
    hfr.sublist (.cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))
  have hwv : MLL.Apart (Below w) (Below v) := hap.head (A, v) List.mem_cons_self
  have hw : (swapReloc ((n + 1, []) : SequentVertex) w).MovesBelow (n + 1, []) w :=
    swapReloc_movesBelow (hfr.tail.head (A, w) List.mem_cons_self)
  have hv : (swapReloc ((n + 1, []) : SequentVertex) w).MovesBelow v v :=
    back_keeps (hn (A, v) (List.mem_cons_of_mem _ List.mem_cons_self)) (apart_comm hwv)
  have hfix : ∀ c ∈ Γ ++ Δ,
      (swapReloc ((n + 1, []) : SequentVertex) w).MovesBelow c.2 c.2 := fun c hc =>
    back_keeps (hn c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
      (apart_comm (hap.head c (List.mem_cons_of_mem _ hc)))
  have hΔ : Moves (swapReloc ((n + 1, []) : SequentVertex) w) ((A.dual, v) :: Δ)
      ((A.dual, v) :: Δ) :=
    .cons _ hv (Moves.of_fixed fun c hc => hfix c (List.mem_append_right _ hc))
  have e₁ := comp_relocate_single hMGU hapX hX.mem hg.mem hw hv
  rw [hg.relocate_self hΔ] at e₁
  -- the insertion
  have hins : PlacedApart ((A, w) :: (A, (n, [])) :: (A, (n + 1, [])) :: (A, v) :: Γ) := by
    refine placedApart_perm (List.perm_middle (l₁ := [(A, ((n, []) : SequentVertex)),
      (A, ((n + 1, []) : SequentVertex))]) (a := (A, w)) (l₂ := (A, v) :: Γ)) ?_
    exact hfr.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (List.sublist_append_left _ _)))))
  have e₂ := (PlainSiteEquivalent.of_equivalent (insert_identity_ctx hMGU hins hf g)).relocate
    (swapReloc ((n + 1, []) : SequentVertex) w)
  rw [(hf.comp hMGU hap hg).relocate_self (Moves.of_fixed hfix)] at e₂
  exact e₁.trans e₂

/-- **(v), at the cut entry of the second arrow.** From the first, by commutativity. -/
theorem wiredCut_normAt_right (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (A, v) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g) :
    PlainSiteEquivalent (wiredCut hMGU A w v f (normAt hMGU n A.dual v g))
      (wiredCut hMGU A w v f g) := by
  have hf' : IsArrow ((A.dual.dual, w) :: Γ) f := by
    rw [Formula.dual_dual]
    exact hf
  have p : ((A, w) :: (A, v) :: (Γ ++ Δ)).Perm ((A, v) :: (A, w) :: (Δ ++ Γ)) :=
    (List.Perm.swap _ _ _).trans ((List.perm_append_comm.cons _).cons _)
  have hap' : PlacedApart ((A.dual, v) :: (A.dual, w) :: (Δ ++ Γ)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _) (placedApart_perm p hap)
  have hn' : IndexLt n ((A.dual, v) :: (A.dual, w) :: (Δ ++ Γ)) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | h | h
    · exact hn (A, v) (by simp)
    · exact hn (A, w) (by simp)
    · exact hn c (by simp [h])
    · exact hn c (by simp [h])
  have hng : IndexLt n ((A.dual, v) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | h
    · exact hn (A, v) (by simp)
    · exact hn c (by simp [h])
  have hg' := normAt_isArrow hMGU hng hg
  have e₁ := PlainSiteEquivalent.of_equivalent (comp_comm hMGU hap hf hg')
  have e₂ := wiredCut_normAt_left hMGU hap' hn' hg hf'
  have e₃ := PlainSiteEquivalent.of_equivalent (comp_comm hMGU hap hf hg)
  exact (e₁.trans e₂).trans e₃.symm

/-- **(ii) `N` at two distinct entries commute**, up to the sites of plain rays, whatever the
levels. `N` at the one is a cut and a relocation, and `N` at the other goes through both. -/
theorem normAt_comm (hn : IndexLt n ((C, w) :: (D, u) :: Γ))
    (hm : IndexLt m ((C, w) :: (D, u) :: Γ)) (hf : IsArrow ((C, w) :: (D, u) :: Γ) f) :
    PlainSiteEquivalent (normAt hMGU n D u (normAt hMGU m C w f))
      (normAt hMGU m C w (normAt hMGU n D u f)) := by
  have hf' : IsArrow ((D, u) :: (C, w) :: Γ) f := hf.perm (List.Perm.swap _ _ _)
  have hswap : ∀ {k : Nat}, IndexLt k ((C, w) :: (D, u) :: Γ) →
      IndexLt k ((D, u) :: (C, w) :: Γ) := fun h c hc =>
    h c ((List.Perm.swap (D, u) (C, w) Γ).mem_iff.mpr hc)
  -- a level above the two addresses of the first
  let k := max n (m + 2)
  have hk : IndexLt k ((C, w) :: (D, u) :: Γ) := fun c hc =>
    Nat.lt_of_lt_of_le (hn c hc) (Nat.le_max_left _ _)
  have hap := placedApart_normAt hm hf.apart
  have hX : IsArrow ((D, u) :: (Γ ++ [(C, (m + 1, []))]))
      (wiredCut hMGU C w (m, []) f (etaWires C.dual (m, []) (m + 1, []))) :=
    cutIdentity_isArrow hMGU hap hf
  have hback : Moves (swapReloc ((m + 1, []) : SequentVertex) w)
      ((D, u) :: (Γ ++ [(C, (m + 1, []))])) ((D, u) :: (Γ ++ [(C, w)])) := moves_back_append hap
  have hηa : MLL.Apart (Below ((m, []) : SequentVertex)) (Below ((m + 1, []) : SequentVertex)) :=
    apart_of_index (by show m ≠ m + 1; omega)
  have hη : IsArrow ((C.dual, (m, [])) :: [(C, (m + 1, []))])
      (etaWires C.dual (m, []) (m + 1, [])) := (etaWires_isAdmissibleArrow C hηa).arrow
  have hap₁ : PlacedApart ((C, w) :: (C, (m, [])) :: (D, u) :: (Γ ++ [(C, (m + 1, []))])) :=
    identity_placedApart hap
  have hk₁ : IndexLt k ((C, w) :: (C, (m, [])) :: (D, u) :: (Γ ++ [(C, (m + 1, []))])) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | h | rfl
    · exact hk _ (by simp)
    · show m < k
      omega
    · exact hk _ (by simp)
    · exact hk c (by simp [h])
    · show m + 1 < k
      omega
  have e₁ := normAt_wiredCut_left hMGU hap₁ hk₁ hf hη
  have hk₂ : IndexLt k ((D, u) :: (Γ ++ [(C, (m + 1, []))])) := hk₁.mono fun c hc =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  have hk₃ : IndexLt k ((D, u) :: (Γ ++ [(C, w)])) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | h | rfl
    · exact hk _ (by simp)
    · exact hk c (by simp [h])
    · exact hk _ (by simp)
  have e₂ := normAt_relocate hMGU hk₂ hk₃ hX hback
  have hNf : IsArrow ((D, u) :: (C, w) :: Γ) (normAt hMGU m C w f) :=
    (normAt_isArrow hMGU hm hf).perm (List.Perm.swap _ _ _)
  have e₃ := normAt_level hMGU (hswap hk) (hswap hn) hNf
  have e₄ : PlainSiteEquivalent (normAt hMGU m C w (normAt hMGU k D u f))
      (normAt hMGU m C w (normAt hMGU n D u f)) :=
    normAt_congr hMGU (normAt_level hMGU (hswap hn) (hswap hk) hf')
  exact (e₃.trans (e₂.trans (e₁.relocate _))).trans e₄

end Composition

/-! ## `N` at a list of entries -/

section Lists

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`N` at a list of entries**, one after the other. -/
noncomputable def normList (n : Nat) : Placement → RawConstellation signature →
    RawConstellation signature
  | [], f => f
  | c :: cs, f => normList n cs (normAt hMGU n c.1 c.2 f)

variable {n m : Nat} {Γ : Placement} {f f' : RawConstellation signature}

theorem IndexLt.perm {Θ Θ' : Placement} (p : Θ.Perm Θ') (h : IndexLt n Θ) : IndexLt n Θ' :=
  fun c hc => h c (p.mem_iff.mpr hc)

theorem normList_append : ∀ (cs ds : Placement) (f : RawConstellation signature),
    normList hMGU n (cs ++ ds) f = normList hMGU n ds (normList hMGU n cs f)
  | [], _, _ => rfl
  | _ :: cs, ds, _ => normList_append cs ds _

/-- **It is an arrow** over the same placement. -/
theorem normList_isArrow : ∀ (cs : Placement) {Γ : Placement} {f : RawConstellation signature},
    IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f → IsArrow (cs ++ Γ) (normList hMGU n cs f)
  | [], _, _, _, hf => hf
  | c :: cs, Γ, f, hn, hf => by
      have p : (cs ++ c :: Γ).Perm (c :: (cs ++ Γ)) := List.perm_middle
      exact (normList_isArrow cs (hn.perm p.symm)
        ((normAt_isArrow hMGU hn hf).perm p.symm)).perm p

/-- **(i) At the entries that are not in the list it has the active rays that the arrow has.** -/
theorem hasSiteRay_normList : ∀ (cs : Placement) {Γ : Placement}
    {f : RawConstellation signature}, IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      ∀ {c : Formula × SequentVertex}, c ∈ Γ → ∀ {s : Bool} {ℓ : StableSite},
        formulaSites c.1 c.2 ℓ → (HasSiteRay (normList hMGU n cs f) s ℓ ↔ HasSiteRay f s ℓ)
  | [], _, _, _, _, _, _, _, _, _ => Iff.rfl
  | d :: cs, Γ, f, hn, hf, c, hc, s, ℓ, hℓ => by
      have p : (cs ++ d :: Γ).Perm (d :: (cs ++ Γ)) := List.perm_middle
      have h₁ := hasSiteRay_normList cs (hn.perm p.symm)
        ((normAt_isArrow hMGU hn hf).perm p.symm) (List.mem_cons_of_mem _ hc) (s := s) hℓ
      exact h₁.trans (hasSiteRay_normAt hMGU hn hf (List.mem_append_right _ hc) hℓ)

theorem admissibleAt_normList_iff (cs : Placement) (hn : IndexLt n (cs ++ Γ))
    (hf : IsArrow (cs ++ Γ) f) {c : Formula × SequentVertex} (hc : c ∈ Γ) :
    AdmissibleAt c.1 c.2 (normList hMGU n cs f) ↔ AdmissibleAt c.1 c.2 f := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact forall_congr' fun ℓ => forall_congr' fun hℓ => forall_congr' fun s => by
    rw [hasSiteRay_normList hMGU cs hn hf hc hℓ]

/-- **(iii) It is admissible at every entry of the list**, for every arrow. -/
theorem admissibleAt_normList : ∀ (cs : Placement) {Γ : Placement}
    {f : RawConstellation signature}, IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      ∀ c ∈ cs, AdmissibleAt c.1 c.2 (normList hMGU n cs f)
  | d :: cs, Γ, f, hn, hf, c, hc => by
      have p : (cs ++ d :: Γ).Perm (d :: (cs ++ Γ)) := List.perm_middle
      have hg := (normAt_isArrow hMGU hn hf).perm p.symm
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (admissibleAt_normList_iff hMGU cs (hn.perm p.symm) hg List.mem_cons_self).mpr
          (admissibleAt_normAt hMGU hn hf)
      · exact admissibleAt_normList cs (hn.perm p.symm) hg c hc

/-- **(iv) It respects the equality of arrows**; nothing is asked. -/
theorem normList_congr : ∀ (cs : Placement) {f f' : RawConstellation signature},
    PlainSiteEquivalent f f' →
      PlainSiteEquivalent (normList hMGU n cs f) (normList hMGU n cs f')
  | [], _, _, h => h
  | _ :: cs, _, _, h => normList_congr cs (normAt_congr hMGU h)

/-- **And presentations.** -/
theorem normList_congr_equivalent : ∀ (cs : Placement) {f f' : RawConstellation signature},
    f.PresentationEquivalent f' →
      (normList hMGU n cs f).PresentationEquivalent (normList hMGU n cs f')
  | [], _, _, h => h
  | _ :: cs, _, _, h => normList_congr_equivalent cs (normAt_congr_equivalent hMGU h)

/-- **(iii) An arrow admissible at the entries of the list is fixed**, up to presentation. -/
theorem normList_equivalent : ∀ (cs : Placement) {Γ : Placement}
    {f : RawConstellation signature}, IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      (∀ c ∈ cs, AdmissibleAt c.1 c.2 f) → (normList hMGU n cs f).PresentationEquivalent f
  | [], _, _, _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | c :: cs, Γ, f, hn, hf, ha => by
      have p : (cs ++ c :: Γ).Perm (c :: (cs ++ Γ)) := List.perm_middle
      obtain ⟨e₁⟩ := normList_congr_equivalent hMGU cs
        (normAt_equivalent hMGU hn hf (ha c List.mem_cons_self))
      obtain ⟨e₂⟩ := normList_equivalent cs (hn.perm p.symm) (hf.perm p.symm)
        fun d hd => ha d (List.mem_cons_of_mem _ hd)
      exact ⟨e₁.trans e₂⟩

/-- **(iii) `N` at a list of entries fixes exactly the arrows that are admissible at them.** -/
theorem normList_same_iff (cs : Placement) (hn : IndexLt n (cs ++ Γ)) (hf : IsArrow (cs ++ Γ) f) :
    PlainSiteEquivalent (normList hMGU n cs f) f ↔ ∀ c ∈ cs, AdmissibleAt c.1 c.2 f :=
  ⟨fun e c hc => (admissibleAt_plainSite e).mp (admissibleAt_normList hMGU cs hn hf c hc),
    fun ha => PlainSiteEquivalent.of_equivalent (normList_equivalent hMGU cs hn hf ha)⟩

/-- **(i) It is idempotent**, up to presentation. -/
theorem normList_idem (cs : Placement) (hn : IndexLt n (cs ++ Γ)) (hm : IndexLt m (cs ++ Γ))
    (hf : IsArrow (cs ++ Γ) f) :
    (normList hMGU n cs (normList hMGU m cs f)).PresentationEquivalent (normList hMGU m cs f) :=
  normList_equivalent hMGU cs hn (normList_isArrow hMGU cs hm hf)
    (admissibleAt_normList hMGU cs hm hf)

/-- **The level is immaterial**, up to the sites of plain rays. -/
theorem normList_level : ∀ (cs : Placement) {Γ : Placement} {f : RawConstellation signature},
    IndexLt n (cs ++ Γ) → IndexLt m (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      PlainSiteEquivalent (normList hMGU m cs f) (normList hMGU n cs f)
  | [], _, _, _, _, _ => PlainSiteEquivalent.refl _
  | c :: cs, Γ, f, hn, hm, hf => by
      have p : (cs ++ c :: Γ).Perm (c :: (cs ++ Γ)) := List.perm_middle
      exact (normList_congr hMGU cs (normAt_level hMGU hn hm hf)).trans
        (normList_level cs (hn.perm p.symm) (hm.perm p.symm)
          ((normAt_isArrow hMGU hn hf).perm p.symm))

/-- **(ii) The order of the entries is immaterial**, up to the sites of plain rays. -/
theorem normList_perm {cs cs' : Placement} (p : cs.Perm cs') : ∀ {Γ : Placement}
    {f : RawConstellation signature}, IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      PlainSiteEquivalent (normList hMGU n cs f) (normList hMGU n cs' f) := by
  induction p with
  | nil => exact fun _ _ => PlainSiteEquivalent.refl _
  | @cons c cs cs' p ih =>
      intro Γ f hn hf
      have q : (cs ++ c :: Γ).Perm (c :: (cs ++ Γ)) := List.perm_middle
      exact ih (hn.perm q.symm) ((normAt_isArrow hMGU hn hf).perm q.symm)
  | swap c d cs =>
      intro Γ f hn hf
      exact normList_congr hMGU cs (normAt_comm hMGU hn hn hf)
  | trans p₁ p₂ ih₁ ih₂ =>
      intro Γ f hn hf
      exact (ih₁ hn hf).trans (ih₂ (hn.perm (p₁.append_right Γ)) (hf.perm (p₁.append_right Γ)))

/-- **(iv) It commutes with relocation**, up to the sites of plain rays. -/
theorem normList_relocate : ∀ {cs cs' Γ Γ' : Placement} {f : RawConstellation signature}
    {ρ : SiteRelocation}, IndexLt n (cs ++ Γ) → IndexLt m (cs' ++ Γ') → IsArrow (cs ++ Γ) f →
      Moves ρ cs cs' → Moves ρ Γ Γ' →
        PlainSiteEquivalent (normList hMGU m cs' (ρ.relocate f))
          (ρ.relocate (normList hMGU n cs f))
  | [], _, _, _, _, _, _, _, _, .nil, _ => PlainSiteEquivalent.refl _
  | (C, w) :: cs, (_, w') :: cs', Γ, Γ', f, ρ, hn, hm, hf, .cons _ hw t, hΓ => by
      have p : (cs ++ (C, w) :: Γ).Perm ((C, w) :: (cs ++ Γ)) := List.perm_middle
      have p' : (cs' ++ (C, w') :: Γ').Perm ((C, w') :: (cs' ++ Γ')) := List.perm_middle
      have e₁ := normAt_relocate hMGU hn hm hf (.cons C hw (t.append hΓ))
      exact (normList_congr hMGU cs' e₁).trans (normList_relocate (hn.perm p.symm)
        (hm.perm p'.symm) ((normAt_isArrow hMGU hn hf).perm p.symm) t (.cons C hw hΓ))

/-- **(v), at a list of entries of the first arrow that are not cut**: `N` there goes inside the
composite, up to the sites of plain rays. -/
theorem normList_wiredCut_left {A : Formula} {w v : SequentVertex} {Δ : Placement}
    {g : RawConstellation signature} (hg : IsArrow ((A.dual, v) :: Δ) g) :
    ∀ (cs : Placement) {Γ : Placement} {f : RawConstellation signature},
      PlacedApart ((A, w) :: (A, v) :: ((cs ++ Γ) ++ Δ)) →
        IndexLt n ((A, w) :: (A, v) :: ((cs ++ Γ) ++ Δ)) → IsArrow ((A, w) :: (cs ++ Γ)) f →
          PlainSiteEquivalent (normList hMGU n cs (wiredCut hMGU A w v f g))
            (wiredCut hMGU A w v (normList hMGU n cs f) g)
  | [], _, _, _, _, _ => PlainSiteEquivalent.refl _
  | c :: cs, Γ, f, hap, hn, hf => by
      have p : (cs ++ c :: Γ).Perm (c :: (cs ++ Γ)) := List.perm_middle
      have q : ((A, w) :: (A, v) :: (c :: (cs ++ Γ) ++ Δ)).Perm
          ((A, w) :: (A, v) :: ((cs ++ c :: Γ) ++ Δ)) :=
        ((p.symm.append_right Δ).cons _).cons _
      have e₁ := normAt_wiredCut_left hMGU hap hn hf hg
      have hnf : IndexLt n (c :: (A, w) :: (cs ++ Γ)) := by
        intro d hd
        simp only [List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | rfl | h | h
        · exact hn _ (by simp)
        · exact hn _ (by simp)
        · exact hn d (by simp [h])
        · exact hn d (by simp [h])
      have hf' : IsArrow ((A, w) :: (cs ++ c :: Γ)) (normAt hMGU n c.1 c.2 f) :=
        (normAt_isArrow hMGU hnf (hf.perm (List.Perm.swap _ _ _))).perm
          ((List.Perm.swap _ _ _).trans (p.symm.cons _))
      exact (normList_congr hMGU cs e₁).trans (normList_wiredCut_left hg cs
        (placedApart_perm q hap) (hn.perm q) hf')

/-- **(v), at a list of entries of the second arrow that are not cut.** -/
theorem normList_wiredCut_right {A : Formula} {w v : SequentVertex} {Γ : Placement}
    {f : RawConstellation signature} (hf : IsArrow ((A, w) :: Γ) f) :
    ∀ (cs : Placement) {Δ : Placement} {g : RawConstellation signature},
      PlacedApart ((A, w) :: (A, v) :: (Γ ++ (cs ++ Δ))) →
        IndexLt n ((A, w) :: (A, v) :: (Γ ++ (cs ++ Δ))) → IsArrow ((A.dual, v) :: (cs ++ Δ)) g →
          PlainSiteEquivalent (normList hMGU n cs (wiredCut hMGU A w v f g))
            (wiredCut hMGU A w v f (normList hMGU n cs g))
  | [], _, _, _, _, _ => PlainSiteEquivalent.refl _
  | c :: cs, Δ, g, hap, hn, hg => by
      have p : (cs ++ c :: Δ).Perm (c :: (cs ++ Δ)) := List.perm_middle
      have q : ((A, w) :: (A, v) :: (Γ ++ (c :: cs ++ Δ))).Perm
          ((A, w) :: (A, v) :: (Γ ++ (cs ++ c :: Δ))) :=
        ((p.symm.append_left Γ).cons _).cons _
      have r : ((A, w) :: (A, v) :: (Γ ++ (c :: cs ++ Δ))).Perm
          ((A, w) :: (A, v) :: c :: (Γ ++ (cs ++ Δ))) :=
        ((List.perm_middle (l₁ := Γ) (a := c) (l₂ := cs ++ Δ)).cons _).cons _
      have e₁ := normAt_wiredCut_right hMGU (placedApart_perm r hap) (hn.perm r) hf hg
      have hng : IndexLt n (c :: (A.dual, v) :: (cs ++ Δ)) := by
        intro d hd
        simp only [List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | rfl | h | h
        · exact hn _ (by simp)
        · exact hn (A, v) (by simp)
        · exact hn d (by simp [h])
        · exact hn d (by simp [h])
      have hg' : IsArrow ((A.dual, v) :: (cs ++ c :: Δ)) (normAt hMGU n c.1 c.2 g) :=
        (normAt_isArrow hMGU hng (hg.perm (List.Perm.swap _ _ _))).perm
          ((List.Perm.swap _ _ _).trans (p.symm.cons _))
      exact (normList_congr hMGU cs e₁).trans (normList_wiredCut_right hf cs
        (placedApart_perm q hap) (hn.perm q) hg')

end Lists

/-! ## `N` at every entry -/

section All

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`N f`**, for an arrow `f` over `Θ`: `N` at every entry of `Θ`, one after the other. -/
noncomputable def norm (Θ : Placement) (f : RawConstellation signature) :
    RawConstellation signature :=
  normList hMGU (freshIndex Θ) Θ f

variable {n : Nat} {Θ Θ' : Placement} {f f' : RawConstellation signature}

theorem indexLt_append_nil (h : IndexLt n Θ) : IndexLt n (Θ ++ []) := by
  rw [List.append_nil]
  exact h

theorem isArrow_append_nil (h : IsArrow Θ f) : IsArrow (Θ ++ []) f := by
  rw [List.append_nil]
  exact h

/-- **At any level**, up to the sites of plain rays. -/
theorem normList_same_norm (hn : IndexLt n Θ) (hf : IsArrow Θ f) :
    PlainSiteEquivalent (normList hMGU n Θ f) (norm hMGU Θ f) :=
  normList_level hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ)) (indexLt_append_nil hn)
    (isArrow_append_nil hf)

theorem norm_isArrow (hf : IsArrow Θ f) : IsArrow Θ (norm hMGU Θ f) := by
  have h := normList_isArrow hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ))
    (isArrow_append_nil hf)
  rwa [List.append_nil] at h

/-- **(iii) `N f` is an admissible arrow**, for every arrow `f`. -/
theorem norm_isAdmissibleArrow (hf : IsArrow Θ f) : IsAdmissibleArrow Θ (norm hMGU Θ f) :=
  ⟨norm_isArrow hMGU hf, admissibleAt_normList hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ))
    (isArrow_append_nil hf)⟩

/-- **(iii) `N` fixes the admissible arrows**, up to presentation. -/
theorem norm_equivalent (hf : IsAdmissibleArrow Θ f) :
    (norm hMGU Θ f).PresentationEquivalent f :=
  normList_equivalent hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ))
    (isArrow_append_nil hf.arrow) hf.admissible

/-- **(iii) `N` fixes exactly the admissible arrows.** -/
theorem norm_same_iff (hf : IsArrow Θ f) :
    PlainSiteEquivalent (norm hMGU Θ f) f ↔ IsAdmissibleArrow Θ f :=
  ⟨fun e => (IsAdmissibleArrow.congr e).mp (norm_isAdmissibleArrow hMGU hf),
    fun h => PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU h)⟩

/-- **(i) `N` is idempotent**, up to presentation. -/
theorem norm_idem (hf : IsArrow Θ f) :
    (norm hMGU Θ (norm hMGU Θ f)).PresentationEquivalent (norm hMGU Θ f) :=
  norm_equivalent hMGU (norm_isAdmissibleArrow hMGU hf)

/-- **(iv) `N` respects the equality of arrows**; nothing is asked. -/
theorem norm_congr (h : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ f') :=
  normList_congr hMGU Θ h

/-- **(iv) `N` respects exchange**, up to the sites of plain rays. -/
theorem norm_perm (p : Θ.Perm Θ') (hf : IsArrow Θ f) :
    PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ' f) :=
  (normList_perm hMGU p (indexLt_append_nil (indexLt_freshIndex Θ)) (isArrow_append_nil hf)).trans
    (normList_same_norm hMGU ((indexLt_freshIndex Θ).perm p) (hf.perm p))

/-- **(iv) `N` commutes with relocation**, up to the sites of plain rays. -/
theorem norm_relocate {ρ : SiteRelocation} (hf : IsArrow Θ f) (hρ : Moves ρ Θ Θ') :
    PlainSiteEquivalent (norm hMGU Θ' (ρ.relocate f)) (ρ.relocate (norm hMGU Θ f)) :=
  normList_relocate hMGU (indexLt_append_nil (indexLt_freshIndex Θ))
    (indexLt_append_nil (indexLt_freshIndex Θ')) (isArrow_append_nil hf) hρ .nil

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {g : RawConstellation signature}

/-- **Inside a cut, `N` at all the entries of the first arrow is `N` at those that are not cut.** -/
theorem normList_cons_wiredCut_left (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (A, v) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g) :
    PlainSiteEquivalent (wiredCut hMGU A w v (normList hMGU n ((A, w) :: Γ) f) g)
      (wiredCut hMGU A w v (normList hMGU n Γ f) g) := by
  have hnf : IndexLt n ((A, w) :: Γ) := hn.mono fun c hc => by
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  have hap' : PlacedApart ((A, w) :: (A, v) :: ((Γ ++ []) ++ Δ)) := by
    rw [List.append_nil]
    exact hap
  have hn' : IndexLt n ((A, w) :: (A, v) :: ((Γ ++ []) ++ Δ)) := by
    rw [List.append_nil]
    exact hn
  have e₁ := normList_wiredCut_left hMGU hg Γ hap' hn'
    (by rw [List.append_nil]; exact normAt_isArrow hMGU hnf hf)
  have e₂ := normList_wiredCut_left hMGU hg Γ hap' hn' (by rw [List.append_nil]; exact hf)
  exact (e₁.symm.trans (normList_congr hMGU Γ (wiredCut_normAt_left hMGU hap hn hf hg))).trans e₂

/-- **And of the second arrow.** -/
theorem normList_cons_wiredCut_right (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (A, v) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g) :
    PlainSiteEquivalent (wiredCut hMGU A w v f (normList hMGU n ((A.dual, v) :: Δ) g))
      (wiredCut hMGU A w v f (normList hMGU n Δ g)) := by
  have hng : IndexLt n ((A.dual, v) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | h
    · exact hn (A, v) (by simp)
    · exact hn c (by simp [h])
  have hap' : PlacedApart ((A, w) :: (A, v) :: (Γ ++ (Δ ++ []))) := by
    rw [List.append_nil]
    exact hap
  have hn' : IndexLt n ((A, w) :: (A, v) :: (Γ ++ (Δ ++ []))) := by
    rw [List.append_nil]
    exact hn
  have e₁ := normList_wiredCut_right hMGU hf Δ hap' hn'
    (by rw [List.append_nil]; exact normAt_isArrow hMGU hng hg)
  have e₂ := normList_wiredCut_right hMGU hf Δ hap' hn' (by rw [List.append_nil]; exact hg)
  exact (e₁.symm.trans (normList_congr hMGU Δ (wiredCut_normAt_right hMGU hap hn hf hg))).trans e₂

/-- **(v) `N` respects composition**, up to the sites of plain rays, for all arrows. -/
theorem norm_wiredCut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    PlainSiteEquivalent (norm hMGU (Γ ++ Δ) (wiredCut hMGU A w v f g))
      (wiredCut hMGU A w v (norm hMGU ((A, w) :: Γ) f) (norm hMGU ((A.dual, v) :: Δ) g)) := by
  -- one level for the three arrows
  have hn : IndexLt (freshIndex ((A, w) :: (A, v) :: (Γ ++ Δ)))
      ((A, w) :: (A, v) :: (Γ ++ Δ)) := indexLt_freshIndex _
  generalize freshIndex ((A, w) :: (A, v) :: (Γ ++ Δ)) = n at hn
  have hnf : IndexLt n ((A, w) :: Γ) := hn.mono fun c hc => by
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  have hng : IndexLt n ((A.dual, v) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | h
    · exact hn (A, v) (by simp)
    · exact hn c (by simp [h])
  have hnc : IndexLt n (Γ ++ Δ) := hn.mono fun c hc =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  have hfg := hf.comp hMGU hap hg
  -- the left side, at the level `n`
  have e₁ := (normList_same_norm hMGU hnc hfg).symm
  rw [normList_append] at e₁
  have hap₁ : PlacedApart ((A, w) :: (A, v) :: ((Γ ++ []) ++ Δ)) := by
    rw [List.append_nil]
    exact hap
  have hn₁ : IndexLt n ((A, w) :: (A, v) :: ((Γ ++ []) ++ Δ)) := by
    rw [List.append_nil]
    exact hn
  have e₂ := normList_congr hMGU (n := n) Δ
    (normList_wiredCut_left hMGU hg Γ hap₁ hn₁ (by rw [List.append_nil]; exact hf))
  have hΓf : IsArrow ((A, w) :: Γ) (normList hMGU n Γ f) :=
    ((normList_isArrow hMGU Γ (Γ := [(A, w)]) (hnf.perm (List.perm_append_singleton _ _).symm)
      (hf.perm (List.perm_append_singleton _ _).symm))).perm (List.perm_append_singleton _ _)
  have hap₂ : PlacedApart ((A, w) :: (A, v) :: (Γ ++ (Δ ++ []))) := by
    rw [List.append_nil]
    exact hap
  have hn₂ : IndexLt n ((A, w) :: (A, v) :: (Γ ++ (Δ ++ []))) := by
    rw [List.append_nil]
    exact hn
  have e₃ := normList_wiredCut_right hMGU hΓf Δ hap₂ hn₂ (by rw [List.append_nil]; exact hg)
  -- the right side
  have hΔg : IsArrow ((A.dual, v) :: Δ) (normList hMGU n ((A.dual, v) :: Δ) g) := by
    have h := normList_isArrow hMGU ((A.dual, v) :: Δ) (indexLt_append_nil hng)
      (isArrow_append_nil hg)
    rwa [List.append_nil] at h
  have e₄ := normList_cons_wiredCut_right hMGU hap hn hΓf hg
  have e₅ := normList_cons_wiredCut_left hMGU hap hn hf hΔg
  have e₆ := comp_congr hMGU (B := A) (b := w) (b' := v)
    (normList_same_norm hMGU hnf hf) (normList_same_norm hMGU hng hg)
  exact e₁.trans (e₂.trans (e₃.trans (e₄.symm.trans (e₅.symm.trans e₆))))

end All

end TranscendentalSyntax.MLL.ProbeNormalisation
