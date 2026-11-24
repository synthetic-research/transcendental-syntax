import Probe.MultiplicativeTensor

/-!
# Probe (research only, #58 C3): the cut at a tensor, and interchange (P1)

Track P, stage P1: the reduction of the cut between a tensor and a par, for arbitrary members of the
localised stellar model, and the interchange of the tensor with the composition of morphisms. The
setting is M0 and M1 (`Probe/MultiplicativePar.lean`, `Probe/MultiplicativeTensor.lean`).

**The `⊗`/`⅋` step, at one address** (`frozenCut_tensor`). Let `f` be a member of `⊢ C, Γ` and `g`
one of `⊢ D, Δ`, with `C` and `D` at the children of `w`, and let `h` be a member of
`⊢ (C ⊗ D)^⊥, Λ`, with `(C ⊗ D)^⊥` at `w`, everything apart. By M0 `h` is also a member of
`⊢ C^⊥, D^⊥, Λ`, with the two at the children. The frozen cut of the union `f ⊎ g` with `h` at the
sites of `C ⊗ D` is the frozen cut of `h` with `f` at `C` and then with `g` at `D`, in either order,
**up to presentation**. The coherence of two cuts (`two_cuts_coherent`) makes both sides one frozen
contraction, at the sites of `C` and `D` together.

**The step, wired** (`wiredCut_tensor`). The same with `(C ⊗ D)^⊥` at another address `v`: the wired
cut along `C ⊗ D` of `f ⊎ g` with `h` is the wired cut of `h` along `C` with `f` and then along `D`
with `g`, in either order, **up to presentation**. The wiring of `C ⊗ D` is the wirings of `C` and
of `D` side by side (`wiring_tensor`), so the first cut is the two cuts with the wirings, side by
side (`frozenCut_union`), and the second is the step at one address.

**Cuts of unions** (`frozenCut_union`, `wiredCut_union`). For constellations located on two sides
with apart sites, the cut of two unions is the union of the two cuts, **up to presentation**. No
member, no admissibility and no partner condition: only C7a and where the constellations are
located. The wired cut along `C ⅋ D` is the same constellation as along `C ⊗ D` (`wiredCut_par`).

**Interchange** (`tensor_interchange`, `par_interchange`, `tensorMor_rootComp`, `parMor_rootComp`).
For `f : A → B`, `g : B → C`, `f' : A' → B'` and `g' : B' → C'`, the composite along `B ⊗ B'` of
`f ⊗ f'` and `g ⊗ g'` is the tensor of the composites, and the same for the par, with no
admissibility:
- at addresses, with the four morphisms at the children, **up to presentation** (only the locations
  are used);
- at the roots, for the composition `rootComp` and the tensor `tensorMor`, up to
  `PlainSiteEquivalent`, as the two sides put their interfaces at different addresses.

`hMGU` appears where a cut does. **Not claimed:** anything about non-located constellations; the
units of the tensor, which the MLL here does not have. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.BlockFacts (placedSites_singleton placedSites_append)
open LocalisedStellar.FrozenCutStages (siteOr)
open LocalisedStellar.FrozenCutCoherence (frozenCut frozenContraction frozenContraction_equivalent
  frozenContraction_disjointUnion frozenContraction_siteOr_left frozenContraction_siteOr_right)
open LocalisedStellar.TreeExecution (siteColours noSelectedRay_of_apart freeze_located
  contracted_located)
open LocalisedStellar.CutWiring (cutWirePairs placed_cutWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_comm
  relocate_congr_located)
open LocalisedStellar.BlockFacts (relocTrans relocTrans_map)
open ProbeFormulaAssociativity (located_disjointUnion)
open ProbeFrozenCut (placed_perm placedApart_perm placedApart_of_snd_sublist two_cuts_coherent
  disjointUnion_interchange frozenCut_congr wiring wiredCut placed_wiring cut_closure IsMorphism
  rootComp rootOut rootIn rootOut_moves rootIn_moves rootComp_apart comp_relocate tableReloc
  tableIndex tableIndex_of_getElem? movesBelow_of_moves_pair)

/-! ## The `⊗`/`⅋` step, at one address -/

section Step

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w v : SequentVertex} {Γ Δ Λ : Placement}
  {f g h : RawConstellation signature}

/-- **The `⊗`/`⅋` step, at one address.** Let `f` be a member of `⊢ C, Γ`, `g` one of `⊢ D, Δ`, with
`C` and `D` at the children of `w`, and `h` one of `⊢ (C ⊗ D)^⊥, Λ`, with `(C ⊗ D)^⊥` at `w`, which
is the same as one of `⊢ C^⊥, D^⊥, Λ` at the children (M0). The frozen cut at the sites of `C ⊗ D`
of the union `f ⊎ g` with `h` is the two frozen cuts of `h`, with `f` at `C` and with `g` at `D`, in
either order, up to presentation. No admissibility: both sides are one contraction, by the coherence
of two cuts (`two_cuts_coherent`). -/
theorem frozenCut_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ (Λ ++ Δ))))
    (hf : placed ((C, child w .left) :: Γ) f) (hg : placed ((D, child w .right) :: Δ) g)
    (hh : placed (((Formula.tensor C D).dual, w) :: Λ) h) :
    (frozenCut hMGU (formulaSites (.tensor C D) w) (f.disjointUnion g) h).PresentationEquivalent
        (frozenCut hMGU (formulaSites D (child w .right))
          (frozenCut hMGU (formulaSites C (child w .left)) f h) g) ∧
      (frozenCut hMGU (formulaSites (.tensor C D) w) (f.disjointUnion g) h).PresentationEquivalent
        (frozenCut hMGU (formulaSites C (child w .left)) f
          (frozenCut hMGU (formulaSites D (child w .right)) h g)) := by
  have hapΛ : PlacedApart ((.par C.dual D.dual, w) :: Λ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons w ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))) hap
  have hh' : placed ((C.dual, child w .left) :: (D.dual, child w .right) :: Λ) h := by
    rw [placed_par_cons hMGU hapΛ]
    exact hh
  have hg' : placed ((D.dual.dual, child w .right) :: Δ) g := by
    rw [Formula.dual_dual]
    exact hg
  obtain ⟨⟨e₁⟩, ⟨e₂⟩, -⟩ := two_cuts_coherent hMGU (A := C) (B := D.dual) (w := child w .left)
    (v := child w .right) (Γ := Γ) (Δ' := Λ) (Δ := Δ) (placedApart_children hap) hf hh' hg'
  -- the cut at the tensor is the simultaneous contraction
  obtain ⟨a⟩ := frozenContraction_equivalent hMGU (L := formulaSites (.tensor C D) w)
    ⟨(RawConstellation.disjointUnion_assoc f g h).trans
      (((RawConstellation.PresentationEquiv.refl f).disjointUnion
        (RawConstellation.disjointUnion_comm g h)).trans
        (RawConstellation.disjointUnion_assoc f h g).symm)⟩
  rw [formulaSites_dual] at e₁ e₂
  exact ⟨⟨a.trans e₁.symm⟩, ⟨a.trans e₂.symm⟩⟩

end Step

/-! ## Cuts of unions -/

section Unions

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {u v : SequentVertex} {L L' S S' : StableSite → Prop}
  {X X' Y Y' f f' g g' : RawConstellation signature}

/-- **A frozen contraction of a located constellation is located there.** -/
theorem located_frozenContraction (hX : Located S X) : Located S (frozenContraction hMGU L X) :=
  freeze_located (contracted_located hMGU (hX.mono fun _ h => .inr h))

/-- **The frozen cut of two unions is the union of two frozen cuts**, up to presentation: let `X`
and `Y` be located at `S`, and `X'` and `Y'` at `S'`, apart, with `L'` apart from `S` and `L` from
`S'`. Then the cut of `X ⊎ X'` with `Y ⊎ Y'` at `L ∪ L'` is the cut of `X` with `Y` at `L`, beside
the cut of `X'` with `Y'` at `L'`. Locality (C7a); no member, no partner condition. -/
theorem frozenCut_union (hS : MLL.Apart S S') (hL : MLL.Apart L S') (hL' : MLL.Apart L' S)
    (hX : Located S X) (hY : Located S Y) (hX' : Located S' X') (hY' : Located S' Y') :
    (frozenCut hMGU (siteOr L L') (X.disjointUnion X')
      (Y.disjointUnion Y')).PresentationEquivalent
      ((frozenCut hMGU L X Y).disjointUnion (frozenCut hMGU L' X' Y')) := by
  have h := located_disjointUnion hX hY
  have h' := located_disjointUnion hX' hY'
  obtain ⟨a⟩ := frozenContraction_equivalent hMGU (L := siteOr L L')
    ⟨disjointUnion_interchange X X' Y Y'⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion hMGU (L := siteOr L L')
    (noLinkAcross_of_apart hS h h' (siteColours (siteOr L L')))
  obtain ⟨c⟩ := frozenContraction_siteOr_right hMGU (K := L) (K' := L')
    (noSelectedRay_of_apart hL' h)
  obtain ⟨d⟩ := frozenContraction_siteOr_left hMGU (K := L) (K' := L')
    (noSelectedRay_of_apart hL h')
  exact ⟨(a.trans b).trans (c.disjointUnion d)⟩

/-- **The wiring of a tensor is the wirings of its premises, side by side.** -/
theorem wiring_tensor (C D : Formula) (u v : SequentVertex) :
    (wiring (.tensor C D) u v).PresentationEquivalent
      ((wiring C (child u .left) (child v .left)).disjointUnion
        (wiring D (child u .right) (child v .right))) :=
  ⟨ofPairsAppend (cutWirePairs C (child u .left) (child v .left))
    (cutWirePairs D (child u .right) (child v .right))⟩

/-- **A wiring is located at its two ends.** -/
theorem located_wiring {C : Formula} (huv : MLL.Apart (Below u) (Below v)) :
    Located (siteOr (formulaSites C u) (formulaSites C v)) (wiring C u v) := by
  refine (placed_cutWires C huv).1.2.mono fun ℓ h => ?_
  rw [placedSites_cons, placedSites_singleton, formulaSites_dual] at h
  exact h

/-- **The wired cut of two unions at a tensor is the union of the two wired cuts**, up to
presentation: for `f`, `g` located at `S` and `f'`, `g'` at `S'`, and the interfaces `u` and `v` of
the tensor with the sites of `C` at the left children in `S`, those of `D` at the right ones in
`S'`, and `S` and `S'` apart. No member. The wired cut at the par of the two is the same
constellation (`wiredCut_par`). -/
theorem wiredCut_union (huv : MLL.Apart (Below u) (Below v)) (hS : MLL.Apart S S')
    (hCu : ∀ ℓ, formulaSites C (child u .left) ℓ → S ℓ)
    (hCv : ∀ ℓ, formulaSites C (child v .left) ℓ → S ℓ)
    (hDu : ∀ ℓ, formulaSites D (child u .right) ℓ → S' ℓ)
    (hDv : ∀ ℓ, formulaSites D (child v .right) ℓ → S' ℓ)
    (hf : Located S f) (hg : Located S g) (hf' : Located S' f') (hg' : Located S' g') :
    (wiredCut hMGU (.tensor C D) u v (f.disjointUnion f')
      (g.disjointUnion g')).PresentationEquivalent
      ((wiredCut hMGU C (child u .left) (child v .left) f g).disjointUnion
        (wiredCut hMGU D (child u .right) (child v .right) f' g')) := by
  have hK : Located S (wiring C (child u .left) (child v .left)) :=
    (located_wiring (apart_children_four huv _ _)).mono fun ℓ h => h.elim (hCu ℓ) (hCv ℓ)
  have hK' : Located S' (wiring D (child u .right) (child v .right)) :=
    (located_wiring (apart_children_four huv _ _)).mono fun ℓ h => h.elim (hDu ℓ) (hDv ℓ)
  -- the first cut
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) u)
    ⟨RawConstellation.PresentationEquiv.refl (f.disjointUnion f')⟩ (wiring_tensor C D u v)
  obtain ⟨b⟩ := frozenCut_union hMGU (L := formulaSites C (child u .left))
    (L' := formulaSites D (child u .right)) hS (fun ℓ h h' => hS ℓ (hCu ℓ h) h')
    (fun ℓ h h' => hS ℓ h' (hDu ℓ h)) hf hK hf' hK'
  -- the second cut
  obtain ⟨c⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) v) ⟨a.trans b⟩
    ⟨RawConstellation.PresentationEquiv.refl (g.disjointUnion g')⟩
  obtain ⟨d⟩ := frozenCut_union hMGU (L := formulaSites C (child v .left))
    (L' := formulaSites D (child v .right)) hS (fun ℓ h h' => hS ℓ (hCv ℓ h) h')
    (fun ℓ h h' => hS ℓ h' (hDv ℓ h))
    (located_frozenContraction hMGU (L := formulaSites C (child u .left))
      (located_disjointUnion hf hK)) hg
    (located_frozenContraction hMGU (L := formulaSites D (child u .right))
      (located_disjointUnion hf' hK')) hg'
  exact ⟨c.trans d⟩

/-- **The wired cut at a par is the wired cut at the tensor of the same premises**, the same
constellation: the two have the same leaf sites and the same wiring. -/
theorem wiredCut_par (C D : Formula) (u v : SequentVertex) (X Y : RawConstellation signature) :
    wiredCut hMGU (.par C D) u v X Y = wiredCut hMGU (.tensor C D) u v X Y := rfl

end Unions

/-! ## The `⊗`/`⅋` step, wired -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A C D : Formula} {w v : SequentVertex} {Γ Δ Λ : Placement}
  {X f g h : RawConstellation signature}

/-- **A member cut with the wiring is a member at the other end**, with any context. -/
theorem frozenCut_wiring_mem (hap : PlacedApart ((A, w) :: (A, v) :: Γ))
    (hX : placed ((A, w) :: Γ) X) :
    placed ((A, v) :: Γ) (frozenCut hMGU (formulaSites A w) X (wiring A w v)) := by
  have hapX : PlacedApart ((A, w) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have hapK : PlacedApart ((A.dual, w) :: [(A, v)]) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_nil]
    exact .cons_cons w (.cons_cons v (List.nil_sublist _))) hap
  have hapΓ : PlacedApart (Γ ++ [(A, v)]) :=
    placedApart_perm (List.perm_append_singleton (A, v) Γ).symm hap.tail
  exact placed_perm (List.perm_append_singleton (A, v) Γ)
    (cut_closure hMGU (Γ := Γ) (Δ := [(A, v)]) hapX hapK hapΓ hX (placed_wiring hap))

/-- **The addresses of the premises, for a tensor at two addresses.** -/
theorem tensor_addresses (hap : PlacedApart ((.tensor C D, w) :: (.tensor C D, v) ::
      (Γ ++ (Λ ++ Δ)))) :
    MLL.Apart (Below w) (Below v) ∧
      PlacedApart ((C, child w .left) :: (C, child v .left) :: Γ) ∧
      PlacedApart ((D, child w .right) :: (D, child v .right) :: Δ) ∧
      PlacedApart ((C, child w .left) :: (C, child v .left) :: Γ ++
        (D, child w .right) :: (D, child v .right) :: Δ) := by
  have hwv : MLL.Apart (Below w) (Below v) := hap.head _ List.mem_cons_self
  -- the children of `v` in its place, then those of `w`
  have h₁ : PlacedApart ((C, child v .left) :: (D, child v .right) ::
      (.tensor C D, w) :: (Γ ++ Δ)) := by
    have hq : PlacedApart ((.tensor C D, v) :: (.tensor C D, w) :: (Γ ++ Δ)) :=
      placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append]
        exact .cons_cons v (.cons_cons w ((List.Sublist.refl _).append
          (List.sublist_append_right _ _))))
        (placedApart_perm (List.Perm.swap (Formula.tensor C D, v) (Formula.tensor C D, w)
          (Γ ++ (Λ ++ Δ))) hap)
    exact placedApart_children hq
  have h₂ : PlacedApart ((C, child w .left) :: (D, child w .right) :: (C, child v .left) ::
      (D, child v .right) :: (Γ ++ Δ)) := by
    have p : ((C, child v .left) :: (D, child v .right) :: (Formula.tensor C D, w) ::
        (Γ ++ Δ)).Perm ((Formula.tensor C D, w) :: (C, child v .left) :: (D, child v .right) ::
          (Γ ++ Δ)) := List.perm_middle (l₁ := [(C, child v .left), (D, child v .right)])
    exact placedApart_children (placedApart_perm p h₁)
  have key : PlacedApart ((C, child w .left) :: (C, child v .left) :: Γ ++
      (D, child w .right) :: (D, child v .right) :: Δ) := by
    have p : ((C, child w .left) :: (D, child w .right) :: (C, child v .left) ::
        (D, child v .right) :: (Γ ++ Δ)).Perm ((C, child w .left) :: (C, child v .left) :: Γ ++
          (D, child w .right) :: (D, child v .right) :: Δ) := by
      refine .cons _ ?_
      refine (List.Perm.swap (C, child v .left) (D, child w .right) _).trans (.cons _ ?_)
      refine (List.Perm.cons (D, child w .right) (List.perm_middle (l₁ := Γ)
        (a := (D, child v .right)) (l₂ := Δ)).symm).trans ?_
      exact (List.perm_middle (l₁ := Γ) (a := (D, child w .right))
        (l₂ := (D, child v .right) :: Δ)).symm
    exact placedApart_perm p h₂
  refine ⟨hwv, (List.pairwise_append.mp key).1, (List.pairwise_append.mp key).2.1, key⟩

/-- **The `⊗`/`⅋` step, wired.** Let `f` be a member of `⊢ C, Γ`, `g` one of `⊢ D, Δ`, with `C` and
`D` at the children of `w`, and `h` one of `⊢ (C ⊗ D)^⊥, Λ`, with `(C ⊗ D)^⊥` at `v`. The wired cut
along `C ⊗ D` of the union `f ⊎ g` with `h` is the two wired cuts of `h`, with `f` along `C` and
with `g` along `D`, in either order, up to presentation. No admissibility. -/
theorem wiredCut_tensor (hap : PlacedApart ((.tensor C D, w) :: (.tensor C D, v) ::
      (Γ ++ (Λ ++ Δ))))
    (hf : placed ((C, child w .left) :: Γ) f) (hg : placed ((D, child w .right) :: Δ) g)
    (hh : placed (((Formula.tensor C D).dual, v) :: Λ) h) :
    (wiredCut hMGU (.tensor C D) w v (f.disjointUnion g) h).PresentationEquivalent
        (wiredCut hMGU D (child w .right) (child v .right) g
          (wiredCut hMGU C (child w .left) (child v .left) f h)) ∧
      (wiredCut hMGU (.tensor C D) w v (f.disjointUnion g) h).PresentationEquivalent
        (wiredCut hMGU C (child w .left) (child v .left) f
          (wiredCut hMGU D (child w .right) (child v .right) g h)) := by
  obtain ⟨hwv, hapC, hapD, hapCD⟩ := tensor_addresses hap
  -- the first cut, with the wiring
  have hSS : MLL.Apart (placedSites ((C, child w .left) :: (C, child v .left) :: Γ))
      (placedSites ((D, child w .right) :: (D, child v .right) :: Δ)) :=
    ProbeBlockDecomposition.placedSites_append_apart hapCD
  have kC : Located (placedSites ((C, child w .left) :: (C, child v .left) :: Γ))
      (wiring C (child w .left) (child v .left)) :=
    (located_wiring (apart_children_four hwv _ _)).mono fun ℓ h => by
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inl h)
  have kD : Located (placedSites ((D, child w .right) :: (D, child v .right) :: Δ))
      (wiring D (child w .right) (child v .right)) :=
    (located_wiring (apart_children_four hwv _ _)).mono fun ℓ h => by
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inl h)
  have lf : Located (placedSites ((C, child w .left) :: (C, child v .left) :: Γ)) f :=
    hf.1.2.mono fun ℓ h => by
      rw [placedSites_cons] at h
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inr h)
  have lg : Located (placedSites ((D, child w .right) :: (D, child v .right) :: Δ)) g :=
    hg.1.2.mono fun ℓ h => by
      rw [placedSites_cons] at h
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inr h)
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) w)
    ⟨RawConstellation.PresentationEquiv.refl (f.disjointUnion g)⟩ (wiring_tensor C D w v)
  obtain ⟨b⟩ := frozenCut_union hMGU (L := formulaSites C (child w .left))
    (L' := formulaSites D (child w .right)) hSS
    (fun ℓ h h' => hSS ℓ (by rw [placedSites_cons]; exact .inl h) h')
    (fun ℓ h h' => hSS ℓ h' (by rw [placedSites_cons]; exact .inl h)) lf kC lg kD
  obtain ⟨c⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) v) ⟨a.trans b⟩
    ⟨RawConstellation.PresentationEquiv.refl h⟩
  -- the second cut, by the step at `v`
  have hF := frozenCut_wiring_mem hMGU hapC hf
  have hG := frozenCut_wiring_mem hMGU hapD hg
  obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := frozenCut_tensor hMGU (Γ := Γ) (Δ := Δ) (Λ := Λ)
    (hap.sublist (.cons _ (List.Sublist.refl _))) hF hG hh
  obtain ⟨e₁⟩ := frozenContraction_equivalent hMGU (L := formulaSites D (child v .right))
    ⟨RawConstellation.disjointUnion_comm
      (wiredCut hMGU C (child w .left) (child v .left) f h)
      (frozenCut hMGU (formulaSites D (child w .right)) g
        (wiring D (child w .right) (child v .right)))⟩
  obtain ⟨e₂⟩ := frozenCut_congr hMGU (L := formulaSites C (child v .left))
    ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites C (child w .left)) f
      (wiring C (child w .left) (child v .left)))⟩
    (frozenContraction_equivalent hMGU (L := formulaSites D (child v .right))
      ⟨RawConstellation.disjointUnion_comm h (frozenCut hMGU (formulaSites D (child w .right)) g
        (wiring D (child w .right) (child v .right)))⟩)
  exact ⟨⟨(c.trans d₁).trans e₁⟩, ⟨(c.trans d₂).trans e₂⟩⟩

end Wired

/-! ## Interchange of the tensor and the composition of morphisms -/

section Interchange

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' C C' : Formula} {s t u v : SequentVertex} {f f' g g' : RawConstellation signature}

/-- **The sites below the children, on one side**, of four addresses. -/
def belowChildren (d : Branch) (s t u v : SequentVertex) : StableSite → Prop :=
  fun ℓ => ∃ x ∈ [s, t, u, v], Below (child x d) ℓ

/-- **The two sides are apart**, for apart addresses. -/
theorem belowChildren_apart {X Y Z W : Formula}
    (hap : PlacedApart [(X, s), (Y, t), (Z, u), (W, v)]) :
    MLL.Apart (belowChildren .left s t u v) (belowChildren .right s t u v) := by
  rintro ℓ ⟨x, hx, h⟩ ⟨y, hy, h'⟩
  by_cases hxy : x = y
  · subst hxy
    exact apart_children x ℓ h h'
  · -- two addresses of an apart placement
    have key : ∀ {l : List (Formula × SequentVertex)}, PlacedApart l →
        ∀ a ∈ l, ∀ b ∈ l, a.2 ≠ b.2 → MLL.Apart (Below a.2) (Below b.2) := by
      intro l hl
      induction l with
      | nil => exact fun a ha => absurd ha List.not_mem_nil
      | cons c l ih =>
          intro a ha b hb hne
          rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
          · exact absurd (by rw [ha', hb']) hne
          · rw [ha']
            exact hl.head b hb'
          · rw [hb']
            exact apart_comm (hl.head a ha')
          · exact ih hl.tail a ha' b hb' hne
    have mem : ∀ {z : SequentVertex}, z ∈ [s, t, u, v] →
        ∃ c ∈ [(X, s), (Y, t), (Z, u), (W, v)], c.2 = z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨(X, _), by simp, rfl⟩
      · exact ⟨(Y, _), by simp, rfl⟩
      · exact ⟨(Z, _), by simp, rfl⟩
      · exact ⟨(W, _), by simp, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem hx
    obtain ⟨c', hc', rfl⟩ := mem hy
    exact key hap c hc c' hc' hxy ℓ (below_of_child h) (below_of_child h')

/-- **Interchange, at addresses**: the composite along `B ⊗ B'` of the tensors `f ⊗ f'` and `g ⊗ g'`
is the tensor of the two composites, up to presentation. No admissibility, and no member: only
where the four constellations are located. -/
theorem tensor_interchange
    (hap : PlacedApart [((Formula.tensor A A').dual, s), (.tensor B B', u),
      ((Formula.tensor B B').dual, v), (.tensor C C', t)])
    (hf : Located (placedSites [(A.dual, child s .left), (B, child u .left)]) f)
    (hf' : Located (placedSites [(A'.dual, child s .right), (B', child u .right)]) f')
    (hg : Located (placedSites [(B.dual, child v .left), (C, child t .left)]) g)
    (hg' : Located (placedSites [(B'.dual, child v .right), (C', child t .right)]) g') :
    (wiredCut hMGU (.tensor B B') u v (f.disjointUnion f')
      (g.disjointUnion g')).PresentationEquivalent
      ((wiredCut hMGU B (child u .left) (child v .left) f g).disjointUnion
        (wiredCut hMGU B' (child u .right) (child v .right) f' g')) := by
  have mem : ∀ (d : Branch) {E : Formula} {x : SequentVertex}, x ∈ [s, u, v, t] → ∀ ℓ,
      formulaSites E (child x d) ℓ → belowChildren d s u v t ℓ := fun d _ x hx ℓ h =>
    ⟨x, hx, formulaSites_below _ _ h⟩
  have pair : ∀ (d : Branch) {E E' : Formula} {x y : SequentVertex}, x ∈ [s, u, v, t] →
      y ∈ [s, u, v, t] → ∀ ℓ, placedSites [(E, child x d), (E', child y d)] ℓ →
        belowChildren d s u v t ℓ := by
    intro d E E' x y hx hy ℓ h
    rw [placedSites_cons, placedSites_singleton] at h
    exact h.elim (mem d hx ℓ) (mem d hy ℓ)
  have hs : s ∈ [s, u, v, t] := by simp
  have hu : u ∈ [s, u, v, t] := by simp
  have hv : v ∈ [s, u, v, t] := by simp
  have ht : t ∈ [s, u, v, t] := by simp
  exact wiredCut_union hMGU (hap.tail.head _ List.mem_cons_self) (belowChildren_apart hap)
    (mem .left hu) (mem .left hv) (mem .right hu) (mem .right hv)
    (hf.mono (pair .left hs hu)) (hg.mono (pair .left hv ht))
    (hf'.mono (pair .right hs hu)) (hg'.mono (pair .right hv ht))

/-- **Interchange of the par and the composition, at addresses**: the same constellations. -/
theorem par_interchange
    (hap : PlacedApart [((Formula.tensor A A').dual, s), (.tensor B B', u),
      ((Formula.tensor B B').dual, v), (.tensor C C', t)])
    (hf : Located (placedSites [(A.dual, child s .left), (B, child u .left)]) f)
    (hf' : Located (placedSites [(A'.dual, child s .right), (B', child u .right)]) f')
    (hg : Located (placedSites [(B.dual, child v .left), (C, child t .left)]) g)
    (hg' : Located (placedSites [(B'.dual, child v .right), (C', child t .right)]) g') :
    (wiredCut hMGU (.par B B') u v (f.disjointUnion f')
      (g.disjointUnion g')).PresentationEquivalent
      ((wiredCut hMGU B (child u .left) (child v .left) f g).disjointUnion
        (wiredCut hMGU B' (child u .right) (child v .right) f' g')) :=
  tensor_interchange hMGU hap hf hf' hg hg'

/-- **A relocation of a root, and the branch.** -/
theorem relocate_childReloc {C₁ C₂ : Formula} {ρ : SiteRelocation} {n m n' m' : Nat}
    (hρ : Moves ρ [(C₁, (n, [])), (C₂, (m, []))] [(C₁, (n', [])), (C₂, (m', []))]) (d : Branch)
    (hρd : Moves ρ [(C₁, child (n, []) d), (C₂, child (m, []) d)]
      [(C₁, child (n', []) d), (C₂, child (m', []) d)])
    (hf : Located (placedSites [(C₁, ((n, []) : SequentVertex)), (C₂, (m, []))]) f) :
    ρ.relocate ((childReloc d).relocate f) = (childReloc d).relocate (ρ.relocate f) := by
  have e₁ : ρ.relocate ((childReloc d).relocate f) =
      (relocTrans (childReloc d) ρ).relocate f := by
    rw [SiteRelocation.relocate_comp]
    rfl
  have e₂ : (childReloc d).relocate (ρ.relocate f) =
      (relocTrans ρ (childReloc d)).relocate f := by
    rw [SiteRelocation.relocate_comp]
    rfl
  rw [e₁, e₂]
  refine relocate_congr_located hf fun ℓ hℓ => ?_
  rw [placedSites_cons, placedSites_singleton] at hℓ
  have key : ∀ {E : Formula} {k k' : Nat}, ρ.MovesBelow (k, []) (k', []) →
      ρ.MovesBelow (child (k, []) d) (child (k', []) d) → formulaSites E (k, []) ℓ →
      (relocTrans (childReloc d) ρ).map ℓ = (relocTrans ρ (childReloc d)).map ℓ := by
    intro E k k' h hd hE
    obtain ⟨π, rfl⟩ := formulaSites_below _ _ hE
    rw [relocTrans_map, relocTrans_map, childReloc_movesBelow d k π, h π,
      childReloc_movesBelow d k' π, hd π]
  rcases hℓ with hℓ | hℓ
  · exact key (movesBelow_of_moves_pair hρ).1 (movesBelow_of_moves_pair hρd).1 hℓ
  · exact key (movesBelow_of_moves_pair hρ).2 (movesBelow_of_moves_pair hρd).2 hℓ

/-- **A table of root indices moves the children of the roots.** -/
theorem tableReloc_movesBelow_child {l : List Nat} {hl : l.Nodup} {hb : ∀ x ∈ l, x < 100}
    {n x : Nat} (h : l[n]? = some x) (d : Branch) :
    (tableReloc l hl hb).MovesBelow (child (n, []) d) (child (x, []) d) := fun π => by
  show StableSite.address (tableIndex l n, ([] ++ [d]) ++ π) = _
  rw [tableIndex_of_getElem? h]
  rfl

/-- **Interchange, at the roots**: the composite of the tensors is the tensor of the composites, as
morphisms. The composition at the roots moves the interface, so this is up to
`PlainSiteEquivalent`. No admissibility. -/
theorem tensorMor_rootComp (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') (hg : IsMorphism B C (0, []) (1, []) g)
    (hg' : IsMorphism B' C' (0, []) (1, []) g') :
    PlainSiteEquivalent
      (rootComp hMGU (.tensor B B') (tensorMor f f') (tensorMor g g'))
      (tensorMor (rootComp hMGU B f g) (rootComp hMGU B' f' g')) := by
  -- the operands, under a branch
  have hout : ∀ (d : Branch) {E E' : Formula} {k : RawConstellation signature},
      IsMorphism E E' (0, []) (1, []) k →
      rootOut.relocate ((childReloc d).relocate k) = (childReloc d).relocate (rootOut.relocate k) :=
    fun d E E' k hk => relocate_childReloc (rootOut_moves _ _) d
      (.cons _ (tableReloc_movesBelow_child rfl d)
        (.cons _ (tableReloc_movesBelow_child rfl d) .nil)) hk.mem.1.2
  have hin : ∀ (d : Branch) {E E' : Formula} {k : RawConstellation signature},
      IsMorphism E E' (0, []) (1, []) k →
      rootIn.relocate ((childReloc d).relocate k) = (childReloc d).relocate (rootIn.relocate k) :=
    fun d E E' k hk => relocate_childReloc (rootIn_moves _ _) d
      (.cons _ (tableReloc_movesBelow_child rfl d)
        (.cons _ (tableReloc_movesBelow_child rfl d) .nil)) hk.mem.1.2
  -- the morphisms at the four roots of the composition
  have mOut : ∀ {E E' : Formula} {k : RawConstellation signature},
      IsMorphism E E' (0, []) (1, []) k → IsMorphism E E' (0, []) (2, []) (rootOut.relocate k) :=
    fun hk => ⟨(rootOut_moves _ _).placedApart hk.apart, (rootOut_moves _ _).placed_iff.mpr hk.mem⟩
  have mIn : ∀ {E E' : Formula} {k : RawConstellation signature},
      IsMorphism E E' (0, []) (1, []) k → IsMorphism E E' (3, []) (1, []) (rootIn.relocate k) :=
    fun hk => ⟨(rootIn_moves _ _).placedApart hk.apart, (rootIn_moves _ _).placed_iff.mpr hk.mem⟩
  -- and under a branch
  have loc : ∀ (d : Branch) {E E' : Formula} {n m : Nat} {k : RawConstellation signature},
      IsMorphism E E' (n, []) (m, []) k →
      Located (placedSites [(E.dual, child (n, []) d), (E', child (m, []) d)])
        ((childReloc d).relocate k) := fun d E E' n m k hk =>
    ((childReloc_moves d E.dual E' n m).placed_iff.mpr hk.mem).1.2
  unfold rootComp
  have e₁ : rootOut.relocate (tensorMor f f') =
      ((childReloc .left).relocate (rootOut.relocate f)).disjointUnion
        ((childReloc .right).relocate (rootOut.relocate f')) := by
    unfold tensorMor
    rw [SiteRelocation.relocate_disjointUnion, hout .left hf, hout .right hf']
  have e₂ : rootIn.relocate (tensorMor g g') =
      ((childReloc .left).relocate (rootIn.relocate g)).disjointUnion
        ((childReloc .right).relocate (rootIn.relocate g')) := by
    unfold tensorMor
    rw [SiteRelocation.relocate_disjointUnion, hin .left hg, hin .right hg']
  rw [e₁, e₂]
  have a := tensor_interchange hMGU (A := A) (A' := A') (B := B) (B' := B') (C := C) (C' := C')
    (s := (0, [])) (u := (2, [])) (v := (3, [])) (t := (1, []))
    (rootComp_apart _ _ _ _) (loc .left (mOut hf)) (loc .right (mOut hf')) (loc .left (mIn hg))
    (loc .right (mIn hg'))
  -- each composite, under its branch
  have b : ∀ (d : Branch) {E E' E'' : Formula} {k l : RawConstellation signature},
      IsMorphism E E' (0, []) (1, []) k → IsMorphism E' E'' (0, []) (1, []) l →
      PlainSiteEquivalent (wiredCut hMGU E' (child (2, []) d) (child (3, []) d)
          ((childReloc d).relocate (rootOut.relocate k)) ((childReloc d).relocate
            (rootIn.relocate l)))
        ((childReloc d).relocate (wiredCut hMGU E' (2, []) (3, []) (rootOut.relocate k)
          (rootIn.relocate l))) := fun d E E' E'' k l hk hl =>
    comp_relocate hMGU (rootComp_apart E.dual E' E'.dual E'') (mOut hk) (mIn hl)
      (.cons _ (childReloc_movesBelow d 0) (.cons _ (childReloc_movesBelow d 2)
        (.cons _ (childReloc_movesBelow d 3) (.cons _ (childReloc_movesBelow d 1) .nil))))
  exact (PlainSiteEquivalent.of_equivalent a).trans
    ((b .left hf hg).disjointUnion (b .right hf' hg'))

/-- **Interchange for the par, at the roots.** -/
theorem parMor_rootComp (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') (hg : IsMorphism B C (0, []) (1, []) g)
    (hg' : IsMorphism B' C' (0, []) (1, []) g') :
    PlainSiteEquivalent
      (rootComp hMGU (.par B B') (tensorMor f f') (tensorMor g g'))
      (tensorMor (rootComp hMGU B f g) (rootComp hMGU B' f' g')) :=
  tensorMor_rootComp hMGU hf hf' hg hg'

end Interchange

end TranscendentalSyntax.MLL.ProbeMultiplicative
