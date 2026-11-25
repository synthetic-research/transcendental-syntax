import Experiments.LocalisedStellar.ArrowNormalisation
import Experiments.LocalisedStellar.TensorParStep
import Experiments.LocalisedStellar.EtaExpandedCut

/-!
# The localised stellar model: normalisation, the connectives, and its kernel

For `N` of `LocalisedStellar.ArrowNormalisation`, in the localised stellar model ((V0) in #58, C3):
`N` on unions, the tensor and the par, and its kernel, in arbitrary contexts, for all arrows and
under the library's assumption on unification (`hMGU`). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Connectives** (vi).
- *Unions.* `N` at an entry of one part of a union is the union with `N` of that part, **up to
  presentation** (`normAt_union_left`, `normAt_union_right`, and for lists of entries
  `normList_union_left`, `normList_union_right`): a part with no ray at the interface stays as it is
  (`frozenCut_bystander`, `wiredCut_bystander`).
- *The tensor.* At the entry `(C ⊗ D, w)` of the union of an arrow over `(C, w.l), Γ` and one over
  `(D, w.r), Δ`, `N` is the union of `N` at `C` and `N` at `D` (`normAt_tensor`), by the cut of
  unions (`wiredCut_union`, `LocalisedStellar.TensorParStep`). So `N (f ⊎ g)` is `N f ⊎ N g`
  (`norm_tensor`).
- *The par.* At the entry `(C ⅋ D, w)`, `N` is `N` at `(C, w.l)` and then at `(D, w.r)`
  (`normAt_par`), by the reduction of the cut of a tensor with a par (`wiredCut_tensor`,
  `LocalisedStellar.TensorParStep`). So `N` of an arrow over `(C ⅋ D, w), Γ` is `N` of it as an
  arrow over `(C, w.l), (D, w.r), Γ` (`norm_par`).

The laws of the tensor and of the par are **up to `PlainSiteEquivalent`**: the cuts on the two sides
are at different addresses, so what is frozen is at other sites.

**The kernel** (vii). A *context* for an entry `(C, w)` of an arrow is an arrow over `(C^⊥, v), Λ`,
for any address `v` and any placement `Λ` (`EntryContext`; `ContextArrows` for the arrows of a list
of them). Contexts for a list `cs` of entries of an arrow over `cs, Γ` are one for each, all the
addresses, of the arrow and of the contexts, being apart (`IsContexts`). In the contexts, the arrow
is cut with each, at its entry, one after the other (`cutWith`). Then:
- in contexts, `N` at their entries does nothing (`cutWith_normList`), by (v);
- `N f` and `N f'`, at a list of entries, are the same exactly when `f` and `f'` are the same in all
  contexts for these entries (`normList_same_iff_contexts`); at one entry
  (`normAt_same_iff_contexts`), and at all (`norm_same_iff_contexts`). In the converse the contexts
  are the canonical identities, at addresses all distinct (`identityContexts`,
  `cutWith_identityContexts`);
- so `N f` is the same as `f` in all contexts (`cutWith_norm`), and it is the only admissible arrow
  that is, up to the equality (`same_norm_of_contexts`).

The same is **`PlainSiteEquivalent`** throughout.

**What it does not say.** The laws of the tensor and the par hold up to `PlainSiteEquivalent` only;
`N` at an entry of a union, up to presentation. The contexts are arrows cut at each entry, all
addresses apart: no completeness is claimed for other contexts or other observations, and the kernel
is not a coarsest equivalence for other tests. The tensor of morphisms at the roots, and the
retraction up to presentation at chosen addresses, are not stated. The composition is the wired cut,
whose cuts freeze what the saturated classes leave; freezing is the model's operation, not ES2022's.
The closest precedent is Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4),
which replace residual colours by uncoloured duplicates: there for the residues of all correct
diagrams, with one duplicate for each colour, here only for what the saturated classes leave, with
the site kept and the sign dropped. With them Girard states the Church–Rosser property for several
cuts and anticipates the compositionality of cut (§4.2). The model realises that programme locally:
it is neither the explicit-form construction nor ES2022's semantics, and it is not a proof of the
result that Eng and Seiller state and omit (a ∗-autonomous category of conducts and vehicles,
ES2020, p. 17).

**The proof.** Unions: a part with no ray at the interface stays as it is (`frozenCut_bystander`).
The tensor: the cut of unions, with the canonical identity of `C ⊗ D` as the union of those of `C`
and `D` (`tensorWires_equivalent`, `LocalisedStellar.EtaExpandedCut`), and the relocations of
`LocalisedStellar.ArrowNormalisation`. The par: the cut of a tensor with a par and the canonical
identity of `C ⅋ D`, read as one of the tensor of the duals. The kernel: the laws at a cut entry
(`wiredCut_normAt_left`), and in the converse the canonical identities as contexts, by the unit law.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ArrowNormalisation`, `LocalisedStellar.TensorParStep` and
`LocalisedStellar.EtaExpandedCut`, through their theorems.

**Changes from the research proofs.** The statements of the probe
`Probe/ArrowNormalisationLaws.lean`, of branch `research/c3-v0-formula-associativity`, unchanged but
for these:
- Library forms, as in `LocalisedStellar.ArrowNormalisation`: the relocations of placements,
  `PlacedApart.children` for `placedApart_children`, `apart_children_of_apart` for
  `apart_children_four`, `frozenContraction_congr` for `frozenContraction_equivalent`,
  `PlacedApart.perm` for some `placedApart_perm`, and `MovesPlacement.append_inv` for
  `moves_append_inv`.
- The children of three addresses are one fact, `placedApart_three_children`
  (`LocalisedStellar.Placements`), by counting the addresses; it replaces the probe's
  `three_children_apart`, `placedApart_branch_three` and `placedApart_six`.
- Not ported: `canonicalComposite_same_norm`, with the canonical composite. The last section of the
  probe is in `LocalisedStellar.MorphismRetraction`, with the retraction of morphisms.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The retraction of morphisms (`LocalisedStellar.MorphismRetraction`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-- Permutations of explicit lists, by counting. -/
local macro "perm_count" : tactic =>
  `(tactic| (rw [List.perm_iff_count]; intro z; simp only [List.count_cons, List.count_append,
    List.count_nil, List.cons_append, List.nil_append]; omega))

/-! ## `N` at an entry, with the addresses chosen -/

section Addresses

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C : Formula} {w x y : SequentVertex} {Γ : Placement}
  {f : RawConstellation signature} {ρ : SiteRelocation}

/-- The relocation that does nothing. -/
theorem moves_id (Θ : Placement) :
    MovesPlacement (SiteRelocation.reindex (fun n => n) fun h => h) Θ Θ :=
  MovesPlacement.of_fixed fun _ _ _ => rfl

/-- **`N` at an entry, through any addresses and any relocation back.** -/
theorem cutIdentity_back (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : MovesPlacement ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
    PlainSiteEquivalent (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y)))
      (normAt hMGU n C w f) := by
  obtain ⟨τ, hτ, -⟩ := exists_movesPlacement (Θ := (C, w) :: Γ) (Θ' := (C, y) :: Γ) rfl hf.apart
    hap.tail.tail [] fun _ _ _ hc => absurd hc List.not_mem_nil
  have e := (cutIdentity_same hMGU hn hf hap (moves_id _) hτ).relocate ρ
  rw [(moves_id _).relocate_self hf.mem.1.2,
    hτ.relocate_comp_eq hρ (moves_id _) (normAt_isArrow hMGU hn hf).mem.1.2,
    (moves_id _).relocate_self (normAt_isArrow hMGU hn hf).mem.1.2] at e
  exact e

end Addresses

/-! ## `N` and unions (vi) -/

section Union

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C D : Formula} {u w x y : SequentVertex} {Γ Δ : Placement}
  {f g h : RawConstellation signature} {L S : StableSite → Prop}

/-- **A frozen cut with a bystander**: a union whose second part has no ray at the interface is cut
as its first part is, beside the second, up to presentation. -/
theorem frozenCut_bystander (hS : Apart L S) (hg : Located S g) :
    (frozenCut hMGU L (f.disjointUnion g) h).PresentationEquivalent
      ((frozenCut hMGU L f h).disjointUnion g) := by
  obtain ⟨a⟩ := frozenContraction_congr hMGU (L := L)
    ⟨(RawConstellation.disjointUnion_assoc f g h).trans
      (((RawConstellation.PresentationEquiv.refl f).disjointUnion
        (RawConstellation.disjointUnion_comm g h)).trans
        (RawConstellation.disjointUnion_assoc f h g).symm)⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion_right hMGU (X := f.disjointUnion h) (Y := g)
    (L := L) (noSelectedRay_of_apart hS hg)
  exact ⟨a.trans b⟩

/-- **A wired cut with a bystander.** -/
theorem wiredCut_bystander (hu : Apart (formulaSites C u) S)
    (hx : Apart (formulaSites C x) S) (hg : Located S g) :
    (wiredCut hMGU C u x (f.disjointUnion g) h).PresentationEquivalent
      ((wiredCut hMGU C u x f h).disjointUnion g) := by
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites C x)
    (frozenCut_bystander hMGU (f := f) (h := wiring C u x) hu hg)
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨b⟩ := frozenCut_bystander hMGU (L := formulaSites C x)
    (f := frozenCut hMGU (formulaSites C u) f (wiring C u x)) (h := h) hx hg
  exact ⟨a.trans b⟩

/-- **(vi) `N` at an entry of the first part of a union**, up to presentation. -/
theorem normAt_union_left (hap : PlacedApart ((C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((C, u) :: (Γ ++ Δ))) (hg : placed Δ g) :
    (normAt hMGU n C u (f.disjointUnion g)).PresentationEquivalent
      ((normAt hMGU n C u f).disjointUnion g) := by
  have hu : Apart (formulaSites C u) (placedSites Δ) := fun ℓ h₁ ⟨c, hc, h₂⟩ =>
    hap.head c (List.mem_append_right _ hc) ℓ (formulaSites_below _ _ h₁)
      (formulaSites_below _ _ h₂)
  have hx : Apart (formulaSites C (n, [])) (placedSites Δ) := fun ℓ h₁ ⟨c, hc, h₂⟩ =>
    apart_of_index (by
      have := hn c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      show n ≠ c.2.1
      omega) ℓ (formulaSites_below _ _ h₁) (formulaSites_below _ _ h₂)
  have hfix : (swapReloc ((n + 1, []) : SequentVertex) u).relocate g = g :=
    (MovesPlacement.of_fixed fun c hc =>
      back_keeps (hn c (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))
        (apart_comm (hap.head c (List.mem_append_right _ hc)))).relocate_self hg.1.2
  have e := relocate_presentationEquivalent (ρ := swapReloc ((n + 1, []) : SequentVertex) u)
    (wiredCut_bystander hMGU (f := f) (h := etaWires C.dual (n, []) (n + 1, [])) hu hx hg.1.2)
  rw [SiteRelocation.relocate_disjointUnion, hfix] at e
  exact e

/-- **(vi) `N` at an entry of the second part**, up to presentation. -/
theorem normAt_union_right (hap : PlacedApart ((C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((C, u) :: (Γ ++ Δ))) (hf : placed Γ f) :
    (normAt hMGU n C u (f.disjointUnion g)).PresentationEquivalent
      (f.disjointUnion (normAt hMGU n C u g)) := by
  have p : ((C, u) :: (Γ ++ Δ)).Perm ((C, u) :: (Δ ++ Γ)) := List.perm_append_comm.cons _
  obtain ⟨a⟩ := normAt_congr_equivalent hMGU (n := n) (C := C) (w := u)
    ⟨RawConstellation.disjointUnion_comm f g⟩
  obtain ⟨b⟩ := normAt_union_left hMGU (f := g) (placedApart_of_addresses hap) (hn.perm p) hf
  exact ⟨(a.trans b).trans (RawConstellation.disjointUnion_comm _ _)⟩

end Union

/-! ## `N` at a tensor and at a par (vi) -/

section Connectives

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {E C D : Formula} {w x y : SequentVertex} {Γ Δ : Placement}
  {f g : RawConstellation signature}

/-- **(vi) `N` at a tensor entry of a union**: for an arrow `f` over `(C, w.l), Γ` and an arrow `g`
over `(D, w.r), Δ`, `N` of the union at the entry `(C ⊗ D, w)` is the union of `N f` at `C` and
`N g` at `D`, up to the sites of plain rays. -/
theorem normAt_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ)))
    (hn : IndexLt n ((.tensor C D, w) :: (Γ ++ Δ)))
    (hf : IsArrow ((C, child w .left) :: Γ) f) (hg : IsArrow ((D, child w .right) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n (.tensor C D) w (f.disjointUnion g))
      ((normAt hMGU n C (child w .left) f).disjointUnion
        (normAt hMGU n D (child w .right) g)) := by
  have hap₃ : PlacedApart ((.tensor C D, w) :: (.tensor C D, (n, [])) ::
      (.tensor C D, (n + 1, [])) :: (Γ ++ Δ)) := placedApart_normAt hn hap
  have h₆ := placedApart_three_children (C := C) (D := D) hap₃
  have hS : Apart
      (placedSites ((C, child w .left) :: (C, child (n, []) .left) ::
        (C, child (n + 1, []) .left) :: Γ))
      (placedSites ((D, child w .right) :: (D, child (n, []) .right) ::
        (D, child (n + 1, []) .right) :: Δ)) := placedSites_apart_of_addresses h₆
  have hwx : Apart (Below w) (Below ((n, []) : SequentVertex)) :=
    hap₃.head (.tensor C D, (n, [])) List.mem_cons_self
  have hΓ : PlacedApart ((.tensor C D, w) :: (.tensor C D, (n, [])) ::
      (.tensor C D, (n + 1, [])) :: Γ) := hap₃.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.sublist_append_left _ _))))
  have hΔ : PlacedApart ((.tensor C D, w) :: (.tensor C D, (n, [])) ::
      (.tensor C D, (n + 1, [])) :: Δ) := hap₃.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.sublist_append_right _ _))))
  have hC : PlacedApart ((C, child w .left) :: (C, child (n, []) .left) ::
      (C, child (n + 1, []) .left) :: Γ) := placedApart_of_addresses h₆
  have hD : PlacedApart ((D, child w .right) :: (D, child (n, []) .right) ::
      (D, child (n + 1, []) .right) :: Δ) := placedApart_of_addresses h₆
  -- the canonical identity is the union of the two under the children
  have hηC : IsArrow [(C.dual, child (n, []) .left), (C, child (n + 1, []) .left)]
      (etaWires C.dual (child (n, []) .left) (child (n + 1, []) .left)) :=
    (etaWires_isAdmissibleArrow C (hC.tail.head _ List.mem_cons_self)).arrow
  have hηD : IsArrow [(D.dual, child (n, []) .right), (D, child (n + 1, []) .right)]
      (etaWires D.dual (child (n, []) .right) (child (n + 1, []) .right)) :=
    (etaWires_isAdmissibleArrow D (hD.tail.head _ List.mem_cons_self)).arrow
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := .tensor C D) (b := w) (b' := (n, []))
    (f := f.disjointUnion g) (f' := f.disjointUnion g) ⟨RawConstellation.PresentationEquiv.refl _⟩
    (tensorWires_equivalent C D (n, []) (n + 1, []))
  obtain ⟨e₂⟩ := wiredCut_union hMGU (C := C) (D := D) (u := w) (v := (n, []))
    (f := f) (f' := g) hwx hS
    (fun ℓ h => ⟨(C, child w .left), by simp, h⟩)
    (fun ℓ h => ⟨(C, child (n, []) .left), by simp, h⟩)
    (fun ℓ h => ⟨(D, child w .right), by simp, h⟩)
    (fun ℓ h => ⟨(D, child (n, []) .right), by simp, h⟩)
    (hf.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => ⟨c, by
      simp only [List.mem_cons] at hc ⊢
      rcases hc with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h)), h⟩)
    (hηC.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [formulaSites_dual] at h
        exact ⟨(C, child (n, []) .left), by simp, h⟩
      · exact ⟨(C, child (n + 1, []) .left), by simp, h⟩)
    (hg.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => ⟨c, by
      simp only [List.mem_cons] at hc ⊢
      rcases hc with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h)), h⟩)
    (hηD.mem.1.2.mono fun ℓ ⟨c, hc, h⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [formulaSites_dual] at h
        exact ⟨(D, child (n, []) .right), by simp, h⟩
      · exact ⟨(D, child (n + 1, []) .right), by simp, h⟩)
  have e₃ := (PlainSiteEquivalent.of_equivalent ⟨e₁.trans e₂⟩).relocate
    (swapReloc ((n + 1, []) : SequentVertex) w)
  rw [SiteRelocation.relocate_disjointUnion] at e₃
  -- each side, relocated back
  have hb := (moves_back hap₃).2
  have kΓ : MovesPlacement (swapReloc ((n + 1, []) : SequentVertex) w) Γ Γ := (moves_back hΓ).1
  have kΔ : MovesPlacement (swapReloc ((n + 1, []) : SequentVertex) w) Δ Δ := (moves_back hΔ).1
  have hnC : IndexLt n ((C, child w .left) :: Γ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have hnD : IndexLt n ((D, child w .right) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have e₄ := cutIdentity_back hMGU hnC hf hC (.cons C (hb.child .left) kΓ)
  have e₅ := cutIdentity_back hMGU hnD hg hD (.cons D (hb.child .right) kΔ)
  exact e₃.trans (e₄.disjointUnion e₅)

/-- **(vi) `N` at a par entry** is `N` at its two premises, one after the other, up to the sites of
plain rays: an arrow over `(C ⅋ D, w), Γ` is one over `(C, w.l), (D, w.r), Γ` (M0). By the reduction
of the cut of a tensor with a par (`wiredCut_tensor`): the canonical identity of `C ⅋ D` is the
union of those of `C` and `D`. -/
theorem normAt_par (hn : IndexLt n ((.par C D, w) :: Γ)) (hf : IsArrow ((.par C D, w) :: Γ) f) :
    PlainSiteEquivalent (normAt hMGU n (.par C D) w f)
      (normAt hMGU n D (child w .right) (normAt hMGU n C (child w .left) f)) := by
  have hap₃ : PlacedApart ((.par C D, w) :: (.par C D, (n, [])) ::
      (.par C D, (n + 1, [])) :: Γ) := placedApart_normAt hn hf.apart
  have h₆ := placedApart_three_children (C := C) (D := D) hap₃
  have hf' : IsArrow ((C, child w .left) :: (D, child w .right) :: Γ) f := by
    refine ⟨PlacedApart.children hf.apart, ?_⟩
    rw [placed_par_cons hMGU hf.apart]
    exact hf.mem
  have hnx : Apart (Below ((n, []) : SequentVertex)) (Below ((n + 1, []) : SequentVertex)) :=
    hap₃.tail.head (.par C D, (n + 1, [])) List.mem_cons_self
  have hη := (etaWires_isAdmissibleArrow (.par C D) hnx).arrow
  have hηC := (etaWires_isAdmissibleArrow C (apart_children_of_apart hnx .left .left)).arrow
  have hηD := (etaWires_isAdmissibleArrow D (apart_children_of_apart hnx .right .right)).arrow
  -- the cut with the identity, as two cuts
  obtain ⟨e₁⟩ := comp_comm hMGU (placedApart_of_addresses hap₃) hf hη
  obtain ⟨e₂⟩ := wiredCut_congr_equivalent hMGU (B := .tensor C.dual D.dual)
    (b := ((n, []) : SequentVertex)) (b' := w)
    (f := etaWires (.tensor C.dual D.dual) (n, []) (n + 1, []))
    (show (etaWires (.tensor C.dual D.dual) (n, []) (n + 1, [])).PresentationEquivalent _ from
      tensorWires_equivalent C D (n, []) (n + 1, []))
    ⟨RawConstellation.PresentationEquiv.refl f⟩
  have hapT : PlacedApart ((.tensor C.dual D.dual, ((n, []) : SequentVertex)) ::
      (.tensor C.dual D.dual, w) :: ([(C, child (n + 1, []) .left)] ++
        (Γ ++ [(D, child (n + 1, []) .right)]))) := by
    have k₁ : PlacedApart ((.par C D, ((n + 1, []) : SequentVertex)) :: (.par C D, (n, [])) ::
        (.par C D, w) :: Γ) := placedApart_of_addresses hap₃
    have k₂ : PlacedApart ((C, child (n + 1, []) .left) :: (D, child (n + 1, []) .right) ::
        (.par C D, ((n, []) : SequentVertex)) :: (.par C D, w) :: Γ) := PlacedApart.children k₁
    have k₃ : PlacedApart ((.par C D, ((n, []) : SequentVertex)) :: (.par C D, w) ::
        ([(C, child (n + 1, []) .left)] ++ (Γ ++ [(D, child (n + 1, []) .right)]))) :=
      placedApart_of_addresses k₂
    exact placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _) k₃
  have hh : placed (((Formula.tensor C.dual D.dual).dual, w) :: Γ) f := by
    show placed ((.par C.dual.dual D.dual.dual, w) :: Γ) f
    rw [Formula.dual_dual, Formula.dual_dual]
    exact hf.mem
  obtain ⟨e₃⟩ := (wiredCut_tensor hMGU hapT hηC.mem hηD.mem hh).1
  have hapC : PlacedApart ((C, child w .left) :: (C, child (n, []) .left) ::
      (C, child (n + 1, []) .left) :: (D, child w .right) :: Γ) :=
    (placedApart_of_addresses h₆ : PlacedApart ((C, child w .left) ::
      (C, child (n, []) .left) :: (C, child (n + 1, []) .left) :: (D, child w .right) ::
      (Γ ++ [(D, child (n, []) .right), (D, child (n + 1, []) .right)]))).sublist
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_left _ _)))))
  have e₄ := comp_comm hMGU (placedApart_of_addresses hapC) hf' hηC
  have hY := cutIdentity_isArrow hMGU hapC hf'
  have hY' : IsArrow ((D, child w .right) :: (Γ ++ [(C, child (n + 1, []) .left)]))
      (wiredCut hMGU C (child w .left) (child (n, []) .left) f
        (etaWires C.dual (child (n, []) .left) (child (n + 1, []) .left))) := hY
  have hapD : PlacedApart ((D, child w .right) :: (D, child (n, []) .right) ::
      (D, child (n + 1, []) .right) :: (Γ ++ [(C, child (n + 1, []) .left)])) :=
    (placedApart_of_addresses h₆ : PlacedApart ((D, child w .right) ::
      (D, child (n, []) .right) :: (D, child (n + 1, []) .right) ::
      ((Γ ++ [(C, child (n + 1, []) .left)]) ++
        [(C, child w .left), (C, child (n, []) .left)]))).sublist
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_left _ _))))
  obtain ⟨e₅⟩ := comp_comm hMGU (placedApart_of_addresses hapD) hY' hηD
  obtain ⟨e₄'⟩ := wiredCut_congr_equivalent hMGU (B := D.dual) (b := child (n, []) .right)
    (b' := child w .right) (f := etaWires D.dual (child (n, []) .right)
      (child (n + 1, []) .right)) ⟨RawConstellation.PresentationEquiv.refl _⟩ e₄
  have e₆ := PlainSiteEquivalent.of_equivalent
    ⟨(((e₁.trans e₂).trans e₃).trans e₄'.symm).trans e₅.symm⟩
  -- the two cuts are `N` at `C` and then at `D`, relocated
  have hnC : IndexLt n ((C, child w .left) :: (D, child w .right) :: Γ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact hn (.par C D, w) List.mem_cons_self
    · exact hn (.par C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have hnD : IndexLt n ((D, child w .right) :: (C, child w .left) :: Γ) :=
    hnC.perm (List.Perm.swap _ _ _)
  obtain ⟨τC, hτC, -⟩ := exists_movesPlacement
    (Θ := (C, child w .left) :: (D, child w .right) :: Γ)
    (Θ' := (C, child (n + 1, []) .left) :: (D, child w .right) :: Γ) rfl hf'.apart
    hapC.tail.tail [] fun _ _ _ hc => absurd hc List.not_mem_nil
  have e₇ := cutIdentity_same hMGU hnC hf' hapC (moves_id _) hτC
  rw [(moves_id _).relocate_self hf'.mem.1.2] at e₇
  have e₈ := PlainSiteEquivalent.wiredCut hMGU (A := D) (w := child w .right)
    (w' := child (n, []) .right) e₇
    (PlainSiteEquivalent.refl (etaWires D.dual (child (n, []) .right) (child (n + 1, []) .right)))
  have hN : IsArrow ((D, child w .right) :: (C, child w .left) :: Γ)
      (normAt hMGU n C (child w .left) f) :=
    (normAt_isArrow hMGU hnC hf').perm (List.Perm.swap _ _ _)
  have hσ : MovesPlacement τC ((D, child w .right) :: (C, child w .left) :: Γ)
      ((D, child w .right) :: (C, child (n + 1, []) .left) :: Γ) := by
    cases hτC with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t => exact .cons D h₂ (.cons C h₁ t)
  have hapD' : PlacedApart ((D, child w .right) :: (D, child (n, []) .right) ::
      (D, child (n + 1, []) .right) :: (C, child (n + 1, []) .left) :: Γ) :=
    placedApart_of_addresses hapD
  obtain ⟨τ, hτ, -⟩ := exists_movesPlacement
    (Θ := (D, child w .right) :: (C, child w .left) :: Γ)
    (Θ' := (D, child (n + 1, []) .right) :: (C, child (n + 1, []) .left) :: Γ) rfl hN.apart
    hapD'.tail.tail [] fun _ _ _ hc => absurd hc List.not_mem_nil
  have e₉ := cutIdentity_same hMGU hnD hN hapD' hσ hτ
  have e₁₀ := (e₆.trans (e₈.trans e₉)).relocate (swapReloc ((n + 1, []) : SequentVertex) w)
  have hb := (moves_back hap₃).2
  have hback : MovesPlacement (swapReloc ((n + 1, []) : SequentVertex) w)
      ((D, child (n + 1, []) .right) :: (C, child (n + 1, []) .left) :: Γ)
      ((D, child w .right) :: (C, child w .left) :: Γ) :=
    .cons D (hb.child .right) (.cons C (hb.child .left) (moves_back hap₃).1)
  have hZ := normAt_isArrow hMGU hnD hN
  rw [hτ.relocate_comp_eq hback (moves_id _) hZ.mem.1.2, (moves_id _).relocate_self hZ.mem.1.2]
    at e₁₀
  exact e₁₀

/-- **(vi) `N` at a list of entries of the first part of a union**, up to presentation. -/
theorem normList_union_left (hg : placed Δ g) : ∀ (cs : Placement)
    {f : RawConstellation signature}, PlacedApart (cs ++ Δ) → IndexLt n (cs ++ Δ) →
      (normList hMGU n cs (f.disjointUnion g)).PresentationEquivalent
        ((normList hMGU n cs f).disjointUnion g)
  | [], _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | c :: cs, f, hap, hn => by
      obtain ⟨e₁⟩ := normList_congr_equivalent hMGU (n := n) cs
        (normAt_union_left hMGU (f := f) hap hn hg)
      obtain ⟨e₂⟩ := normList_union_left hg cs (f := normAt hMGU n c.1 c.2 f) hap.tail
        (hn.mono fun d hd => List.mem_cons_of_mem _ hd)
      exact ⟨e₁.trans e₂⟩

/-- **(vi) `N` at a list of entries of the second part**, up to presentation. -/
theorem normList_union_right (hf : placed Γ f) : ∀ (cs : Placement)
    {g : RawConstellation signature}, PlacedApart (cs ++ Γ) → IndexLt n (cs ++ Γ) →
      (normList hMGU n cs (f.disjointUnion g)).PresentationEquivalent
        (f.disjointUnion (normList hMGU n cs g))
  | [], _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | c :: cs, g, hap, hn => by
      have p : (c :: (cs ++ Γ)).Perm (c :: (Γ ++ cs)) := List.perm_append_comm.cons _
      obtain ⟨e₁⟩ := normList_congr_equivalent hMGU (n := n) cs
        (normAt_union_right hMGU (g := g) (placedApart_of_addresses hap) (hn.perm p) hf)
      obtain ⟨e₂⟩ := normList_union_right hf cs (g := normAt hMGU n c.1 c.2 g) hap.tail
        (hn.mono fun d hd => List.mem_cons_of_mem _ hd)
      exact ⟨e₁.trans e₂⟩

/-- **(vi) `N` respects the tensor**, up to the sites of plain rays: for an arrow `f` over
`(C, w.l), Γ` and an arrow `g` over `(D, w.r), Δ`, `N` of their union, an arrow over
`(C ⊗ D, w), Γ, Δ`, is the union of `N f` and `N g`. -/
theorem norm_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ)))
    (hf : IsArrow ((C, child w .left) :: Γ) f) (hg : IsArrow ((D, child w .right) :: Δ) g) :
    PlainSiteEquivalent (norm hMGU ((.tensor C D, w) :: (Γ ++ Δ)) (f.disjointUnion g))
      ((norm hMGU ((C, child w .left) :: Γ) f).disjointUnion
        (norm hMGU ((D, child w .right) :: Δ) g)) := by
  have hn : IndexLt (freshIndex ((.tensor C D, w) :: (Γ ++ Δ)))
      ((.tensor C D, w) :: (Γ ++ Δ)) := indexLt_freshIndex _
  -- one level for the three arrows
  show PlainSiteEquivalent (normList hMGU (freshIndex ((.tensor C D, w) :: (Γ ++ Δ))) (Γ ++ Δ)
    (normAt hMGU (freshIndex ((.tensor C D, w) :: (Γ ++ Δ))) (.tensor C D) w
      (f.disjointUnion g))) _
  generalize freshIndex ((.tensor C D, w) :: (Γ ++ Δ)) = n at hn ⊢
  rw [normList_append]
  have e₁ : PlainSiteEquivalent
      (normList hMGU n Δ (normList hMGU n Γ (normAt hMGU n (.tensor C D) w (f.disjointUnion g))))
      (normList hMGU n Δ (normList hMGU n Γ ((normAt hMGU n C (child w .left) f).disjointUnion
        (normAt hMGU n D (child w .right) g)))) :=
    normList_congr hMGU Δ (normList_congr hMGU Γ (normAt_tensor hMGU hap hn hf hg))
  have hnC : IndexLt n ((C, child w .left) :: Γ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have hnD : IndexLt n ((D, child w .right) :: Δ) := by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  -- the two parts, and the entries that are not the tensor's
  have hch : PlacedApart ((C, child w .left) :: (D, child w .right) :: (Γ ++ Δ)) :=
    PlacedApart.children hap
  have hfN := normAt_isArrow hMGU hnC hf
  have hgN := normAt_isArrow hMGU hnD hg
  have hap₁ : PlacedApart (Γ ++ ((D, child w .right) :: Δ)) :=
    placedApart_of_addresses hch.tail
  have hn₁ : IndexLt n (Γ ++ ((D, child w .right) :: Δ)) := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hn c (by simp [hc])
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have e₂ := PlainSiteEquivalent.of_equivalent (normList_union_left hMGU hgN.mem Γ
    (f := normAt hMGU n C (child w .left) f) hap₁ hn₁)
  have hΓ : IsArrow ((C, child w .left) :: Γ) (normList hMGU n ((C, child w .left) :: Γ) f) := by
    have h := normList_isArrow hMGU ((C, child w .left) :: Γ) (indexLt_append_nil hnC)
      (isArrow_append_nil hf)
    rwa [List.append_nil] at h
  have hap₂ : PlacedApart (Δ ++ ((C, child w .left) :: Γ)) :=
    (placedApart_of_addresses hch : PlacedApart ((Δ ++ ((C, child w .left) :: Γ)) ++
      [(D, child w .right)])).sublist (List.sublist_append_left _ _)
  have hn₂ : IndexLt n (Δ ++ ((C, child w .left) :: Γ)) := by
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hn c (by simp [hc])
    · exact hn (.tensor C D, w) List.mem_cons_self
    · exact hn c (by simp [hc])
  have e₃ := PlainSiteEquivalent.of_equivalent (normList_union_right hMGU hΓ.mem Δ
    (g := normAt hMGU n D (child w .right) g) hap₂ hn₂)
  have e₄ : PlainSiteEquivalent (normList hMGU n Δ (normList hMGU n Γ
      ((normAt hMGU n C (child w .left) f).disjointUnion (normAt hMGU n D (child w .right) g))))
      (normList hMGU n Δ ((normList hMGU n ((C, child w .left) :: Γ) f).disjointUnion
        (normAt hMGU n D (child w .right) g))) := normList_congr hMGU Δ e₂
  have e₅ := (normList_same_norm hMGU hnC hf).disjointUnion (normList_same_norm hMGU hnD hg)
  exact e₁.trans (e₄.trans (e₃.trans e₅))

/-- **(vi) `N` respects the par**, up to the sites of plain rays: `N` of an arrow over
`(C ⅋ D, w), Γ` is `N` of it as an arrow over `(C, w.l), (D, w.r), Γ`. -/
theorem norm_par (hf : IsArrow ((.par C D, w) :: Γ) f) :
    PlainSiteEquivalent (norm hMGU ((.par C D, w) :: Γ) f)
      (norm hMGU ((C, child w .left) :: (D, child w .right) :: Γ) f) := by
  have hn : IndexLt (freshIndex ((.par C D, w) :: Γ)) ((.par C D, w) :: Γ) := indexLt_freshIndex _
  have e₁ : PlainSiteEquivalent (norm hMGU ((.par C D, w) :: Γ) f)
      (normList hMGU (freshIndex ((.par C D, w) :: Γ))
        ((C, child w .left) :: (D, child w .right) :: Γ) f) :=
    normList_congr hMGU Γ (normAt_par hMGU hn hf)
  have hf' : IsArrow ((C, child w .left) :: (D, child w .right) :: Γ) f := by
    refine ⟨PlacedApart.children hf.apart, ?_⟩
    rw [placed_par_cons hMGU hf.apart]
    exact hf.mem
  refine e₁.trans (normList_same_norm hMGU (fun c hc => ?_) hf')
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · exact hn (.par C D, w) List.mem_cons_self
  · exact hn (.par C D, w) List.mem_cons_self
  · exact hn c (by simp [hc])

end Connectives

/-! ## The kernel (vii) -/

section Kernel

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A context for an entry** `(C, w)`: an arrow over `(C^⊥, v), Λ`, given by its address `v`, the
rest `Λ` of its placement, and the constellation. -/
structure EntryContext where
  address : SequentVertex
  rest : Placement
  arrow : RawConstellation signature

/-- **The placements of a list of contexts**, one for each entry of a list. -/
def contextPlacement : Placement → List EntryContext → Placement
  | (C, _) :: cs, k :: ks => ((C.dual, k.address) :: k.rest) ++ contextPlacement cs ks
  | _, _ => []

/-- **The contexts are arrows**, one for each entry of the list. -/
def ContextArrows : Placement → List EntryContext → Prop
  | [], [] => True
  | (C, _) :: cs, k :: ks => IsArrow ((C.dual, k.address) :: k.rest) k.arrow ∧ ContextArrows cs ks
  | _, _ => False

/-- **Contexts for the entries `cs` of an arrow over `cs, Γ`**: one for each entry, an arrow with
the dual of the entry's formula among its own, all the addresses of the arrow and of the contexts
being apart. -/
structure IsContexts (cs Γ : Placement) (ks : List EntryContext) : Prop where
  apart : PlacedApart ((cs ++ Γ) ++ contextPlacement cs ks)
  arrows : ContextArrows cs ks

/-- **An arrow in the contexts**: it is cut with each, at its entry, one after the other. -/
noncomputable def cutWith : Placement → List EntryContext → RawConstellation signature →
    RawConstellation signature
  | (C, w) :: cs, k :: ks, f => cutWith cs ks (wiredCut hMGU C w k.address f k.arrow)
  | _, _, f => f

variable {n m : Nat} {Γ Θ : Placement} {f f' : RawConstellation signature}

theorem cutWith_congr : ∀ (cs : Placement) (ks : List EntryContext)
    {f f' : RawConstellation signature}, PlainSiteEquivalent f f' →
      PlainSiteEquivalent (cutWith hMGU cs ks f) (cutWith hMGU cs ks f')
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | (_, _) :: cs, _ :: ks, _, _, h =>
      cutWith_congr cs ks (PlainSiteEquivalent.wiredCut hMGU h (PlainSiteEquivalent.refl _))

/-- **In contexts, `N` at their entries does nothing**, up to the sites of plain rays. By (v): `N`
at the entry of the first cut does nothing inside it, and `N` at the others goes inside. -/
theorem cutWith_normList : ∀ (cs : Placement) (ks : List EntryContext) {Γ : Placement}
    {f : RawConstellation signature}, IndexLt n ((cs ++ Γ) ++ contextPlacement cs ks) →
      IsArrow (cs ++ Γ) f → IsContexts cs Γ ks →
        PlainSiteEquivalent (cutWith hMGU cs ks (normList hMGU n cs f)) (cutWith hMGU cs ks f)
  | [], _, _, _, _, _, _ => PlainSiteEquivalent.refl _
  | _ :: _, [], _, _, _, _, hk => hk.arrows.elim
  | (C, w) :: cs, k :: ks, Γ, f, hn, hf, hk => by
      obtain ⟨hg, harr⟩ := hk.arrows
      -- the placement of the first cut
      have p : (((C, w) :: cs ++ Γ) ++ contextPlacement ((C, w) :: cs) (k :: ks)).Perm
          ((C, w) :: (C.dual, k.address) :: ((cs ++ Γ) ++ k.rest) ++ contextPlacement cs ks) := by
        show (((C, w) :: cs ++ Γ) ++ (((C.dual, k.address) :: k.rest) ++
          contextPlacement cs ks)).Perm _
        perm_count
      have hap₀ := PlacedApart.perm p.symm hk.apart
      have hn₀ := hn.perm p
      have hap₁ : PlacedApart ((C, w) :: (C, k.address) :: ((cs ++ Γ) ++ k.rest)) :=
        placedApart_of_snd_sublist (by
          simp only [List.map_cons]
          exact List.Sublist.refl _)
          (hap₀.sublist (List.sublist_append_left _ _))
      have hn₁ : IndexLt n ((C, w) :: (C, k.address) :: ((cs ++ Γ) ++ k.rest)) := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact hn₀ _ (by simp)
        · exact hn₀ (C.dual, k.address) (by simp)
        · refine hn₀ c ?_
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢
          exact .inr (.inr (.inl hc))
      have hnf : IndexLt n ((C, w) :: (cs ++ Γ)) := hn₁.mono fun c hc => by
        simp only [List.mem_cons, List.mem_append] at hc ⊢
        rcases hc with h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
      -- `N` at the other entries goes inside the first cut, and `N` at its entry does nothing
      have e₁ := normList_wiredCut_left hMGU hg cs hap₁ hn₁ (normAt_isArrow hMGU hnf hf)
      have e₂ := normList_congr hMGU (n := n) cs (wiredCut_normAt_left hMGU hap₁ hn₁ hf hg)
      have e₃ := cutWith_congr hMGU cs ks (e₁.symm.trans e₂)
      -- the other cuts
      have hfg : IsArrow (cs ++ (Γ ++ k.rest)) (wiredCut hMGU C w k.address f k.arrow) := by
        rw [← List.append_assoc]
        exact hf.comp hMGU hap₁ hg
      have hap₂ : PlacedApart ((cs ++ (Γ ++ k.rest)) ++ contextPlacement cs ks) := by
        rw [← List.append_assoc]
        exact hap₀.sublist (.cons _ (.cons _ (List.Sublist.refl _)))
      have hn₂ : IndexLt n ((cs ++ (Γ ++ k.rest)) ++ contextPlacement cs ks) := by
        rw [← List.append_assoc]
        exact hn₀.mono fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
      exact e₃.trans (cutWith_normList cs ks hn₂ hfg ⟨hap₂, harr⟩)

/-- **A placement moved onto itself is kept**, entry by entry. -/
theorem movesBelow_of_moves_self {σ : SiteRelocation} {Θ Θ' : Placement}
    (h : MovesPlacement σ Θ Θ') :
    Θ = Θ' → ∀ c ∈ Θ, σ.MovesBelow c.2 c.2 := by
  induction h with
  | nil => exact fun _ c hc => absurd hc List.not_mem_nil
  | cons D hw _ ih =>
      intro e c hc
      injection e with e₁ e₂
      injection e₁ with _ ew
      subst ew
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hw
      · exact ih e₂ c hc

/-! ### The canonical identities as contexts -/

/-- **The canonical identities as contexts**: for each entry, that of its formula, at two root
addresses, all of them distinct. -/
noncomputable def identityContexts : Nat → Placement → List EntryContext
  | _, [] => []
  | m, (C, _) :: cs => ⟨(m, []), [(C, (m + 1, []))], etaWires C.dual (m, []) (m + 1, [])⟩ ::
      identityContexts (m + 2) cs

/-- The other ends of the identities. -/
def identityEnds : Nat → Placement → Placement
  | _, [] => []
  | m, (C, _) :: cs => (C, (m + 1, [])) :: identityEnds (m + 2) cs

theorem identityEnds_map_fst : ∀ (m : Nat) (cs : Placement),
    (identityEnds m cs).map Prod.fst = cs.map Prod.fst
  | _, [] => rfl
  | m, (C, _) :: cs => by
      show C :: (identityEnds (m + 2) cs).map Prod.fst = C :: cs.map Prod.fst
      rw [identityEnds_map_fst (m + 2) cs]

theorem identityEnds_le : ∀ (m : Nat) (cs : Placement), ∀ c ∈ identityEnds m cs, m < c.2.1
  | _, [], c, hc => absurd hc List.not_mem_nil
  | m, (C, w) :: cs, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · show m < m + 1
        omega
      · have := identityEnds_le (m + 2) cs c hc
        omega

theorem contextPlacement_identity_le : ∀ (m : Nat) (cs : Placement),
    ∀ c ∈ contextPlacement cs (identityContexts m cs), m ≤ c.2.1
  | _, [], c, hc => absurd hc List.not_mem_nil
  | m, (C, w) :: cs, c, hc => by
      have hc' : c ∈ ((C.dual, ((m, []) : SequentVertex)) :: [(C, (m + 1, []))]) ++
          contextPlacement cs (identityContexts (m + 2) cs) := hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with (rfl | rfl) | hc'
      · exact Nat.le_refl _
      · show m ≤ m + 1
        omega
      · have := contextPlacement_identity_le (m + 2) cs c hc'
        omega

/-- **The canonical identities are contexts.** -/
theorem identityContexts_isContexts : ∀ (cs : Placement) (m : Nat) {Γ : Placement},
    IndexLt m (cs ++ Γ) → PlacedApart (cs ++ Γ) → IsContexts cs Γ (identityContexts m cs) := by
  have harr : ∀ (cs : Placement) (m : Nat), ContextArrows cs (identityContexts m cs) := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
        intro m
        obtain ⟨C, w⟩ := c
        exact ⟨(etaWires_isAdmissibleArrow C (apart_of_index (by show m ≠ m + 1; omega))).arrow,
          ih (m + 2)⟩
  have hap : ∀ (cs : Placement) (m : Nat),
      PlacedApart (contextPlacement cs (identityContexts m cs)) := by
    intro cs
    induction cs with
    | nil => exact fun _ => List.Pairwise.nil
    | cons c cs ih =>
        intro m
        obtain ⟨C, w⟩ := c
        show PlacedApart (((C.dual, ((m, []) : SequentVertex)) :: [(C, (m + 1, []))]) ++
          contextPlacement cs (identityContexts (m + 2) cs))
        refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_,
          ih (m + 2)⟩⟩
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact apart_of_index (by show m ≠ m + 1; omega)
          · exact apart_of_index (by
              have := contextPlacement_identity_le (m + 2) cs d hd
              show m ≠ d.2.1
              omega)
        · exact apart_of_index (by
            have := contextPlacement_identity_le (m + 2) cs d hd
            show m + 1 ≠ d.2.1
            omega)
  intro cs m Γ hm hΓ
  refine ⟨List.pairwise_append.mpr ⟨hΓ, hap cs m, fun c hc d hd => ?_⟩, harr cs m⟩
  exact apart_of_index (by
    have h₁ := hm c hc
    have h₂ := contextPlacement_identity_le m cs d hd
    show c.2.1 ≠ d.2.1
    omega)

/-- **An arrow admissible at the entries, in the canonical identities, is the arrow with the entries
relocated to their ends**, up to the sites of plain rays. By the unit law, one entry after the
other. -/
theorem cutWith_identityContexts : ∀ (cs : Placement) (m : Nat) {Γ : Placement}
    {f : RawConstellation signature} {τ : SiteRelocation}, IndexLt m (cs ++ Γ) →
      IsArrow (cs ++ Γ) f → (∀ c ∈ cs, AdmissibleAt c.1 c.2 f) →
        MovesPlacement τ (cs ++ Γ) (identityEnds m cs ++ Γ) →
          PlainSiteEquivalent (cutWith hMGU cs (identityContexts m cs) f) (τ.relocate f)
  | [], _, _, f, τ, _, hf, _, hτ => by
      rw [hτ.relocate_self hf.mem.1.2]
      exact PlainSiteEquivalent.refl _
  | (C, w) :: cs, m, Γ, f, τ, hm, hf, ha, hτ => by
      have hap := placedApart_normAt hm hf.apart
      -- the first cut, by the unit law
      obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := (C, w) :: (cs ++ Γ))
        (Θ' := (C, (m + 1, [])) :: (cs ++ Γ)) rfl hf.apart hap.tail.tail [] fun _ _ _ hc =>
          absurd hc List.not_mem_nil
      have e₁ := PlainSiteEquivalent.of_equivalent
        (comp_identity hMGU hap hf (ha (C, w) List.mem_cons_self) hσ)
      have e₂ := cutWith_congr hMGU cs (identityContexts (m + 2) cs) e₁
      -- the relocated arrow
      have p : (cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ).Perm
          ((C, (m + 1, [])) :: (cs ++ Γ)) := List.perm_middle
      have hσf : IsArrow (cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ) (σ.relocate f) :=
        (hf.relocate hσ).perm p.symm
      have hm' : IndexLt (m + 2) (cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ) := by
        intro c hc
        rcases List.mem_cons.mp (p.mem_iff.mp hc) with rfl | hc
        · show m + 1 < m + 2
          omega
        · have := hm c (List.mem_cons_of_mem _ hc)
          omega
      have hσ' : MovesPlacement σ (cs ++ Γ) (cs ++ Γ) := by
        cases hσ with
        | cons _ _ t => exact t
      have ha' : ∀ c ∈ cs, AdmissibleAt c.1 c.2 (σ.relocate f) := fun c hc => by
        exact (admissibleAt_relocate hf.mem.1.2 (movesBelow_of_moves_self hσ' rfl c
          (List.mem_append_left _ hc))).mpr (ha c (List.mem_cons_of_mem _ hc))
      -- the other cuts
      have q : (identityEnds (m + 2) cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ).Perm
          ((C, (m + 1, [])) :: (identityEnds (m + 2) cs ++ Γ)) := List.perm_middle
      have hends :
          PlacedApart (identityEnds (m + 2) cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ) :=
        PlacedApart.perm q (hτ.placedApart hf.apart)
      obtain ⟨τ', hτ', -⟩ := exists_movesPlacement
        (Θ := cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ)
        (Θ' := identityEnds (m + 2) cs ++ (C, ((m + 1, []) : SequentVertex)) :: Γ)
        (by simp only [List.map_append, List.map_cons, identityEnds_map_fst]) hσf.apart hends []
        fun _ _ _ hc => absurd hc List.not_mem_nil
      have e₃ := cutWith_identityContexts cs (m + 2) hm' hσf ha' hτ'
      -- the composite of the two relocations
      have hτ'' : MovesPlacement τ' ((C, (m + 1, [])) :: (cs ++ Γ))
          ((C, (m + 1, [])) :: (identityEnds (m + 2) cs ++ Γ)) := by
        obtain ⟨t₁, t₂⟩ := hτ'.append_inv (identityEnds_map_fst (m + 2) cs).symm
        cases t₂ with
        | cons _ hw t => exact .cons C hw (t₁.append t)
      rw [hσ.relocate_comp_eq hτ'' hτ hf.mem.1.2] at e₃
      exact e₂.trans e₃

/-! ### The kernel -/

/-- **(vii) The kernel of `N` at a list of entries.** For arrows `f` and `f'` over `cs, Γ`: `N f`
and `N f'`, at the entries `cs`, are the same exactly when `f` and `f'` are the same in all contexts
for these entries. -/
theorem normList_same_iff_contexts (cs : Placement) (hn : IndexLt n (cs ++ Γ))
    (hf : IsArrow (cs ++ Γ) f) (hf' : IsArrow (cs ++ Γ) f') :
    PlainSiteEquivalent (normList hMGU n cs f) (normList hMGU n cs f') ↔
      ∀ ks, IsContexts cs Γ ks →
        PlainSiteEquivalent (cutWith hMGU cs ks f) (cutWith hMGU cs ks f') := by
  constructor
  · intro e ks hk
    -- a level above the contexts
    have hm := indexLt_freshIndex ((cs ++ Γ) ++ contextPlacement cs ks)
    generalize freshIndex ((cs ++ Γ) ++ contextPlacement cs ks) = m at hm
    have hm' : IndexLt m (cs ++ Γ) := hm.mono fun c hc => List.mem_append_left _ hc
    have e' : PlainSiteEquivalent (normList hMGU m cs f) (normList hMGU m cs f') :=
      ((normList_level hMGU cs hn hm' hf).trans e).trans (normList_level hMGU cs hm' hn hf')
    exact (cutWith_normList hMGU cs ks hm hf hk).symm.trans
      ((cutWith_congr hMGU cs ks e').trans (cutWith_normList hMGU cs ks hm hf' hk))
  · intro h
    -- the canonical identities
    have hk := identityContexts_isContexts cs n hn hf.apart
    have hm := indexLt_freshIndex ((cs ++ Γ) ++ contextPlacement cs (identityContexts n cs))
    generalize freshIndex ((cs ++ Γ) ++ contextPlacement cs (identityContexts n cs)) = m at hm
    have hm' : IndexLt m (cs ++ Γ) := hm.mono fun c hc => List.mem_append_left _ hc
    have hN := normList_isArrow hMGU cs hm' hf
    have hN' := normList_isArrow hMGU cs hm' hf'
    have hends : PlacedApart (identityEnds n cs ++ Γ) := by
      have hap : PlacedApart (identityEnds n cs) := by
        have key : ∀ (cs : Placement) (k : Nat), PlacedApart (identityEnds k cs) := by
          intro cs
          induction cs with
          | nil => exact fun _ => List.Pairwise.nil
          | cons c cs ih =>
              intro k
              obtain ⟨C, w⟩ := c
              refine List.pairwise_cons.mpr ⟨fun d hd => ?_, ih (k + 2)⟩
              exact apart_of_index (by
                have := identityEnds_le (k + 2) cs d hd
                show k + 1 ≠ d.2.1
                omega)
        exact key cs n
      refine List.pairwise_append.mpr ⟨hap, (List.pairwise_append.mp hf.apart).2.1,
        fun c hc d hd => ?_⟩
      exact apart_of_index (by
        have h₁ := identityEnds_le n cs c hc
        have h₂ := hn d (List.mem_append_right _ hd)
        show c.2.1 ≠ d.2.1
        omega)
    obtain ⟨τ, hτ, -⟩ := exists_movesPlacement (Θ := cs ++ Γ) (Θ' := identityEnds n cs ++ Γ)
      (by simp only [List.map_append, identityEnds_map_fst]) hf.apart hends [] fun _ _ _ hc =>
        absurd hc List.not_mem_nil
    have e₁ := cutWith_identityContexts hMGU cs n hn hN (admissibleAt_normList hMGU cs hm' hf) hτ
    have e₂ := cutWith_identityContexts hMGU cs n hn hN' (admissibleAt_normList hMGU cs hm' hf') hτ
    have e₃ := cutWith_normList hMGU cs (identityContexts n cs) hm hf hk
    have e₄ := cutWith_normList hMGU cs (identityContexts n cs) hm hf' hk
    have e₅ : PlainSiteEquivalent (τ.relocate (normList hMGU m cs f))
        (τ.relocate (normList hMGU m cs f')) :=
      e₁.symm.trans (e₃.trans ((h _ hk).trans (e₄.symm.trans e₂)))
    -- relocated back
    obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := identityEnds n cs ++ Γ) (Θ' := cs ++ Γ)
      (by simp only [List.map_append, identityEnds_map_fst]) hends hf.apart [] fun _ _ _ hc =>
        absurd hc List.not_mem_nil
    have e₆ := e₅.relocate σ
    rw [hτ.relocate_comp_eq hσ (moves_id _) hN.mem.1.2,
      hτ.relocate_comp_eq hσ (moves_id _) hN'.mem.1.2, (moves_id _).relocate_self hN.mem.1.2,
      (moves_id _).relocate_self hN'.mem.1.2] at e₆
    exact ((normList_level hMGU cs hm' hn hf).trans e₆).trans (normList_level hMGU cs hn hm' hf')

/-- **(vii) The kernel of `N`.** For arrows `f` and `f'` over `Θ`: `N f` and `N f'` are the same
exactly when `f` and `f'` are the same in all contexts that cut an arrow at each entry. -/
theorem norm_same_iff_contexts (hf : IsArrow Θ f) (hf' : IsArrow Θ f') :
    PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ f') ↔
      ∀ ks, IsContexts Θ [] ks →
        PlainSiteEquivalent (cutWith hMGU Θ ks f) (cutWith hMGU Θ ks f') :=
  normList_same_iff_contexts hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ))
    (isArrow_append_nil hf) (isArrow_append_nil hf')

/-- **(vii) The kernel of `N` at an entry**: `N f` and `N f'` at `(C, w)` are the same exactly when
the composites of `f` and of `f'` along `C` with any arrow are. -/
theorem normAt_same_iff_contexts {C : Formula} {w : SequentVertex}
    (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f)
    (hf' : IsArrow ((C, w) :: Γ) f') :
    PlainSiteEquivalent (normAt hMGU n C w f) (normAt hMGU n C w f') ↔
      ∀ (v : SequentVertex) (Λ : Placement) (g : RawConstellation signature),
        PlacedApart (((C, w) :: Γ) ++ ((C.dual, v) :: Λ)) → IsArrow ((C.dual, v) :: Λ) g →
          PlainSiteEquivalent (wiredCut hMGU C w v f g) (wiredCut hMGU C w v f' g) := by
  have key := normList_same_iff_contexts hMGU [(C, w)] hn hf hf'
  constructor
  · intro e v Λ g hap hg
    refine key.mp e [⟨v, Λ, g⟩] ⟨?_, hg, trivial⟩
    show PlacedApart (((C, w) :: Γ) ++ (((C.dual, v) :: Λ) ++ []))
    rw [List.append_nil]
    exact hap
  · intro h
    refine key.mpr fun ks hk => ?_
    match ks, hk with
    | [], hk => exact hk.arrows.elim
    | [k], hk =>
        refine h k.address k.rest k.arrow ?_ hk.arrows.1
        have hap : PlacedApart (((C, w) :: Γ) ++ (((C.dual, k.address) :: k.rest) ++ [])) :=
          hk.apart
        rwa [List.append_nil] at hap
    | _ :: _ :: _, hk => exact hk.arrows.2.elim

/-- **`N f` is the same as `f` in all contexts.** -/
theorem cutWith_norm (hf : IsArrow Θ f) {ks : List EntryContext} (hk : IsContexts Θ [] ks) :
    PlainSiteEquivalent (cutWith hMGU Θ ks (norm hMGU Θ f)) (cutWith hMGU Θ ks f) :=
  (norm_same_iff_contexts hMGU (norm_isArrow hMGU hf) hf).mp
    (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hf)) ks hk

/-- **And it is the only admissible arrow that is**, up to the equality of arrows. -/
theorem same_norm_of_contexts {g : RawConstellation signature} (hf : IsArrow Θ f)
    (hg : IsAdmissibleArrow Θ g)
    (h : ∀ ks, IsContexts Θ [] ks →
      PlainSiteEquivalent (cutWith hMGU Θ ks g) (cutWith hMGU Θ ks f)) :
    PlainSiteEquivalent g (norm hMGU Θ f) :=
  (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hg)).symm.trans
    ((norm_same_iff_contexts hMGU hg.arrow hf).mpr h)

end Kernel

end TranscendentalSyntax.MLL.LocalisedStellar
