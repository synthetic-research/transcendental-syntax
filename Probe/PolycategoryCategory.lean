import Probe.PolycategoryStructural

/-!
# Probe (research only, #58 C3): the symmetry and the associativity of the tensor, as morphisms (P5)

Track P, stage P5, second part, on the category of admissible morphisms at the roots
(`Probe/AdmissibleCategory.lean`).

**Composition, component by component** (`rootComp_tree`). `putAt x y f` is a morphism at the roots
put at two other addresses; the choice of the relocation does not matter (`putAt_eq`). Let `F` be
the union of morphisms `fᵢ : Aᵢ → Bᵢ`, with their outputs at the factors of a tensor of the `Bᵢ`,
bracketed in any way, and their inputs anywhere below the root `0`, apart. Let `G` be the union of
morphisms `gᵢ : Bᵢ → Cᵢ`, with their inputs at the factors, and their outputs anywhere below the
root `1`. Then the composite of `F` with `G` is the union of the composites of the `fᵢ` with the
`gᵢ`, put at the outer addresses, up to `PlainSiteEquivalent`. For **all** morphisms: only the cut
of two unions (`wiredCut_union`) is used. Interchange is the case of two components at the children.

**The symmetry** `rootSymm A B : A ⊗ B → B ⊗ A` is the canonical identities of the two factors with
their ends exchanged. It is the arrow of the tensor of `B` and `A` (`rootSymm_eq`), an admissible
morphism, its own inverse, and natural (`rootSymm_laws`).

**The associativity** `rootAssoc A B C : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`, and back (`rootAssocInv`), is
the canonical identities of the three factors, put from the one bracketing to the other: the
canonical identity, relocated. They are admissible morphisms, inverse, and natural
(`rootAssoc_laws`).

The laws are up to `PlainSiteEquivalent`. Naturality is for admissible morphisms: it uses the unit
laws of the components. `hMGU` appears where a composite or M0 does.

**Not claimed.** No coherence law (pentagon, hexagon) is proved; by hand, they are consequences of
the universal property of the tensor in the polycategory (`Probe/PolycategoryTensor.lean`). There is
no unit of the tensor. Scope: the localised stellar model of `Experiments/LocalisedStellar`,
unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires relocate_etaWires exists_reloc_pair)
open LocalisedStellar.BlockFacts (relocTrans placedSites_singleton)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_comm apart_of_index
  movesBelow_comp)
open ProbeFormulaAssociativity (located_disjointUnion)
open ProbeFrozenCut (IsMorphism IsAdmissible AllArrows AdmissibleArrows wiredCut rootComp rootOut
  rootIn rootOut_moves rootIn_moves rootIdent rootIdent_isAdmissible rootComp_congr comp_root
  comp_closure rootComp_isMorphism rootComp_ident rootIdent_comp exists_moves relocate_back
  relocate_congr_of_moves movesBelow_of_moves_pair placedApart_of_snd_sublist)

/-! ## A morphism at the roots, put at two addresses -/

section Placed

variable {A B C : Formula} {x x' y y' u v : SequentVertex} {f f' g : RawConstellation signature}
  {ρ σ : SiteRelocation}

open Classical in
/-- **A morphism at the roots, put at the addresses `x` and `y`**: relocated by any relocation that
moves the roots there. -/
noncomputable def putAt (x y : SequentVertex) (f : RawConstellation signature) :
    RawConstellation signature :=
  if h : ∃ ρ : SiteRelocation, ρ.MovesBelow (0, []) x ∧ ρ.MovesBelow (1, []) y then
    (Classical.choose h).relocate f
  else f

/-- **The choice of the relocation does not matter.** -/
theorem putAt_eq (hf : IsMorphism A B (0, []) (1, []) f) (hx : ρ.MovesBelow (0, []) x)
    (hy : ρ.MovesBelow (1, []) y) : putAt x y f = ρ.relocate f := by
  have h : ∃ ρ : SiteRelocation, ρ.MovesBelow (0, []) x ∧ ρ.MovesBelow (1, []) y := ⟨ρ, hx, hy⟩
  unfold putAt
  rw [dite_eq_left h]
  have hc := Classical.choose_spec h
  exact relocate_congr_of_moves (.cons A.dual hc.1 (.cons B hc.2 .nil))
    (.cons A.dual hx (.cons B hy .nil)) hf.mem.1.2

/-- **Relocated**, it is put at the new addresses. -/
theorem relocate_putAt (hf : IsMorphism A B (0, []) (1, []) f)
    (hxy : MLL.Apart (Below x) (Below y)) (hx : σ.MovesBelow x x') (hy : σ.MovesBelow y y') :
    σ.relocate (putAt x y f) = putAt x' y' f := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_reloc_pair hxy
  rw [putAt_eq hf h₁ h₂, putAt_eq (ρ := relocTrans ρ σ) hf (movesBelow_comp h₁ hx)
    (movesBelow_comp h₂ hy), SiteRelocation.relocate_comp]
  rfl

/-- **At the roots it is the morphism.** -/
theorem putAt_root (hf : IsMorphism A B (0, []) (1, []) f) : putAt (0, []) (1, []) f = f := by
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h)
      [(A.dual, (0, [])), (B, (1, []))] [(A.dual, (0, [])), (B, (1, []))] :=
    Moves.of_fixed fun _ _ _ => rfl
  rw [putAt_eq hf (movesBelow_of_moves_pair hid).1 (movesBelow_of_moves_pair hid).2]
  exact (isMorphism_iff_isArrow.mp hf).relocate_self hid

theorem putAt_isMorphism (hf : IsMorphism A B (0, []) (1, []) f)
    (hxy : MLL.Apart (Below x) (Below y)) : IsMorphism A B x y (putAt x y f) := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_reloc_pair hxy
  rw [putAt_eq hf h₁ h₂]
  exact isMorphism_iff_isArrow.mpr ((isMorphism_iff_isArrow.mp hf).relocate
    (.cons A.dual h₁ (.cons B h₂ .nil)))

theorem putAt_isAdmissible (hf : IsAdmissible A B (0, []) (1, []) f)
    (hxy : MLL.Apart (Below x) (Below y)) : IsAdmissible A B x y (putAt x y f) := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_reloc_pair hxy
  rw [putAt_eq hf.morphism h₁ h₂]
  exact hf.relocate (.cons A.dual h₁ (.cons B h₂ .nil))

theorem putAt_congr (h : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (putAt x y f) (putAt x y f') := by
  unfold putAt
  split
  · exact h.relocate _
  · exact h

/-- **The canonical identity, put at two addresses.** -/
theorem putAt_rootIdent (E : Formula) (hxy : MLL.Apart (Below x) (Below y)) :
    putAt x y (rootIdent E) = etaWires E.dual x y := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_reloc_pair hxy
  rw [putAt_eq (rootIdent_isAdmissible E).morphism h₁ h₂]
  exact relocate_etaWires E.dual h₁ h₂

/-- **The tensor of two morphisms at the roots**, as two morphisms put under the children. -/
theorem tensorMor_eq {A' B' : Formula} (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism A' B' (0, []) (1, []) g) :
    tensorMor f g = (putAt (child (0, []) .left) (child (1, []) .left) f).disjointUnion
      (putAt (child (0, []) .right) (child (1, []) .right) g) := by
  rw [putAt_eq hf (childReloc_movesBelow .left 0) (childReloc_movesBelow .left 1),
    putAt_eq hg (childReloc_movesBelow .right 0) (childReloc_movesBelow .right 1)]
  rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composition of two morphisms that are put at apart addresses** is the composition at the
roots, put at the outer addresses. -/
theorem comp_putAt (hap : PlacedApart [(A.dual, x), (B, u), (B.dual, v), (C, y)])
    (hf : IsMorphism A B (0, []) (1, []) f) (hg : IsMorphism B C (0, []) (1, []) g) :
    PlainSiteEquivalent (wiredCut hMGU B u v (putAt x u f) (putAt v y g))
      (putAt x y (rootComp hMGU B f g)) := by
  have hxu : MLL.Apart (Below x) (Below u) := hap.head _ List.mem_cons_self
  have hvy : MLL.Apart (Below v) (Below y) := hap.tail.tail.head _ List.mem_cons_self
  have hxy : MLL.Apart (Below x) (Below y) :=
    hap.head _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hF := putAt_isMorphism hf hxu
  have hG := putAt_isMorphism hg hvy
  have hroot : ∀ (D E : Formula),
      PlacedApart [(D, ((0 : Nat), ([] : List Branch))), (E, (1, []))] := fun _ _ =>
    placedApart_pair roots_apart_below
  obtain ⟨ρ₁, h₁⟩ := exists_moves (Θ := [(A.dual, x), (B, u)])
    (Θ' := [(A.dual, (0, [])), (B, (1, []))]) rfl hF.apart (hroot _ _)
  obtain ⟨ρ₂, h₂⟩ := exists_moves (Θ := [(B.dual, v), (C, y)])
    (Θ' := [(B.dual, (0, [])), (C, (1, []))]) rfl hG.apart (hroot _ _)
  obtain ⟨ρ, h⟩ := exists_moves (Θ := [(A.dual, x), (C, y)])
    (Θ' := [(A.dual, (0, [])), (C, (1, []))]) rfl (placedApart_pair hxy) (hroot _ _)
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := [(A.dual, (0, [])), (C, (1, []))])
    (Θ' := [(A.dual, x), (C, y)]) rfl (hroot _ _) (placedApart_pair hxy)
  have e := comp_root hMGU hap hF hG h₁ h₂ h
  rw [relocate_putAt hf hxu (movesBelow_of_moves_pair h₁).1 (movesBelow_of_moves_pair h₁).2,
    relocate_putAt hg hvy (movesBelow_of_moves_pair h₂).1 (movesBelow_of_moves_pair h₂).2,
    putAt_root hf, putAt_root hg] at e
  have hW := comp_closure hMGU hap hF hG
  have e' := e.relocate σ
  rw [relocate_back h hσ hW.mem.1.2,
    ← putAt_eq (rootComp_isMorphism hMGU hf hg) (movesBelow_of_moves_pair hσ).1
      (movesBelow_of_moves_pair hσ).2] at e'
  exact e'

end Placed

/-! ## Composition, component by component -/

section Trees

/-- **A component**: two composable morphisms at the roots, `f : A → B` and `g : B → C`, and the
addresses of `A^⊥` and of `C`. -/
structure Component where
  A : Formula
  B : Formula
  C : Formula
  x : SequentVertex
  y : SequentVertex
  f : RawConstellation signature
  g : RawConstellation signature

/-- **Components in a tree**: the middle formula is the tensor of the middle formulas of the
components, bracketed as the tree. -/
inductive CTree where
  | leaf (c : Component)
  | node (s t : CTree)

namespace CTree

/-- The middle formula. -/
def middle : CTree → Formula
  | leaf c => c.B
  | node s t => .tensor s.middle t.middle

/-- The union of the first morphisms, with their outputs at the middle formula at `u`. -/
noncomputable def left : CTree → SequentVertex → RawConstellation signature
  | leaf c, u => putAt c.x u c.f
  | node s t, u => (s.left (child u .left)).disjointUnion (t.left (child u .right))

/-- The union of the second morphisms, with their inputs at the middle formula at `v`. -/
noncomputable def right : CTree → SequentVertex → RawConstellation signature
  | leaf c, v => putAt v c.y c.g
  | node s t, v => (s.right (child v .left)).disjointUnion (t.right (child v .right))

/-- The union of the composites. -/
noncomputable def comp
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    CTree → RawConstellation signature
  | leaf c => putAt c.x c.y (rootComp hMGU c.B c.f c.g)
  | node s t => (s.comp hMGU).disjointUnion (t.comp hMGU)

/-- The addresses of the outer ends. -/
def ends : CTree → List SequentVertex
  | leaf c => [c.x, c.y]
  | node s t => s.ends ++ t.ends

/-- The morphisms are morphisms. -/
def Good : CTree → Prop
  | leaf c => IsMorphism c.A c.B (0, []) (1, []) c.f ∧ IsMorphism c.B c.C (0, []) (1, []) c.g
  | node s t => s.Good ∧ t.Good

end CTree

/-- **Addresses that are apart.** -/
def Spread (l : List SequentVertex) : Prop :=
  l.Pairwise fun a b => MLL.Apart (Below a) (Below b)

/-- **The sites below some addresses.** -/
def sitesBelow (l : List SequentVertex) : StableSite → Prop := fun ℓ => ∃ x ∈ l, Below x ℓ

theorem Spread.apart {l l' : List SequentVertex} (h : Spread (l ++ l')) :
    MLL.Apart (sitesBelow l) (sitesBelow l') := by
  rintro ℓ ⟨x, hx, hℓ⟩ ⟨y, hy, hℓ'⟩
  exact (List.pairwise_append.mp h).2.2 x hx y hy ℓ hℓ hℓ'

theorem Spread.perm {l l' : List SequentVertex} (p : l.Perm l') (h : Spread l) : Spread l' :=
  (List.Perm.pairwise_iff (fun {_ _} hxy => apart_comm hxy) p).mp h

/-- **The children of two apart addresses, in their place.** -/
theorem Spread.children {u v : SequentVertex} {l : List SequentVertex}
    (h : Spread (u :: v :: l)) :
    Spread (child u .left :: child v .left :: child u .right :: child v .right :: l) := by
  have hu := List.pairwise_cons.mp h
  have hv := List.pairwise_cons.mp hu.2
  have huv := hu.1 v List.mem_cons_self
  refine List.pairwise_cons.mpr ⟨fun a ha => ?_, List.pairwise_cons.mpr ⟨fun a ha => ?_,
    List.pairwise_cons.mpr ⟨fun a ha => ?_, List.pairwise_cons.mpr ⟨fun a ha => ?_, hv.2⟩⟩⟩⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact apart_children_four huv _ _
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact apart_children u
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact apart_children_four huv _ _
        · exact apart_child (hu.1 a (List.mem_cons_of_mem _ ha))
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact apart_comm (apart_children_four huv _ _)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact apart_children v
      · exact apart_child (hv.1 a ha)
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact apart_children_four huv _ _
    · exact apart_child (hu.1 a (List.mem_cons_of_mem _ ha))
  · exact apart_child (hv.1 a ha)

theorem Spread.head {u : SequentVertex} {l : List SequentVertex} (h : Spread (u :: l)) :
    ∀ x ∈ l, MLL.Apart (Below u) (Below x) := (List.pairwise_cons.mp h).1

theorem Spread.child {u : SequentVertex} {l l' : List SequentVertex} (d : Branch)
    (h : Spread (u :: l)) (hl : l'.Sublist l) : Spread (MLL.child u d :: l') :=
  List.pairwise_cons.mpr ⟨fun x hx => apart_child (h.head x (hl.subset hx)),
    (List.pairwise_cons.mp h).2.sublist hl⟩

theorem sitesBelow_mono {l l' : List SequentVertex}
    (h : ∀ x ∈ l, ∃ y ∈ l', ∀ ℓ, Below x ℓ → Below y ℓ) (ℓ : StableSite) (hℓ : sitesBelow l ℓ) :
    sitesBelow l' ℓ := by
  obtain ⟨x, hx, hℓ⟩ := hℓ
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact ⟨y, hy, hxy ℓ hℓ⟩

/-- **The first morphisms are located below their ends.** -/
theorem CTree.located_left : ∀ (T : CTree) {u : SequentVertex}, T.Good → Spread (u :: T.ends) →
    Located (sitesBelow (u :: T.ends)) (T.left u)
  | .leaf c, u, hT, hS => by
      have hxu : MLL.Apart (Below c.x) (Below u) := apart_comm (hS.head c.x List.mem_cons_self)
      refine (putAt_isMorphism hT.1 hxu).mem.1.2.mono fun ℓ hℓ => ?_
      rw [placedSites_cons, placedSites_singleton] at hℓ
      rcases hℓ with hℓ | hℓ
      · exact ⟨c.x, List.mem_cons_of_mem _ List.mem_cons_self, formulaSites_below _ _ hℓ⟩
      · exact ⟨u, List.mem_cons_self, formulaSites_below _ _ hℓ⟩
  | .node s t, u, hT, hS => by
      have h₁ := CTree.located_left s hT.1
        (hS.child .left (List.sublist_append_left s.ends t.ends))
      have h₂ := CTree.located_left t hT.2
        (hS.child .right (List.sublist_append_right s.ends t.ends))
      refine located_disjointUnion (h₁.mono (sitesBelow_mono fun x hx => ?_))
        (h₂.mono (sitesBelow_mono fun x hx => ?_))
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨u, List.mem_cons_self, fun ℓ => below_of_child⟩
        · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), fun _ h => h⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨u, List.mem_cons_self, fun ℓ => below_of_child⟩
        · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), fun _ h => h⟩

/-- **And the second ones.** -/
theorem CTree.located_right : ∀ (T : CTree) {v : SequentVertex}, T.Good → Spread (v :: T.ends) →
    Located (sitesBelow (v :: T.ends)) (T.right v)
  | .leaf c, v, hT, hS => by
      have hvy : MLL.Apart (Below v) (Below c.y) :=
        hS.head c.y (List.mem_cons_of_mem _ List.mem_cons_self)
      refine (putAt_isMorphism hT.2 hvy).mem.1.2.mono fun ℓ hℓ => ?_
      rw [placedSites_cons, placedSites_singleton] at hℓ
      rcases hℓ with hℓ | hℓ
      · exact ⟨v, List.mem_cons_self, formulaSites_below _ _ hℓ⟩
      · exact ⟨c.y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          formulaSites_below _ _ hℓ⟩
  | .node s t, v, hT, hS => by
      have h₁ := CTree.located_right s hT.1
        (hS.child .left (List.sublist_append_left s.ends t.ends))
      have h₂ := CTree.located_right t hT.2
        (hS.child .right (List.sublist_append_right s.ends t.ends))
      refine located_disjointUnion (h₁.mono (sitesBelow_mono fun x hx => ?_))
        (h₂.mono (sitesBelow_mono fun x hx => ?_))
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v, List.mem_cons_self, fun ℓ => below_of_child⟩
        · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), fun _ h => h⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v, List.mem_cons_self, fun ℓ => below_of_child⟩
        · exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), fun _ h => h⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composition along a tensor is component by component**, for unions of morphisms, with the
middle formula bracketed in any way. By the cut of two unions (`wiredCut_union`); no admissibility.
-/
theorem CTree.wiredCut_tree : ∀ (T : CTree) {u v : SequentVertex}, T.Good →
    Spread (u :: v :: T.ends) →
      PlainSiteEquivalent (wiredCut hMGU T.middle u v (T.left u) (T.right v)) (T.comp hMGU)
  | .leaf c, u, v, hT, hS => by
      have hap : PlacedApart [(c.A.dual, c.x), (c.B, u), (c.B.dual, v), (c.C, c.y)] := by
        have q : [u, v, c.x, c.y].Perm [c.x, u, v, c.y] :=
          (List.perm_middle (l₁ := [u, v]) (a := c.x) (l₂ := [c.y]))
        exact (List.pairwise_map (f := Prod.snd) (R := fun a b => MLL.Apart (Below a) (Below b))
          (l := [(c.A.dual, c.x), (c.B, u), (c.B.dual, v), (c.C, c.y)])).mp (hS.perm q)
      exact comp_putAt hMGU hap hT.1 hT.2
  | .node s t, u, v, hT, hS => by
      have huv : MLL.Apart (Below u) (Below v) := hS.head v List.mem_cons_self
      have hS' : Spread ((child u .left :: child v .left :: s.ends) ++
          (child u .right :: child v .right :: t.ends)) := by
        refine Spread.perm ?_ hS.children
        refine .cons _ (.cons _ ?_)
        exact (List.perm_append_comm (l₁ := [child u .right, child v .right])
          (l₂ := s.ends)).append_right t.ends |>.trans (by
            rw [List.append_assoc]
            exact List.Perm.refl _)
      have hs := (List.pairwise_append.mp hS').1
      have ht := (List.pairwise_append.mp hS').2.1
      have hsu : Spread (child u .left :: s.ends) := hs.sublist (.cons_cons _ (.cons _
        (List.Sublist.refl _)))
      have hsv : Spread (child v .left :: s.ends) := hs.sublist (.cons _ (List.Sublist.refl _))
      have htu : Spread (child u .right :: t.ends) := ht.sublist (.cons_cons _ (.cons _
        (List.Sublist.refl _)))
      have htv : Spread (child v .right :: t.ends) := ht.sublist (.cons _ (List.Sublist.refl _))
      have mono : ∀ {a b : SequentVertex} {l : List SequentVertex} (ℓ : StableSite),
          sitesBelow (a :: l) ℓ → sitesBelow (a :: b :: l) ℓ := fun ℓ h =>
        sitesBelow_mono (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨x, List.mem_cons_self, fun _ h => h⟩
          · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), fun _ h => h⟩) ℓ h
      have mono' : ∀ {a b : SequentVertex} {l : List SequentVertex} (ℓ : StableSite),
          sitesBelow (b :: l) ℓ → sitesBelow (a :: b :: l) ℓ := fun ℓ h =>
        sitesBelow_mono (fun x hx => ⟨x, List.mem_cons_of_mem _ hx, fun _ h => h⟩) ℓ h
      have e := wiredCut_union hMGU (C := s.middle) (D := t.middle) huv hS'.apart
        (fun ℓ h => ⟨_, List.mem_cons_self, formulaSites_below _ _ h⟩)
        (fun ℓ h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, formulaSites_below _ _ h⟩)
        (fun ℓ h => ⟨_, List.mem_cons_self, formulaSites_below _ _ h⟩)
        (fun ℓ h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, formulaSites_below _ _ h⟩)
        ((CTree.located_left s hT.1 hsu).mono mono) ((CTree.located_right s hT.1 hsv).mono mono')
        ((CTree.located_left t hT.2 htu).mono mono) ((CTree.located_right t hT.2 htv).mono mono')
      exact (PlainSiteEquivalent.of_equivalent e).trans
        ((CTree.wiredCut_tree s hT.1 hs).disjointUnion (CTree.wiredCut_tree t hT.2 ht))

end Trees

/-! ## Composition at the roots, component by component -/

section RootTrees

namespace CTree

/-- The outer ends of the components are below the roots `0` and `1`. -/
def Rooted : CTree → Prop
  | leaf c => c.x.1 = 0 ∧ c.y.1 = 1
  | node s t => s.Rooted ∧ t.Rooted

theorem Rooted.ends : ∀ {T : CTree}, T.Rooted → ∀ x ∈ T.ends, x.1 = 0 ∨ x.1 = 1
  | .leaf c, h, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl h.1
      · rw [List.mem_singleton.mp hx]
        exact .inr h.2
  | .node s t, h, x, hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact Rooted.ends h.1 x hx
      · exact Rooted.ends h.2 x hx

variable {σ : SiteRelocation}

/-- **The first morphisms, relocated**: the middle formula moves, and the outer ends are kept. -/
theorem relocate_left : ∀ (T : CTree) {u u' : SequentVertex}, T.Good → T.Rooted → u.1 = 1 →
    σ.MovesBelow u u' → (∀ π, σ.MovesBelow (0, π) (0, π)) → σ.relocate (T.left u) = T.left u'
  | .leaf c, u, u', hT, hR, hu, hσ, h0 => by
      have hx : c.x = (0, c.x.2) := Prod.ext hR.1 rfl
      refine relocate_putAt hT.1 (apart_of_index (by rw [hR.1, hu]; decide)) ?_ hσ
      rw [hx]
      exact h0 _
  | .node s t, u, u', hT, hR, hu, hσ, h0 => by
      show σ.relocate ((s.left _).disjointUnion (t.left _)) = _
      rw [SiteRelocation.relocate_disjointUnion,
        relocate_left s (u := child u .left) hT.1 hR.1 hu (hσ.child .left) h0,
        relocate_left t (u := child u .right) hT.2 hR.2 hu (hσ.child .right) h0]
      rfl

/-- **And the second ones.** -/
theorem relocate_right : ∀ (T : CTree) {v v' : SequentVertex}, T.Good → T.Rooted → v.1 = 0 →
    σ.MovesBelow v v' → (∀ π, σ.MovesBelow (1, π) (1, π)) → σ.relocate (T.right v) = T.right v'
  | .leaf c, v, v', hT, hR, hv, hσ, h1 => by
      have hy : c.y = (1, c.y.2) := Prod.ext hR.2 rfl
      refine relocate_putAt hT.2 (apart_of_index (by rw [hR.2, hv]; decide)) hσ ?_
      rw [hy]
      exact h1 _
  | .node s t, v, v', hT, hR, hv, hσ, h1 => by
      show σ.relocate ((s.right _).disjointUnion (t.right _)) = _
      rw [SiteRelocation.relocate_disjointUnion,
        relocate_right s (v := child v .left) hT.1 hR.1 hv (hσ.child .left) h1,
        relocate_right t (v := child v .right) hT.2 hR.2 hv (hσ.child .right) h1]
      rfl

end CTree

theorem movesBelow_path {σ : SiteRelocation} {n m : Nat} (h : σ.MovesBelow (n, []) (m, []))
    (π : List Branch) : σ.MovesBelow (n, π) (m, π) := fun π' => by
  have := h (π ++ π')
  simpa using this

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composition at the roots along a tensor is component by component**, for unions of
morphisms, with the middle formula bracketed in any way. No admissibility. -/
theorem rootComp_tree (T : CTree) (hT : T.Good) (hR : T.Rooted) (hS : Spread T.ends) :
    PlainSiteEquivalent (rootComp hMGU T.middle (T.left (1, [])) (T.right (0, [])))
      (T.comp hMGU) := by
  unfold rootComp
  rw [T.relocate_left hT hR rfl (movesBelow_of_moves_pair (rootOut_moves T.middle T.middle)).2
      (movesBelow_path (movesBelow_of_moves_pair (rootOut_moves T.middle T.middle)).1),
    T.relocate_right hT hR rfl (movesBelow_of_moves_pair (rootIn_moves T.middle T.middle)).1
      (movesBelow_path (movesBelow_of_moves_pair (rootIn_moves T.middle T.middle)).2)]
  refine T.wiredCut_tree hMGU hT (List.pairwise_cons.mpr ⟨fun x hx => apart_of_index ?_,
    List.pairwise_cons.mpr ⟨fun x hx => apart_of_index ?_, hS⟩⟩)
  · rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · rcases hR.ends x hx with h | h <;> rw [h] <;> decide
  · rcases hR.ends x hx with h | h <;> rw [h] <;> decide

end RootTrees

/-! ## The symmetry and the associativity of the tensor, as morphisms -/

section Laws

/-- **The laws of a natural symmetry** of an operation on objects and arrows, with no quotient: an
isomorphism, natural in the two arguments. -/
structure SymmetryLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) (obj : Obj → Obj → Obj)
    (arr : Arr → Arr → Arr) (symm : Obj → Obj → Arr) : Prop where
  mem : ∀ A B, Hom (obj A B) (obj B A) (symm A B)
  inverse : ∀ A B, Same (comp (obj B A) (symm A B) (symm B A)) (ident (obj A B))
  natural : ∀ {A A' B B' f g}, Hom A A' f → Hom B B' g →
    Same (comp (obj A' B') (arr f g) (symm A' B')) (comp (obj B A) (symm A B) (arr g f))

/-- **The laws of a natural associativity**, with no quotient: an isomorphism, natural in the three
arguments. -/
structure AssociativityLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop)
    (Same : Arr → Arr → Prop) (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr)
    (obj : Obj → Obj → Obj) (arr : Arr → Arr → Arr) (assoc inv : Obj → Obj → Obj → Arr) : Prop where
  mem : ∀ A B C, Hom (obj (obj A B) C) (obj A (obj B C)) (assoc A B C)
  mem_inv : ∀ A B C, Hom (obj A (obj B C)) (obj (obj A B) C) (inv A B C)
  inverse : ∀ A B C, Same (comp (obj A (obj B C)) (assoc A B C) (inv A B C))
    (ident (obj (obj A B) C))
  inverse' : ∀ A B C, Same (comp (obj (obj A B) C) (inv A B C) (assoc A B C))
    (ident (obj A (obj B C)))
  natural : ∀ {A A' B B' C C' f g h}, Hom A A' f → Hom B B' g → Hom C C' h →
    Same (comp (obj (obj A' B') C') (arr (arr f g) h) (assoc A' B' C'))
      (comp (obj A (obj B C)) (assoc A B C) (arr f (arr g h)))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' C C' : Formula} {f g h : RawConstellation signature}

/-- **The symmetry of the tensor** `A ⊗ B → B ⊗ A`: the identities of `B` and of `A`, put with their
ends exchanged. -/
noncomputable def rootSymm (A B : Formula) : RawConstellation signature :=
  (putAt (child (0, []) .right) (child (1, []) .left) (rootIdent B)).disjointUnion
    (putAt (child (0, []) .left) (child (1, []) .right) (rootIdent A))

/-- The addresses below the two roots are apart. -/
theorem apart_below_roots {u v : SequentVertex} (hu : u.1 = 0) (hv : v.1 = 1) :
    MLL.Apart (Below u) (Below v) := apart_of_index (by rw [hu, hv]; decide)

/-- **It is the arrow of the tensor** of `B` and `A`. -/
theorem rootSymm_eq (A B : Formula) : rootSymm A B =
    tensorArrow B A (child (0, []) .right) (child (0, []) .left) (1, []) := by
  unfold rootSymm tensorArrow
  rw [putAt_rootIdent (x := child (0, []) .right) (y := child (1, []) .left) B
      (apart_below_roots rfl rfl),
    putAt_rootIdent (x := child (0, []) .left) (y := child (1, []) .right) A
      (apart_below_roots rfl rfl)]

include hMGU in
/-- **It is an admissible morphism.** -/
theorem rootSymm_isAdmissible (A B : Formula) :
    IsAdmissible (.tensor A B) (.tensor B A) (0, []) (1, []) (rootSymm A B) := by
  have hap : PlacedApart [(.tensor B A, ((1 : Nat), ([] : List Branch))),
      (B.dual, child (0, []) .right), (A.dual, child (0, []) .left)] :=
    List.pairwise_cons.mpr ⟨fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact apart_comm (apart_below_roots rfl rfl)
      · rw [List.mem_singleton.mp hc]
        exact apart_comm (apart_below_roots rfl rfl),
      placedApart_pair (apart_comm (apart_children _))⟩
  have T := (tensorArrow_isTensor hMGU hap).over
  rw [← rootSymm_eq] at T
  have p : [(.tensor B A, ((1 : Nat), ([] : List Branch))), (B.dual, child (0, []) .right),
      (A.dual, child (0, []) .left)].Perm [(A.dual, child (0, []) .left),
        (B.dual, child (0, []) .right), (.tensor B A, ((1 : Nat), ([] : List Branch)))] :=
    List.reverse_perm _ |>.symm
  exact isAdmissible_iff_isAdmissibleArrow.mpr
    ((isAdmissibleArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mp (T.perm p))

/-- Two addresses that are apart, by computation: of different indices, or neither a prefix of the
other. -/
def apartB (u v : SequentVertex) : Bool :=
  u.1 != v.1 || (!(u.2.isPrefixOf v.2) && !(v.2.isPrefixOf u.2))

theorem apart_of_apartB {u v : SequentVertex} (h : apartB u v = true) :
    MLL.Apart (Below u) (Below v) := by
  rintro ℓ ⟨π, rfl⟩ ⟨π', e⟩
  obtain ⟨hi, hp⟩ : u.1 = v.1 ∧ u.2 ++ π = v.2 ++ π' := Prod.mk.inj (StableSite.address.inj e)
  unfold apartB at h
  simp only [hi, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases List.append_eq_append_iff.mp hp with ⟨as, h₁, -⟩ | ⟨bs, h₁, -⟩
  · have := List.isPrefixOf_iff_prefix.mpr ⟨as, h₁.symm⟩
    rw [this] at h
    exact absurd h.1 (by decide)
  · have := List.isPrefixOf_iff_prefix.mpr ⟨bs, h₁.symm⟩
    rw [this] at h
    exact absurd h.2 (by decide)

theorem spread_of_apartB {l : List SequentVertex} (h : l.Pairwise fun u v => apartB u v = true) :
    Spread l := h.imp apart_of_apartB

theorem union_comm (X Y : RawConstellation signature) :
    PlainSiteEquivalent (X.disjointUnion Y) (Y.disjointUnion X) :=
  PlainSiteEquivalent.of_equivalent ⟨RawConstellation.disjointUnion_comm X Y⟩

theorem union_assoc (X Y Z : RawConstellation signature) :
    PlainSiteEquivalent ((X.disjointUnion Y).disjointUnion Z)
      (X.disjointUnion (Y.disjointUnion Z)) :=
  PlainSiteEquivalent.of_equivalent ⟨RawConstellation.disjointUnion_assoc X Y Z⟩

theorem rootIdent_isMorphism (E : Formula) : IsMorphism E E (0, []) (1, []) (rootIdent E) :=
  (rootIdent_isAdmissible E).morphism

/-- **A morphism that is admissible, then an identity, put at two addresses.** -/
theorem putAt_comp_ident {x y : SequentVertex} (hf : IsAdmissible A B (0, []) (1, []) f) :
    PlainSiteEquivalent (putAt x y (rootComp hMGU B f (rootIdent B))) (putAt x y f) :=
  putAt_congr (PlainSiteEquivalent.of_equivalent (rootComp_ident hMGU hf))

theorem putAt_ident_comp {x y : SequentVertex} (hf : IsAdmissible A B (0, []) (1, []) f) :
    PlainSiteEquivalent (putAt x y (rootComp hMGU A (rootIdent A) f)) (putAt x y f) :=
  putAt_congr (PlainSiteEquivalent.of_equivalent (rootIdent_comp hMGU hf))

/-- **The symmetry is natural.** -/
theorem rootSymm_natural (hf : IsAdmissible A A' (0, []) (1, []) f)
    (hg : IsAdmissible B B' (0, []) (1, []) g) :
    PlainSiteEquivalent
      (rootComp hMGU (.tensor A' B') (tensorMor f g) (rootSymm A' B'))
      (rootComp hMGU (.tensor B A) (rootSymm A B) (tensorMor g f)) := by
  -- the two sides, component by component
  have e := rootComp_tree hMGU (.node
    (.leaf ⟨A, A', A', child (0, []) .left, child (1, []) .right, f, rootIdent A'⟩)
    (.leaf ⟨B, B', B', child (0, []) .right, child (1, []) .left, g, rootIdent B'⟩))
    ⟨⟨hf.morphism, rootIdent_isMorphism A'⟩, ⟨hg.morphism, rootIdent_isMorphism B'⟩⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ (spread_of_apartB (by simp only [CTree.ends]; decide))
  have e' := rootComp_tree hMGU (.node
    (.leaf ⟨B, B, B', child (0, []) .right, child (1, []) .left, rootIdent B, g⟩)
    (.leaf ⟨A, A, A', child (0, []) .left, child (1, []) .right, rootIdent A, f⟩))
    ⟨⟨rootIdent_isMorphism B, hg.morphism⟩, ⟨rootIdent_isMorphism A, hf.morphism⟩⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ (spread_of_apartB (by simp only [CTree.ends]; decide))
  rw [tensorMor_eq hf.morphism hg.morphism, tensorMor_eq hg.morphism hf.morphism]
  refine (rootComp_congr hMGU (PlainSiteEquivalent.refl _) (union_comm _ _)).trans (e.trans ?_)
  refine PlainSiteEquivalent.trans ?_ e'.symm
  exact ((putAt_comp_ident hMGU hf).disjointUnion (putAt_comp_ident hMGU hg)).trans
    ((union_comm _ _).trans ((putAt_ident_comp hMGU hg).disjointUnion
      (putAt_ident_comp hMGU hf)).symm)

/-- **And its own inverse.** -/
theorem rootSymm_inverse (A B : Formula) :
    PlainSiteEquivalent (rootComp hMGU (.tensor B A) (rootSymm A B) (rootSymm B A))
      (rootIdent (.tensor A B)) := by
  have e := rootComp_tree hMGU (.node
    (.leaf ⟨B, B, B, child (0, []) .right, child (1, []) .right, rootIdent B, rootIdent B⟩)
    (.leaf ⟨A, A, A, child (0, []) .left, child (1, []) .left, rootIdent A, rootIdent A⟩))
    ⟨⟨rootIdent_isMorphism B, rootIdent_isMorphism B⟩,
      ⟨rootIdent_isMorphism A, rootIdent_isMorphism A⟩⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ (spread_of_apartB (by simp only [CTree.ends]; decide))
  refine (rootComp_congr hMGU (PlainSiteEquivalent.refl _) (union_comm _ _)).trans (e.trans ?_)
  refine ((putAt_ident_comp hMGU (rootIdent_isAdmissible B)).disjointUnion
    (putAt_ident_comp hMGU (rootIdent_isAdmissible A))).trans ((union_comm _ _).trans ?_)
  have e' := PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent A B)
  rwa [tensorMor_eq (rootIdent_isMorphism A) (rootIdent_isMorphism B)] at e'

/-- **The symmetry of the tensor of the admissible morphisms.** -/
theorem rootSymm_laws : SymmetryLaws AdmissibleArrows PlainSiteEquivalent (rootComp hMGU) rootIdent
    Formula.tensor tensorMor rootSymm where
  mem A B := rootSymm_isAdmissible hMGU A B
  inverse A B := rootSymm_inverse hMGU A B
  natural hf hg := rootSymm_natural hMGU hf hg

/-- **The associativity of the tensor** `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`: the identities of the three
factors, put from the one bracketing to the other. -/
noncomputable def rootAssoc (A B C : Formula) : RawConstellation signature :=
  (putAt (child (child (0, []) .left) .left) (child (1, []) .left) (rootIdent A)).disjointUnion
    ((putAt (child (child (0, []) .left) .right) (child (child (1, []) .right) .left)
        (rootIdent B)).disjointUnion
      (putAt (child (0, []) .right) (child (child (1, []) .right) .right) (rootIdent C)))

/-- **And back**, `A ⊗ (B ⊗ C) → (A ⊗ B) ⊗ C`. -/
noncomputable def rootAssocInv (A B C : Formula) : RawConstellation signature :=
  ((putAt (child (0, []) .left) (child (child (1, []) .left) .left) (rootIdent A)).disjointUnion
    (putAt (child (child (0, []) .right) .left) (child (child (1, []) .left) .right)
      (rootIdent B))).disjointUnion
    (putAt (child (child (0, []) .right) .right) (child (1, []) .right) (rootIdent C))

include hMGU in
/-- **The tensor of two morphisms, put at two addresses**, is the two put at the children. -/
theorem putAt_tensorMor {x y : SequentVertex} (hf : IsMorphism A A' (0, []) (1, []) f)
    (hg : IsMorphism B B' (0, []) (1, []) g) (hxy : MLL.Apart (Below x) (Below y)) :
    putAt x y (tensorMor f g) = (putAt (child x .left) (child y .left) f).disjointUnion
      (putAt (child x .right) (child y .right) g) := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_reloc_pair hxy
  rw [putAt_eq (tensorMor_isMorphism hMGU hf hg) h₁ h₂, tensorMor_eq hf hg,
    SiteRelocation.relocate_disjointUnion,
    relocate_putAt hf (apart_below_roots rfl rfl) (h₁.child .left) (h₂.child .left),
    relocate_putAt hg (apart_below_roots rfl rfl) (h₁.child .right) (h₂.child .right)]

include hMGU in
/-- **The tensor of three morphisms, bracketed to the left.** -/
theorem tensorMor_left_eq (hf : IsMorphism A A' (0, []) (1, []) f)
    (hg : IsMorphism B B' (0, []) (1, []) g) (hh : IsMorphism C C' (0, []) (1, []) h) :
    tensorMor (tensorMor f g) h =
      ((putAt (child (child (0, []) .left) .left) (child (child (1, []) .left) .left)
          f).disjointUnion
        (putAt (child (child (0, []) .left) .right) (child (child (1, []) .left) .right)
          g)).disjointUnion
        (putAt (child (0, []) .right) (child (1, []) .right) h) := by
  rw [tensorMor_eq (tensorMor_isMorphism hMGU hf hg) hh,
    putAt_tensorMor hMGU hf hg (apart_below_roots rfl rfl)]

include hMGU in
/-- **And to the right.** -/
theorem tensorMor_right_eq (hf : IsMorphism A A' (0, []) (1, []) f)
    (hg : IsMorphism B B' (0, []) (1, []) g) (hh : IsMorphism C C' (0, []) (1, []) h) :
    tensorMor f (tensorMor g h) =
      (putAt (child (0, []) .left) (child (1, []) .left) f).disjointUnion
        ((putAt (child (child (0, []) .right) .left) (child (child (1, []) .right) .left)
          g).disjointUnion
          (putAt (child (child (0, []) .right) .right) (child (child (1, []) .right) .right)
            h)) := by
  rw [tensorMor_eq hf (tensorMor_isMorphism hMGU hg hh),
    putAt_tensorMor hMGU hg hh (apart_below_roots rfl rfl)]

/-- **The identity of three factors**, bracketed to the left. -/
theorem rootIdent_left (A B C : Formula) : PlainSiteEquivalent
    (tensorMor (tensorMor (rootIdent A) (rootIdent B)) (rootIdent C))
    (rootIdent (.tensor (.tensor A B) C)) :=
  (tensorMor_congr (PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent A B))
    (PlainSiteEquivalent.refl _)).trans
    (PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent (.tensor A B) C))

theorem rootIdent_right (A B C : Formula) : PlainSiteEquivalent
    (tensorMor (rootIdent A) (tensorMor (rootIdent B) (rootIdent C)))
    (rootIdent (.tensor A (.tensor B C))) :=
  (tensorMor_congr (PlainSiteEquivalent.refl _)
    (PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent B C))).trans
    (PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent A (.tensor B C)))

/-- **The associativity is natural.** -/
theorem rootAssoc_natural (hf : IsAdmissible A A' (0, []) (1, []) f)
    (hg : IsAdmissible B B' (0, []) (1, []) g) (hh : IsAdmissible C C' (0, []) (1, []) h) :
    PlainSiteEquivalent
      (rootComp hMGU (.tensor (.tensor A' B') C') (tensorMor (tensorMor f g) h)
        (rootAssoc A' B' C'))
      (rootComp hMGU (.tensor A (.tensor B C)) (rootAssoc A B C)
        (tensorMor f (tensorMor g h))) := by
  have e := rootComp_tree hMGU (.node (.node
    (.leaf ⟨A, A', A', child (child (0, []) .left) .left, child (1, []) .left, f, rootIdent A'⟩)
    (.leaf ⟨B, B', B', child (child (0, []) .left) .right, child (child (1, []) .right) .left, g,
      rootIdent B'⟩))
    (.leaf ⟨C, C', C', child (0, []) .right, child (child (1, []) .right) .right, h,
      rootIdent C'⟩))
    ⟨⟨⟨hf.morphism, rootIdent_isMorphism A'⟩, ⟨hg.morphism, rootIdent_isMorphism B'⟩⟩,
      ⟨hh.morphism, rootIdent_isMorphism C'⟩⟩
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
    (spread_of_apartB (by simp only [CTree.ends]; decide))
  have e' := rootComp_tree hMGU (.node
    (.leaf ⟨A, A, A', child (child (0, []) .left) .left, child (1, []) .left, rootIdent A, f⟩)
    (.node (.leaf ⟨B, B, B', child (child (0, []) .left) .right,
      child (child (1, []) .right) .left, rootIdent B, g⟩)
      (.leaf ⟨C, C, C', child (0, []) .right, child (child (1, []) .right) .right, rootIdent C,
        h⟩)))
    ⟨⟨rootIdent_isMorphism A, hf.morphism⟩, ⟨rootIdent_isMorphism B, hg.morphism⟩,
      ⟨rootIdent_isMorphism C, hh.morphism⟩⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (spread_of_apartB (by simp only [CTree.ends]; decide))
  rw [tensorMor_left_eq hMGU hf.morphism hg.morphism hh.morphism,
    tensorMor_right_eq hMGU hf.morphism hg.morphism hh.morphism]
  refine (rootComp_congr hMGU (PlainSiteEquivalent.refl _) (union_assoc _ _ _).symm).trans
    (e.trans ?_)
  refine PlainSiteEquivalent.trans ?_ e'.symm
  exact (((putAt_comp_ident hMGU hf).disjointUnion (putAt_comp_ident hMGU hg)).disjointUnion
    (putAt_comp_ident hMGU hh)).trans ((union_assoc _ _ _).trans
      ((putAt_ident_comp hMGU hf).disjointUnion ((putAt_ident_comp hMGU hg).disjointUnion
        (putAt_ident_comp hMGU hh))).symm)

/-- **The two associativities are inverse.** -/
theorem rootAssoc_inverse (A B C : Formula) :
    PlainSiteEquivalent
      (rootComp hMGU (.tensor A (.tensor B C)) (rootAssoc A B C) (rootAssocInv A B C))
      (rootIdent (.tensor (.tensor A B) C)) := by
  have e := rootComp_tree hMGU (.node
    (.leaf ⟨A, A, A, child (child (0, []) .left) .left, child (child (1, []) .left) .left,
      rootIdent A, rootIdent A⟩)
    (.node (.leaf ⟨B, B, B, child (child (0, []) .left) .right,
      child (child (1, []) .left) .right, rootIdent B, rootIdent B⟩)
      (.leaf ⟨C, C, C, child (0, []) .right, child (1, []) .right, rootIdent C, rootIdent C⟩)))
    ⟨⟨rootIdent_isMorphism A, rootIdent_isMorphism A⟩,
      ⟨rootIdent_isMorphism B, rootIdent_isMorphism B⟩,
      ⟨rootIdent_isMorphism C, rootIdent_isMorphism C⟩⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (spread_of_apartB (by simp only [CTree.ends]; decide))
  refine (rootComp_congr hMGU (PlainSiteEquivalent.refl _) (union_assoc _ _ _)).trans
    (e.trans ?_)
  refine ((putAt_ident_comp hMGU (rootIdent_isAdmissible A)).disjointUnion
    ((putAt_ident_comp hMGU (rootIdent_isAdmissible B)).disjointUnion
      (putAt_ident_comp hMGU (rootIdent_isAdmissible C)))).trans
    ((union_assoc _ _ _).symm.trans ?_)
  have e' := rootIdent_left A B C
  rwa [tensorMor_left_eq hMGU (rootIdent_isMorphism A) (rootIdent_isMorphism B)
    (rootIdent_isMorphism C)] at e'

theorem rootAssoc_inverse' (A B C : Formula) :
    PlainSiteEquivalent
      (rootComp hMGU (.tensor (.tensor A B) C) (rootAssocInv A B C) (rootAssoc A B C))
      (rootIdent (.tensor A (.tensor B C))) := by
  have e := rootComp_tree hMGU (.node (.node
    (.leaf ⟨A, A, A, child (0, []) .left, child (1, []) .left, rootIdent A, rootIdent A⟩)
    (.leaf ⟨B, B, B, child (child (0, []) .right) .left, child (child (1, []) .right) .left,
      rootIdent B, rootIdent B⟩))
    (.leaf ⟨C, C, C, child (child (0, []) .right) .right, child (child (1, []) .right) .right,
      rootIdent C, rootIdent C⟩))
    ⟨⟨⟨rootIdent_isMorphism A, rootIdent_isMorphism A⟩,
      ⟨rootIdent_isMorphism B, rootIdent_isMorphism B⟩⟩,
      ⟨rootIdent_isMorphism C, rootIdent_isMorphism C⟩⟩
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
    (spread_of_apartB (by simp only [CTree.ends]; decide))
  refine (rootComp_congr hMGU (PlainSiteEquivalent.refl _) (union_assoc _ _ _).symm).trans
    (e.trans ?_)
  refine (((putAt_ident_comp hMGU (rootIdent_isAdmissible A)).disjointUnion
    (putAt_ident_comp hMGU (rootIdent_isAdmissible B))).disjointUnion
      (putAt_ident_comp hMGU (rootIdent_isAdmissible C))).trans
    ((union_assoc _ _ _).trans ?_)
  have e' := rootIdent_right A B C
  rwa [tensorMor_right_eq hMGU (rootIdent_isMorphism A) (rootIdent_isMorphism B)
    (rootIdent_isMorphism C)] at e'

/-- An apart placement, by computation of its addresses. -/
theorem placedApart_of_apartB {Θ : Placement}
    (h : (Θ.map Prod.snd).Pairwise fun u v => apartB u v = true) : PlacedApart Θ :=
  (List.pairwise_map (f := Prod.snd) (R := fun a b => MLL.Apart (Below a) (Below b)) (l := Θ)).mp
    (spread_of_apartB h)

include hMGU in
/-- **The associativity is an admissible morphism**: the canonical identity, relocated. -/
theorem rootAssoc_isAdmissible (A B C : Formula) :
    IsAdmissible (.tensor (.tensor A B) C) (.tensor A (.tensor B C)) (0, []) (1, [])
      (rootAssoc A B C) := by
  have hid : IsAdmissibleArrow (((Formula.tensor A (.tensor B C)).dual, ((0 : Nat), [])) ::
      [(.tensor A (.tensor B C), (1, []))]) (rootIdent (.tensor A (.tensor B C))) :=
    isAdmissible_iff_isAdmissibleArrow.mp (rootIdent_isAdmissible _)
  have hL := (isAdmissibleArrow_tensor_right_iff hMGU).mp hid
  obtain ⟨ρ, hρ⟩ := exists_moves
    (Θ := [(A.dual, child (0, []) .left), (B.dual, child (child (0, []) .right) .left),
      (C.dual, child (child (0, []) .right) .right), (.tensor A (.tensor B C), (1, []))])
    (Θ' := [(A.dual, child (child (0, []) .left) .left),
      (B.dual, child (child (0, []) .left) .right), (C.dual, child (0, []) .right),
      (.tensor A (.tensor B C), (1, []))]) rfl hL.arrow.apart
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  refine isAdmissible_iff_isAdmissibleArrow.mpr
    ((IsAdmissibleArrow.congr ?_).mp (hid.tensor_assoc_symm hMGU hρ))
  -- the relocated identity
  have e := (rootIdent_right A B C).relocate ρ
  rw [tensorMor_right_eq hMGU (rootIdent_isMorphism A) (rootIdent_isMorphism B)
    (rootIdent_isMorphism C)] at e
  cases hρ with
  | cons _ hA t =>
    cases t with
    | cons _ hB t =>
      cases t with
      | cons _ hC t =>
        cases t with
        | cons _ h1 _ =>
          rw [SiteRelocation.relocate_disjointUnion, SiteRelocation.relocate_disjointUnion,
            relocate_putAt (rootIdent_isMorphism A) (apart_below_roots rfl rfl) hA
              (h1.child .left),
            relocate_putAt (rootIdent_isMorphism B) (apart_below_roots rfl rfl) hB
              ((h1.child .right).child .left),
            relocate_putAt (rootIdent_isMorphism C) (apart_below_roots rfl rfl) hC
              ((h1.child .right).child .right)] at e
          exact e.symm

include hMGU in
theorem rootAssocInv_isAdmissible (A B C : Formula) :
    IsAdmissible (.tensor A (.tensor B C)) (.tensor (.tensor A B) C) (0, []) (1, [])
      (rootAssocInv A B C) := by
  have hid : IsAdmissibleArrow (((Formula.tensor (.tensor A B) C).dual, ((0 : Nat), [])) ::
      [(.tensor (.tensor A B) C, (1, []))]) (rootIdent (.tensor (.tensor A B) C)) :=
    isAdmissible_iff_isAdmissibleArrow.mp (rootIdent_isAdmissible _)
  have hL := (isAdmissibleArrow_tensor_left_iff hMGU).mp hid
  obtain ⟨ρ, hρ⟩ := exists_moves
    (Θ := [(A.dual, child (child (0, []) .left) .left),
      (B.dual, child (child (0, []) .left) .right), (C.dual, child (0, []) .right),
      (.tensor (.tensor A B) C, (1, []))])
    (Θ' := [(A.dual, child (0, []) .left), (B.dual, child (child (0, []) .right) .left),
      (C.dual, child (child (0, []) .right) .right), (.tensor (.tensor A B) C, (1, []))]) rfl
    hL.arrow.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  refine isAdmissible_iff_isAdmissibleArrow.mpr
    ((IsAdmissibleArrow.congr ?_).mp (hid.tensor_assoc hMGU hρ))
  have e := (rootIdent_left A B C).relocate ρ
  rw [tensorMor_left_eq hMGU (rootIdent_isMorphism A) (rootIdent_isMorphism B)
    (rootIdent_isMorphism C)] at e
  cases hρ with
  | cons _ hA t =>
    cases t with
    | cons _ hB t =>
      cases t with
      | cons _ hC t =>
        cases t with
        | cons _ h1 _ =>
          rw [SiteRelocation.relocate_disjointUnion, SiteRelocation.relocate_disjointUnion,
            relocate_putAt (rootIdent_isMorphism A) (apart_below_roots rfl rfl) hA
              ((h1.child .left).child .left),
            relocate_putAt (rootIdent_isMorphism B) (apart_below_roots rfl rfl) hB
              ((h1.child .left).child .right),
            relocate_putAt (rootIdent_isMorphism C) (apart_below_roots rfl rfl) hC
              (h1.child .right)] at e
          exact e.symm

/-- **The associativity of the tensor of the admissible morphisms.** -/
theorem rootAssoc_laws : AssociativityLaws AdmissibleArrows PlainSiteEquivalent (rootComp hMGU)
    rootIdent Formula.tensor tensorMor rootAssoc rootAssocInv where
  mem A B C := rootAssoc_isAdmissible hMGU A B C
  mem_inv A B C := rootAssocInv_isAdmissible hMGU A B C
  inverse A B C := rootAssoc_inverse hMGU A B C
  inverse' A B C := rootAssoc_inverse' hMGU A B C
  natural hf hg hh := rootAssoc_natural hMGU hf hg hh

end Laws

end TranscendentalSyntax.MLL.ProbeMultiplicative
