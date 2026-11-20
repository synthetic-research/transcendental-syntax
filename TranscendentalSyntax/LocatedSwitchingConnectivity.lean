import TranscendentalSyntax.LocatedSwitchingLinearity

/-!
# Classes are components, and the located switching test sees connectedness

The two lemmas that item (c) of #58's C3 MLL-observation study needs for a located strict
interpretation (`LocatedStrictMLL`). Both are reconstructions (#58's evidence label 6), on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, counting classes.

**Lemma (ii), in general: classes are components**
(`RawConstellation.AtMostOnePartner.classes_components`). For any constellation with bounded
support, at most one partner for each ray, renaming links and an acyclic dependency graph, there
is a map from the star occurrences onto the correct saturated classes that identifies exactly the
stars reaching each other through links. So there is one class for each component, and one class
exactly when there is a star and every two stars reach each other
(`RawConstellation.AtMostOnePartner.singleClass_iff`). No closure is asked: a ray with no partner
stays free. The proof colour-erases the rays with no partner (#292's
`RawConstellation.eraseUnlinked`, which changes no class), and applies the tree-component classes of
#207 and #237 (`componentClassOf`, `componentClassOf_eq_iff`, `exists_eq_componentClassOf`), the
library's analogue for unique partners. One class also gives no cycle, with at most one partner
(`RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass`).

**Contraction and connectivity** (`Contraction.linkConnected`, `Contraction.linkConnected_of_lifts`,
graph theory on #314's `Contraction`). A contraction keeps connectivity when every star of the
contracted constellation is the image of a selected ray; with #316's lifting and component
hypotheses (`Contraction.Lifts`, `Contraction.Connected`) it reflects it, when every star of the
original is joined by internal links to an external ray with an image.

**Lemma (i): connectivity through #314's contraction**
(`ProofStructure.switchingTest_linkConnected_iff`). For a well-formed, well-typed, cut-free
structure with conclusions `Γ` and stable vehicle `V`, and a located switching `ϕ`,
`V ⊎ Test(⊢ Γ)^ϕ` is connected exactly when the switching graph of `p.switchingOf ϕ` is. It
mirrors #332's acyclicity lemma: Lemma 4.28 for connectivity
(`linkConnected_iff_connected_withCuts`), #294's stable rays with the same links
(`ProofStructure.linkConnected_stable_iff`), and #314's contraction
(`ProofStructure.stableUnion_linkConnected_iff`), with #316's `stable_lifts` and `stable_connected`.
The new instance facts:
- every star of the located test has a first ray (`switchingTest_rayZero`: a switched component
  has a leaf), and so does every star of the stable vehicle (`ProofStructure.stableVehicle_rayZero`);
- every leaf of `⊢ Γ` has its atom's star in the stable test (`ProofStructure.stableTest_leaf`: a
  live position with an atomic formula is an atom);
- above every vertex is a leaf of the switched syntax forest (`exists_leaf_below`), so every star
  of the stable test is joined by position links to an atom's address ray
  (`ProofStructure.stableUnion_cover`, climbing as in #316's `stable_connected`), and every star of
  `V ⊎ Test(⊢ Γ)^ϕ` is the image of a selected ray (`ProofStructure.bridgeStar_surjective`).

**What is not claimed.** No execution correspondence between the stable test and the located one;
the lemmas are about dependency graphs and, for (ii), the classes of one constellation. Not
`⊥^1`, `⊥^R` or entries for the source's tests, which #240 treats.
-/

namespace TranscendentalSyntax.SourceStellar

section Components

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **Classes are components, with at most one partner**: under bounded support, at most one
partner, renaming links and an acyclic dependency graph, a map from the star occurrences onto the
correct saturated classes identifies exactly the stars that reach each other. -/
theorem RawConstellation.AtMostOnePartner.classes_components (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (hlink : Φ.RenamingLinked B) (hacyc : DependencyAcyclic Φ B) :
    ∃ f : Φ.Occurrence → RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      (∀ d, ∃ o, f o = d) ∧ ∀ o o', f o = f o' ↔ Φ.LinkReach B o.val o'.val := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  have hp := hc.linkPattern
  let E := Φ.eraseUnlinked B
  have hNE : E.SupportBelow N := hN.eraseUnlinked
  have hup : E.UniquePartners B := hone.uniquePartners_eraseUnlinked
  have hcorr : E.DiagramsCorrect B := RawConstellation.RenamingLinked.diagramsCorrect hlink.eraseUnlinked
  have hacE : DependencyAcyclic E B := DependencyAcyclic.of_linkPattern hp.symm hacyc
  have htree : ∀ o : E.Occurrence, E.TreeComponent B N o.val := fun o => hacE.treeComponent N o.val
  let bij := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
  let toE : Φ.Occurrence → E.Occurrence := fun o =>
    ⟨o.val, RawConstellation.occurs_of_shape hc.shape o.property⟩
  refine ⟨fun o => bij.backward (E.componentClassOf hNE hup hcorr (toE o)), fun d => ?_,
    fun o o' => ?_⟩
  · obtain ⟨o, ho⟩ := E.exists_eq_componentClassOf hNE hup hcorr htree (bij.forward d)
    refine ⟨⟨o.val, RawConstellation.occurs_of_shape hc.symm.shape o.property⟩, ?_⟩
    show bij.backward _ = d
    have : toE ⟨o.val, RawConstellation.occurs_of_shape hc.symm.shape o.property⟩ = o := rfl
    rw [this, ← ho, bij.leftInv]
  · constructor
    · intro h
      have h' := congrArg bij.forward h
      rw [bij.rightInv, bij.rightInv, E.componentClassOf_eq_iff hNE hup hcorr htree] at h'
      exact h'.of_linkPattern hp.symm
    · intro h
      show bij.backward _ = bij.backward _
      rw [(E.componentClassOf_eq_iff hNE hup hcorr htree (toE o) (toE o')).mpr
        (h.of_linkPattern hp)]

/-- **One class exactly when one component**, with at most one partner and no cycle: a star, and
every two stars reach each other. -/
theorem RawConstellation.AtMostOnePartner.singleClass_iff (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (hlink : Φ.RenamingLinked B) (hacyc : DependencyAcyclic Φ B) :
    Φ.SingleClass B ↔
      Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val := by
  obtain ⟨f, hsurj, hiff⟩ := hone.classes_components hN hlink hacyc
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨o, -⟩ := hsurj d
    exact ⟨⟨o⟩, fun o o' => (hiff o o').mp ((hd _).trans (hd _).symm)⟩
  · rintro ⟨⟨o⟩, h⟩
    exact ⟨f o, fun d => by
      obtain ⟨o', rfl⟩ := hsurj d
      exact (hiff o' o).mpr (h o' o)⟩

/-- **One class gives no cycle**, with at most one partner. -/
theorem RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) (hlink : Φ.RenamingLinked B)
    (h : Φ.SingleClass B) : DependencyAcyclic Φ B :=
  (hone.finiteClasses_iff_dependencyAcyclic hN hlink).mp h.finiteClasses

/-- **A star of a class is present.** -/
theorem RawConstellation.SingleClass.nonempty (h : Φ.SingleClass B) : Nonempty Φ.Occurrence := by
  obtain ⟨d, -⟩ := h
  let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  exact ⟨⟨d.onRaw.presentation.map.vertex v, d.onRaw.presentation.map.vertexDefined v⟩⟩

end Components

section Reach

variable {σ : Signature} {R R' : RawConstellation σ} {S I S' : Bool → Nat → Prop}

/-- **Two dual rays link their stars.** -/
theorem RawConstellation.linked_of_rayRef {a b : Nat × Nat} {v w : Term σ}
    (ha : R.rayRef a.1 a.2 = some v) (hb : R.rayRef b.1 b.2 = some w) (hd : Dual S v w) :
    R.Linked S a.1 b.1 := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  exact ⟨r, s, hd⟩

/-- **Reachability along the same links**: if every pair of linked references of `R` is linked in
`R'`, a star that reaches another in `R` reaches it in `R'`. -/
theorem RawConstellation.LinkReach.of_linkedRefs
    (h : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual S v w →
        ∃ v' w', R'.rayRef a.1 a.2 = some v' ∧ R'.rayRef b.1 b.2 = some w' ∧ Dual S' v' w')
    {i j : Nat} (hr : R.LinkReach S i j) : R'.LinkReach S' i j := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      obtain ⟨v', w', h₁, h₂, hd'⟩ := h (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq
        s.rayRef_eq hd
      exact .tail ih (RawConstellation.linked_of_rayRef h₁ h₂ hd')

/-- **Internally joined stars reach each other.** -/
theorem InternallyJoined.linkReach {i j : Nat} (h : InternallyJoined R S I i j) :
    R.LinkReach S i j := by
  induction h with
  | refl => exact .refl
  | step hs _ ih =>
      obtain ⟨a, b, v, w, rfl, rfl, hv, hw, hd, -⟩ := hs
      exact (RawConstellation.LinkReach.tail .refl
        (RawConstellation.linked_of_rayRef hv hw hd)).trans ih

end Reach

section Connected

variable {R R' : RawConstellation MLL.signature} {S I S' : Bool → Nat → Prop}

/-- **Connectivity along the same links**: if every pair of linked references of `R` is linked in
`R'`, and every star of `R'` is one of `R`, then `R'` is connected when `R` is. -/
theorem RawConstellation.LinkConnected.of_linkedRefs
    (h : ∀ (a b : Nat × Nat) (v w : Term MLL.signature), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual S v w →
        ∃ v' w', R'.rayRef a.1 a.2 = some v' ∧ R'.rayRef b.1 b.2 = some w' ∧ Dual S' v' w')
    (hocc : ∀ k, (R' k).isSome → (R k).isSome) (hc : R.LinkConnected S) :
    R'.LinkConnected S' :=
  fun i j hi hj => (hc i j (hocc i hi) (hocc j hj)).of_linkedRefs h

namespace Contraction

variable {f : Nat × Nat → Nat × Nat} {c : Nat × Nat → Nat} (H : Contraction R S I R' S' f c)
include H

/-- **A star reached in `R` is reached, contracted, in `R'`**: from the star `c` gives a selected
ray of `R`, the star `c` gives each selected ray of a star reached. -/
theorem linkReach_image {a : Nat × Nat} {v : Term MLL.signature} (ha : R.rayRef a.1 a.2 = some v)
    (hv : HasSelectedColour S v) {k : Nat} (hr : R.LinkReach S a.1 k) :
    ∀ (b : Nat × Nat) (w : Term MLL.signature), R.rayRef b.1 b.2 = some w →
      HasSelectedColour S w → b.1 = k → R'.LinkReach S' (c a) (c b) := by
  induction hr with
  | refl =>
      intro b w hb hw e
      rw [H.same a b v w ha hb hv hw e.symm]
      exact .refl
  | @tail j k _ hl ih =>
      intro b w hb hw e
      obtain ⟨r, s, hd⟩ := hl
      have hr : R.rayRef (j, r.index.val).1 (j, r.index.val).2 = some r.value := r.rayRef_eq
      have hs : R.rayRef (k, s.index.val).1 (k, s.index.val).2 = some s.value := s.rayRef_eq
      have h₁ := ih (j, r.index.val) r.value hr hd.1 rfl
      have h₂ : c (k, s.index.val) = c b := H.same _ b _ w hs hb hd.2.1 hw e.symm
      rw [← h₂]
      by_cases hI : HasSelectedColour I r.value
      · rw [← H.inside (j, r.index.val) (k, s.index.val) _ _ hr hs hd hI]
        exact h₁
      · obtain ⟨v', w', hv', hw', hd'⟩ := H.link (j, r.index.val) (k, s.index.val) _ _ hr hs hd hI
        have hsI : ¬ HasSelectedColour I s.value := fun h =>
          hI (H.closed (k, s.index.val) (j, r.index.val) _ _ hs hr hd.symm h)
        have e₁ := H.star (j, r.index.val) _ hr hd.1 hI
        have e₂ := H.star (k, s.index.val) _ hs hd.2.1 hsI
        have hl' := RawConstellation.linked_of_rayRef hv' hw' hd'
        rw [e₁, e₂] at hl'
        exact h₁.tail hl'

/-- **Contraction keeps connectivity**: if `R` is connected and every star of `R'` is the one `c`
gives a selected ray of `R`, then `R'` is connected. -/
theorem linkConnected (hc : R.LinkConnected S)
    (hsurj : ∀ j, (R' j).isSome → ∃ (a : Nat × Nat) (v : Term MLL.signature),
      R.rayRef a.1 a.2 = some v ∧ HasSelectedColour S v ∧ c a = j) :
    R'.LinkConnected S' := by
  intro i j hi hj
  obtain ⟨a, v, ha, hv, rfl⟩ := hsurj i hi
  obtain ⟨b, w, hb, hw, rfl⟩ := hsurj j hj
  have hai : (R a.1).isSome := by
    obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef ha
    exact r.isSome
  have hbi : (R b.1).isSome := by
    obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef hb
    exact r.isSome
  exact H.linkReach_image ha hv (hc a.1 b.1 hai hbi) b w hb hw rfl

/-- **A star reached in `R'` lifts**: with every link lifted and each component connected, a star
of `R'` reached from the star `c` gives an external ray `a` is the star of an external ray reached
from `a`'s star in `R`. -/
theorem lift_linkReach (hl : Lifts R S I R' S' f) (hcon : Connected R S I c) {a : Nat × Nat} {v : Term MLL.signature}
    (ha : R.rayRef a.1 a.2 = some v) (hv : HasSelectedColour S v) (hvI : ¬ HasSelectedColour I v)
    {k : Nat} (hr : R'.LinkReach S' (c a) k) :
    ∃ (b : Nat × Nat) (w : Term MLL.signature), R.rayRef b.1 b.2 = some w ∧ HasSelectedColour S w ∧
      ¬ HasSelectedColour I w ∧ c b = k ∧ R.LinkReach S a.1 b.1 := by
  induction hr with
  | refl => exact ⟨a, v, ha, hv, hvI, rfl, .refl⟩
  | @tail j k _ hlk ih =>
      obtain ⟨b, w, hb, hw, hwI, hbj, hab⟩ := ih
      obtain ⟨r', s', hd'⟩ := hlk
      obtain ⟨a₁, b₁, v₁, w₁, h₁, h₂, hd, hI, e₁, e₂⟩ :=
        hl (j, r'.index.val) (k, s'.index.val) _ _ r'.rayRef_eq s'.rayRef_eq hd'
      have hI₂ : ¬ HasSelectedColour I w₁ := fun h => hI (H.closed _ _ _ _ h₂ h₁ hd.symm h)
      have ca₁ : c a₁ = j := by
        rw [← H.star _ _ h₁ hd.1 hI, e₁]
      have cb₁ : c b₁ = k := by
        rw [← H.star _ _ h₂ hd.2.1 hI₂, e₂]
      have hj : InternallyJoined R S I b.1 a₁.1 :=
        hcon b a₁ w v₁ hb h₁ hw hd.1 hwI hI (hbj.trans ca₁.symm)
      exact ⟨b₁, w₁, h₂, hd.2.1, hI₂, cb₁, (hab.trans hj.linkReach).tail
        (RawConstellation.linked_of_rayRef h₁ h₂ hd)⟩

/-- **Contraction reflects connectivity**: with every link of `R'` lifted and each component
connected, if `R'` is connected and every star of `R` is joined by internal links to an external
ray whose image is a ray of `R'`, then `R` is connected. -/
theorem linkConnected_of_lifts (hl : Lifts R S I R' S' f) (hcon : Connected R S I c)
    (hc : R'.LinkConnected S')
    (himg : ∀ (a : Nat × Nat) (v : Term MLL.signature), R.rayRef a.1 a.2 = some v →
      HasSelectedColour S v → ¬ HasSelectedColour I v → ∃ v', R'.rayRef (f a).1 (f a).2 = some v')
    (hcover : ∀ i, (R i).isSome → ∃ (a : Nat × Nat) (v : Term MLL.signature),
      InternallyJoined R S I i a.1 ∧ R.rayRef a.1 a.2 = some v ∧ HasSelectedColour S v ∧
        ¬ HasSelectedColour I v) :
    R.LinkConnected S := by
  intro i j hi hj
  obtain ⟨a, v, hia, ha, hv, hvI⟩ := hcover i hi
  obtain ⟨b, w, hjb, hb, hw, hwI⟩ := hcover j hj
  have occ : ∀ (a : Nat × Nat) (v : Term MLL.signature), R.rayRef a.1 a.2 = some v →
      HasSelectedColour S v → ¬ HasSelectedColour I v → (R' (c a)).isSome := by
    intro a v ha hv hvI
    obtain ⟨v', hv'⟩ := himg a v ha hv hvI
    obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef hv'
    have := r.isSome
    rwa [H.star a v ha hv hvI] at this
  obtain ⟨b', w', hb', hw', hw'I, e, hab'⟩ :=
    H.lift_linkReach hl hcon ha hv hvI (hc _ _ (occ a v ha hv hvI) (occ b w hb hw hwI))
  have hj' : InternallyJoined R S I b'.1 b.1 := hcon b' b w' w hb' hb hw' hw hw'I hwI e
  exact hia.linkReach.trans ((hab'.trans hj'.linkReach).trans hjb.linkReach.symm)

end Contraction

end Connected

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Every star has a first ray -/

section RayZero

/-- **Every star of `Φ` has a ray at position `0`.** -/
def RayZero (Φ : RawConstellation signature) : Prop :=
  ∀ j, (Φ j).isSome → ∃ v, Φ.rayRef j 0 = some v

/-- **A union keeps first rays.** -/
theorem RayZero.disjointUnion {X Y : RawConstellation signature} (hX : RayZero X)
    (hY : RayZero Y) : RayZero (X.disjointUnion Y) := by
  intro j hj
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [RawConstellation.disjointUnion] at hj
  split at hj
  · rename_i h
    simp only [h, ↓reduceIte]
    exact hX _ hj
  · rename_i h
    simp only [h, ↓reduceIte]
    exact hY _ hj

/-- **The empty constellation has no star.** -/
theorem rayZero_empty : RayZero (emptyConstellation signature) := fun j hj => by
  simp [emptyConstellation] at hj

/-- **One star of a nonempty list of rays has a first ray.** -/
theorem rayZero_listStar {l : List (Term signature)} (hl : l ≠ []) :
    RayZero (RawConstellation.ofList [listStar l]) := by
  intro j hj
  cases j with
  | zero =>
      obtain ⟨v, t, rfl⟩ := List.exists_cons_of_ne_nil hl
      exact ⟨v, by rw [rayRef_ofList_listStar_zero]; rfl⟩
  | succ j => simp [RawConstellation.ofList] at hj

/-- **The root star of a located test has a ray**: a leaf the switching keeps. -/
theorem testRoot_ne_nil (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex), testRoot ϕ A w ≠ []
  | .atom _, _ => by simp [testRoot]
  | .negAtom _, _ => by simp [testRoot]
  | .tensor a _, w => by
      simp only [testRoot]
      exact fun h => testRoot_ne_nil ϕ a _ (List.append_eq_nil_iff.mp h).1
  | .par a b, w => by
      simp only [testRoot]
      split
      · exact testRoot_ne_nil ϕ b _
      · exact testRoot_ne_nil ϕ a _

/-- **The other stars of a located test have first rays.** -/
theorem testRest_rayZero (ϕ : Switching) :
    ∀ (A : Formula) (w : SequentVertex), RayZero (testRest ϕ A w)
  | .atom _, _ => rayZero_empty
  | .negAtom _, _ => rayZero_empty
  | .tensor a b, w =>
      (testRest_rayZero ϕ a (child w .left)).disjointUnion (testRest_rayZero ϕ b (child w .right))
  | .par a b, w => by
      simp only [testRest]
      split
      · exact ((rayZero_listStar (testRoot_ne_nil ϕ _ _)).disjointUnion
          (testRest_rayZero ϕ a _)).disjointUnion (testRest_rayZero ϕ b _)
      · exact (testRest_rayZero ϕ a _).disjointUnion
          ((rayZero_listStar (testRoot_ne_nil ϕ _ _)).disjointUnion (testRest_rayZero ϕ b _))

/-- **The tests of a list of conclusions have first rays.** -/
theorem conclusionsTest_rayZero (ϕ : Switching) :
    ∀ Γ : List (Formula × Nat), RayZero (conclusionsTest ϕ Γ)
  | [] => rayZero_empty
  | (C, k) :: Γ =>
      ((rayZero_listStar (testRoot_ne_nil ϕ C (k, []))).disjointUnion
        (testRest_rayZero ϕ C (k, []))).disjointUnion (conclusionsTest_rayZero ϕ Γ)

/-- **Every star of the located switching test has a first ray**: a switched component has a
leaf. -/
theorem switchingTest_rayZero (Γ : List Formula) (ϕ : Switching) :
    RayZero (switchingTest Γ ϕ) :=
  conclusionsTest_rayZero ϕ _

end RayZero

/-! ## Leaves above a vertex -/

/-- **Above each vertex of `⊢ Γ` is a leaf**, along the switched syntax forest: climb along a
tensor's left premise or a par's kept one. -/
theorem exists_leaf_below {Γ : List Formula} (ϕ : Switching) :
    ∀ (A : Formula) {z : SequentVertex}, IsVertex Γ z A → ∃ x, IsLeaf Γ x ∧ SwitchedBelow Γ ϕ x z
  | .atom i, z, h => ⟨z, ⟨.atom i, h, rfl⟩, .refl z⟩
  | .negAtom i, z, h => ⟨z, ⟨.negAtom i, h, rfl⟩, .refl z⟩
  | .tensor a b, z, h => by
      obtain ⟨x, hx, hb⟩ := exists_leaf_below ϕ a (isVertex_child h (d := .left) rfl)
      exact ⟨x, hx, .up .left hb (.inl ⟨a, b, h⟩)⟩
  | .par a b, z, h => by
      cases hϕ : ϕ z
      · obtain ⟨x, hx, hb⟩ := exists_leaf_below ϕ a (isVertex_child h (d := .left) rfl)
        exact ⟨x, hx, .up .left hb (.inr ⟨⟨a, b, h⟩, by simp [kept, hϕ]⟩)⟩
      · obtain ⟨x, hx, hb⟩ := exists_leaf_below ϕ b (isVertex_child h (d := .right) rfl)
        exact ⟨x, hx, .up .right hb (.inr ⟨⟨a, b, h⟩, by simp [kept, hϕ]⟩)⟩

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **Every star of the stable vehicle has a first ray**: it is an axiom's binary star. -/
theorem stableVehicle_rayZero {V : RawConstellation signature} (hV : p.stableVehicle? = some V) :
    RayZero V := by
  intro j hj
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hj
  have hs₀ := hs
  unfold stableVehicle? at hV
  cases hm : p.axioms.mapM p.stableAxiomStar? with
  | none => rw [hm] at hV; cases hV
  | some L =>
  rw [hm] at hV
  simp only [Option.map_some, Option.some.injEq] at hV
  subst hV
  obtain ⟨e, -, he⟩ := List.mem_of_mapM_some hm (List.mem_of_getElem? hs)
  unfold stableAxiomStar? at he
  cases h₁ : p.address? e.1 with
  | none => rw [h₁] at he; cases he
  | some cπ₁ =>
  cases h₂ : p.address? e.2 with
  | none => rw [h₁, h₂] at he; cases he
  | some cπ₂ =>
  rw [h₁, h₂] at he
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at he
  subst he
  exact ⟨_, (binaryStar_rayRef hs₀).1⟩

section Stars

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching) {Φ' : RawConstellation signature}
  (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ')

include hwf hty hΓ hΦ' in
/-- **Each leaf of `⊢ Γ` has its atom's star in the stable test**: `[−s_x(X), +ℓ_x(X)]`, at the
sites of a live position named `x`. A live position with an atomic formula is introduced by no
tensor or par link, so it is an atom. -/
theorem stableTest_leaf {x : SequentVertex} (hx : IsLeaf Γ x) :
    ∃ m, Φ'.rayRef m 0 = some (stableRay false (.address x)) ∧
      Φ'.rayRef m 1 = some (stableRay true (.position x)) ∧ ∃ u ∈ p.live, p.nameOf u = x := by
  obtain ⟨C, hv, hat⟩ := hx
  obtain ⟨v, hlive, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hv
  have hn : p.nameOf v = x := nameOf_eq hname
  have hatom : p.IsAtom v = true := by
    refine isAtom_of_introducer?_eq_none hwf hlive ?_
    cases h : p.introducer? v with
    | none => rfl
    | some l =>
        exfalso
        obtain ⟨hl, rfl⟩ := introducer?_spec h
        obtain ⟨-, ht, hp, -⟩ := (wellTyped_iff p label).mp hty
        rcases List.mem_append.mp hl with hl | hl
        · rw [ht l hl] at hlab
          rw [← hlab] at hat
          cases hat
        · rw [hp l hl] at hlab
          rw [← hlab] at hat
          cases hat
  have hax := mem_axiomEnds_of_isAtom hatom
  obtain ⟨c, π, ha⟩ := address?_of_mem_axiomEnds hwf (named_of_wellTyped hwf hty) hax
  have hst : p.stableAtomStar? v = some (binaryStar (stableRay false (p.addressSiteOf c π))
      (stableRay true (p.positionSite v))) := by simp [stableAtomStar?, ha]
  obtain ⟨m, hm⟩ := stableTest_index ϕ hΦ' (.inl ⟨v, hax, hst⟩)
  have hsite : p.addressSiteOf c π = .address x := by
    rw [← hn, nameOf_eq (name?_of_address ha)]
    rfl
  refine ⟨m, ?_, ?_, v, hlive, hn⟩
  · rw [(binaryStar_rayRef hm).1, hsite]
  · rw [(binaryStar_rayRef hm).2, positionSite, hn]

include hwf hΦ' in
/-- **The first ray of each star of the stable test**: an atom's address ray `−s_x(X)`, or a live
position's ray `−ℓ_w(X)`. -/
theorem stableTest_rayZero {i : Nat} (hi : (Φ' i).isSome) :
    (∃ x, Φ'.rayRef i 0 = some (stableRay false (.address x))) ∨
      ∃ w ∈ p.live, Φ'.rayRef i 0 = some (stableRay false (.position (p.nameOf w))) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hi
  have hs₀ := hs
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
  unfold stableTest? at hΦ'
  simp only [switchingOf_length, ↓reduceIte] at hΦ'
  cases hm : p.axiomEnds.mapM p.stableAtomStar? with
  | none => rw [hm] at hΦ'; cases hΦ'
  | some atoms =>
  rw [hm] at hΦ'
  simp only [Option.map_some, Option.some.injEq] at hΦ'
  subst hΦ'
  have hmem : s ∈ atoms ++ p.tensors.map p.stableTensorStar ++
      (p.pars.zip (p.switchingOf ϕ)).flatMap (fun lc => p.stableParStars lc.1 lc.2) ++
      p.conclusions.map p.stableConclusionStar := List.mem_of_getElem? hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hmem
  rcases hmem with ((hs | ⟨l, hl, rfl⟩) | ⟨⟨l, ch⟩, hl, hs⟩) | ⟨v, hv, rfl⟩
  · obtain ⟨u, -, hv⟩ := List.mem_of_mapM_some hm hs
    unfold stableAtomStar? at hv
    cases ha : p.address? u with
    | none => rw [ha] at hv; cases hv
    | some cπ =>
    rw [ha] at hv
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
    subst hv
    exact .inl ⟨_, (binaryStar_rayRef hs₀).1⟩
  · refine .inr ⟨l.left, (hlinks l (List.mem_append_left _ hl)).2.1, ?_⟩
    rw [rayRef_of_eq hs₀ (⟨0, by decide⟩ : Fin 3)]
    rfl
  · have hl' : l ∈ p.pars := (List.of_mem_zip hl).1
    have hlv := hlinks l (List.mem_append_right _ hl')
    unfold stableParStars at hs
    cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hs <;> rcases hs with rfl | rfl
    · exact .inr ⟨l.left, hlv.2.1, (binaryStar_rayRef hs₀).1⟩
    · exact .inr ⟨l.right, hlv.2.2, by rw [rayRef_of_eq hs₀ (⟨0, by decide⟩ : Fin 1)]; rfl⟩
    · exact .inr ⟨l.left, hlv.2.1, by rw [rayRef_of_eq hs₀ (⟨0, by decide⟩ : Fin 1)]; rfl⟩
    · exact .inr ⟨l.right, hlv.2.2, (binaryStar_rayRef hs₀).1⟩
  · exact .inr ⟨v, (List.mem_filter.mp hv).1, (binaryStar_rayRef hs₀).1⟩

end Stars

/-- **A stable ray has a stable colour.** -/
theorem selectStable_stableRay {b : Bool} {ℓ : StableSite} :
    HasSelectedColour selectStable (stableRay b ℓ) :=
  hasSelectedColour_stableRay.mpr ⟨_, rfl⟩

section Connectivity

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching) {Φ Ψ Φ' Ψ' : RawConstellation signature}
  (hΦ : p.test? (p.switchingOf ϕ) = some Φ) (hΨ : p.testVehicle? = some Ψ)
  (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') (hΨ' : p.stableVehicle? = some Ψ')

include hwf hcut hty hΓ hΦ' in
/-- **Climbing below a vertex of the switched syntax forest follows position links**, from a star
holding `+ℓ_x(X)` to one holding `+ℓ_z(X)` (the climb in #316's `stable_connected`). -/
theorem stable_climb {x z : SequentVertex} (hxz : SwitchedBelow Γ ϕ x z) (i₀ : Nat)
    (h : ∃ i, InternallyJoined (Φ'.disjointUnion Ψ') selectStable selectPosition i₀ i ∧
      ∃ k, (Φ'.disjointUnion Ψ').rayRef i k = some (stableRay true (.position x)) ∧
        ∃ u ∈ p.live, p.nameOf u = x) :
    ∃ i, InternallyJoined (Φ'.disjointUnion Ψ') selectStable selectPosition i₀ i ∧
      ∃ k, (Φ'.disjointUnion Ψ').rayRef i k = some (stableRay true (.position z)) ∧
        ∃ u ∈ p.live, p.nameOf u = z := by
  induction hxz with
  | refl => exact h
  | @up z d _ he ih =>
      obtain ⟨i, hj, k, hk, u, hu, hun⟩ := ih
      obtain ⟨m, k₁, k₂, h₁, h₂, w', hw', hw'n⟩ :=
        stableTest_edge hwf hcut hty hΓ ϕ hΦ' hu hun he
      exact ⟨2 * m, hj.trans (.single ⟨(i, k), (2 * m, k₁), _, _, rfl, rfl, hk,
        rayRef_even h₁, dual_position _, selectPosition_position⟩), k₂, rayRef_even h₂,
        w', hw', hw'n⟩

include hwf hcut hty hΓ hΦ hΨ hΦ' hΨ' in
/-- **Every star of the stable test and vehicle is joined by position links to an address ray**:
a vehicle star holds `+s_x(X)`; an atom's star holds `−s_x(X)`; any other star of the stable test
holds a live position's `−ℓ_z(X)`, and climbing to `z` from a leaf above it reaches its partner
`+ℓ_z(X)` from that leaf's atom. -/
theorem stableUnion_cover {i : Nat} (hi : ((Φ'.disjointUnion Ψ') i).isSome) :
    ∃ (a : Nat × Nat) (v : Term signature),
      InternallyJoined (Φ'.disjointUnion Ψ') selectStable selectPosition i a.1 ∧
        (Φ'.disjointUnion Ψ').rayRef a.1 a.2 = some v ∧ HasSelectedColour selectStable v ∧
          ¬ HasSelectedColour selectPosition v := by
  have H := stable_contraction hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hΨ'
  have hri : ∀ k, (Φ'.disjointUnion Ψ').rayRef i k =
      if i % 2 = 0 then Φ'.rayRef (i / 2) k else Ψ'.rayRef (i / 2) k :=
    fun k => RawConstellation.rayRef_disjointUnion _ _ _ _
  by_cases hie : i % 2 = 0
  · have hi' : (Φ' (i / 2)).isSome := by
      simpa [RawConstellation.disjointUnion, hie] using hi
    rcases stableTest_rayZero hwf ϕ hΦ' hi' with ⟨x, hx⟩ | ⟨w, hw, hz⟩
    · exact ⟨(i, 0), _, .refl i, by rw [hri]; simp only [hie, ↓reduceIte]; exact hx, selectStable_stableRay,
        not_selectPosition_address⟩
    · obtain ⟨x, hx, hxz⟩ := exists_leaf_below ϕ _ (nameOf_isVertex hwf hcut hty hΓ hw)
      obtain ⟨m, h₀, h₁, hu⟩ := stableTest_leaf hwf hty hΓ ϕ hΦ' hx
      obtain ⟨i₁, hj, k, hk, -⟩ := stable_climb hwf hcut hty hΓ ϕ hΦ' hxz (2 * m)
        ⟨2 * m, .refl _, 1, rayRef_even h₁, hu⟩
      have hs : InternalStep (Φ'.disjointUnion Ψ') selectStable selectPosition i i₁ :=
        ⟨(i, 0), (i₁, k), _, _, rfl, rfl, by rw [hri]; simp only [hie, ↓reduceIte]; exact hz, hk,
          (dual_position _).symm, selectPosition_position⟩
      exact ⟨(2 * m, 0), _, (InternallyJoined.single hs).trans (hj.symm H.closed),
        rayRef_even h₀, selectStable_stableRay, not_selectPosition_address⟩
  · have hi' : (Ψ' (i / 2)).isSome := by
      simpa [RawConstellation.disjointUnion, hie] using hi
    obtain ⟨v, hv⟩ := stableVehicle_rayZero hΨ' _ hi'
    obtain ⟨ℓ, ⟨x, -, rfl⟩, rfl⟩ := stableVehicle_oneSign hwf hcut hty hΓ hΨ' _ _ _ hv
    exact ⟨(i, 0), _, .refl i, by rw [hri]; simp only [hie, ↓reduceIte]; exact hv, selectStable_stableRay,
      not_selectPosition_address⟩

include hwf hcut hty hΓ hΦ' hΨ' in
/-- **Every star of `V ⊎ Test(⊢ Γ)^ϕ` is the image of a selected ray** of the stable test and
vehicle: a vehicle star of its own first ray, and a star of the located test of the address ray
of the atom of one of its leaves. -/
theorem bridgeStar_surjective {j : Nat}
    (hj : ((Ψ'.disjointUnion (switchingTest Γ ϕ)) j).isSome) :
    ∃ (a : Nat × Nat) (v : Term signature), (Φ'.disjointUnion Ψ').rayRef a.1 a.2 = some v ∧
      HasSelectedColour selectStable v ∧ bridgeStar ϕ Γ (Φ'.disjointUnion Ψ') a = j := by
  by_cases hje : j % 2 = 0
  · have hj' : (Ψ' (j / 2)).isSome := by
      simpa [RawConstellation.disjointUnion, hje] using hj
    obtain ⟨v, hv⟩ := stableVehicle_rayZero hΨ' _ hj'
    obtain ⟨ℓ, -, rfl⟩ := stableVehicle_oneSign hwf hcut hty hΓ hΨ' _ _ _ hv
    refine ⟨(j + 1, 0), stableRay true ℓ, ?_, selectStable_stableRay, ?_⟩
    · rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (j + 1) % 2 ≠ 0 by omega, show (j + 1) / 2 = j / 2 by omega, ↓reduceIte]
      exact hv
    · simp only [bridgeStar, show (j + 1) % 2 = 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
  · have hj' : ((switchingTest Γ ϕ) (j / 2)).isSome := by
      simpa [RawConstellation.disjointUnion, hje] using hj
    obtain ⟨u, hu⟩ := switchingTest_rayZero Γ ϕ _ hj'
    obtain ⟨x, hx, -, hxs, -⟩ := switchingTest_ref ϕ hu
    obtain ⟨m, h₀, -, -⟩ := stableTest_leaf hwf hty hΓ ϕ hΦ' hx
    have h₀' := rayRef_even (Ψ := Ψ') h₀
    refine ⟨(2 * m, 0), _, h₀', selectStable_stableRay, ?_⟩
    simp only [bridgeStar, show 2 * m % 2 ≠ 1 by omega, ↓reduceIte, h₀', Option.getD_some,
      siteVertex_stableRay, StableSite.vertex, hxs]
    omega

include hwf hcut hty hΓ hΦ hΨ hΦ' hΨ' in
/-- **The contraction keeps and reflects connectivity**: the stable test and vehicle are connected
exactly when `V ⊎ Test(⊢ Γ)^ϕ` is. -/
theorem stableUnion_linkConnected_iff :
    (Φ'.disjointUnion Ψ').LinkConnected selectStable ↔
      (Ψ'.disjointUnion (switchingTest Γ ϕ)).LinkConnected selectStable := by
  have H := stable_contraction hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hΨ'
  exact ⟨fun hc => H.linkConnected hc fun j hj =>
      bridgeStar_surjective hwf hcut hty hΓ ϕ hΦ' hΨ' hj,
    fun hc => H.linkConnected_of_lifts (stable_lifts ϕ hΦ' hΨ')
      (stable_connected hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hΨ') hc
      (fun a v ha hv hI => ⟨v, bridgeRef_rayRef hwf hcut hty hΓ ϕ hΦ' hΨ' ha hv hI⟩)
      (fun i hi => stableUnion_cover hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hΨ' hi)⟩

end Connectivity

/-- **The library's test and vehicle are connected exactly when the stable ones are**: #294's
stable rays have the same links (`RayStable.dual_iff`). -/
theorem linkConnected_stable_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.stableTest? choices = some Φ')
    (hΨ' : p.stableVehicle? = some Ψ') :
    (Φ.disjointUnion Ψ).LinkConnected selectCT ↔
      (Φ'.disjointUnion Ψ').LinkConnected selectStable := by
  have hnamed := named_of_wellTyped hwf hty
  have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2
  constructor
  · refine RawConstellation.LinkConnected.of_linkedRefs (fun a b v w ha hb hd => ?_) (fun k hk => ?_)
    · rcases rayRef_raysRelated hrel a.1 a.2 with ⟨h, -⟩ | ⟨v₀, v', hv₀, hv', hrv⟩
      · rw [h] at ha; cases ha
      rcases rayRef_raysRelated hrel b.1 b.2 with ⟨h, -⟩ | ⟨w₀, w', hw₀, hw', hrw⟩
      · rw [h] at hb; cases hb
      rw [ha] at hv₀
      cases hv₀
      rw [hb] at hw₀
      cases hw₀
      exact ⟨v', w', hv', hw', (RayStable.dual_iff hwf hcut hnamed hrv hrw).mp hd⟩
    · rcases hrel k with ⟨-, h⟩ | ⟨s, -, h, -, -⟩
      · rw [h] at hk; cases hk
      · rw [h]; rfl
  · refine RawConstellation.LinkConnected.of_linkedRefs (fun a b v' w' ha hb hd => ?_) (fun k hk => ?_)
    · rcases rayRef_raysRelated hrel a.1 a.2 with ⟨-, h⟩ | ⟨v, v₀, hv, hv₀, hrv⟩
      · rw [h] at ha; cases ha
      rcases rayRef_raysRelated hrel b.1 b.2 with ⟨-, h⟩ | ⟨w, w₀, hw, hw₀, hrw⟩
      · rw [h] at hb; cases hb
      rw [ha] at hv₀
      cases hv₀
      rw [hb] at hw₀
      cases hw₀
      exact ⟨v, w, hv, hw, (RayStable.dual_iff hwf hcut hnamed hrv hrw).mpr hd⟩
    · rcases hrel k with ⟨h, -⟩ | ⟨-, s, -, h, -⟩
      · rw [h] at hk; cases hk
      · rw [h]; rfl

/-- **Lemma (i): the located test is connected exactly when the switching graph is**, for one
switching. -/
theorem switchingTest_linkConnected_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (ϕ : Switching) :
    (V.disjointUnion (switchingTest Γ ϕ)).LinkConnected selectStable ↔
      (p.switching (p.switchingOf ϕ)).connected = true := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  obtain ⟨Φ', hΦ', -⟩ := stableTest?_of_test? hwf hcut hΦ
  rw [← linkConnected_iff_connected_withCuts hwf hΦ hΨ,
    linkConnected_stable_iff hwf hcut hty hΦ hΨ hΦ' hV,
    stableUnion_linkConnected_iff hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hV]

end ProofStructure

end TranscendentalSyntax.MLL
