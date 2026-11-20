import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# The execution of tree components, star by star

A general tool for computing a partial execution when every component is a tree, for #58's C3
programme (the execution correspondence of `SwitchingTestExecution`). A reconstruction, on the
library's ray-injective execution (`rayInjectiveExecutionRaw`), under `hMGU`, counting classes
(one entry for each correct saturated class), up to equivalence of presentations. No source item
states it: it is implementation mathematics, generalising the one-component computations of #312
(`stableTriple_execution`) and #322 (`wired_execution`).

**The entry of a component** (`RawConstellation.componentClass_entry_eq`). For `Φ` with bounded
support, unique partners for `B`, equal links and one variable in every ray (#209's conditions),
the entry of the class of a component is a given star `s` when the rays of `s` are, without
repetition, the rays of the component with no colour in `B`, each such ray being one of `s` and
distinct such rays having distinct values. The rays with no colour in `B` are the free ports of
the component's diagram (`RawConstellation.componentDiagram_freePort_iff`), and #209's
`rayInjectiveExecution_oneVariable_eq` reads the entry off any ordering of the free ports.

**The execution by fibres** (`rayInjectiveExecutionRaw_presentationEquivalent_ofFibres`). Let
`img` send the stars of `Φ` to the occurrences of a second raw constellation `T`, such that
linked stars have one image, every occurrence of `T` has a star of `Φ` (`occ`) reaching every star
with its image, and the rays of each star of `T` are, as above, the rays with no colour in `B`
of the stars with that image. If moreover `D[Φ; B]` is acyclic, `Ex_B(Φ)` and `T` are equivalent
presentations, multiplicities included: #220's census (`componentCensus`) matches the components
with the occurrences of `T`.

**What is not claimed.** Nothing without the tree hypothesis, where #192's loss of multiplicities
can occur, and nothing beyond one variable with equal links, where the entry is not the star of the
free rays as terms.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-! ## The entry of one component -/

section Entry

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hE : Φ.EqualLinked B)
  (hU : Φ.OneVariable) (o : Φ.Occurrence) (s : RawStar σ)

/-- **The ray of a free port, chosen**: a ray of the component with no colour in `B`. -/
private theorem exists_unselected_of_port
    (p : RayPort (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)).graph)
    (hp : FreePort (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)) p) :
    ∃ r : IndexedRay Φ
        ((Φ.componentDiagram N o.val hN hup o.property).presentation.map.vertex p.vertex),
      r.index.val = p.position ∧ ¬ HasSelectedColour B r.value := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver
    (Φ.componentDiagram N o.val hN hup o.property)).rawRayAtAvailablePort p hp.1
  exact ⟨r, hr, (RawConstellation.componentDiagram_freePort_iff hN hup o.property p r hr).mp hp⟩

private theorem rayPort_ext {g : FiniteMultigraph} {p p' : RayPort g} (hv : p.vertex = p'.vertex)
    (hp : p.position = p'.position) : p = p' := by
  cases p
  cases p'
  cases hv
  cases hp
  rfl

/-- The star of a vertex of the component is in the component. -/
private theorem vertex_mem
    (v : Fin (Φ.component B N o.val).length) :
    (Φ.componentDiagram N o.val hN hup o.property).presentation.map.vertex v ∈
      Φ.component B N o.val :=
  List.getElem_mem v.isLt

include hU hE in
/-- **The entry of a component is a given star `s`**, when the rays of `s` are, one for one, the
rays of the component with no colour in `B`: every such ray is a ray of `s` (`hin`), every ray of
`s` is such a ray (`hout`), distinct such rays have distinct values (`hsep`), and the rays of `s`
are distinct (`hs`). -/
theorem RawConstellation.componentClass_entry_eq (hs : Function.Injective s.2)
    (hin : ∀ j ∈ Φ.component B N o.val, ∀ r : IndexedRay Φ j, ¬ HasSelectedColour B r.value →
      ∃ k, s.2 k = r.value)
    (hout : ∀ k, ∃ j ∈ Φ.component B N o.val, ∃ r : IndexedRay Φ j,
      ¬ HasSelectedColour B r.value ∧ r.value = s.2 k)
    (hsep : ∀ j ∈ Φ.component B N o.val, ∀ j' ∈ Φ.component B N o.val,
      ∀ (r : IndexedRay Φ j) (r' : IndexedRay Φ j'), ¬ HasSelectedColour B r.value →
        ¬ HasSelectedColour B r'.value → r.value = r'.value → j = j' ∧
          r.index.val = r'.index.val) :
    rayInjectiveExecution hMGU (Φ.componentClass hN hup hE.renamingLinked o) =
      Quotient.mk _ s := by
  let δ := presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)
  -- the port of a ray of `s`
  have hport : ∀ k, ∃ p : {p : RayPort δ.graph // FreePort δ p}, δ.freeRayValue p = s.2 k := by
    intro k
    obtain ⟨j, hj, r, hr, hv⟩ := hout k
    let v := Φ.componentVertex N o.val hj
    have hl : (Φ.componentDiagram N o.val hN hup o.property).presentation.map.vertex v = j :=
      RawConstellation.componentVertex_label hj
    let r' : IndexedRay Φ
        ((Φ.componentDiagram N o.val hN hup o.property).presentation.map.vertex v) :=
      r.castOcc hl.symm
    have hfree : FreePort δ ⟨v, r.index.val⟩ :=
      (RawConstellation.componentDiagram_freePort_iff hN hup o.property ⟨v, r.index.val⟩ r'
        rfl).mpr hr
    exact ⟨⟨⟨v, r.index.val⟩, hfree⟩, (δ.freeRayValue_eq ⟨⟨v, r.index.val⟩, hfree⟩ r' rfl).trans hv⟩
  -- the ray of `s` at a port
  have hidx : ∀ p : {p : RayPort δ.graph // FreePort δ p}, ∃ k, s.2 k = δ.freeRayValue p := by
    intro p
    obtain ⟨r, hr, hsel⟩ := exists_unselected_of_port hN hup o p.val p.property
    obtain ⟨k, hk⟩ := hin _ (vertex_mem hN hup o p.val.vertex) r hsel
    exact ⟨k, hk.trans (δ.freeRayValue_eq p r hr).symm⟩
  let ord : IndexBijection (Fin s.1) {p : RayPort δ.graph // FreePort δ p} :=
    { forward := fun k => Classical.choose (hport k)
      backward := fun p => Classical.choose (hidx p)
      leftInv := fun k => hs ((Classical.choose_spec (hidx _)).trans
        (Classical.choose_spec (hport k)))
      rightInv := fun p => by
        have e : δ.freeRayValue (Classical.choose (hport (Classical.choose (hidx p)))) =
            δ.freeRayValue p :=
          (Classical.choose_spec (hport _)).trans (Classical.choose_spec (hidx p))
        generalize Classical.choose (hport (Classical.choose (hidx p))) = q at e ⊢
        obtain ⟨r, hr, hsel⟩ := exists_unselected_of_port hN hup o q.val q.property
        obtain ⟨r', hr', hsel'⟩ := exists_unselected_of_port hN hup o p.val p.property
        rw [δ.freeRayValue_eq q r hr, δ.freeRayValue_eq p r' hr'] at e
        obtain ⟨hj, hpos⟩ := hsep _ (vertex_mem hN hup o q.val.vertex) _
          (vertex_mem hN hup o p.val.vertex) r r' hsel hsel' e
        have hv : q.val.vertex = p.val.vertex := RawConstellation.component_vertex_inj hj
        exact Subtype.ext (rayPort_ext hv (hr.symm.trans (hpos.trans hr'))) }
  exact rayInjectiveExecution_oneVariable_eq hMGU δ rfl hU hE s.2 ord
    fun k => Classical.choose_spec (hport k)

end Entry

/-! ## The execution by fibres -/

section Fibres

variable {T : RawConstellation σ}

/-- **A family placed at the occurrences of a constellation is that constellation.** -/
noncomputable def RawConstellation.ofFamilyStarAt (T : RawConstellation σ) :
    (RawConstellation.ofFamily (fun o : T.Occurrence => o.val) T.starAt).PresentationEquiv T where
  occurrence := RawConstellation.ofFamilyOccurrences (fun _ _ h => Subtype.ext h) T.starAt
  star o := RawStar.VariantMap.ofEq (RawConstellation.ofFamily_starAt o)

/-- **Linked stars of one image keep it along reachability.** -/
theorem RawConstellation.LinkReach.img_eq {img : Nat → Nat}
    (hlink : ∀ i j, Φ.Linked B i j → img i = img j) {i j : Nat} (h : Φ.LinkReach B i j) :
    img i = img j := by
  induction h with
  | refl => rfl
  | tail _ hl ih => exact ih.trans (hlink _ _ hl)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The execution by fibres**: when `D[Φ; B]` is acyclic (#209's and #220's conditions besides)
and `img` sends the components of `Φ` one for one to the occurrences of `T`, each star of `T`
having, one for one, the rays with no colour in `B` of the stars of its fibre, `Ex_B(Φ)` and `T`
are equivalent presentations, counting classes. -/
theorem rayInjectiveExecutionRaw_presentationEquivalent_ofFibres (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hE : Φ.EqualLinked B) (hU : Φ.OneVariable)
    (hacyc : DependencyAcyclic Φ B) (img : Nat → Nat)
    (hlink : ∀ i j, Φ.Linked B i j → img i = img j)
    (himg : ∀ o : Φ.Occurrence, (T (img o.val)).isSome)
    (occ : T.Occurrence → Φ.Occurrence) (hocc : ∀ j, img (occ j).val = j.val)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B (occ ⟨img o.val, himg o⟩).val o.val)
    (hinj : ∀ j : T.Occurrence, Function.Injective (T.starAt j).2)
    (hin : ∀ (j : T.Occurrence) (i : Nat) (r : IndexedRay Φ i), img i = j.val →
      ¬ HasSelectedColour B r.value → ∃ k, (T.starAt j).2 k = r.value)
    (hout : ∀ (j : T.Occurrence) k, ∃ (i : Nat) (r : IndexedRay Φ i), img i = j.val ∧
      ¬ HasSelectedColour B r.value ∧ r.value = (T.starAt j).2 k)
    (hsep : ∀ (i i' : Nat) (r : IndexedRay Φ i) (r' : IndexedRay Φ i'), img i = img i' →
      ¬ HasSelectedColour B r.value → ¬ HasSelectedColour B r'.value → r.value = r'.value →
        i = i' ∧ r.index.val = r'.index.val) :
    (rayInjectiveExecutionRaw hMGU Φ B).PresentationEquivalent T := by
  have hmem : ∀ (j : T.Occurrence) (i : Nat), i ∈ Φ.component B N (occ j).val → img i = j.val :=
    fun j i hi => ((RawConstellation.LinkReach.img_eq hlink
      (Φ.mem_component.mp hi).2.2).symm.trans (hocc j))
  have hmem' : ∀ (j : T.Occurrence) (i : Nat) (r : IndexedRay Φ i), img i = j.val →
      i ∈ Φ.component B N (occ j).val := by
    intro j i r hi
    have ho : (Φ i).isSome := r.isSome
    have e : (⟨img i, himg ⟨i, ho⟩⟩ : T.Occurrence) = j := Subtype.ext hi
    have h := hreach ⟨i, ho⟩
    rw [e] at h
    exact Φ.mem_component.mpr ⟨hN i ho, ho, h⟩
  have hc := rayInjectiveExecutionRaw_presentationEquivalent_components hMGU hN hup
    hE.renamingLinked (fun o => hacyc.treeComponent N o.val) occ
    (fun o => ⟨⟨img o.val, himg o⟩, hreach o⟩)
    (fun i j h => Subtype.ext ((hocc i).symm.trans
      ((RawConstellation.LinkReach.img_eq hlink h).trans (hocc j))))
    (code := fun o : T.Occurrence => o.val) (fun _ _ h => Subtype.ext h) (star := T.starAt)
    fun j => (RawConstellation.componentClass_entry_eq hMGU hN hup hE hU (occ j) _ (hinj j)
      (fun i hi r hr => hin j i r (hmem j i hi) hr)
      (fun k => by
        obtain ⟨i, r, hi, hr, hv⟩ := hout j k
        exact ⟨i, hmem' j i r hi, r, hr, hv⟩)
      (fun i hi i' hi' r r' hr hr' hv =>
        hsep i i' r r' ((hmem j i hi).trans (hmem j i' hi').symm) hr hr' hv)).symm
  obtain ⟨e⟩ := hc
  exact ⟨e.trans T.ofFamilyStarAt⟩

end Fibres

end TranscendentalSyntax.SourceStellar
