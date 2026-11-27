import Probe.UniformDuplicator

/-!
# Research probe (#58, C3): `~E` star by star, and classes of a part closed under links

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. General tools for the proof of Theorem N2
(`Probe.UniformDuplicatorProof`), with no MLL in them.

- **Stars up to `~E`** (`EStar`): two stars are `~E` as one-star constellations. `~E` of two
  constellations is a bijection of their stars under which corresponding stars are `~E`
  (`erasedEquivalent_iff_stars`), from main's `plainSiteEquivalent_iff`. Variants are `~E`
  (`EStar.of_variant`).
- **`~E` is a congruence for the frozen execution** (`erasedEquivalent_frozenExecution`), with every
  stable site selected, as main has it for the frozen contraction (`erasedEquivalent_frozenContraction`,
  which selects the frozen sites only), through main's `execution_equiv_contracted`.
- **The stars of a frozen execution are the frozen entries of its classes**
  (`frozenClasses`, `frozenExecution_starAt`).
- **Classes of a part closed under links** (`LinkClosed`): a class with a vertex in the part is a class
  of the part's constellation, with the same entry (`exists_class_restrict`), and a class of the
  part's constellation is one of the whole (`exists_class_unrestrict`), by main's port maps.
- **A star with no partner is a class on its own** (`singleClass`), the one-vertex diagram.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar LocalisedStellar

/-! ## Stars up to `~E` -/

section Stars

/-- **One star, as a constellation.** -/
abbrev single (s : RawStar signature) : RawConstellation signature := RawConstellation.ofList [s]

theorem single_val {s : RawStar signature} (o : (single s).Occurrence) : o.val = 0 := by
  obtain ⟨i, hi⟩ := o
  cases i with
  | zero => rfl
  | succ n => simp [single, RawConstellation.ofList] at hi

theorem single_starAt (s : RawStar signature) (o : (single s).Occurrence) :
    (single s).starAt o = s := by
  obtain ⟨i, hi⟩ := o
  cases i with
  | zero => rfl
  | succ n => simp [single, RawConstellation.ofList] at hi

/-- **A variant map of two stars presents their one-star constellations.** -/
noncomputable def singleEquiv {s s' : RawStar signature} (f : s.VariantMap s') :
    (single s).PresentationEquiv (single s') where
  occurrence :=
    { forward := fun _ => ⟨0, rfl⟩
      backward := fun _ => ⟨0, rfl⟩
      leftInv := fun o => Subtype.ext (single_val o).symm
      rightInv := fun o => Subtype.ext (single_val o).symm }
  star o := (RawStar.VariantMap.ofEq (single_starAt s o)).trans
    (f.trans (RawStar.VariantMap.ofEq (single_starAt s' _).symm))

/-- **Two stars agree up to `~E`**: as one-star constellations. -/
def EStar (s s' : RawStar signature) : Prop := ErasedEquivalent (single s) (single s')

theorem EStar.refl (s : RawStar signature) : EStar s s := ErasedEquivalent.refl _

theorem EStar.symm {s s' : RawStar signature} (h : EStar s s') : EStar s' s :=
  ErasedEquivalent.symm h

theorem EStar.trans {s s' s'' : RawStar signature} (h : EStar s s') (h' : EStar s' s'') :
    EStar s s'' :=
  ErasedEquivalent.trans h h'

/-- **Variants agree up to `~E`.** -/
theorem EStar.of_variant {s s' : RawStar signature} (h : s.Variant s') : EStar s s' :=
  ErasedEquivalent.of_equivalent ⟨singleEquiv h.toVariantMap⟩

/-- **The clause of main's `plainSiteEquivalent_iff`, for two stars.** -/
def StarRel (s s' : RawStar signature) : Prop :=
  ∃ (π : IndexBijection (Fin s.1) (Fin s'.1)) (ν : VariablePermutation),
    ∀ i, SameRayUpToSite (Term.rename ν.forward (s.2 i)) (s'.2 (π.forward i))

/-- **A star with its plain rays erased.** -/
noncomputable abbrev eraseStar (s : RawStar signature) : RawStar signature :=
  starKeep (fun t => ¬ PlainTerm t) s

theorem erasePlain_single (s : RawStar signature) :
    erasePlain (single s) = single (eraseStar s) := by
  funext k
  show ([s][k]?).map _ = [eraseStar s][k]?
  cases k with
  | zero => rfl
  | succ n => simp

theorem plainSiteEquivalent_single_iff {s s' : RawStar signature} :
    PlainSiteEquivalent (single s) (single s') ↔ StarRel s s' := by
  rw [plainSiteEquivalent_iff]
  constructor
  · rintro ⟨b, hb⟩
    have e : b.forward ⟨0, rfl⟩ = ⟨0, rfl⟩ := Subtype.ext (single_val _)
    have h := hb ⟨0, rfl⟩
    rw [e] at h
    exact h
  · intro h
    refine ⟨singleEquiv (RawStar.VariantMap.refl s) |>.occurrence |> fun _ =>
      { forward := fun _ => ⟨0, rfl⟩, backward := fun _ => ⟨0, rfl⟩,
        leftInv := fun o => Subtype.ext (single_val o).symm,
        rightInv := fun o => Subtype.ext (single_val o).symm }, fun o => ?_⟩
    obtain ⟨i, hi⟩ := o
    cases i with
    | zero => exact h
    | succ n => simp [single, RawConstellation.ofList] at hi

/-- **Two stars are `~E` exactly when their erased forms satisfy the clause.** -/
theorem eStar_iff {s s' : RawStar signature} :
    EStar s s' ↔ StarRel (eraseStar s) (eraseStar s') := by
  show PlainSiteEquivalent (erasePlain (single s)) (erasePlain (single s')) ↔ _
  rw [erasePlain_single, erasePlain_single]
  exact plainSiteEquivalent_single_iff

/-- **The occurrences of `erasePlain X` are those of `X`.** -/
noncomputable def eraseOccurrences (X : RawConstellation signature) :
    IndexBijection (erasePlain X).Occurrence X.Occurrence :=
  occurrenceBijection fun i => by
    show (X i).isSome = ((X i).map _).isSome
    simp

theorem erasePlain_starAt (X : RawConstellation signature) (o : (erasePlain X).Occurrence) :
    (erasePlain X).starAt o = eraseStar (X.starAt ((eraseOccurrences X).forward o)) := by
  have h1 : some ((erasePlain X).starAt o) = erasePlain X o.val := Option.some_get _
  have h3 : X o.val = some (X.starAt ((eraseOccurrences X).forward o)) := (Option.some_get _).symm
  have h2 : erasePlain X o.val = (X o.val).map eraseStar := rfl
  rw [h2, h3] at h1
  exact Option.some.inj h1

/-- **`~E`, star by star**: a bijection of the occurrences, under which corresponding stars are
`~E`. -/
theorem erasedEquivalent_iff_stars {X Y : RawConstellation signature} :
    ErasedEquivalent X Y ↔ ∃ b : IndexBijection X.Occurrence Y.Occurrence,
      ∀ o, EStar (X.starAt o) (Y.starAt (b.forward o)) := by
  show PlainSiteEquivalent (erasePlain X) (erasePlain Y) ↔ _
  rw [plainSiteEquivalent_iff]
  constructor
  · rintro ⟨b', hb'⟩
    refine ⟨((eraseOccurrences X).symm.trans b').trans (eraseOccurrences Y), fun o => ?_⟩
    have h := hb' ((eraseOccurrences X).backward o)
    rw [erasePlain_starAt, erasePlain_starAt, (eraseOccurrences X).rightInv] at h
    exact eStar_iff.mpr h
  · rintro ⟨b, hb⟩
    refine ⟨((eraseOccurrences X).trans b).trans (eraseOccurrences Y).symm, fun o => ?_⟩
    rw [erasePlain_starAt, erasePlain_starAt]
    have h := eStar_iff.mp (hb ((eraseOccurrences X).forward o))
    show StarRel _ (eraseStar (Y.starAt ((eraseOccurrences Y).forward
      ((eraseOccurrences Y).backward (b.forward ((eraseOccurrences X).forward o))))))
    rw [(eraseOccurrences Y).rightInv]
    exact h

end Stars

/-! ## The frozen execution respects `~E` -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (L : StableSite → Prop)

/-- **The frozen contraction respects `~E`, for every selection**: main's
`erasedEquivalent_frozenContraction`, whose selection is the frozen sites. -/
theorem erasedEquivalent_freezeContracted (B : Bool → Nat → Prop) {X Y : RawConstellation signature}
    (h : ErasedEquivalent X Y) :
    ErasedEquivalent (freeze L (contracted hMGU X B)) (freeze L (contracted hMGU Y B)) := by
  have step : ∀ Z : RawConstellation signature,
      PlainSiteEquivalent (erasePlain (freeze L (contracted hMGU Z B)))
        (erasePlain (freeze L (contracted hMGU (erasePlain Z) B))) := fun Z => by
    obtain ⟨e⟩ := erasePlain_contracted hMGU Z B
    obtain ⟨e'⟩ := (keepRays_presentationEquivalent (P := fun t => ¬ PlainTerm t)
      (fun ρ t => not_congr (plainTerm_rename_iff ρ t))
        ⟨freeze_presentationEquiv L e⟩ :
        (erasePlain (freeze L (erasePlain (contracted hMGU Z B)))).PresentationEquivalent
          (erasePlain (freeze L (contracted hMGU (erasePlain Z) B))))
    rw [← erasePlain_freeze_erasePlain]
    exact PlainSiteEquivalent.of_equivalent ⟨e'⟩
  have c : PlainSiteEquivalent (erasePlain (freeze L (contracted hMGU (erasePlain X) B)))
      (erasePlain (freeze L (contracted hMGU (erasePlain Y) B))) :=
    ErasedEquivalent.of_plainSite ((PlainSiteEquivalent.contracted hMGU h).freeze L)
  exact (step X).trans (c.trans (step Y).symm)

/-- **The frozen execution respects `~E`**, with every stable site selected. -/
theorem erasedEquivalent_frozenExecution {X Y : RawConstellation signature}
    (h : ErasedEquivalent X Y) :
    ErasedEquivalent (frozenExecution hMGU L X) (frozenExecution hMGU L Y) := by
  have e : ∀ Z : RawConstellation signature,
      ErasedEquivalent (frozenExecution hMGU L Z) (freeze L (contracted hMGU Z selectStable)) :=
    fun Z => by
      obtain ⟨a⟩ := execution_equiv_contracted hMGU (R := Z) (B := selectStable)
      exact ErasedEquivalent.of_equivalent ⟨freeze_presentationEquiv L a⟩
  exact ((e X).trans (erasedEquivalent_freezeContracted hMGU L selectStable h)).trans (e Y).symm

/-- **The classes of a constellation**, every stable site selected. -/
abbrev Cls (U : RawConstellation signature) : Type :=
  RayInjectiveCorrectSaturatedDiagram (quotientOfRaw U) selectStable

/-- **The stars of the frozen execution are the classes.** -/
noncomputable def frozenClasses (U : RawConstellation signature) :
    IndexBijection (frozenExecution hMGU L U).Occurrence (Cls U) :=
  (occurrenceBijection (Φ := frozenExecution hMGU L U)
      (Ψ := rayInjectiveExecutionRaw hMGU U selectStable) fun i => by
    show ((rayInjectiveExecutionRaw hMGU U selectStable) i).isSome =
      (((rayInjectiveExecutionRaw hMGU U selectStable) i).map _).isSome
    simp).trans (rayInjectiveExecutionRaw_occurrences hMGU)

/-- **A star, frozen.** -/
noncomputable abbrev freezeStar (s : RawStar signature) : RawStar signature :=
  s.mapRays (freezeRay L)

/-- **The frozen entry of a class.** -/
noncomputable abbrev frozenEntry {U : RawConstellation signature} (c : Cls U) : RawStar signature :=
  freezeStar L (rayInjectiveExecution hMGU c).rep

theorem freezeStar_variant {s s' : RawStar signature} (h : s.Variant s') :
    (freezeStar L s).Variant (freezeStar L s') := by
  obtain ⟨π, ν, hν⟩ := h
  exact ⟨π, ν, fun i => (rename_freezeRay L ν.forward (s.2 i)).trans (congrArg (freezeRay L) (hν i))⟩

/-- **The star of the frozen execution at a class is its frozen entry**, up to `~E`. -/
theorem frozenExecution_starAt (U : RawConstellation signature)
    (o : (frozenExecution hMGU L U).Occurrence) :
    EStar ((frozenExecution hMGU L U).starAt o) (frozenEntry hMGU L ((frozenClasses hMGU L U).forward o)) := by
  let o' : (rayInjectiveExecutionRaw hMGU U selectStable).Occurrence := ⟨o.val, by
    have h := o.property
    simpa [frozenExecution, freeze, RawConstellation.mapRays] using h⟩
  have hv : ((rayInjectiveExecutionRaw hMGU U selectStable).starAt o').Variant
      (rayInjectiveExecution hMGU ((rayInjectiveExecutionRaw_occurrences hMGU).forward o')).rep :=
    Quotient.exact ((rayInjectiveExecutionRaw_starAt hMGU o').trans
      (UnorderedAlphaStar.rep_spec _).symm)
  have e : (frozenExecution hMGU L U).starAt o =
      freezeStar L ((rayInjectiveExecutionRaw hMGU U selectStable).starAt o') := by
    have h1 : some ((frozenExecution hMGU L U).starAt o) = (frozenExecution hMGU L U) o.val :=
      Option.some_get _
    have h3 : (rayInjectiveExecutionRaw hMGU U selectStable) o.val =
        some ((rayInjectiveExecutionRaw hMGU U selectStable).starAt o') := (Option.some_get _).symm
    have h2 : (frozenExecution hMGU L U) o.val =
        ((rayInjectiveExecutionRaw hMGU U selectStable) o.val).map (freezeStar L) := rfl
    rw [h2, h3] at h1
    exact Option.some.inj h1
  rw [e]
  exact EStar.of_variant (freezeStar_variant L hv)

/-- **Classes with one entry have `~E` frozen entries.** -/
theorem frozenEntry_eq {U U' : RawConstellation signature} {c : Cls U} {c' : Cls U'}
    (h : rayInjectiveExecution hMGU c = rayInjectiveExecution hMGU c') :
    frozenEntry hMGU L c = frozenEntry hMGU L c' := by
  unfold frozenEntry
  rw [h]

end Frozen

/-! ## Classes of a part closed under links -/

section Parts

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Φ : RawConstellation signature} {C : List Nat}

/-- **`C` is closed under the links of `Φ`.** -/
def LinkClosed (Φ : RawConstellation signature) (C : List Nat) : Prop :=
  ∀ {i j : Nat}, i ∈ C → Φ.Linked selectStable i j → j ∈ C

/-- **A diagram of `Φ` with its stars in `C`, moved to `Φ.restrict C`.** -/
def restrictPortMap (δ : PresentedDiagram Φ selectStable)
    (hK : ∀ v, δ.presentation.map.vertex v ∈ C) : δ.PortMap (Φ.restrict C) selectStable where
  map := (δ.restrict hK).presentation.map
  shape v := by
    show (Φ (δ.presentation.map.vertex v)).map Sigma.fst =
      ((Φ.restrict C) (δ.presentation.map.vertex v)).map Sigma.fst
    rw [RawConstellation.restrict_of_mem (hK v)]
  left_index _ := rfl
  right_index _ := rfl

/-- **A diagram of `Φ.restrict C`, moved to `Φ`.** -/
def unrestrictPortMap (δ : PresentedDiagram (Φ.restrict C) selectStable) :
    δ.PortMap Φ selectStable where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := fun v => by
        have h := δ.presentation.map.vertexDefined v
        unfold Occurs at h ⊢
        by_cases hv : δ.presentation.map.vertex v ∈ C
        · rwa [RawConstellation.restrict_of_mem hv] at h
        · simp [RawConstellation.restrict, hv] at h
      edge := fun e =>
        ⟨(δ.presentation.map.edge e).source, (δ.presentation.map.edge e).target,
          (δ.presentation.map.edge e).left.unrestrict, (δ.presentation.map.edge e).right.unrestrict,
          (δ.presentation.map.edge e).dual⟩
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  shape v := by
    show ((Φ.restrict C) (δ.presentation.map.vertex v)).map Sigma.fst =
      (Φ (δ.presentation.map.vertex v)).map Sigma.fst
    by_cases hv : δ.presentation.map.vertex v ∈ C
    · rw [RawConstellation.restrict_of_mem hv]
    · have h := δ.presentation.map.vertexDefined v
      unfold Occurs at h
      simp [RawConstellation.restrict, hv] at h
  left_index _ := rfl
  right_index _ := rfl

/-- **A class with a vertex in a part closed under links is a class of the part's
constellation**, with the same entry. -/
theorem exists_class_restrict {N : Nat} (hN : Φ.SupportBelow N) (hC : LinkClosed Φ C)
    (c : Cls Φ) {o : Nat} (ho : c.HasVertexAt o) (hoC : o ∈ C) :
    ∃ c₁ : Cls (Φ.restrict C), rayInjectiveExecution hMGU c₁ = rayInjectiveExecution hMGU c := by
  obtain ⟨v, hv⟩ := ho.of_class (presentedDiagramOver c.onRaw) c.onRaw_class
  have hK : ∀ w, c.onRaw.presentation.map.vertex w ∈ C := fun w =>
    Φ.component_subset_of_closed (N := N) (B := selectStable) (fun hi hl => hC hi hl) hoC _
      (Φ.mem_component_of_vertex hN c.onRaw hv w)
  let m := restrictPortMap (C := C) c.onRaw hK
  have hsol : m.SameSolutions := fun _ _ => Iff.rfl
  have hlink : ∀ p, ¬ PortIncident (presentedDiagramOver c.onRaw) p →
      (presentedDiagramOver m.diagram).Linkable p → (presentedDiagramOver c.onRaw).Linkable p :=
    fun p _ ⟨out, d, hd, hk⟩ =>
      ⟨out, ⟨d.source, d.target, d.left.unrestrict, d.right.unrestrict, d.dual⟩, hd, hk⟩
  let c₁ : Cls (Φ.restrict C) :=
    ⟨⟨sourceDiagramOf (presentedDiagramOver m.diagram), m.rayInjective_iff.mpr c.onRaw_rayInjective⟩,
      m.saturated c.onRaw_rayInjective c.onRaw_saturated hlink,
      (m.correct_iff hsol).mpr c.onRaw_correct⟩
  exact ⟨c₁, rayInjectiveExecution_portMap_of_solutions hMGU m c.onRaw_class rfl hsol
    fun p _ r hr => ⟨r.restrict (hK p.vertex), hr, rfl⟩⟩

/-- **A class of the part's constellation is a class of `Φ`**, with the same entry, when the part
is closed under links. -/
theorem exists_class_unrestrict (hC : LinkClosed Φ C) (c₂ : Cls (Φ.restrict C)) :
    ∃ c' : Cls Φ, rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c₂ := by
  let m := unrestrictPortMap (Φ := Φ) (C := C) c₂.onRaw
  have hsol : m.SameSolutions := fun _ _ => Iff.rfl
  have hlink : ∀ p, ¬ PortIncident (presentedDiagramOver c₂.onRaw) p →
      (presentedDiagramOver m.diagram).Linkable p → (presentedDiagramOver c₂.onRaw).Linkable p := by
    intro p _ ⟨out, d, hd, hk⟩
    -- the edge has an end at a star of `C`, so both ends are in `C`
    have hsC : d.source ∈ C ∧ d.target ∈ C := by
      have hv : c₂.onRaw.presentation.map.vertex p.vertex ∈ C := by
        have h := c₂.onRaw.presentation.map.vertexDefined p.vertex
        unfold Occurs at h
        by_cases hv : c₂.onRaw.presentation.map.vertex p.vertex ∈ C
        · exact hv
        · simp [RawConstellation.restrict, hv] at h
      cases out with
      | true =>
          have h₁ : d.source ∈ C := by
            have e : d.source = _ := hd
            rw [e]; exact hv
          exact ⟨h₁, hC h₁ ⟨d.left, d.right, d.dual⟩⟩
      | false =>
          have h₂ : d.target ∈ C := by
            have e : d.target = _ := hd
            rw [e]; exact hv
          exact ⟨hC h₂ ⟨d.right, d.left, d.dual.symm⟩, h₂⟩
    exact ⟨out, ⟨d.source, d.target, d.left.restrict hsC.1, d.right.restrict hsC.2, d.dual⟩, hd, hk⟩
  let c' : Cls Φ :=
    ⟨⟨sourceDiagramOf (presentedDiagramOver m.diagram), m.rayInjective_iff.mpr c₂.onRaw_rayInjective⟩,
      m.saturated c₂.onRaw_rayInjective c₂.onRaw_saturated hlink,
      (m.correct_iff hsol).mpr c₂.onRaw_correct⟩
  exact ⟨c', rayInjectiveExecution_portMap_of_solutions hMGU m c₂.onRaw_class rfl hsol
    fun p _ r hr => ⟨r.unrestrict, hr, rfl⟩⟩

end Parts

/-! ## A star with no partner is a class on its own -/

section Single

variable {Φ : RawConstellation signature}

/-- **The one-vertex class of a star with no partner.** -/
noncomputable def singleClass (o : Φ.Occurrence)
    (h : ∀ (r : IndexedRay Φ o.val) {j : Nat} (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value) : Cls Φ :=
  ⟨⟨sourceDiagramOf (DiagramOver.single selectStable o), DiagramOver.single_rayInjective o⟩,
    (rayInjectiveSaturated_iff_not_linkable _ _).mpr fun p _ ⟨out, d, hd, hk⟩ => by
      cases out with
      | true =>
          have hs : d.source = o.val := hd
          exact h (d.left.castOcc hs) d.right d.dual
      | false =>
          have ht : d.target = o.val := hd
          exact h (d.right.castOcc ht) d.left d.dual.symm,
    DiagramOver.single_correct o⟩

theorem singleClass_hasVertexAt (o : Φ.Occurrence)
    (h : ∀ (r : IndexedRay Φ o.val) {j : Nat} (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value) : (singleClass o h).HasVertexAt o.val :=
  ⟨DiagramOver.single selectStable o, rfl, ⟨0, Nat.zero_lt_one⟩, rfl⟩

/-- **Its only star is `o`.** -/
theorem singleClass_hasVertexAt_iff (o : Φ.Occurrence)
    (h : ∀ (r : IndexedRay Φ o.val) {j : Nat} (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value) {j : Nat} :
    (singleClass o h).HasVertexAt j → j = o.val := fun hj => by
  obtain ⟨v, hv⟩ := hj.of_class (DiagramOver.single selectStable o) rfl
  exact hv.symm

end Single

end TranscendentalSyntax.MLL.R00Obstructions
