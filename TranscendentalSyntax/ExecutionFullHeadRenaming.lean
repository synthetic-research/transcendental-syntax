import TranscendentalSyntax.ExecutionHeadRenaming

/-!
# Recolouring up to a renaming of heads, coloured heads included

#215's `HeadRenaming` renames the plain head of a term and leaves a coloured head alone, so its
recolouring up to a renaming (`RawConstellation.RecolouringUpTo`) asks that an unlinkable ray
with a colour at its head not change. A relocation of sites (`StableRelocation`) moves exactly
such rays: a member of a behaviour can have a coloured ray with no partner, which stays free in
the execution and keeps its renamed colour in an entry. This module renames coloured heads too,
and shows that the entries then correspond by that renaming. It is a reconstruction (#58's
evidence label 6) for #58's C3 programme, the execution part of `RelocationNaturality`.

- **A renaming of heads, coloured heads included** (`FullHeadRenaming`): #215's renaming of
  plain symbols, and an injective map of colour symbols that keeps colourability and arity. It
  renames the head of a term, plain or coloured (`FullHeadRenaming.head`,
  `FullHeadRenaming.term`), leaves variables and arguments alone, and is injective
  (`FullHeadRenaming.term_injective`). It commutes with renaming variables, with tagging a ray
  by its vertex, with reifying a scoped term and with substitution at an application, as #215's
  does, so it acts on stars up to α and reindexing, injectively
  (`UnorderedAlphaStar.mapFullHeads`, `UnorderedAlphaStar.mapFullHeads_injective`). It keeps
  whether a colour occurs in a term (`FullHeadRenaming.hasColour_term`), and keeps the selected
  colours when its colour map does (`FullHeadRenaming.hasSelectedColour_term_iff`).
- **#215's renaming is the case of the identity on colours** (`HeadRenaming.full`,
  `HeadRenaming.term_full`, `UnorderedAlphaStar.mapHeads_eq_mapFullHeads`,
  `RawConstellation.RecolouringUpTo.full`).
- **Recolouring up to it** (`RawConstellation.RecolouringUpToFull`): `R` and `R'` correspond
  link for link (#205), and every ray of `R` that is not linkable is an application whose head
  the renaming renames in `R'`. Corresponding classes then have entries related by the renaming
  (`rayInjectiveExecution_recolourUpToFull`, `rayInjectiveExecution_recolourUpToFullClass`), the
  entries of `R'`'s execution are the image of `R`'s
  (`rayInjectiveExecutionEntries_recolourUpToFull`), and finitely many entries, or exactly one,
  are kept (`finiteEntries_recolourUpToFull_iff`, `singleEntry_recolourUpToFull_iff`). The
  proofs are #215's, with coloured heads renamed as plain ones are.

**Why the unlinkable rays must still be applications**, as in #215: a free ray that is a
variable `X` has the output `θ(X)`, and the renaming of its head changes nothing, so that output
would not be renamed where the map on entries renames it. Whether `θ(X)` can have a renamed head
on the domain of interest is not decided here; the condition is kept.

Scope: the ray-injective reconstruction of ES2022's execution, which ES2022 Def 2.16 does not
ask for, under `hMGU` for the entries. ES2022 Def 5.5 calls a conjugation a replacement of rays
with `D[µ(Φ)] ≃ D[Φ]`; this module states, for renamings of heads, what that gives on entries. It
is not an instance of a printed result.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Renaming heads, coloured heads included -/

/-- A **renaming of heads, coloured heads included**: #215's renaming of plain symbols and an
injective map of colour symbols that keeps colourability and arity. -/
structure FullHeadRenaming (σ : Signature) where
  /-- The renaming of plain symbols. -/
  plain : HeadRenaming σ
  /-- The new name of a colour symbol. -/
  colour : Nat → Nat
  /-- A colour stays a colour. -/
  colourable_colour : ∀ {f : Nat}, σ.colourable f → σ.colourable (colour f)
  /-- Arities are kept. -/
  arity_colour : ∀ f, σ.arity (colour f) = σ.arity f
  /-- No two colours get the same name. -/
  colour_injective : ∀ {f g : Nat}, colour f = colour g → f = g

namespace FullHeadRenaming

variable (μ : FullHeadRenaming σ)

/-- **Rename a head**, plain or coloured, keeping its polarity. -/
def head : Head σ → Head σ
  | .plain f => .plain (μ.plain.map f)
  | .colour p f h => .colour p (μ.colour f) (μ.colourable_colour h)

theorem arity_head : ∀ h : Head σ, (μ.head h).arity = h.arity
  | .plain f => μ.plain.arity_map f
  | .colour _ f _ => μ.arity_colour f

theorem head_injective {h h' : Head σ} (e : μ.head h = μ.head h') : h = h' := by
  cases h with
  | plain f =>
      cases h' with
      | plain g =>
          injection e with e
          rw [μ.plain.injective e]
      | colour q g hg => cases e
  | colour p f hf =>
      cases h' with
      | plain g => cases e
      | colour q g hg =>
          injection e with ep ef
          subst ep
          obtain rfl := μ.colour_injective ef
          rfl

/-- **Rename the head** of a term; variables and arguments stay as they are. -/
def term : Term σ → Term σ
  | .var x => .var x
  | .app h args => .app (μ.head h) fun i => args (Fin.cast (μ.arity_head h) i)

/-- **Rename the head** of a scoped term, in the same way. -/
def scopedTerm {ι : Type} : ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => .var v x
  | .app h args => .app (μ.head h) fun i => args (Fin.cast (μ.arity_head h) i)

theorem term_rename (ρ : Nat → Nat) (t : Term σ) :
    Term.rename ρ (μ.term t) = μ.term (Term.rename ρ t) := by
  cases t <;> rfl

theorem scopedTerm_fromTerm {ι : Type} (v : ι) (t : Term σ) :
    ScopedTerm.fromTerm v (μ.term t) = μ.scopedTerm (ScopedTerm.fromTerm v t) := by
  cases t <;> rfl

theorem toSource_scopedTerm {ι : Type} (code : ScopeCode ι) (t : ScopedTerm σ ι) :
    (μ.scopedTerm t).toSource code = μ.term (t.toSource code) := by
  cases t <;> rfl

theorem subst_scopedTerm_app {ι : Type} (θ : ι → Nat → ScopedTerm σ ι) (h : Head σ)
    (args : Fin h.arity → ScopedTerm σ ι) :
    ScopedTerm.subst θ (μ.scopedTerm (.app h args)) =
      μ.scopedTerm (ScopedTerm.subst θ (.app h args)) :=
  rfl

/-- **Renaming heads is injective.** -/
theorem term_injective : ∀ {t t' : Term σ}, μ.term t = μ.term t' → t = t'
  | .var _, .var _, e => e
  | .var _, .app _ _, e => by cases e
  | .app _ _, .var _, e => by cases e
  | .app h args, .app h' args', e => by
      injection e with eh eargs
      obtain rfl := μ.head_injective eh
      have hargs := eq_of_heq eargs
      refine congrArg (Term.app h) (funext fun j => ?_)
      have hj : Fin.cast (μ.arity_head h) (Fin.cast (μ.arity_head h).symm j) = j := Fin.ext rfl
      have hk := congrFun hargs (Fin.cast (μ.arity_head h).symm j)
      exact (congrArg args hj).symm.trans (hk.trans (congrArg args' hj))

private theorem any_finRange_cast {n m : Nat} (h : n = m) (p : Fin m → Bool) :
    (List.finRange n).any (fun i => p (Fin.cast h i)) = (List.finRange m).any p := by
  subst h
  rfl

private theorem exists_cast_iff {n m : Nat} (h : n = m) (P : Fin m → Prop) :
    (∃ i : Fin n, P (Fin.cast h i)) ↔ ∃ j : Fin m, P j := by
  subst h
  exact Iff.rfl

/-- **Whether a colour occurs is kept**: a plain head stays plain, a coloured one coloured, and
the arguments are kept. -/
theorem hasColour_term : ∀ t : Term σ, (μ.term t).hasColour = t.hasColour
  | .var _ => rfl
  | .app (.colour _ _ _) _ => rfl
  | .app (.plain f) args =>
      any_finRange_cast (μ.plain.arity_map f) fun i => (args i).hasColour

/-- **A selected colour occurs exactly when it occurs in the renamed term**, when the renaming
of colours keeps the selection. -/
theorem hasSelectedColour_term_iff {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p (μ.colour f) ↔ S p f) :
    ∀ t : Term σ, HasSelectedColour S (μ.term t) ↔ HasSelectedColour S t
  | .var _ => Iff.rfl
  | .app (.plain f) args =>
      exists_cast_iff (μ.plain.arity_map f) fun i => HasSelectedColour S (args i)
  | .app (.colour p f _) args =>
      or_congr (hS p f) (exists_cast_iff (μ.arity_colour f) fun i => HasSelectedColour S (args i))

/-- Rename the heads of a star's rays. -/
def star (a : RawStar σ) : RawStar σ :=
  ⟨a.1, fun i => μ.term (a.2 i)⟩

theorem star_variant {a b : RawStar σ} (h : a.Variant b) : (μ.star a).Variant (μ.star b) := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact ⟨π, ρ, fun i => (μ.term_rename ρ.forward (a.2 i)).trans (congrArg μ.term (hρ i))⟩

theorem variant_of_star_variant {a b : RawStar σ} (h : (μ.star a).Variant (μ.star b)) :
    a.Variant b := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact ⟨π, ρ, fun i => μ.term_injective ((μ.term_rename ρ.forward (a.2 i)).symm.trans (hρ i))⟩

theorem star_outputRawStar {ι V : Type} {n : Nat} (o : IndexBijection (Fin n) ι)
    (c : ScopeCode V) (f : ι → ScopedTerm σ V) :
    μ.star (outputRawStar o c f) = outputRawStar o c (fun i => μ.scopedTerm (f i)) :=
  congrArg (Sigma.mk n) (funext fun i => (μ.toSource_scopedTerm c (f (o.forward i))).symm)

end FullHeadRenaming

/-- **Rename the heads**, coloured heads included, of a star up to α and reindexing. -/
def UnorderedAlphaStar.mapFullHeads (μ : FullHeadRenaming σ) :
    UnorderedAlphaStar σ → UnorderedAlphaStar σ :=
  Quotient.lift (fun a => (Quotient.mk _ (μ.star a) : UnorderedAlphaStar σ))
    fun _ _ h => Quotient.sound (μ.star_variant h)

theorem UnorderedAlphaStar.mapFullHeads_mk (μ : FullHeadRenaming σ) (a : RawStar σ) :
    UnorderedAlphaStar.mapFullHeads μ (Quotient.mk _ a) = Quotient.mk _ (μ.star a) :=
  rfl

/-- **It is injective on stars up to α and reindexing.** -/
theorem UnorderedAlphaStar.mapFullHeads_injective (μ : FullHeadRenaming σ)
    {s t : UnorderedAlphaStar σ}
    (h : UnorderedAlphaStar.mapFullHeads μ s = UnorderedAlphaStar.mapFullHeads μ t) : s = t := by
  induction s using Quotient.inductionOn with
  | h a =>
    induction t using Quotient.inductionOn with
    | h b => exact Quotient.sound (μ.variant_of_star_variant (Quotient.exact h))

/-! ## #215's renaming as a special case -/

/-- **#215's renaming of heads**, with the identity on colours. -/
def HeadRenaming.full (μ : HeadRenaming σ) : FullHeadRenaming σ where
  plain := μ
  colour f := f
  colourable_colour h := h
  arity_colour _ := rfl
  colour_injective h := h

theorem HeadRenaming.term_full (μ : HeadRenaming σ) (t : Term σ) : μ.full.term t = μ.term t := by
  cases t with
  | var x => rfl
  | app h args => cases h <;> rfl

theorem UnorderedAlphaStar.mapHeads_eq_mapFullHeads (μ : HeadRenaming σ)
    (s : UnorderedAlphaStar σ) :
    UnorderedAlphaStar.mapHeads μ s = UnorderedAlphaStar.mapFullHeads μ.full s := by
  induction s using Quotient.inductionOn with
  | h a =>
    refine congrArg (Quotient.mk _) (congrArg (Sigma.mk a.1) (funext fun i => ?_))
    exact (HeadRenaming.term_full μ (a.2 i)).symm

/-! ## Recolouring up to a renaming of heads, coloured heads included -/

section Correspondence

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {μ : FullHeadRenaming σ}

/-- `R'` is `R` **recoloured up to the renaming of heads `μ`**, coloured heads included: the two
correspond link for link, and every ray of `R` that is not linkable is an application whose head
`μ` renames in `R'`. -/
structure RawConstellation.RecolouringUpToFull (R R' : RawConstellation σ)
    (S S' : Bool → Nat → Prop) (μ : FullHeadRenaming σ) : Prop
    extends RawConstellation.LinkCorrespondence R R' S S' where
  /-- A ray of `R` that is not linkable is renamed at its head. -/
  unlinkable : ∀ {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i),
    r.index.val = r'.index.val → (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual S r.value s.value) →
    r'.value = μ.term r.value
  /-- It is an application, not a variable. -/
  unlinkable_app : ∀ {i : Nat} (r : IndexedRay R i),
    (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual S r.value s.value) →
    ∃ (head : Head σ) (args : Fin head.arity → Term σ), r.value = .app head args

/-- **#215's recolouring up to a renaming is one up to its full form.** -/
theorem RawConstellation.RecolouringUpTo.full {ν : HeadRenaming σ}
    (h : R.RecolouringUpTo R' S S' ν) : R.RecolouringUpToFull R' S S' ν.full where
  toLinkCorrespondence := h.toLinkCorrespondence
  unlinkable r r' hr hnot := (h.unlinkable r r' hr hnot).trans (HeadRenaming.term_full ν _).symm
  unlinkable_app := h.unlinkable_app

variable {h : R.RecolouringUpToFull R' S S' μ} {δ : PresentedDiagram R S}

/-- **At a saturated diagram, the ray at a free port is renamed at its head**, and it is an
application. -/
theorem PresentedDiagram.across_value_of_free_upToFull
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (r : IndexedRay R (δ.presentation.map.vertex p.vertex)) (hr : r.index.val = p.position) :
    (r.across h.shape).value = μ.term r.value ∧
      ∃ (head : Head σ) (args : Fin head.arity → Term σ), r.value = .app head args := by
  have hnot : ∀ (j : Nat) (s : IndexedRay R j), ¬ Dual S r.value s.value := fun j s hd =>
    (rayInjectiveSaturated_iff_not_linkable (presentedDiagramOver δ) hi).mp hsat p hp.2
      ⟨true, ⟨_, j, r, s, hd⟩, rfl, hr⟩
  exact ⟨h.unlinkable r (r.across h.shape) rfl hnot, h.unlinkable_app r hnot⟩

/-- **So its output under any substitution is renamed at its head.** -/
theorem PresentedDiagram.across_output_upToFull
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (hp' : FreePort (presentedDiagramOver (δ.across h.toLinkCorrespondence)) p)
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)) :
    ScopedTerm.subst θ
        ((presentedDiagramOver (δ.across h.toLinkCorrespondence)).freeRayTerm ⟨p, hp'⟩) =
      μ.scopedTerm (ScopedTerm.subst θ ((presentedDiagramOver δ).freeRayTerm ⟨p, hp⟩)) := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp.1
  rw [DiagramOver.freeRayTerm_witness
      (δ := presentedDiagramOver (δ.across h.toLinkCorrespondence))
      ⟨p, r.across h.shape, hr, hp'⟩,
    DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver δ) ⟨p, r, hr, hp⟩]
  obtain ⟨hv, head, args, ha⟩ :=
    PresentedDiagram.across_value_of_free_upToFull (h := h) hi hsat p hp r hr
  change ScopedTerm.subst θ (ScopedTerm.fromTerm p.vertex (r.across h.shape).value) =
    μ.scopedTerm (ScopedTerm.subst θ (ScopedTerm.fromTerm p.vertex r.value))
  have hf : ScopedTerm.fromTerm p.vertex r.value =
      ScopedTerm.app head (fun i => ScopedTerm.fromTerm p.vertex (args i)) :=
    congrArg (ScopedTerm.fromTerm p.vertex) ha
  exact (congrArg (fun t => ScopedTerm.subst θ (ScopedTerm.fromTerm p.vertex t)) hv).trans
    ((congrArg (ScopedTerm.subst θ) (μ.scopedTerm_fromTerm p.vertex r.value)).trans
      ((congrArg (fun t => ScopedTerm.subst θ (μ.scopedTerm t)) hf).trans
        ((μ.subst_scopedTerm_app θ head _).trans
          (congrArg (fun t => μ.scopedTerm (ScopedTerm.subst θ t)) hf.symm))))

end Correspondence

/-! ## Entries and the execution -/

section Entries

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {μ : FullHeadRenaming σ}
  {h : R.RecolouringUpToFull R' S S' μ} {δ : PresentedDiagram R S}

/-- **A class and the class of a representative moved across have entries related by the
renaming**, coloured heads included. -/
theorem rayInjectiveExecution_recolourUpToFull
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    (c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S')
    (hc' : sourceDiagramOf (presentedDiagramOver (δ.across h.toLinkCorrespondence)) =
      c'.val.val) :
    rayInjectiveExecution hMGU c' =
      UnorderedAlphaStar.mapFullHeads μ (rayInjectiveExecution hMGU c) := by
  let m := δ.acrossMap h.toLinkCorrespondence
  obtain ⟨u⟩ := (presentedDiagramOver δ).principalProblemSolution_exists_of_singleMGU
    (c.correct_of_class hc) (hMGU _)
  let u' := m.principalProblemSolution
    (PresentedDiagram.across_satisfied_iff (h := h.toLinkCorrespondence)) u
  rw [rayInjectiveExecution_eq hMGU (⟨_, hc', u'⟩ : c'.Presentation),
    rayInjectiveExecution_eq hMGU (⟨_, hc, u⟩ : c.Presentation)]
  change Quotient.mk _ (outputRawStar _ (ScopeCode.forFin _) u'.actualisation) =
    Quotient.mk _ (μ.star (outputRawStar _ (ScopeCode.forFin _) u.actualisation))
  rw [FullHeadRenaming.star_outputRawStar]
  exact Quotient.sound ((OutputEquivalent.of_eq m.freePortBijection fun p =>
    PresentedDiagram.across_output_upToFull (h := h) (c.rayInjective_of_class hc)
      (c.saturated_of_class hc) p.val _ p.property u.substitution).variant.outputRawStar_variant
        _ _ _ _)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Corresponding classes (#205's `acrossBijection`) have entries related by `μ`**,
multiplicities included. -/
theorem rayInjectiveExecution_recolourUpToFullClass (h : R.RecolouringUpToFull R' S S' μ)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU (d.across h.toLinkCorrespondence) =
      UnorderedAlphaStar.mapFullHeads μ (rayInjectiveExecution hMGU d) :=
  rayInjectiveExecution_recolourUpToFull hMGU (h := h) (δ := d.onRaw) d d.onRaw_class
    (d.across h.toLinkCorrespondence) rfl

/-- **So the entries of the execution of `R'` are the image of those of `R`.** -/
theorem rayInjectiveExecutionEntries_recolourUpToFull (h : R.RecolouringUpToFull R' S S' μ)
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU R' S' s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU R S t ∧ UnorderedAlphaStar.mapFullHeads μ t = s := by
  constructor
  · rintro ⟨d', hd'⟩
    refine ⟨rayInjectiveExecution hMGU (d'.across h.toLinkCorrespondence.symm), ⟨_, rfl⟩, ?_⟩
    rw [← rayInjectiveExecution_recolourUpToFullClass hMGU h,
      RayInjectiveCorrectSaturatedDiagram.across_across h.toLinkCorrespondence.symm d']
    exact hd'
  · rintro ⟨t, ⟨d, hd⟩, ht⟩
    exact ⟨d.across h.toLinkCorrespondence,
      (rayInjectiveExecution_recolourUpToFullClass hMGU h d).trans (hd ▸ ht)⟩

/-- **One execution has finitely many entries exactly when the other does.** -/
theorem finiteEntries_recolourUpToFull_iff (h : R.RecolouringUpToFull R' S S' μ) :
    FiniteEntries (rayInjectiveExecutionEntries hMGU R' S') ↔
      FiniteEntries (rayInjectiveExecutionEntries hMGU R S) :=
  finiteEntries_image_iff (UnorderedAlphaStar.mapFullHeads_injective μ)
    (rayInjectiveExecutionEntries_recolourUpToFull hMGU h)

/-- **And exactly one entry exactly when the other does.** -/
theorem singleEntry_recolourUpToFull_iff (h : R.RecolouringUpToFull R' S S' μ) :
    SingleEntry (rayInjectiveExecutionEntries hMGU R' S') ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU R S) :=
  singleEntry_image_iff (UnorderedAlphaStar.mapFullHeads_injective μ)
    (rayInjectiveExecutionEntries_recolourUpToFull hMGU h)

end Entries

end TranscendentalSyntax.SourceStellar
