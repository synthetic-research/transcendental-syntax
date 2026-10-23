import TranscendentalSyntax.ExecutionRecolouring
import TranscendentalSyntax.Orthogonality

/-!
# Recolouring up to a renaming of heads

#205's recolouring (`RawConstellation.Recolouring`) keeps the entries of the execution
because every ray that changes is linkable, so none is free in a saturated diagram.
This module lets the rays that are **not** linkable change too, by an injective
renaming of their head symbol, and shows that the entries then correspond by that
renaming.

- **Renaming heads** (`HeadRenaming`): an injective map `μ` of symbols that keeps
  arities. It renames the plain head of a term (`HeadRenaming.term`) and leaves
  variables and coloured heads alone, and likewise on scoped terms
  (`HeadRenaming.scopedTerm`). It commutes with renaming variables
  (`HeadRenaming.term_rename`), with tagging a ray by its vertex
  (`HeadRenaming.scopedTerm_fromTerm`), with reifying a scoped term
  (`HeadRenaming.toSource_scopedTerm`), and with substitution at an application
  (`HeadRenaming.subst_scopedTerm_app`). It is injective (`HeadRenaming.term_injective`),
  so it acts on stars up to α and reindexing (`UnorderedAlphaStar.mapHeads`),
  injectively (`UnorderedAlphaStar.mapHeads_injective`).
- **Recolouring up to `μ`** (`RawConstellation.RecolouringUpTo`): `R` and `R'`
  correspond link for link (#205's `RawConstellation.LinkCorrespondence`), and every
  ray of `R` that is not linkable is an application whose head `μ` renames in `R'`.
  A linkable ray may change as a link-for-link correspondence allows; an unlinkable
  ray that does not change has its head fixed by `μ`.
- **Free rays.** In a saturated diagram no free port is linkable (#185's criterion),
  so the ray at a free port is renamed at its head
  (`PresentedDiagram.across_value_of_free_upTo`), and so is its output under the same
  principal solution, since renaming a head commutes with substitution at an
  application (`PresentedDiagram.across_output_upTo`).
- **Entries.** Corresponding classes (#205's `acrossBijection`) have entries related
  by the renaming (`rayInjectiveExecution_recolourUpTo`,
  `rayInjectiveExecution_recolourUpToClass`), so the entries of the execution of `R'`
  are the image of those of `R` (`rayInjectiveExecutionEntries_recolourUpTo`). As the
  renaming is injective, counts are kept: one execution has finitely many entries,
  or exactly one, exactly when the other does (`finiteEntries_recolourUpTo_iff`,
  `singleEntry_recolourUpTo_iff`, from `finiteEntries_image_iff` and
  `singleEntry_image_iff`).
- **#205's recolouring is the case of the identity**, when no unlinkable ray is a
  variable (`RawConstellation.Recolouring.recolouringUpTo`,
  `UnorderedAlphaStar.mapHeads_id`). #205 itself needs no such condition, since it
  renames nothing.

**Why the unlinkable rays must be applications.** A free ray that is a variable `X`
has the output `θ(X)`, whatever the principal solution `θ` puts there, and renaming the
head of a variable changes nothing. So that output would keep its head where the map
on entries renames it. Asking for applications keeps one map on entries.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU` for the
entries. New implementation mathematics for ES2022 Prop 5.7, whose proof says that the
two constellations "only differ by conjugation" (Def 5.5). The uncoloured conclusion
rays `p_v(X)` of Def 4.27's tests can't be adapted, since adapters pair rays of
opposite polarity (Def 5.6), so the entries correspond only up to the renaming of
their heads (#135). Not here: the tests of a sequent (Def 5.4) and Prop 5.7 itself.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Renaming heads -/

/-- A **renaming of heads**: an injective map of symbols that keeps arities. It acts on
the plain head of a term. -/
structure HeadRenaming (σ : Signature) where
  /-- The new name of a symbol. -/
  map : Nat → Nat
  /-- Arities are kept. -/
  arity_map : ∀ f, σ.arity (map f) = σ.arity f
  /-- No two symbols get the same name. -/
  injective : ∀ {f g : Nat}, map f = map g → f = g

namespace HeadRenaming

/-- The identity renaming. -/
protected def id : HeadRenaming σ where
  map f := f
  arity_map _ := rfl
  injective h := h

variable (μ : HeadRenaming σ)

/-- **Rename the head** of a term: a plain head `f` becomes `μ f`, with the same
arguments; a variable or a coloured head stays as it is. -/
def term : Term σ → Term σ
  | .var x => .var x
  | .app (.plain f) args => .app (.plain (μ.map f)) fun i => args (Fin.cast (μ.arity_map f) i)
  | .app (.colour p f h) args => .app (.colour p f h) args

/-- **Rename the head** of a scoped term, in the same way. -/
def scopedTerm {ι : Type} : ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => .var v x
  | .app (.plain f) args => .app (.plain (μ.map f)) fun i => args (Fin.cast (μ.arity_map f) i)
  | .app (.colour p f h) args => .app (.colour p f h) args

/-- **Renaming a head commutes with renaming variables.** -/
theorem term_rename (ρ : Nat → Nat) (t : Term σ) :
    Term.rename ρ (μ.term t) = μ.term (Term.rename ρ t) := by
  cases t with
  | var x => rfl
  | app head args => cases head <;> rfl

/-- **And with tagging a ray by its vertex.** -/
theorem scopedTerm_fromTerm {ι : Type} (v : ι) (t : Term σ) :
    ScopedTerm.fromTerm v (μ.term t) = μ.scopedTerm (ScopedTerm.fromTerm v t) := by
  cases t with
  | var x => rfl
  | app head args => cases head <;> rfl

/-- **And with reifying a scoped term.** -/
theorem toSource_scopedTerm {ι : Type} (code : ScopeCode ι) (t : ScopedTerm σ ι) :
    (μ.scopedTerm t).toSource code = μ.term (t.toSource code) := by
  cases t with
  | var v x => rfl
  | app head args => cases head <;> rfl

/-- **And with substitution, at an application**: the head is the same before and
after substituting. -/
theorem subst_scopedTerm_app {ι : Type} (θ : ι → Nat → ScopedTerm σ ι) (head : Head σ)
    (args : Fin head.arity → ScopedTerm σ ι) :
    ScopedTerm.subst θ (μ.scopedTerm (.app head args)) =
      μ.scopedTerm (ScopedTerm.subst θ (.app head args)) := by
  cases head <;> rfl

/-- **Renaming heads is injective.** -/
theorem term_injective {t t' : Term σ} (h : μ.term t = μ.term t') : t = t' := by
  cases t with
  | var x =>
      cases t' with
      | var y => exact h
      | app head' args' => cases head' <;> cases h
  | app head args =>
      cases head with
      | plain f =>
          cases t' with
          | var y => cases h
          | app head' args' =>
              cases head' with
              | plain g =>
                  injection h with hh hargs
                  injection hh with hfg
                  obtain rfl := μ.injective hfg
                  have hargs' := eq_of_heq hargs
                  refine congrArg (Term.app (.plain f)) (funext fun j => ?_)
                  have hj : Fin.cast (μ.arity_map f) (Fin.cast (μ.arity_map f).symm j) = j :=
                    Fin.ext rfl
                  have hk := congrFun hargs' (Fin.cast (μ.arity_map f).symm j)
                  exact (congrArg args hj).symm.trans (hk.trans (congrArg args' hj))
              | colour p g hg => cases h
      | colour p f hf =>
          cases t' with
          | var y => cases h
          | app head' args' =>
              cases head' with
              | plain g => cases h
              | colour q g hg => exact h

/-- **The identity renames nothing.** -/
theorem term_id (t : Term σ) : HeadRenaming.id.term t = t := by
  cases t with
  | var x => rfl
  | app head args => cases head <;> rfl

/-- Rename the heads of a star's rays. -/
def star (a : RawStar σ) : RawStar σ :=
  ⟨a.1, fun i => μ.term (a.2 i)⟩

/-- **Variant stars stay variants.** -/
theorem star_variant {a b : RawStar σ} (h : a.Variant b) : (μ.star a).Variant (μ.star b) := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact ⟨π, ρ, fun i => (μ.term_rename ρ.forward (a.2 i)).trans (congrArg μ.term (hρ i))⟩

/-- **And conversely**, as renaming heads is injective. -/
theorem variant_of_star_variant {a b : RawStar σ} (h : (μ.star a).Variant (μ.star b)) :
    a.Variant b := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact ⟨π, ρ, fun i => μ.term_injective ((μ.term_rename ρ.forward (a.2 i)).symm.trans (hρ i))⟩

/-- **The star of an output family, renamed**, is the star of the renamed family. -/
theorem star_outputRawStar {ι V : Type} {n : Nat} (o : IndexBijection (Fin n) ι)
    (c : ScopeCode V) (f : ι → ScopedTerm σ V) :
    μ.star (outputRawStar o c f) = outputRawStar o c (fun i => μ.scopedTerm (f i)) :=
  congrArg (Sigma.mk n) (funext fun i => (μ.toSource_scopedTerm c (f (o.forward i))).symm)

end HeadRenaming

/-- **Rename the heads** of a star up to α and reindexing. -/
def UnorderedAlphaStar.mapHeads (μ : HeadRenaming σ) :
    UnorderedAlphaStar σ → UnorderedAlphaStar σ :=
  Quotient.lift (fun a => (Quotient.mk _ (μ.star a) : UnorderedAlphaStar σ))
    fun _ _ h => Quotient.sound (μ.star_variant h)

theorem UnorderedAlphaStar.mapHeads_mk (μ : HeadRenaming σ) (a : RawStar σ) :
    UnorderedAlphaStar.mapHeads μ (Quotient.mk _ a) = Quotient.mk _ (μ.star a) :=
  rfl

/-- **Renaming heads is injective on stars up to α and reindexing.** -/
theorem UnorderedAlphaStar.mapHeads_injective (μ : HeadRenaming σ) {s t : UnorderedAlphaStar σ}
    (h : UnorderedAlphaStar.mapHeads μ s = UnorderedAlphaStar.mapHeads μ t) : s = t := by
  induction s using Quotient.inductionOn with
  | h a =>
    induction t using Quotient.inductionOn with
    | h b => exact Quotient.sound (μ.variant_of_star_variant (Quotient.exact h))

/-- **The identity renames nothing.** -/
theorem UnorderedAlphaStar.mapHeads_id (s : UnorderedAlphaStar σ) :
    UnorderedAlphaStar.mapHeads HeadRenaming.id s = s := by
  induction s using Quotient.inductionOn with
  | h a =>
    refine congrArg (Quotient.mk _) ?_
    obtain ⟨n, a⟩ := a
    exact congrArg (Sigma.mk n) (funext fun i => HeadRenaming.term_id (a i))

/-! ## Images of sets of entries -/

section Images

variable {f : UnorderedAlphaStar σ → UnorderedAlphaStar σ} {E E' : UnorderedAlphaStar σ → Prop}

/-- **An injective image has finitely many entries exactly when the set does.** -/
theorem finiteEntries_image_iff (hf : ∀ {s t}, f s = f t → s = t)
    (hE : ∀ s, E' s ↔ ∃ t, E t ∧ f t = s) : FiniteEntries E' ↔ FiniteEntries E := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.filterMap fun s' => if h : ∃ t, E t ∧ f t = s' then some (Classical.choose h)
      else none, fun s hs => ?_⟩
    have hs' : E' (f s) := (hE _).mpr ⟨s, hs, rfl⟩
    have hex : ∃ t, E t ∧ f t = f s := ⟨s, hs, rfl⟩
    refine List.mem_filterMap.mpr ⟨f s, hL _ hs', ?_⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact hf (Classical.choose_spec hex).2
  · rintro ⟨L, hL⟩
    refine ⟨L.map f, fun s hs => ?_⟩
    obtain ⟨t, ht, rfl⟩ := (hE s).mp hs
    exact List.mem_map_of_mem (hL t ht)

/-- **And exactly one entry exactly when the set has one.** -/
theorem singleEntry_image_iff (hf : ∀ {s t}, f s = f t → s = t)
    (hE : ∀ s, E' s ↔ ∃ t, E t ∧ f t = s) : SingleEntry E' ↔ SingleEntry E := by
  constructor
  · rintro ⟨s₁, hs₁⟩
    obtain ⟨t₀, ht₀, hft₀⟩ := (hE s₁).mp ((hs₁ s₁).mpr rfl)
    refine ⟨t₀, fun t => ⟨fun ht => hf ?_, fun h => h ▸ ht₀⟩⟩
    exact ((hs₁ (f t)).mp ((hE _).mpr ⟨t, ht, rfl⟩)).trans hft₀.symm
  · rintro ⟨s₀, hs₀⟩
    refine ⟨f s₀, fun s => ⟨fun hs => ?_, fun h => (hE s).mpr ⟨s₀, (hs₀ s₀).mpr rfl, h.symm⟩⟩⟩
    obtain ⟨t, ht, rfl⟩ := (hE s).mp hs
    rw [(hs₀ t).mp ht]

end Images

/-! ## Recolouring up to a renaming of heads -/

section Correspondence

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {μ : HeadRenaming σ}

/-- `R'` is `R` **recoloured up to the renaming of heads `μ`**, for the selections `S` on
`R` and `S'` on `R'`: the two correspond link for link, and every ray of `R` that is not
linkable is an application whose head `μ` renames in `R'`. -/
structure RawConstellation.RecolouringUpTo (R R' : RawConstellation σ)
    (S S' : Bool → Nat → Prop) (μ : HeadRenaming σ) : Prop
    extends RawConstellation.LinkCorrespondence R R' S S' where
  /-- A ray of `R` that is not linkable is renamed at its head. -/
  unlinkable : ∀ {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i),
    r.index.val = r'.index.val → (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual S r.value s.value) →
    r'.value = μ.term r.value
  /-- It is an application, not a variable. -/
  unlinkable_app : ∀ {i : Nat} (r : IndexedRay R i),
    (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual S r.value s.value) →
    ∃ (head : Head σ) (args : Fin head.arity → Term σ), r.value = .app head args

/-- **#205's recolouring is the case of the identity**, when no unlinkable ray is a
variable: a ray that changes is linkable, so an unlinkable one does not change. -/
theorem RawConstellation.Recolouring.recolouringUpTo (h : R.Recolouring R' S S')
    (happ : ∀ {i : Nat} (r : IndexedRay R i),
      (∀ (j : Nat) (s : IndexedRay R j), ¬ Dual S r.value s.value) →
      ∃ (head : Head σ) (args : Fin head.arity → Term σ), r.value = .app head args) :
    R.RecolouringUpTo R' S S' HeadRenaming.id where
  toLinkCorrespondence := h.toLinkCorrespondence
  unlinkable r r' hr hnot := by
    rw [HeadRenaming.term_id]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨j, s, hd⟩ := h.linkable_of_ne r r' hr (fun he => hne he.symm)
    exact hnot j s hd
  unlinkable_app := happ

variable {h : R.RecolouringUpTo R' S S' μ} {δ : PresentedDiagram R S}

/-- **At a saturated diagram, the ray at a free port is renamed at its head**: the port
is not linkable, so neither is its ray. It is an application. -/
theorem PresentedDiagram.across_value_of_free_upTo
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

/-- **So its output under any substitution is renamed at its head**: the substitution
leaves the head of an application in place. -/
theorem PresentedDiagram.across_output_upTo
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
  obtain ⟨hv, head, args, ha⟩ := PresentedDiagram.across_value_of_free_upTo (h := h) hi hsat p hp r hr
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

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {μ : HeadRenaming σ}
  {h : R.RecolouringUpTo R' S S' μ} {δ : PresentedDiagram R S}

/-- **A class and the class of a representative moved across have entries related by
the renaming**: a principal solution of one is one of the other, since the equations
have the same solutions, and each free ray's output is renamed at its head. -/
theorem rayInjectiveExecution_recolourUpTo
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    (c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S')
    (hc' : sourceDiagramOf (presentedDiagramOver (δ.across h.toLinkCorrespondence)) =
      c'.val.val) :
    rayInjectiveExecution hMGU c' =
      UnorderedAlphaStar.mapHeads μ (rayInjectiveExecution hMGU c) := by
  have hcorrect : (presentedDiagramOver δ).correct2022 := by
    have h0 := c.property.2
    rw [← hc] at h0
    exact h0
  have hi : DiagramRayInjective (presentedDiagramOver δ) := by
    have h0 := c.val.property
    rw [← hc] at h0
    exact h0
  have hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S) := by
    have hv : (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R) S) = c.val := Subtype.ext hc
    rw [hv]
    exact c.property.1
  obtain ⟨u⟩ :=
    (presentedDiagramOver δ).principalProblemSolution_exists_of_singleMGU hcorrect (hMGU _)
  let u' : (presentedDiagramOver (δ.across h.toLinkCorrespondence)).PrincipalProblemSolution :=
    ⟨u.substitution,
      fun e => (PresentedDiagram.across_satisfied_iff (h := h.toLinkCorrespondence) _ e).mpr
        (u.solves e),
      fun η hη => u.principal η fun e =>
        (PresentedDiagram.across_satisfied_iff (h := h.toLinkCorrespondence) η e).mp (hη e)⟩
  have hout : OutputEquivalent u'.actualisation (fun p => μ.scopedTerm (u.actualisation p)) :=
    ⟨{ forward := fun p => ⟨p.val,
          (PresentedDiagram.across_freePort_iff (h := h.toLinkCorrespondence) (δ := δ)
            p.val).mp p.property⟩
       backward := fun p => ⟨p.val,
          (PresentedDiagram.across_freePort_iff (h := h.toLinkCorrespondence) (δ := δ)
            p.val).mpr p.property⟩
       leftInv := fun _ => rfl
       rightInv := fun _ => rfl },
      ⟨fun v x => .var v x, fun p => (ScopedTerm.substAcross_var _).trans
        (PresentedDiagram.across_output_upTo (h := h) hi hsat p.val _ p.property
          u.substitution)⟩,
      ⟨fun v x => .var v x, fun p => (ScopedTerm.substAcross_var _).trans
        (PresentedDiagram.across_output_upTo (h := h) hi hsat p.val p.property _
          u.substitution).symm⟩⟩
  rw [rayInjectiveExecution_eq hMGU
      (⟨presentedDiagramOver (δ.across h.toLinkCorrespondence), hc', u'⟩ : c'.Presentation),
    rayInjectiveExecution_eq hMGU (⟨presentedDiagramOver δ, hc, u⟩ : c.Presentation)]
  change Quotient.mk _ (outputRawStar _ (ScopeCode.forFin _) u'.actualisation) =
    Quotient.mk _ (μ.star (outputRawStar _ (ScopeCode.forFin _) u.actualisation))
  rw [HeadRenaming.star_outputRawStar]
  exact Quotient.sound (hout.variant.outputRawStar_variant _ _ _ _)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Along a recolouring up to `μ`, corresponding classes have entries related by
`μ`.** -/
theorem rayInjectiveExecution_recolourUpToClass (h : R.RecolouringUpTo R' S S' μ)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU (d.across h.toLinkCorrespondence) =
      UnorderedAlphaStar.mapHeads μ (rayInjectiveExecution hMGU d) :=
  rayInjectiveExecution_recolourUpTo hMGU (h := h) (δ := d.onRaw) d d.onRaw_class
    (d.across h.toLinkCorrespondence) rfl

/-- **So the entries of the execution of `R'` are the image of those of `R`.** -/
theorem rayInjectiveExecutionEntries_recolourUpTo (h : R.RecolouringUpTo R' S S' μ)
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU R' S' s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU R S t ∧ UnorderedAlphaStar.mapHeads μ t = s := by
  constructor
  · rintro ⟨d', hd'⟩
    refine ⟨rayInjectiveExecution hMGU (d'.across h.toLinkCorrespondence.symm), ⟨_, rfl⟩, ?_⟩
    rw [← rayInjectiveExecution_recolourUpToClass hMGU h,
      RayInjectiveCorrectSaturatedDiagram.across_across h.toLinkCorrespondence.symm d']
    exact hd'
  · rintro ⟨t, ⟨d, hd⟩, ht⟩
    exact ⟨d.across h.toLinkCorrespondence,
      (rayInjectiveExecution_recolourUpToClass hMGU h d).trans (hd ▸ ht)⟩

/-- **One execution has finitely many entries exactly when the other does.** -/
theorem finiteEntries_recolourUpTo_iff (h : R.RecolouringUpTo R' S S' μ) :
    FiniteEntries (rayInjectiveExecutionEntries hMGU R' S') ↔
      FiniteEntries (rayInjectiveExecutionEntries hMGU R S) :=
  finiteEntries_image_iff (UnorderedAlphaStar.mapHeads_injective μ)
    (rayInjectiveExecutionEntries_recolourUpTo hMGU h)

/-- **And exactly one entry exactly when the other does.** -/
theorem singleEntry_recolourUpTo_iff (h : R.RecolouringUpTo R' S S' μ) :
    SingleEntry (rayInjectiveExecutionEntries hMGU R' S') ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU R S) :=
  singleEntry_image_iff (UnorderedAlphaStar.mapHeads_injective μ)
    (rayInjectiveExecutionEntries_recolourUpTo hMGU h)

end Entries

end TranscendentalSyntax.SourceStellar
