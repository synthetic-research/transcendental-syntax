import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.LinearLocated
import TranscendentalSyntax.SequentTestClasses

/-!
# Freezing: execution keeps a test's partners, in the linear located semantics

# Freezing: execution keeps a test's partners, in the linear located semantics

#58's C3 programme, the step that #317's review names as the next proof. A reconstruction (#58's
evidence label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for, under `hMGU`, in #292's linear base (finite support, at most one partner for each ray,
finitely many correct saturated classes, the counting-classes reading). The general statements
are for any selection and any system of locations; #294's stable sites, where a site is carried
by the colour and the payload is the variable, are the instance #312 and #317 use
(`stableLocations`, colour-separated, with `selectStable` closed under `op`). No source item
states it: it is new implementation mathematics for the denotational cut of #312 and #317.

**Freezing of partners** (`RawConstellation.AtMostOnePartner.executionRaw_disjointUnion`). Let
`R` have finite support, an acyclic dependency graph (ES2022 Def 3.9), one variable in every ray
(`RawConstellation.OneVariable`, #209) and equal links (`RawConstellation.EqualLinked`; located
rays with one variable have them). If `R ⊎ T` has at most one partner for each ray, so has
`Ex(R) ⊎ T`. Nothing is asked of `T`, nor that `R` consume an interface. The proof:
- **Free rays are rays of `R`.** With one variable and equal links, `Ex(R)` is presented, up to
  equivalence, by the star of the free rays of each class's representative on `R`
  (`RawConstellation.freeRayExecution`,
  `rayInjectiveExecutionRaw_presentationEquivalent_freeRayExecution`, through #209's
  `rayInjectiveExecution_oneVariable_onRaw`): each of its rays is a ray of `R`, as a term.
- **Injectively.** Two free rays at one ray of `R` are one free ray
  (`RawConstellation.freeRayEmbedding`). They lie in one class, since with at most one partner and
  no cycle a star lies in one correct saturated class
  (`RawConstellation.AtMostOnePartner.class_eq_of_vertex`: #135's uniqueness for tree components,
  through #292's colour erasure of the rays with no partner); at one vertex, by #151's forest
  lemma (thesis §62.12, `DiagramOver.vertex_injective_of_acyclic`); and at one position.
- **Links are links of the terms.** Duality depends on the two terms only, so an embedding of rays
  that keeps terms and is injective reflects at most one partner
  (`RawConstellation.RayEmbedding.atMostOnePartner`), and location
  (`RawConstellation.RayEmbedding.locatedAt`); it extends to unions with `T`
  (`RawConstellation.RayEmbedding.disjointUnion`). A ray of `T` with two partners in `Ex(R)`
  would have two in `R`; a ray of `Ex(R)` with two partners in `T` would come from a ray of `R`
  with two, and two rays of `Ex(R)` linked to one ray would be two rays of `R` linked to it.

**Acyclicity is needed, by hand.** With at most one partner alone the statement fails: in
`R = [+b(X), −b(X), +t(X)]` the star lies in the class of its loop and in the class of the cycle
through two copies (as #135's `TreeComponentsExamples.loop_two_classes` for `[+b(X), −b(X)]`), so
`Ex(R)` has two stars with a ray `+t(X)`, both partners of `T = [−t(X)]`'s ray, though `R ⊎ T` has
at most one partner for each ray. This is not formalised. Inside the linear base, acyclicity is
automatic: finitely many classes of `R ⊎ T` make it acyclic, and so `R`
(`DependencyAcyclic.left_of_disjointUnion`).

**The linear pole is kept on the left** (`Locations.OrthogonalLinearAt.executionRaw`). For a
colour-separated system, objective `R` and `T`, and `R` with one variable in every ray: if
`R ⊎ T` lies in `𝒰_L` (`O_L R T`), so does `Ex(R) ⊎ T` (`O_L (Ex R) T`). At most one partner is
freezing; location is kept the same way (`Locations.LocatedAt.executionRaw_disjointUnion`);
finitely many classes is #292's `Locations.LinearPair.seesExecution_orthogonalFinClasses`;
finite support holds as `Ex(R)` has finitely many stars. So `Ex(R) ⊎ T` is acyclic
(`Locations.OrthogonalLinearAt.executionRaw_dependencyAcyclic`): the acyclicity transfer.

**What is not claimed.**
- Only one direction. The converse fails, by hand: a ray of `T` dual to a ray of `R` linked
  inside `R` has two partners in `R ⊎ T`, while that ray is gone from `Ex(R)`.
- `SeesExecution` for `O_L` is not claimed: only `O_L R T → O_L (Ex R) T`.
- No membership theorem and no semantic cut rule here. #322 uses this module for one: the
  transport for a one-star premise (`MultiLeafTransport`) and the cut theorem for `Δ` empty
  (`LinearCutTransport.cut_mem_of_transport`), under the transported-membership condition;
  `Δ` non-empty, multi-star premises and the condition in general stay open.
- Nothing about the flip: in particular `Ex(flip R)` and `flip(Ex R)` are not compared.
- `OneVariable` is a restriction: it holds for stable vehicles and cut stars, not for every
  located member. By hand, an execution ray is then an instance of a ray of `R`, and duality of an
  instance gives duality of the ray, so the argument should extend; this is not proved.

`TypedCutExamples` (`Calibration`) checks a typed atomic cut of two axioms over the flip-closed
`oneRayBasis`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Ray embeddings -/

/-- **A ray embedding** of `Φ` into `Ψ`: a relation between the rays of `Φ` and those of `Ψ`, by
star and position, that relates every ray of `Φ` to a ray of `Ψ` with the same term, and relates
no two rays of `Φ` to one ray of `Ψ`. -/
structure RawConstellation.RayEmbedding (Φ Ψ : RawConstellation σ) where
  /-- The relation, on star numbers and positions. -/
  rel : Nat × Nat → Nat × Nat → Prop
  /-- Every ray is related to one of `Ψ`. -/
  total : ∀ {i : Nat} (x : IndexedRay Φ i), ∃ (j : Nat) (y : IndexedRay Ψ j), rel x.key y.key
  /-- Related rays are the same term. -/
  value : ∀ {i j : Nat} (x : IndexedRay Φ i) (y : IndexedRay Ψ j), rel x.key y.key →
    y.value = x.value
  /-- No two rays of `Φ` are related to one ray of `Ψ`. -/
  injective : ∀ {a b a' b' : Nat × Nat}, rel a b → rel a' b' → b = b' → a = a'

/-- Two rays at equal stars, by one position, are one term. -/
theorem IndexedRay.value_eq_of_found_eq {Φ Ψ : RawConstellation σ} {i j : Nat} (x : IndexedRay Φ i)
    (y : IndexedRay Ψ j) (h : Ψ j = Φ i) (hp : y.index.val = x.index.val) : y.value = x.value :=
  congrArg IndexedRay.value (IndexedRay.eq_of_index (y.relabel h.symm) x hp)

/-- Two ray ports with one vertex and one position are one port. -/
theorem RayPort.ext' {g : FiniteMultigraph} {p p' : RayPort g} (hv : p.vertex = p'.vertex)
    (hp : p.position = p'.position) : p = p' := by
  cases p
  cases p'
  cases hv
  cases hp
  rfl

namespace RawConstellation.RayEmbedding

variable {Φ Ψ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **At most one partner is reflected by a ray embedding**: two partners of a ray of `Φ` give two
partners of its image, which are one ray, so they are one ray. -/
theorem atMostOnePartner (f : Φ.RayEmbedding Ψ) (h : Ψ.AtMostOnePartner S) :
    Φ.AtMostOnePartner S := by
  intro i j j' r s s' hs hs'
  obtain ⟨_, yr, hr⟩ := f.total r
  obtain ⟨_, ys, hys⟩ := f.total s
  obtain ⟨_, ys', hys'⟩ := f.total s'
  have h₁ := h yr ys ys' (by rw [f.value r yr hr, f.value s ys hys]; exact hs)
    (by rw [f.value r yr hr, f.value s' ys' hys']; exact hs')
  have e := f.injective hys hys' (Prod.ext h₁.1 h₁.2)
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **Location is reflected by a ray embedding.** -/
theorem locatedAt {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop} (f : Φ.RayEmbedding Ψ)
    (h : Λ.LocatedAt L S Ψ) : Λ.LocatedAt L S Φ := by
  intro i x hx
  obtain ⟨_, y, hy⟩ := f.total x
  rw [← f.value x y hy] at hx ⊢
  exact h y hx

/-- **The left side of a union embeds in it**, at the even stars. -/
def inl (Φ T : RawConstellation σ) : Φ.RayEmbedding (Φ.disjointUnion T) where
  rel a b := b = (2 * a.1, a.2)
  total {i} x := ⟨2 * i, x.relabel (RawConstellation.disjointUnion_even Φ T i), rfl⟩
  value {i j} x y h := by
    have hj : j = 2 * i := congrArg Prod.fst h
    subst hj
    exact IndexedRay.value_eq_of_found_eq x y (RawConstellation.disjointUnion_even Φ T i)
      (congrArg Prod.snd h)
  injective {a b a' b'} h h' e := by
    have e' : ((2 * a.1, a.2) : Nat × Nat) = (2 * a'.1, a'.2) := h.symm.trans (e.trans h')
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext (by omega) e'.2

/-- **An embedding extends to unions with a common right side**, as itself at the even stars and
the identity at the odd ones. -/
def disjointUnion (f : Φ.RayEmbedding Ψ) (T : RawConstellation σ) :
    (Φ.disjointUnion T).RayEmbedding (Ψ.disjointUnion T) where
  rel a b :=
    (a.1 % 2 = 0 ∧ b.1 % 2 = 0 ∧ f.rel (a.1 / 2, a.2) (b.1 / 2, b.2)) ∨ (a.1 % 2 = 1 ∧ b = a)
  total {i} x := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · obtain ⟨j, y, hy⟩ :=
        f.total (x.relabel (RawConstellation.disjointUnion_of_even Φ T hi).symm)
      refine ⟨2 * j, y.relabel (RawConstellation.disjointUnion_even Ψ T j),
        Or.inl ⟨hi, by show 2 * j % 2 = 0; omega, ?_⟩⟩
      have hj : 2 * j / 2 = j := by omega
      show f.rel (i / 2, x.index.val) (2 * j / 2, y.index.val)
      rw [hj]
      exact hy
    · exact ⟨i, x.relabel ((RawConstellation.disjointUnion_of_odd Ψ T hi).trans
        (RawConstellation.disjointUnion_of_odd Φ T hi).symm), Or.inr ⟨hi, rfl⟩⟩
  value {i j} x y h := by
    rcases h with ⟨hi, hj, h⟩ | ⟨hi, h⟩
    · exact f.value (x.relabel (RawConstellation.disjointUnion_of_even Φ T (k := i) hi).symm)
        (y.relabel (RawConstellation.disjointUnion_of_even Ψ T (k := j) hj).symm) h
    · have hj : j = i := congrArg Prod.fst h
      subst hj
      exact IndexedRay.value_eq_of_found_eq x y ((RawConstellation.disjointUnion_of_odd Ψ T (k := j) hi).trans
        (RawConstellation.disjointUnion_of_odd Φ T (k := j) hi).symm) (congrArg Prod.snd h)
  injective {a b a' b'} h h' e := by
    subst e
    rcases h with ⟨ha, hb, h⟩ | ⟨ha, h⟩ <;> rcases h' with ⟨ha', hb', h'⟩ | ⟨ha', h'⟩
    · have e := f.injective h h' rfl
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by omega) e.2
    · rw [h'] at hb
      omega
    · rw [h] at hb'
      omega
    · exact h.symm.trans h'

end RawConstellation.RayEmbedding

/-! ## Acyclicity of the left side of a union -/

section LeftAcyclic

variable {Φ T : RawConstellation σ} {S : Bool → Nat → Prop}

/-- A traversal of `Φ`, as one of `Φ ⊎ T` at the even stars. -/
private def inlDart (t : DependencyDart Φ S) : DependencyDart (Φ.disjointUnion T) S :=
  ⟨⟨2 * t.link.source, 2 * t.link.target,
    t.link.left.relabel (RawConstellation.disjointUnion_even Φ T _),
    t.link.right.relabel (RawConstellation.disjointUnion_even Φ T _), t.link.dual⟩, t.reverse⟩

private theorem inlDart_tail (t : DependencyDart Φ S) : (inlDart (T := T) t).tail = 2 * t.tail := by
  unfold inlDart DependencyDart.tail
  cases t.reverse <;> rfl

private theorem inlDart_head (t : DependencyDart Φ S) : (inlDart (T := T) t).head = 2 * t.head := by
  unfold inlDart DependencyDart.head
  cases t.reverse <;> rfl

private theorem inlDart_tailPosition (t : DependencyDart Φ S) :
    (inlDart (T := T) t).tailPosition = t.tailPosition := by
  unfold inlDart DependencyDart.tailPosition
  cases t.reverse <;> rfl

private theorem inlDart_headPosition (t : DependencyDart Φ S) :
    (inlDart (T := T) t).headPosition = t.headPosition := by
  unfold inlDart DependencyDart.headPosition
  cases t.reverse <;> rfl

/-- **The left side of an acyclic union is acyclic**: a closed walk of `Φ` that does not go back
is one of `Φ ⊎ T`, through the even stars. -/
theorem DependencyAcyclic.left_of_disjointUnion (h : DependencyAcyclic (Φ.disjointUnion T) S) :
    DependencyAcyclic Φ S := by
  have walk : ∀ {t l : DependencyDart Φ S}, DependencyWalk t l →
      DependencyWalk (inlDart (T := T) t) (inlDart l) := by
    intro t l w
    induction w with
    | single => exact .single _
    | @cons t u _ chain forward _ ih =>
        refine DependencyWalk.cons (by rw [inlDart_tail, inlDart_head, chain])
          (fun hr => forward ?_) ih
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hr
        rw [inlDart_tail, inlDart_head] at h₁ h₃
        rw [inlDart_tailPosition, inlDart_headPosition] at h₂ h₄
        exact ⟨by omega, h₂, by omega, h₄⟩
  intro t l w hcl
  exact h (inlDart t) (inlDart l) (walk w) (by rw [inlDart_head, inlDart_tail, hcl])

end LeftAcyclic

/-! ## The free-ray presentation of the execution -/

section FreeRays

variable {R : RawConstellation σ} {S : Bool → Nat → Prop} {N : Nat}

/-- **The free-ray presentation of the execution**: at the code of each correct saturated class,
the star of the free rays of its representative on `R`, the rays of `R` themselves. -/
noncomputable def RawConstellation.freeRayExecution (R : RawConstellation σ)
    (S : Bool → Nat → Prop) : RawConstellation σ :=
  RawConstellation.ofFamily
    (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S => d.val.val.natCode)
    fun d => (presentedDiagramOver d.onRaw).freeRayStar

/-- **With one variable and equal links, it presents the execution** (#209). -/
theorem rayInjectiveExecutionRaw_presentationEquivalent_freeRayExecution
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (hU : R.OneVariable)
    (hE : R.EqualLinked S) :
    (rayInjectiveExecutionRaw hMGU R S).PresentationEquivalent (R.freeRayExecution S) :=
  rayInjectiveExecutionRaw_presentationEquivalent_of hMGU
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    fun d => (rayInjectiveExecution_oneVariable_onRaw hMGU hU hE d).symm

/-- A ray of a star equal to `s` is a ray of `s`. -/
private theorem IndexedRay.exists_of_star_eq {Φ : RawConstellation σ} {i : Nat}
    (x : IndexedRay Φ i) {s : RawStar σ} (h : (⟨x.count, x.star⟩ : RawStar σ) = s) :
    ∃ q : Fin s.1, q.val = x.index.val ∧ x.value = s.2 q := by
  subst h
  exact ⟨x.index, rfl, rfl⟩

/-- **A ray of the free-ray presentation, at the code of a class, is a free ray of the class.** -/
theorem RawConstellation.freeRayExecution_ray {k : Nat} (x : IndexedRay (R.freeRayExecution S) k)
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S} (hd : d.val.val.natCode = k) :
    ∃ q : Fin (presentedDiagramOver d.onRaw).freePortList.length, q.val = x.index.val ∧
      x.value = (presentedDiagramOver d.onRaw).freeRayValue
        ((presentedDiagramOver d.onRaw).freePortOrder.forward q) := by
  let o : (R.freeRayExecution S).Occurrence := ⟨k, by rw [x.found]; rfl⟩
  have h₁ : (R.freeRayExecution S).starAt o = ⟨x.count, x.star⟩ := Option.get_of_eq_some _ x.found
  have h₂ := RawConstellation.ofFamily_starAt o
  have h₃ : RawConstellation.ofFamilyIndex o = d :=
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
      ((RawConstellation.ofFamilyIndex_code
        (code := fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S =>
          d.val.val.natCode) o).trans hd.symm)
  rw [h₃] at h₂
  exact IndexedRay.exists_of_star_eq x (h₁.symm.trans h₂)

/-- A class has a star of the free-ray presentation. -/
private theorem RawConstellation.freeRayExecution_class {k : Nat}
    (x : IndexedRay (R.freeRayExecution S) k) :
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S, d.val.val.natCode = k :=
  ⟨RawConstellation.ofFamilyIndex (⟨k, by rw [x.found]; rfl⟩ : (R.freeRayExecution S).Occurrence),
    RawConstellation.ofFamilyIndex_code
      (code := fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S => d.val.val.natCode)
      _⟩

/-- **With at most one partner and no cycle, a star lies in one correct saturated class**: two
classes with a vertex at one star are one class. Through the colour erasure of the rays with no
partner (#292), this is #135's uniqueness for tree components
(`RawConstellation.TreeComponent.eq_componentClass`). -/
theorem RawConstellation.AtMostOnePartner.class_eq_of_vertex (hN : R.SupportBelow N)
    (hone : R.AtMostOnePartner S) (hlink : R.RenamingLinked S) (hacyc : DependencyAcyclic R S)
    {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    {v : Fin d.onRaw.presentation.graph.vertexCount}
    {v' : Fin d'.onRaw.presentation.graph.vertexCount}
    (hv : d'.onRaw.presentation.map.vertex v' = d.onRaw.presentation.map.vertex v) : d' = d := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := R) (B := S)
  have hacyc' : DependencyAcyclic (R.eraseUnlinked S) S :=
    DependencyAcyclic.of_linkCorrespondence hc.symm hacyc
  let o : (R.eraseUnlinked S).Occurrence := ⟨d.onRaw.presentation.map.vertex v,
    RawConstellation.occurs_of_shape hc.shape (d.onRaw.presentation.map.vertexDefined v)⟩
  have key : ∀ (e : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
      (w : Fin e.onRaw.presentation.graph.vertexCount),
      e.onRaw.presentation.map.vertex w = o.val →
        e.across hc = (R.eraseUnlinked S).componentClass hN.eraseUnlinked
          hone.uniquePartners_eraseUnlinked hlink.eraseUnlinked o :=
    fun e w hw => (hacyc'.treeComponent N o.val).eq_componentClass hN.eraseUnlinked
      hone.uniquePartners_eraseUnlinked hlink.eraseUnlinked
      ⟨presentedDiagramOver (e.onRaw.across hc), rfl, w, hw⟩
  calc d' = (d'.across hc).across hc.symm :=
        (RayInjectiveCorrectSaturatedDiagram.across_across hc d').symm
    _ = (d.across hc).across hc.symm := by rw [key d' v' hv, key d v rfl]
    _ = d := RayInjectiveCorrectSaturatedDiagram.across_across hc d

/-- **The free rays of the classes embed in `R`**, for `R` with finite support, at most one
partner, renaming links and no cycle: each free ray is the ray of `R` at its port, and two free
rays at one ray of `R` are at one class (`RawConstellation.AtMostOnePartner.class_eq_of_vertex`),
at one vertex (#151's forest lemma, `DiagramOver.vertex_injective_of_acyclic`) and one position,
so they are one free ray. -/
noncomputable def RawConstellation.freeRayEmbedding (hN : R.SupportBelow N)
    (hone : R.AtMostOnePartner S) (hlink : R.RenamingLinked S) (hacyc : DependencyAcyclic R S) :
    (R.freeRayExecution S).RayEmbedding R where
  rel a b := ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S,
    d.val.val.natCode = a.1 ∧ ∃ q : Fin (presentedDiagramOver d.onRaw).freePortList.length,
      q.val = a.2 ∧
      d.onRaw.presentation.map.vertex
        ((presentedDiagramOver d.onRaw).freePortOrder.forward q).val.vertex = b.1 ∧
      ((presentedDiagramOver d.onRaw).freePortOrder.forward q).val.position = b.2
  total {k} x := by
    obtain ⟨d, hd⟩ := RawConstellation.freeRayExecution_class x
    obtain ⟨q, hq, -⟩ := RawConstellation.freeRayExecution_ray x hd
    let p := (presentedDiagramOver d.onRaw).freePortOrder.forward q
    obtain ⟨y, hy⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort p.val p.property.1
    exact ⟨_, y, d, hd, q, hq, rfl, hy.symm⟩
  value {k j} x y h := by
    obtain ⟨d, hd, q, hq, hj, hp⟩ := h
    obtain ⟨q', hq', hx⟩ := RawConstellation.freeRayExecution_ray x hd
    have e : q' = q := Fin.ext (hq'.trans hq.symm)
    subst e
    subst hj
    rw [hx]
    exact ((presentedDiagramOver d.onRaw).freeRayValue_eq _ y hp.symm).symm
  injective {a b a' b'} h h' e := by
    subst e
    obtain ⟨d, hd, q, hq, hj, hp⟩ := h
    obtain ⟨d', hd', q', hq', hj', hp'⟩ := h'
    obtain rfl := hone.class_eq_of_vertex hN hlink hacyc (hj'.trans hj.symm)
    have hv := (presentedDiagramOver d'.onRaw).vertex_injective_of_acyclic hacyc
      d'.onRaw_rayInjective (hj'.trans hj.symm)
    have hport := Subtype.ext (RayPort.ext' hv (hp'.trans hp.symm))
    have e : q' = q := by
      have := congrArg (presentedDiagramOver d'.onRaw).freePortOrder.backward hport
      rwa [(presentedDiagramOver d'.onRaw).freePortOrder.leftInv,
        (presentedDiagramOver d'.onRaw).freePortOrder.leftInv] at this
    subst e
    exact Prod.ext (hd.symm.trans hd') (hq.symm.trans hq')

end FreeRays

/-! ## Freezing -/

section Freezing

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
variable {R T : RawConstellation σ} {S : Bool → Nat → Prop} {N : Nat}

/-- **Freezing of partners**: if `R ⊎ T` has at most one partner for each ray, so does
`Ex(R) ⊎ T`, for `R` with finite support, an acyclic dependency graph, one variable in every ray
and equal links. -/
theorem RawConstellation.AtMostOnePartner.executionRaw_disjointUnion (hU : R.OneVariable)
    (hE : R.EqualLinked S) (hN : R.SupportBelow N) (hacyc : DependencyAcyclic R S)
    (h : (R.disjointUnion T).AtMostOnePartner S) :
    ((rayInjectiveExecutionRaw hMGU R S).disjointUnion T).AtMostOnePartner S := by
  have hone : R.AtMostOnePartner S := (RawConstellation.RayEmbedding.inl R T).atMostOnePartner h
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquivalent_freeRayExecution hMGU hU hE
  have h₁ : ((R.freeRayExecution S).disjointUnion T).AtMostOnePartner S :=
    ((R.freeRayEmbedding hN hone hE.renamingLinked hacyc).disjointUnion T).atMostOnePartner h
  exact fun {_ _ _} r s s' hs hs' => RawConstellation.AtMostOnePartner.of_presentationEquiv
    (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl T)) h₁ r s s' hs hs'

/-- **Location is kept the same way**: `Ex(R) ⊎ T` is located where `R ⊎ T` is. -/
theorem Locations.LocatedAt.executionRaw_disjointUnion {Loc : Type} {Λ : Locations σ Loc}
    {L : Loc → Prop} (hU : R.OneVariable) (hE : R.EqualLinked S) (hN : R.SupportBelow N)
    (hone : R.AtMostOnePartner S) (hacyc : DependencyAcyclic R S)
    (h : Λ.LocatedAt L S (R.disjointUnion T)) :
    Λ.LocatedAt L S ((rayInjectiveExecutionRaw hMGU R S).disjointUnion T) := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquivalent_freeRayExecution hMGU hU hE
  exact Locations.LocatedAt.of_presentationEquiv
    (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl T))
    (((R.freeRayEmbedding hN hone hE.renamingLinked hacyc).disjointUnion T).locatedAt h)

private theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | a :: l, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

/-- The execution of a constellation with finitely many classes has finite support. -/
private theorem supportBelow_executionRaw (h : R.FiniteClasses S) :
    ∃ M, (rayInjectiveExecutionRaw hMGU R S).SupportBelow M := by
  obtain ⟨L₀, hL₀⟩ := h
  refine ⟨(L₀.map fun d => d.val.val.natCode).foldr max 0 + 1, fun k hk => ?_⟩
  have hex : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S,
      d.val.val.natCode = k := by
    unfold rayInjectiveExecutionRaw RawConstellation.ofFamily at hk
    split at hk
    · assumption
    · exact absurd hk (by simp)
  obtain ⟨d, rfl⟩ := hex
  exact Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem (hL₀ d)))

/-- **The linear pole is kept by execution on the left**: for a colour-separated system, objective
`R` and `T`, and `R` with one variable in every ray, if `R ⊎ T` lies in `𝒰_L` then so does
`Ex(R) ⊎ T`. At most one partner is `executionRaw_disjointUnion`, location is
`Locations.LocatedAt.executionRaw_disjointUnion`, and finitely many classes is #292's
`Locations.LinearPair.seesExecution_orthogonalFinClasses`. -/
theorem Locations.OrthogonalLinearAt.executionRaw {Loc : Type} {Λ : Locations σ Loc}
    {L : Loc → Prop} (hS : OpClosed S) (hsep : Λ.ColourSeparated) (hRo : R.Objective)
    (hTo : T.Objective) (hU : R.OneVariable) (h : Λ.OrthogonalLinearAt S L R T) :
    Λ.OrthogonalLinearAt S L (rayInjectiveExecutionRaw hMGU R S) T := by
  have hp : Λ.LinearPair S L R T := Locations.LinearPair.of_linearAt hS hsep hRo hTo h
  obtain ⟨⟨⟨N, hNU⟩, honeU, hfU⟩, hlocU⟩ := h
  have hacycU : DependencyAcyclic (R.disjointUnion T) S :=
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hNU honeU
      hlocU.renamingLinked).mp hfU
  have hacyc := DependencyAcyclic.left_of_disjointUnion hacycU
  obtain ⟨NR, hNR⟩ := hp.support_left
  have hone : R.AtMostOnePartner S := hp.linear_left
  have hRloc : Λ.LocatedAt L S R := hp.located_left
  have hlink : R.RenamingLinked S := Locations.LocatedAt.renamingLinked hRloc
  have hE : R.EqualLinked S := RawConstellation.RenamingLinked.equalLinked hU hlink
  obtain ⟨M, hM⟩ := supportBelow_executionRaw hMGU
    ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hNR hone hlink).mpr
      hacyc)
  refine ⟨⟨⟨2 * (M + N), fun k hk => ?_⟩,
    RawConstellation.AtMostOnePartner.executionRaw_disjointUnion hMGU hU hE hNR hacyc honeU,
    (hp.seesExecution_orthogonalFinClasses hMGU).mp hfU⟩,
    Locations.LocatedAt.executionRaw_disjointUnion hMGU hU hE hNR hone hacyc hlocU⟩
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · rw [RawConstellation.disjointUnion_of_even _ _ hk2] at hk
    have := hM _ hk
    omega
  · rw [RawConstellation.disjointUnion_of_odd _ _ hk2] at hk
    have hk' : (R.disjointUnion T (2 * (k / 2) + 1)).isSome := by
      rwa [RawConstellation.disjointUnion_odd]
    have := hNU _ hk'
    omega

/-- **So `Ex(R) ⊎ T` is acyclic when `R ⊎ T` lies in `𝒰_L`**, under the same hypotheses. -/
theorem Locations.OrthogonalLinearAt.executionRaw_dependencyAcyclic {Loc : Type}
    {Λ : Locations σ Loc} {L : Loc → Prop} (hS : OpClosed S) (hsep : Λ.ColourSeparated)
    (hRo : R.Objective) (hTo : T.Objective) (hU : R.OneVariable)
    (h : Λ.OrthogonalLinearAt S L R T) :
    DependencyAcyclic ((rayInjectiveExecutionRaw hMGU R S).disjointUnion T) S :=
  Locations.LinearAt.dependencyAcyclic (h.executionRaw hMGU hS hsep hRo hTo hU)

end Freezing

end TranscendentalSyntax.SourceStellar
