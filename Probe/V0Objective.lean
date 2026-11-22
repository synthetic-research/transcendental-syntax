import Probe.V0AxiomRealised
import Probe.V0Compound

/-!
# Probe (experiment only, #58 C3): (V0) in the objective instance-located universe

The previous probes' instance universe `𝒰ⁱ` (`IU`) admitted rays `ℓ°(±ℓ(t))`, a plain head with
a selected colour inside (`ProbeV0.ghost`). Here the universe is restricted to objective rays
(ES2022, the restriction stated just after Def 2.2: colours as prefixes, uncoloured arguments):

- **`OU L`**: the linear base, and every ray of every star is either a selected ray `±ℓ(t)`
  (`ray b ℓ t`) with `L ℓ` and `PlainTerm t` (any first-order structure, any variables), or a
  *padding* ray: a `PlainTerm`, with no colour at all, hence never linked.
- `OOneAt`, `oneg` are `IOneAt`, `ineg` with `OU` for `IU`; behaviours and orthogonals are taken
  in `OU`. The basis is `Ωᵒ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` in `OU_ℓ`.

Counting classes, the library's ray-injective execution, stable sites. A reconstruction (#58's
label 6), not ES2022 Def 6.1 or Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Obj

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples

/-! ## Classes with one substitution per star

`ProbeV0.singleClass_iff` asks for one variable per ray and one term per star. Here each star gets
its own substitution (`LinksSolvedByS`), which keeps the sharing of variables inside the star and
allows several variables. -/

section Classes

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **The links are solved by one substitution per star.** -/
def LinksSolvedByS (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (κ : Nat → Nat → Term σ) :
    Prop :=
  ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j), Dual B s.value s'.value →
    Term.subst (κ i) (Term.underlying s.value) = Term.subst (κ j) (Term.underlying s'.value)

theorem subst_scoped_fromTerm {V : Type} (θ : V → Nat → Term σ) (o v : V) (t : Term σ) :
    ScopedTerm.subst (fun w x => ScopedTerm.fromTerm o (θ w x)) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm o (Term.subst (θ v) t) := by
  induction t with
  | var y => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst _ (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm o (Term.subst (θ v) (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **Star-scoped solutions make every diagram correct**: each vertex takes its star's
substitution, all at one scope. -/
theorem diagramsCorrect_of_linksSolvedByS {κ : Nat → Nat → Term σ} (h : LinksSolvedByS Φ B κ) :
    Φ.DiagramsCorrect B := fun δ => by
  let δ' := presentedDiagramOver δ
  refine ⟨fun w x => ScopedTerm.fromTerm ⟨0, δ'.diagram.connected.1⟩
    (κ (δ'.diagram.presentation.map.vertex w) x), fun e => ?_⟩
  change ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.source e) _) =
    ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.target e) _)
  rw [subst_scoped_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w)),
    subst_scoped_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w))]
  congr 1
  rw [← δ'.diagram.presentation.map.preservesSource e,
    ← δ'.diagram.presentation.map.preservesTarget e]
  exact h _ _ (δ'.diagram.presentation.map.edge e).dual

theorem linksSolvedByS_eraseUnlinked {κ : Nat → Nat → Term σ} (h : LinksSolvedByS Φ B κ) :
    LinksSolvedByS (Φ.eraseUnlinked B) B κ := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i j s s' hd
  have h' := h (s.across hc.symm.shape) (s'.across hc.symm.shape)
    ((hc.dual_iff _ _ s s' rfl rfl).mpr hd)
  rw [RawConstellation.eraseUnlinked_value (s.across hc.symm.shape) s rfl,
    RawConstellation.eraseUnlinked_value (s'.across hc.symm.shape) s' rfl,
    RawConstellation.underlying_eraseIfUnlinked, RawConstellation.underlying_eraseIfUnlinked]
  exact h'

/-- **Classes are components** (`ProbeV0.classes_components`), with one substitution per star. -/
theorem classes_componentsS (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : LinksSolvedByS Φ B κ) (hacyc : DependencyAcyclic Φ B) :
    ∃ f : Φ.Occurrence → RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      (∀ d, ∃ o, f o = d) ∧ ∀ o o', f o = f o' ↔ Φ.LinkReach B o.val o'.val := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  have hp := hc.linkPattern
  let E := Φ.eraseUnlinked B
  have hNE : E.SupportBelow N := hN.eraseUnlinked
  have hup : E.UniquePartners B := hone.uniquePartners_eraseUnlinked
  have hcorr : E.DiagramsCorrect B :=
    diagramsCorrect_of_linksSolvedByS (linksSolvedByS_eraseUnlinked hκ)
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

/-- **One class exactly when one component**, with one substitution per star. -/
theorem singleClass_iffS (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : LinksSolvedByS Φ B κ) (hacyc : DependencyAcyclic Φ B) :
    Φ.SingleClass B ↔
      Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val := by
  obtain ⟨f, hsurj, hiff⟩ := classes_componentsS hN hone hκ hacyc
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨o, -⟩ := hsurj d
    exact ⟨⟨o⟩, fun o o' => (hiff o o').mp ((hd _).trans (hd _).symm)⟩
  · rintro ⟨⟨o⟩, h⟩
    exact ⟨f o, fun d => by
      obtain ⟨o', rfl⟩ := hsurj d
      exact (hiff o' o).mpr (h o' o)⟩

/-- **Finitely many classes when acyclic**, with one substitution per star. -/
theorem finiteClasses_of_acyclicS (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : LinksSolvedByS Φ B κ) (hacyc : DependencyAcyclic Φ B) :
    Φ.FiniteClasses B := by
  obtain ⟨f, hsurj, -⟩ := classes_componentsS hN hone hκ hacyc
  classical
  refine ⟨(List.range N).filterMap fun i => if hi : (Φ i).isSome then some (f ⟨i, hi⟩) else none,
    fun d => ?_⟩
  obtain ⟨o, rfl⟩ := hsurj d
  rw [List.mem_filterMap]
  exact ⟨o.val, List.mem_range.mpr (hN o.val o.property), by simp [o.property]⟩

/-- **One class gives no cycle**, with one substitution per star. -/
theorem acyclic_of_singleClassS (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    {κ : Nat → Nat → Term σ} (hκ : LinksSolvedByS Φ B κ) (h : Φ.SingleClass B) :
    DependencyAcyclic Φ B := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  let bij := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
  obtain ⟨d, hd⟩ := h
  have hE : (Φ.eraseUnlinked B).SingleClass B :=
    ⟨bij.forward d, fun d' => by rw [← bij.rightInv d', hd (bij.backward d')]⟩
  exact DependencyAcyclic.of_linkPattern hc.linkPattern
    ((Φ.eraseUnlinked B).dependencyAcyclic_of_singleClass_of_diagramsCorrect hN.eraseUnlinked
      hone.uniquePartners_eraseUnlinked
      (diagramsCorrect_of_linksSolvedByS (linksSolvedByS_eraseUnlinked hκ)) hE)

end Classes

/-! ## Acyclicity from a grading

A grading `ρ` of the stars such that every link changes the grade by one, and each star has at
most one linked position towards lower grades and at most one towards higher grades. With at most
one partner, a non-backtracking walk is then monotone, so it never closes. This covers the paths
used below, whatever the number of rays of each star. -/

section Grading

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

theorem dart_linked (t : DependencyDart Φ B) :
    Φ.LinkedRefs B (t.tail, t.tailPosition) (t.head, t.headPosition) := by
  obtain ⟨⟨src, tgt, l, r, hd⟩, rev⟩ := t
  cases rev
  · exact ⟨_, _, l.rayRef_eq, r.rayRef_eq, hd⟩
  · exact ⟨_, _, r.rayRef_eq, l.rayRef_eq, hd.symm⟩

theorem LinkedRefs.symm {a b : Nat × Nat} (h : Φ.LinkedRefs B a b) : Φ.LinkedRefs B b a :=
  let ⟨v, w, hv, hw, hd⟩ := h; ⟨w, v, hw, hv, hd.symm⟩

/-- **Graded acyclicity.** -/
theorem acyclic_of_grading (hone : Φ.AtMostOnePartner B) (ρ : Nat → Nat)
    (hstep : ∀ i p j q, Φ.LinkedRefs B (i, p) (j, q) → ρ j = ρ i + 1 ∨ ρ i = ρ j + 1)
    (hup : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') → Φ.LinkedRefs B (i, q) (k, q') →
      ρ i < ρ j → ρ i < ρ k → p = q)
    (hdown : ∀ i p q j p' k q', Φ.LinkedRefs B (i, p) (j, p') → Φ.LinkedRefs B (i, q) (k, q') →
      ρ j < ρ i → ρ k < ρ i → p = q) :
    DependencyAcyclic Φ B := by
  have huniq : ∀ a b c, Φ.LinkedRefs B a b → Φ.LinkedRefs B a c → b = c := fun a b c hb hc => by
    obtain ⟨v, w, hv, hw, hd⟩ := hb
    obtain ⟨v', w', hv', hw', hd'⟩ := hc
    rw [hv] at hv'
    cases hv'
    exact RawConstellation.atMostOnePartner_iff_refs.mp hone a b c v w w' hv hw hw' hd hd'
  have key : ∀ t l : DependencyDart Φ B, DependencyWalk t l →
      (ρ t.tail < ρ t.head → ρ t.tail < ρ l.head ∧ ρ l.tail < ρ l.head) ∧
      (ρ t.head < ρ t.tail → ρ l.head < ρ t.tail ∧ ρ l.head < ρ l.tail) := by
    intro t l w
    induction w with
    | single t => exact ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩
    | @cons t u l chain forward rest ih =>
        have lt := dart_linked t
        have lu := dart_linked u
        rw [chain] at lu
        have back : ∀ (hp : u.tailPosition = t.headPosition), False := fun hp => by
          rw [hp] at lu
          have e := huniq _ _ _ lu (LinkedRefs.symm lt)
          simp only [Prod.mk.injEq] at e
          exact forward ⟨chain, hp, e.1, e.2⟩
        have hs := hstep _ _ _ _ lu
        constructor
        · intro hup'
          have hu : ρ u.tail < ρ u.head := by
            rcases hs with h | h
            · rw [chain]; omega
            · exact absurd (hdown _ _ _ _ _ _ _ lu (LinkedRefs.symm lt) (by omega) hup') back
          have := (ih.1 hu)
          rw [chain] at hu this
          omega
        · intro hdn
          have hu : ρ u.head < ρ u.tail := by
            rcases hs with h | h
            · exact absurd (hup _ _ _ _ _ _ _ lu (LinkedRefs.symm lt) (by omega) hdn) back
            · rw [chain]; omega
          have := (ih.2 hu)
          rw [chain] at hu this
          omega
  intro t l w hcl
  rcases hstep _ _ _ _ (dart_linked t) with h | h
  · have := (key t l w).1 (by omega)
    rw [hcl] at this
    omega
  · have := (key t l w).2 (by omega)
    rw [hcl] at this
    omega

end Grading

/-! ## The objective instance-located universe -/

section Universe

/-- **An objective ray at `L`, or padding**: a selected ray `±ℓ(t)` with `L ℓ` and `t` plain (any
first-order structure, any variables, no colour), or a ray with no colour at all. -/
def ObjAt (L : StableSite → Prop) (x : Term signature) : Prop :=
  (∃ (b : Bool) (ℓ : StableSite) (t : Term signature), L ℓ ∧ PlainTerm t ∧ x = ray b ℓ t) ∨
    PlainTerm x

/-- **Every ray of `Φ` is objective at `L`, or padding.** -/
def OLocated (L : StableSite → Prop) (Φ : RawConstellation signature) : Prop :=
  ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → ObjAt L x

/-- **The objective universe `𝒰ᵒ_L`**: the linear base, every ray objective at `L` or padding. -/
def OU (L : StableSite → Prop) : PreBehaviour signature :=
  fun Φ => linearBase Φ ∧ OLocated L Φ

/-- **`O¹` in `𝒰ᵒ_L`**: the union is in `𝒰ᵒ_L`, with exactly one correct saturated class. -/
def OOneAt (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  OU L (X.disjointUnion Y) ∧ (X.disjointUnion Y).SingleClass selectStable

/-- **The negation in `𝒰ᵒ_L`.** -/
def oneg (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (OU L) (OOneAt L) A

theorem plain_not_selected {B : Bool → Nat → Prop} {x : Term signature} (h : PlainTerm x) :
    ¬ HasSelectedColour B x := by
  induction h with
  | var x => exact id
  | app f args _ ih => exact fun ⟨i, hi⟩ => ih i hi

theorem not_dual_plain_left {B : Bool → Nat → Prop} {x y : Term signature} (h : PlainTerm x) :
    ¬ Dual B x y := fun hd => plain_not_selected h hd.1

theorem not_dual_plain_right {B : Bool → Nat → Prop} {x y : Term signature} (h : PlainTerm y) :
    ¬ Dual B x y := fun hd => plain_not_selected h hd.2.1

theorem ray_inj {b b' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}
    (h : ray b ℓ t = ray b' ℓ' t') : b = b' ∧ ℓ = ℓ' ∧ t = t' := by
  unfold ray colouredBy at h
  injection h with hh ha
  injection hh with hb hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ hb
  exact ⟨rfl, rfl, congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩⟩

theorem ray_not_plain {b : Bool} {ℓ : StableSite} {t : Term signature} : ¬ PlainTerm (ray b ℓ t) :=
  fun h => by unfold ray colouredBy at h; cases h

/-- **Duality of objective rays**: opposite signs, one site, unifiable payloads. -/
theorem dual_obj {L L' : StableSite → Prop} {x y : Term signature} (hx : ObjAt L x)
    (hy : ObjAt L' y) (hd : Dual selectStable x y) :
    ∃ (c : Bool) (ℓ : StableSite) (t s : Term signature), L ℓ ∧ L' ℓ ∧ PlainTerm t ∧
      PlainTerm s ∧ x = ray c ℓ t ∧ y = ray (!c) ℓ s ∧ Unif t s := by
  rcases hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hx
  · rcases hy with ⟨b', ℓ', s, hℓ', hs, rfl⟩ | hy
    · obtain ⟨hb, rfl, hu⟩ := (dual_ray_iff ht hs).mp hd
      refine ⟨b, ℓ, t, s, hℓ, hℓ', ht, hs, rfl, ?_, hu⟩
      rw [hb, Bool.not_not]
    · exact absurd hd (not_dual_plain_right hy)
  · exact absurd hd (not_dual_plain_left hx)

theorem ObjAt.mono {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ) {x : Term signature}
    (h : ObjAt L x) : ObjAt L' x := by
  rcases h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | h
  · exact .inl ⟨b, ℓ, t, hL ℓ hℓ, ht, rfl⟩
  · exact .inr h

theorem ObjAt.rename {L : StableSite → Prop} (ρ : Nat → Nat) {x : Term signature}
    (h : ObjAt L x) : ObjAt L (Term.rename ρ x) := by
  rcases h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | h
  · exact .inl ⟨b, ℓ, Term.rename ρ t, hℓ, PlainTerm.rename ρ ht, rfl⟩
  · exact .inr (PlainTerm.rename ρ h)

theorem OLocated.mono {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ)
    {Φ : RawConstellation signature} (h : OLocated L Φ) : OLocated L' Φ :=
  fun k p x hx => (h k p x hx).mono hL

theorem OLocated.of_presentationEquiv {L : StableSite → Prop} {Φ Φ' : RawConstellation signature}
    (e : Φ.PresentationEquiv Φ') (h : OLocated L Φ) : OLocated L Φ' := by
  intro k p x hx
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  have hv := e.symm.ray_value r
  have h1 := h _ _ _ (e.symm.ray r).rayRef_eq
  rw [hv] at h1
  have h2 := h1.rename (e.symm.star r.occurrence).permutation.backward
  rwa [Term.rename_backward_forward] at h2

theorem OU.of_equiv {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ)
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') (h : OU L Φ) : OU L' Φ' :=
  ⟨((baseUniverse_linearConstellations selectStable).congr e).mp h.1,
    (h.2.of_presentationEquiv e).mono hL⟩

theorem OOneAt.of_equiv {L L' : StableSite → Prop} {X Y X' Y' : RawConstellation signature}
    (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y')) (hL : ∀ ℓ, L ℓ → L' ℓ)
    (h : OOneAt L X Y) : OOneAt L' X' Y' :=
  ⟨h.1.of_equiv hL e, RawConstellation.SingleClass.of_presentationEquiv e h.2⟩

theorem OOneAt.symm {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : OOneAt L X Y) : OOneAt L Y X :=
  h.of_equiv (RawConstellation.disjointUnion_comm X Y) fun _ h => h

/-- **`𝒰ᵒ` is a restriction of the previous probes' `𝒰ⁱ`.** -/
theorem OU.iu {L : StableSite → Prop} {Φ : RawConstellation signature} (h : OU L Φ) : IU L Φ :=
  ⟨h.1, instanceLocatedAt_iff_refs.mpr fun a x hx hs => by
    rcases h.2 a.1 a.2 x hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · exact ⟨ℓ, hℓ, ray_instanceAt b ℓ ht⟩
    · exact absurd hs (plain_not_selected hp)⟩

/-- **Its members are objective** in the library's sense (`ObjectiveRay`, thesis §48.7). -/
theorem OU.objective {L : StableSite → Prop} {Φ : RawConstellation signature} (h : OU L Φ) :
    Φ.Objective := fun r => by
  rcases h.2 _ _ _ r.rayRef_eq with ⟨b, ℓ, t, -, ht, he⟩ | hp
  · exact .inr ⟨b, ℓ.colour, ℓ.colour_colourable, fun _ => t, he, fun _ => ht⟩
  · exact .inl hp

/-- **The ghost is excluded**: `ℓ°(+ℓ(l·X))` has a plain head and a colour inside. -/
theorem ghost_not_OU (L : StableSite → Prop) (ℓ : StableSite) : ¬ OU L (ghost ℓ) := fun h => by
  rcases h.2 0 0 (pray true ℓ gL) rfl with ⟨b, ℓ', t, -, -, he⟩ | hp
  · unfold pray ray colouredBy at he
    injection he with hh
    injection hh
  · unfold pray at hp
    cases hp with
    | app f args hargs => exact ray_not_plain (hargs ⟨0, arity_site ℓ⟩)

/-- **With no link: classes are stars.** -/
theorem noLinks_facts {Φ : RawConstellation signature} {N : Nat} (hN : Φ.SupportBelow N)
    (hnd : ∀ (a b : Nat × Nat) (x y : Term signature), Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y) :
    linearBase Φ ∧ (Φ.SingleClass selectStable ↔
      Nonempty Φ.Occurrence ∧ ∀ o o' : Φ.Occurrence, o.val = o'.val) := by
  have hnd' : ∀ {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value := fun r s =>
    hnd (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq
  have hone : Φ.AtMostOnePartner selectStable := fun r s _ hd _ => absurd hd (hnd' r s)
  have hκ : LinksSolvedByS Φ selectStable (fun _ => Term.var) :=
    fun r s hd => absurd hd (hnd' r s)
  have hac : DependencyAcyclic Φ selectStable := fun d _ _ _ => by
    obtain ⟨x, y, hx, hy, hd⟩ := d.linkedRefs
    exact hnd _ _ _ _ hx hy hd
  refine ⟨⟨⟨N, hN⟩, hone, finiteClasses_of_acyclicS hN hone hκ hac⟩, ?_⟩
  rw [singleClass_iffS hN hone hκ hac]
  have hr : ∀ {o o' : Nat}, Φ.LinkReach selectStable o o' → o = o' := fun h => by
    induction h with
    | refl => rfl
    | tail _ hl _ => obtain ⟨r, s, hd⟩ := hl; exact absurd hd (hnd' r s)
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, fun o o' => hr (h o o')⟩,
    fun ⟨hne, h⟩ => ⟨hne, fun o o' => by rw [h o o']; exact .refl⟩⟩

end Universe

/-! ## Tests and members are one star with one special ray

`Side X ℓ c t r`: every star of `X` is at `r.1`; if present, it has the ray `c ℓ(t)` at `r`, the
only ray of sign `c`; no ray of the other sign unifies with it. Rays are objective at `ℓ` or
padding. With no star, the conditions are vacuous. -/

section Sides

/-- `[±ℓ(t)]`. `posS` and `negS` are `one true` and `one false`. -/
abbrev one (c : Bool) (ℓ : StableSite) (t : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (ray c ℓ t)]

structure Side (X : RawConstellation signature) (ℓ : StableSite) (c : Bool) (t : Term signature)
    (r : Nat × Nat) : Prop where
  plain : PlainTerm t
  loc : OLocated (· = ℓ) X
  occ : ∀ k, (X k).isSome → k = r.1
  special : (X r.1).isSome → X.rayRef r.1 r.2 = some (ray c ℓ t)
  uniq : ∀ k p t', X.rayRef k p = some (ray c ℓ t') → (k, p) = r
  free : ∀ k p s, X.rayRef k p = some (ray (!c) ℓ s) → ¬ Unif t s

theorem occ_of_rayRef {Φ : RawConstellation signature} {k p : Nat} {x : Term signature}
    (h : Φ.rayRef k p = some x) : (Φ k).isSome := by
  obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef h
  rw [r.found]; rfl

theorem oneU_ref {c : Bool} {ℓ : StableSite} {s : Term signature} {Φ : RawConstellation signature}
    {n p : Nat} {x : Term signature} (h : ((one c ℓ s).disjointUnion Φ).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = ray c ℓ s) ∨ (n % 2 = 1 ∧ Φ.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · simp only [hn, ↓reduceIte] at h
    exact .inr ⟨by omega, h⟩

theorem oneU_ref0 {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} :
    ((one c ℓ s).disjointUnion Φ).rayRef 0 0 = some (ray c ℓ s) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem oneU_refOdd {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} (k p : Nat) :
    ((one c ℓ s).disjointUnion Φ).rayRef (2 * k + 1) p = Φ.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem oneU_occ {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} {n : Nat} (h : (((one c ℓ s).disjointUnion Φ) n).isSome) :
    n = 0 ∨ (n % 2 = 1 ∧ (Φ (n / 2)).isSome) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp at this
    omega
  · simp only [hn, ↓reduceIte] at h
    exact .inr ⟨by omega, h⟩

theorem oneU_occOdd {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} {k : Nat} (h : (Φ k).isSome) :
    (((one c ℓ s).disjointUnion Φ) (2 * k + 1)).isSome := by
  unfold RawConstellation.disjointUnion
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  exact h

theorem oneU_loc {c : Bool} {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s)
    {Φ : RawConstellation signature} (h : OLocated (· = ℓ) Φ) :
    OLocated (· = ℓ) ((one c ℓ s).disjointUnion Φ) := fun n p x hx => by
  rcases oneU_ref hx with ⟨-, -, rfl⟩ | ⟨-, hx⟩
  · exact .inl ⟨c, ℓ, s, rfl, hs, rfl⟩
  · exact h _ _ _ hx

theorem bool_ne_not (c : Bool) : c ≠ !c := by cases c <;> decide

theorem not_eq_of_ne {c c' : Bool} (h : c' ≠ c) : (!c') = c := by
  cases c <;> cases c' <;> first | rfl | exact absurd rfl h

theorem eq_not_of_ne {c c' : Bool} (h : c' ≠ c) : c' = !c := by
  cases c <;> cases c' <;> first | rfl | exact absurd rfl h

/-- **The shape of `Φ` from its orthogonality to `[∓ℓ(X)]`.** If `[∓ℓ(X)] ⊎ Φ` has at most one
partner per ray and one class, and `Φ` is objective at `ℓ`, then `Φ` has no star, or one star with
exactly one ray of sign `c` (linked to `∓ℓ(X)`), and no ray of the other sign linked to it. -/
theorem side_of_orth {c : Bool} {ℓ : StableSite} {Φ : RawConstellation signature} {N : Nat}
    (hloc : OLocated (· = ℓ) Φ)
    (hN : ((one (!c) ℓ X).disjointUnion Φ).SupportBelow N)
    (hone : ((one (!c) ℓ X).disjointUnion Φ).AtMostOnePartner selectStable)
    (hsc : ((one (!c) ℓ X).disjointUnion Φ).SingleClass selectStable) :
    ∃ t r, Side Φ ℓ c t r := by
  let P := (one (!c) ℓ X).disjointUnion Φ
  have hPloc : OLocated (· = ℓ) P := oneU_loc plainTerm_X hloc
  have hone' := RawConstellation.atMostOnePartner_iff_refs.mp hone
  by_cases hex : ∃ k p t, Φ.rayRef k p = some (ray c ℓ t)
  · obtain ⟨k, p, t, hk⟩ := hex
    have ht : PlainTerm t := by
      rcases hloc _ _ _ hk with ⟨b, ℓ', t', -, ht', he⟩ | hp
      · rw [(ray_inj he).2.2]; exact ht'
      · exact absurd hp ray_not_plain
    have hspec : P.rayRef (2 * k + 1) p = some (ray c ℓ t) := by rw [oneU_refOdd]; exact hk
    have dgs : ∀ {t'}, PlainTerm t' → Dual selectStable (ray (!c) ℓ X) (ray c ℓ t') := fun h' =>
      (dual_ray_iff plainTerm_X h').mpr ⟨rfl, rfl, unif_X _⟩
    -- the rays of sign `c` in `P`
    have uniqP : ∀ (a : Nat × Nat) t', P.rayRef a.1 a.2 = some (ray c ℓ t') → PlainTerm t' →
        a = (2 * k + 1, p) := by
      intro a t' ha ht'
      rcases oneU_ref ha with ⟨-, -, he⟩ | ⟨-, -⟩
      · exact absurd (ray_inj he).1 (bool_ne_not c)
      · exact (hone' (0, 0) _ a _ _ _ oneU_ref0 hspec ha (dgs ht) (dgs ht')).symm
    have partnerP : ∀ (b : Nat × Nat) y, P.rayRef b.1 b.2 = some y →
        Dual selectStable (ray c ℓ t) y → b = (0, 0) := fun b y hb hd =>
      (hone' (2 * k + 1, p) _ _ _ _ _ hspec hb oneU_ref0 hd (dgs ht).symm)
    have linksP : ∀ a b, P.LinkedRefs selectStable a b →
        (a = (2 * k + 1, p) ∧ b = (0, 0)) ∨ (a = (0, 0) ∧ b = (2 * k + 1, p)) := by
      rintro a b ⟨x, y, hx, hy, hd⟩
      obtain ⟨c', ℓ', t1, t2, hℓ', -, ht1, ht2, rfl, rfl, -⟩ :=
        dual_obj (hPloc _ _ _ hx) (hPloc _ _ _ hy) hd
      subst ℓ'
      by_cases hc : c' = c
      · subst hc
        have ha := uniqP a t1 hx ht1
        subst ha
        rw [hspec] at hx
        obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj hx)
        exact .inl ⟨rfl, partnerP b _ hy hd⟩
      · rw [not_eq_of_ne hc] at hy hd
        have hb := uniqP b t2 hy ht2
        subst hb
        rw [hspec] at hy
        obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj hy)
        exact .inr ⟨partnerP a _ hx hd.symm, rfl⟩
    -- one substitution per star solves the links
    have hκ : LinksSolvedByS P selectStable (fun n => if n = 0 then fun _ => t else Term.var) := by
      intro i j s' s'' hd
      have hv : ∀ {i : Nat} (q : IndexedRay P i), (i, q.index.val) = (2 * k + 1, p) →
          q.value = ray c ℓ t := fun q hq => by
        have := q.rayRef_eq
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, hp⟩ := hq
        rw [hp, hspec] at this
        exact (Option.some.inj this).symm
      have hg : ∀ {i : Nat} (q : IndexedRay P i), (i, q.index.val) = (0, 0) →
          q.value = ray (!c) ℓ X := fun q hq => by
        have := q.rayRef_eq
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, hp⟩ := hq
        rw [hp, oneU_ref0] at this
        exact (Option.some.inj this).symm
      rcases linksP (i, s'.index.val) (j, s''.index.val)
          ⟨_, _, s'.rayRef_eq, s''.rayRef_eq, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hv s' h1, hg s'' h2]
        simp only [Prod.mk.injEq] at h1 h2
        rw [h1.1, h2.1, subst_underlying_ray _ _ _ ht, subst_underlying_ray _ _ _ plainTerm_X]
        simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, subst_var_self]
        rfl
      · rw [hg s' h1, hv s'' h2]
        simp only [Prod.mk.injEq] at h1 h2
        rw [h1.1, h2.1, subst_underlying_ray _ _ _ ht, subst_underlying_ray _ _ _ plainTerm_X]
        simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, subst_var_self]
        rfl
    have hac := acyclic_of_singleClassS hN hone hκ hsc
    have hreach := ((singleClass_iffS hN hone hκ hac).mp hsc).2
    have closed : ∀ {n}, P.LinkReach selectStable 0 n → n = 0 ∨ n = 2 * k + 1 := fun h => by
      induction h with
      | refl => exact .inl rfl
      | tail _ hl ih =>
          obtain ⟨r, q, hd⟩ := hl
          rcases linksP (_, r.index.val) (_, q.index.val) ⟨_, _, r.rayRef_eq, q.rayRef_eq, hd⟩
            with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [Prod.mk.injEq] at h2; exact .inl h2.1
          · simp only [Prod.mk.injEq] at h2; exact .inr h2.1
    refine ⟨t, (k, p), ⟨ht, hloc, fun k' hk' => ?_, fun _ => hk, fun k' p' t' h' => ?_,
      fun k' p' s hs hu => ?_⟩⟩
    · have := closed (hreach ⟨0, rfl⟩ ⟨2 * k' + 1, oneU_occOdd hk'⟩)
      simp only at this
      show k' = k
      omega
    · have hp' : PlainTerm t' := by
        rcases hloc _ _ _ h' with ⟨b, ℓ', t'', -, ht', he⟩ | hp
        · rw [(ray_inj he).2.2]; exact ht'
        · exact absurd hp ray_not_plain
      have := uniqP (2 * k' + 1, p') t' (by rw [oneU_refOdd]; exact h') hp'
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (by omega) this.2
    · have hps : PlainTerm s := by
        rcases hloc _ _ _ hs with ⟨b, ℓ', s', -, hs', he⟩ | hp
        · rw [(ray_inj he).2.2]; exact hs'
        · exact absurd hp ray_not_plain
      have hd : Dual selectStable (ray c ℓ t) (ray (!c) ℓ s) :=
        (dual_ray_iff ht hps).mpr ⟨by simp, rfl, hu⟩
      have := partnerP (2 * k' + 1, p') _ (by rw [oneU_refOdd]; exact hs) hd
      simp only [Prod.mk.injEq] at this
      omega
  · -- no ray of sign `c`: no link, so `Φ` has no star
    have hnd : ∀ (a b : Nat × Nat) (x y : Term signature), P.rayRef a.1 a.2 = some x →
        P.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y := by
      intro a b x y hx hy hd
      obtain ⟨c', ℓ', t1, t2, hℓ', -, -, -, rfl, rfl, -⟩ :=
        dual_obj (hPloc _ _ _ hx) (hPloc _ _ _ hy) hd
      subst ℓ'
      have nc : ∀ (a : Nat × Nat) t', P.rayRef a.1 a.2 = some (ray c ℓ t') → False := by
        intro a t' ha
        rcases oneU_ref ha with ⟨-, -, he⟩ | ⟨-, ha⟩
        · exact bool_ne_not c (ray_inj he).1
        · exact hex ⟨_, _, _, ha⟩
      by_cases hc : c' = c
      · subst hc; exact nc a t1 hx
      · rw [not_eq_of_ne hc] at hy
        exact nc b t2 hy
    have hocc := ((noLinks_facts hN hnd).2.mp hsc).2
    have none : ∀ k, (Φ k).isSome → False := fun k hk => by
      have := hocc ⟨0, rfl⟩ ⟨2 * k + 1, oneU_occOdd hk⟩
      simp at this
    refine ⟨X, (0, 0), ⟨plainTerm_X, hloc, fun k hk => (none k hk).elim,
      fun h => (none 0 h).elim, fun k p t' h => (none k (occ_of_rayRef h)).elim,
      fun k p s h => (none k (occ_of_rayRef h)).elim⟩⟩

/-- **The special ray unifies with every payload of the opposite sign that `Φ` passes.** -/
theorem unif_of_orth {c : Bool} {ℓ : StableSite} {Φ : RawConstellation signature} {t s : Term signature}
    {r : Nat × Nat} {N : Nat} (hS : Side Φ ℓ c t r) (hr : (Φ r.1).isSome) (hs : PlainTerm s)
    (hN : ((one (!c) ℓ s).disjointUnion Φ).SupportBelow N)
    (hsc : ((one (!c) ℓ s).disjointUnion Φ).SingleClass selectStable) : Unif s t := by
  refine Classical.byContradiction fun hu => ?_
  let P := (one (!c) ℓ s).disjointUnion Φ
  have hPloc : OLocated (· = ℓ) P := oneU_loc hs hS.loc
  have hnd : ∀ (a b : Nat × Nat) (x y : Term signature), P.rayRef a.1 a.2 = some x →
      P.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y := by
    intro a b x y hx hy hd
    obtain ⟨c', ℓ', t1, t2, hℓ', -, -, -, rfl, rfl, h12⟩ :=
      dual_obj (hPloc _ _ _ hx) (hPloc _ _ _ hy) hd
    subst ℓ'
    -- the ray of sign `c` is the special one, the other is `[∓ℓ(s)]` or a ray of `Φ`
    have key : ∀ (a b : Nat × Nat) t1 t2, P.rayRef a.1 a.2 = some (ray c ℓ t1) →
        P.rayRef b.1 b.2 = some (ray (!c) ℓ t2) → Unif t1 t2 → False := by
      intro a b t1 t2 ha hb h
      rcases oneU_ref ha with ⟨-, -, he⟩ | ⟨-, ha⟩
      · exact bool_ne_not c (ray_inj he).1
      have hq := hS.uniq _ _ _ ha
      have ht1 : t1 = t := by
        subst hq
        have e := hS.special hr
        simp only at e
        rw [e] at ha
        exact (ray_inj (Option.some.inj ha)).2.2.symm
      subst ht1
      rcases oneU_ref hb with ⟨-, -, he⟩ | ⟨-, hb⟩
      · rw [(ray_inj he).2.2] at h; exact hu h.symm
      · exact hS.free _ _ _ hb h
    by_cases hc : c' = c
    · subst hc; exact key a b t1 t2 hx hy h12
    · rw [not_eq_of_ne hc] at hy
      rw [eq_not_of_ne hc] at hx
      exact key b a t2 t1 hy hx h12.symm
  have hocc := ((noLinks_facts hN hnd).2.mp hsc).2
  have := hocc ⟨0, rfl⟩ ⟨2 * r.1 + 1, oneU_occOdd hr⟩
  simp at this

end Sides

/-! ## The gluing theorem

`G = A ⊎ (M ⊎ B)`, where `M = [c₁ℓ₁(w₁), c₂ℓ₂(w₂)]` is one two-ray star at two distinct sites, `A`
a side at `ℓ₁` whose special ray has the sign opposite to `M`'s first ray, `B` a side at `ℓ₂`
likewise for `M`'s second ray. Then (1) each end of `M` has at most one partner, (2) no link
joins `A` to `B` or `A`, `B` internally, (3) the two link equations have a joint solution by one
substitution per star (given one), so (4) `G` is one class. -/

section Glue

variable {c₁ c₂ : Bool} {ℓ₁ ℓ₂ : StableSite} {w₁ w₂ ta tb : Term signature}
  {A B : RawConstellation signature} {ra rb : Nat × Nat}

/-- The middle star. -/
abbrev mid (c₁ : Bool) (ℓ₁ : StableSite) (w₁ : Term signature) (c₂ : Bool) (ℓ₂ : StableSite)
    (w₂ : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (ray c₁ ℓ₁ w₁) (ray c₂ ℓ₂ w₂)]

abbrev glue (A M B : RawConstellation signature) : RawConstellation signature :=
  A.disjointUnion (M.disjointUnion B)

theorem glue_ref {M : RawConstellation signature} {n p : Nat} {x : Term signature}
    (h : (glue A M B).rayRef n p = some x) :
    (n % 2 = 0 ∧ A.rayRef (n / 2) p = some x) ∨ (n % 4 = 1 ∧ M.rayRef (n / 4) p = some x) ∨
      (n % 4 = 3 ∧ B.rayRef (n / 4) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)

theorem glue_refA {M : RawConstellation signature} (k p : Nat) :
    (glue A M B).rayRef (2 * k) p = A.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]

theorem glue_refB {M : RawConstellation signature} (k p : Nat) :
    (glue A M B).rayRef (4 * k + 3) p = B.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (4 * k + 3) % 2 = 1 by omega, show (4 * k + 3) / 2 = 2 * k + 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]

theorem mid_ref {n p : Nat} {x : Term signature} (h : (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).rayRef n p = some x) :
    n = 0 ∧ ((p = 0 ∧ x = ray c₁ ℓ₁ w₁) ∨ (p = 1 ∧ x = ray c₂ ℓ₂ w₂)) := by
  obtain ⟨rfl, hp, rfl⟩ := rayRef_single h
  have : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

theorem glue_ref1 (p : Nat) :
    (glue A (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).rayRef 1 p = (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).rayRef 0 p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (1 : Nat) % 2 = 1 by omega, show (1 : Nat) / 2 = 0 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte]
  rw [RawConstellation.rayRef_disjointUnion]
  rfl

theorem glue_occ {M : RawConstellation signature} {n : Nat} (h : ((glue A M B) n).isSome) :
    (n % 2 = 0 ∧ (A (n / 2)).isSome) ∨ (n % 4 = 1 ∧ (M (n / 4)).isSome) ∨
      (n % 4 = 3 ∧ (B (n / 4)).isSome) := by
  change ((A.disjointUnion (M.disjointUnion B)) n).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h
    by_cases hm : n / 2 % 2 = 0
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)
    · simp only [hm, ↓reduceIte] at h
      exact .inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)

theorem val_of {P : RawConstellation signature} {i : Nat} (q : IndexedRay P i) {a : Nat × Nat}
    {x : Term signature} (hq : (i, q.index.val) = a) (ha : P.rayRef a.1 a.2 = some x) :
    q.value = x := by
  subst hq
  exact Option.some.inj (q.rayRef_eq.symm.trans ha)

theorem side_plain {X : RawConstellation signature} {ℓ : StableSite} {c b : Bool}
    {t s : Term signature} {r : Nat × Nat} (hS : Side X ℓ c t r) {k p : Nat}
    {ℓ' : StableSite} (h : X.rayRef k p = some (ray b ℓ' s)) : PlainTerm s ∧ ℓ' = ℓ := by
  rcases hS.loc _ _ _ h with ⟨b', ℓ'', s', hℓ, hs', he⟩ | hp
  · obtain ⟨-, rfl, rfl⟩ := ray_inj he; exact ⟨hs', hℓ⟩
  · exact absurd hp ray_not_plain

/-- **No link inside a side.** -/
theorem side_internal {X : RawConstellation signature} {ℓ : StableSite} {b : Bool}
    {t : Term signature} {r : Nat × Nat} (hS : Side X ℓ b t r) {k p k' p' : Nat}
    {x y : Term signature} (hx : X.rayRef k p = some x) (hy : X.rayRef k' p' = some y) :
    ¬ Dual selectStable x y := fun hd => by
  obtain ⟨c', ℓ'', t1, t2, -, -, -, -, rfl, rfl, hu⟩ :=
    dual_obj (hS.loc _ _ _ hx) (hS.loc _ _ _ hy) hd
  obtain ⟨-, rfl⟩ := side_plain hS hx
  have spec : ∀ {k p t'}, X.rayRef k p = some (ray b ℓ'' t') → t' = t := fun {k p t'} h => by
    have hq := hS.uniq _ _ _ h
    have e := hS.special (by rw [← hq]; exact occ_of_rayRef h)
    rw [← hq] at e
    rw [e] at h
    exact (ray_inj (Option.some.inj h)).2.2.symm
  by_cases hc : c' = b
  · subst hc
    rw [spec hx] at hu
    exact hS.free _ _ _ hy hu
  · rw [not_eq_of_ne hc] at hy
    rw [spec hy] at hu
    rw [eq_not_of_ne hc] at hx
    exact hS.free _ _ _ hx hu.symm

/-- **A link between a side's ray and a ray `cℓ'(s)`** of the opposite sign to the special
ray: the side's ray is the special one, and the sites agree. -/
theorem side_mid {X : RawConstellation signature} {ℓ ℓ' : StableSite} {c : Bool}
    {t s : Term signature} {r : Nat × Nat} (hS : Side X ℓ (!c) t r) (hs : PlainTerm s)
    {k p : Nat} {x : Term signature} (hx : X.rayRef k p = some x)
    (hd : Dual selectStable x (ray c ℓ' s)) : (k, p) = r ∧ x = ray (!c) ℓ t ∧ ℓ' = ℓ := by
  rcases hS.loc _ _ _ hx with ⟨b, ℓ'', t1, rfl, ht1, rfl⟩ | hp
  · obtain ⟨hb, rfl, -⟩ := (dual_ray_iff ht1 hs).mp hd
    subst hb
    have hq := hS.uniq _ _ _ hx
    have e := hS.special (by rw [← hq]; exact occ_of_rayRef hx)
    rw [← hq] at e
    rw [e] at hx
    exact ⟨hq, (Option.some.inj hx).symm, rfl⟩
  · exact absurd hd (not_dual_plain_left hp)

theorem side_site {X : RawConstellation signature} {ℓ ℓ' : StableSite} {b c' : Bool}
    {t s : Term signature} {r : Nat × Nat} (hS : Side X ℓ b t r) (hs : PlainTerm s)
    {k p : Nat} {x : Term signature} (hx : X.rayRef k p = some x)
    (hd : Dual selectStable x (ray c' ℓ' s)) : ℓ' = ℓ := by
  rcases hS.loc _ _ _ hx with ⟨b, ℓ'', t1, rfl, ht1, rfl⟩ | hp
  · exact ((dual_ray_iff ht1 hs).mp hd).2.1.symm
  · exact absurd hd (not_dual_plain_left hp)

theorem cross_site {X Y : RawConstellation signature} {ℓ ℓ' : StableSite} {b b' : Bool}
    {t t' : Term signature} {r r' : Nat × Nat} (hX : Side X ℓ b t r) (hY : Side Y ℓ' b' t' r')
    {k p k' p' : Nat} {x y : Term signature} (hx : X.rayRef k p = some x)
    (hy : Y.rayRef k' p' = some y) (hd : Dual selectStable x y) : ℓ = ℓ' := by
  obtain ⟨-, ℓ'', -, -, h1, h2, -⟩ := dual_obj (hX.loc _ _ _ hx) (hY.loc _ _ _ hy) hd
  exact h1.symm.trans h2

theorem pair_of {n p a b : Nat} (h : (n / 2, p) = (a, b)) (hn : n % 2 = 0) : (n, p) = (2 * a, b) := by
  simp only [Prod.mk.injEq] at h ⊢; omega

theorem pair_of4 {n p a b : Nat} (h : (n / 4, p) = (a, b)) (hn : n % 4 = 3) :
    (n, p) = (4 * a + 3, b) := by
  simp only [Prod.mk.injEq] at h ⊢; omega

theorem mid_dual {c₁ c₂ : Bool} {ℓ₁ ℓ₂ : StableSite} {w₁ w₂ : Term signature} (hℓ : ℓ₁ ≠ ℓ₂)
    (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂) {x y : Term signature}
    (hx : x = ray c₁ ℓ₁ w₁ ∨ x = ray c₂ ℓ₂ w₂) (hy : y = ray c₁ ℓ₁ w₁ ∨ y = ray c₂ ℓ₂ w₂) :
    ¬ Dual selectStable x y := fun hd => by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact bool_ne_not _ ((dual_ray_iff hw₁ hw₁).mp hd).1
  · exact hℓ ((dual_ray_iff hw₁ hw₂).mp hd).2.1
  · exact hℓ ((dual_ray_iff hw₂ hw₁).mp hd).2.1.symm
  · exact bool_ne_not _ ((dual_ray_iff hw₂ hw₂).mp hd).1

/-- **The links of the glued constellation**: the special ray of `A` with the middle star's first
ray, and the middle star's second ray with the special ray of `B`. -/
theorem glue_links (hA : Side A ℓ₁ (!c₁) ta ra) (hB : Side B ℓ₂ (!c₂) tb rb) (hℓ : ℓ₁ ≠ ℓ₂)
    (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂) (a b : Nat × Nat)
    (h : (glue A (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).LinkedRefs selectStable a b) :
    (a = (2 * ra.1, ra.2) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (2 * ra.1, ra.2)) ∨
      (a = (4 * rb.1 + 3, rb.2) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (4 * rb.1 + 3, rb.2)) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  have midv : ∀ {n p z}, n % 4 = 1 → (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).rayRef (n / 4) p = some z →
      (n = 1 ∧ p = 0 ∧ z = ray c₁ ℓ₁ w₁) ∨ (n = 1 ∧ p = 1 ∧ z = ray c₂ ℓ₂ w₂) := by
    intro n p z hn hz
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref hz
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr ⟨by omega, rfl, rfl⟩
  rcases glue_ref hx with ⟨ha, hx⟩ | ⟨ha, hx⟩ | ⟨ha, hx⟩ <;>
    rcases glue_ref hy with ⟨hb, hy⟩ | ⟨hb, hy⟩ | ⟨hb, hy⟩
  · exact absurd hd (side_internal hA hx hy)
  · rcases midv hb hy with ⟨hb1, hb2, rfl⟩ | ⟨hb1, hb2, rfl⟩
    · obtain ⟨hq, -, -⟩ := side_mid hA hw₁ hx hd
      exact .inl ⟨pair_of hq ha, Prod.ext hb1 hb2⟩
    · exact absurd (side_site hA hw₂ hx hd) hℓ.symm
  · exact absurd (cross_site hA hB hx hy hd) hℓ
  · rcases midv ha hx with ⟨ha1, ha2, rfl⟩ | ⟨ha1, ha2, rfl⟩
    · obtain ⟨hq, -, -⟩ := side_mid hA hw₁ hy hd.symm
      exact .inr (.inl ⟨Prod.ext ha1 ha2, pair_of hq hb⟩)
    · exact absurd (side_site hA hw₂ hy hd.symm) hℓ.symm
  · rcases midv ha hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases midv hb hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact absurd hd (mid_dual (c₁ := c₁) (c₂ := c₂) hℓ hw₁ hw₂
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl))
  · rcases midv ha hx with ⟨ha1, ha2, rfl⟩ | ⟨ha1, ha2, rfl⟩
    · exact absurd (side_site hB hw₁ hy hd.symm) hℓ
    · obtain ⟨hq, -, -⟩ := side_mid hB hw₂ hy hd.symm
      exact .inr (.inr (.inr ⟨Prod.ext ha1 ha2, pair_of4 hq hb⟩))
  · exact absurd (cross_site hB hA hx hy hd) hℓ.symm
  · rcases midv hb hy with ⟨hb1, hb2, rfl⟩ | ⟨hb1, hb2, rfl⟩
    · exact absurd (side_site hB hw₁ hx hd) hℓ
    · obtain ⟨hq, -, -⟩ := side_mid hB hw₂ hx hd
      exact .inr (.inr (.inl ⟨pair_of4 hq ha, Prod.ext hb1 hb2⟩))
  · exact absurd hd (side_internal hB hx hy)

/-- **The gluing theorem.** `A ⊎ (M ⊎ B)` is in `𝒰ᵒ` at `{ℓ₁, ℓ₂}` and has exactly one correct
saturated class, when `A` and `B` are sides with special rays of the signs opposite to `M`'s
rays there, `B` has its star, and one substitution per star solves the two link equations
(`α` on `A`'s star, `μ` on `M`, `β` on `B`'s). `A` may have no star. -/
theorem glue_oneClass (hA : Side A ℓ₁ (!c₁) ta ra) (hB : Side B ℓ₂ (!c₂) tb rb)
    (hBne : (B rb.1).isSome) (hℓ : ℓ₁ ≠ ℓ₂) (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂)
    {NA NB : Nat} (hNA : A.SupportBelow NA) (hNB : B.SupportBelow NB)
    {α μ β : Nat → Term signature}
    (hj : Term.subst α ta = Term.subst μ w₁ ∧ Term.subst μ w₂ = Term.subst β tb) :
    OU (fun ℓ => ℓ = ℓ₁ ∨ ℓ = ℓ₂) (glue A (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B) ∧
      (glue A (mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).SingleClass selectStable := by
  let M := mid c₁ ℓ₁ w₁ c₂ ℓ₂ w₂
  let G := glue A M B
  have links := glue_links hA hB hℓ hw₁ hw₂
  have hNM : M.SupportBelow 1 := fun i hi => by
    have := RawConstellation.ofList_isSome_iff.mp hi; simp at this; omega
  have hN : G.SupportBelow _ := hNA.disjointUnion (hNM.disjointUnion hNB)
  have hone : G.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
      rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links a c ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
          ⟨h1', h2'⟩ <;>
        rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega
  -- the values at the four linked references
  have v10 : G.rayRef 1 0 = some (ray c₁ ℓ₁ w₁) := by rw [glue_ref1]; rfl
  have v11 : G.rayRef 1 1 = some (ray c₂ ℓ₂ w₂) := by rw [glue_ref1]; rfl
  have vA : (A ra.1).isSome → G.rayRef (2 * ra.1) ra.2 = some (ray (!c₁) ℓ₁ ta) := fun h => by
    rw [glue_refA]; exact hA.special h
  have vB : G.rayRef (4 * rb.1 + 3) rb.2 = some (ray (!c₂) ℓ₂ tb) := by
    rw [glue_refB]; exact hB.special hBne
  have valA : ∀ {i} (q : IndexedRay G i), (i, q.index.val) = (2 * ra.1, ra.2) →
      q.value = ray (!c₁) ℓ₁ ta := fun q h => by
    have hq := q.rayRef_eq
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    rw [hp, glue_refA] at hq
    rw [hA.special (occ_of_rayRef hq)] at hq
    exact (Option.some.inj hq).symm
  have hκ : LinksSolvedByS G selectStable
      (fun n => if n = 1 then μ else if n % 2 = 0 then α else β) := by
    intro i j s' s'' hd
    have e1 : Term.subst α (Term.underlying (ray (!c₁) ℓ₁ ta)) =
        Term.subst μ (Term.underlying (ray c₁ ℓ₁ w₁)) := by
      rw [subst_underlying_ray _ _ _ hA.plain, subst_underlying_ray _ _ _ hw₁, hj.1]
    have e2 : Term.subst μ (Term.underlying (ray c₂ ℓ₂ w₂)) =
        Term.subst β (Term.underlying (ray (!c₂) ℓ₂ tb)) := by
      rw [subst_underlying_ray _ _ _ hB.plain, subst_underlying_ray _ _ _ hw₂, hj.2]
    have kA : (if 2 * ra.1 = 1 then μ else if 2 * ra.1 % 2 = 0 then α else β) = α := by
      simp only [show 2 * ra.1 ≠ 1 by omega, show 2 * ra.1 % 2 = 0 by omega, ↓reduceIte]
    have kB : (if 4 * rb.1 + 3 = 1 then μ else if (4 * rb.1 + 3) % 2 = 0 then α else β) = β := by
      simp only [show 4 * rb.1 + 3 ≠ 1 by omega, show ¬ (4 * rb.1 + 3) % 2 = 0 by omega,
        ↓reduceIte]
    rcases links (i, s'.index.val) (j, s''.index.val) ⟨_, _, s'.rayRef_eq, s''.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [valA s' h1, val_of s'' h2 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kA]; simp only [↓reduceIte]; exact e1
    · rw [valA s'' h2, val_of s' h1 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kA]; simp only [↓reduceIte]; exact e1.symm
    · rw [val_of s' h1 vB, val_of s'' h2 v11]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kB]; simp only [↓reduceIte]; exact e2.symm
    · rw [val_of s'' h2 vB, val_of s' h1 v11]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kB]; simp only [↓reduceIte]; exact e2
  have hac : DependencyAcyclic G selectStable := by
    refine acyclic_of_grading hone (fun n => n % 2 + n % 4 / 3) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' hl hl' => ?_) (fun i p q j p' k q' h h' hl hl' => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  have dA : (A ra.1).isSome → G.LinkedRefs selectStable (1, 0) (2 * ra.1, ra.2) := fun h =>
    ⟨_, _, v10, vA h, (dual_ray_iff hw₁ hA.plain).mpr ⟨by rw [Bool.not_not], rfl, μ, α, hj.1.symm⟩⟩
  have dB : G.LinkedRefs selectStable (1, 1) (4 * rb.1 + 3, rb.2) :=
    ⟨_, _, v11, vB, (dual_ray_iff hw₂ hB.plain).mpr ⟨by rw [Bool.not_not], rfl, μ, β, hj.2⟩⟩
  have reach1 : ∀ o : G.Occurrence, G.LinkReach selectStable 1 o.val := fun o => by
    rcases glue_occ o.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hA.occ _ h2
      have ho : o.val = 2 * ra.1 := by omega
      rw [this] at h2
      obtain ⟨v, w, hv, hw, hd⟩ := dA h2
      rw [ho]
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
    · have h0 : o.val / 4 = 0 := by
        have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
      rw [show o.val = 1 by omega]
      exact .refl
    · have := hB.occ _ h2
      rw [show o.val = 4 * rb.1 + 3 by omega]
      obtain ⟨v, w, hv, hw, hd⟩ := dB
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
  have occ1 : (G 1).isSome := by
    change ((A.disjointUnion (M.disjointUnion B)) 1).isSome = true
    unfold RawConstellation.disjointUnion; rfl
  refine ⟨⟨⟨⟨_, hN⟩, hone, finiteClasses_of_acyclicS hN hone hκ hac⟩, fun n p x hx => ?_⟩,
    (singleClass_iffS hN hone hκ hac).mpr ⟨⟨⟨1, occ1⟩⟩, fun o o' =>
      (reach1 o).symm.trans (reach1 o')⟩⟩
  rcases glue_ref hx with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
  · exact (hA.loc _ _ _ hx).mono fun _ h => .inl h
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
    · exact .inl ⟨c₁, ℓ₁, w₁, .inl rfl, hw₁, rfl⟩
    · exact .inl ⟨c₂, ℓ₂, w₂, .inr rfl, hw₂, rfl⟩
  · exact (hB.loc _ _ _ hx).mono fun _ h => .inr h

end Glue

end TranscendentalSyntax.MLL.ProbeV0Obj

namespace TranscendentalSyntax.MLL.ProbeV0Obj

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples

/-! ## Two one-ray stars, any plain payloads -/

section Pair

theorem pair_ref {c : Bool} {ℓ : StableSite} {s t : Term signature} {n p : Nat} {x : Term signature}
    (h : ((one c ℓ s).disjointUnion (one (!c) ℓ t)).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = ray c ℓ s) ∨ (n = 1 ∧ p = 0 ∧ x = ray (!c) ℓ t) := by
  rcases oneU_ref h with h0 | ⟨hn, h⟩
  · exact .inl h0
  · obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **`[±ℓ(s)] ⊎ [∓ℓ(t)]` is in `𝒰ᵒ_ℓ` with one class when `s` and `t` unify**, for any plain
payloads (several variables allowed): one substitution per star. -/
theorem pair_oneAt {c : Bool} {ℓ : StableSite} {s t : Term signature} (hs : PlainTerm s)
    (ht : PlainTerm t) (hu : Unif s t) : OOneAt (· = ℓ) (one c ℓ s) (one (!c) ℓ t) := by
  let P := (one c ℓ s).disjointUnion (one (!c) ℓ t)
  have v0 : P.rayRef 0 0 = some (ray c ℓ s) := oneU_ref0
  have v1 : P.rayRef 1 0 = some (ray (!c) ℓ t) := by
    have := oneU_refOdd (c := c) (ℓ := ℓ) (s := s) (Φ := one (!c) ℓ t) 0 0
    exact this.trans rfl
  have hd : Dual selectStable (ray c ℓ s) (ray (!c) ℓ t) := (dual_ray_iff hs ht).mpr ⟨by simp, rfl, hu⟩
  have links : ∀ a b, P.LinkedRefs selectStable a b →
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) := by
    rintro a b ⟨x, y, hx, hy, hd⟩
    rcases pair_ref hx with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
      rcases pair_ref hy with ⟨h1', h2', rfl⟩ | ⟨h1', h2', rfl⟩
    · exact absurd ((dual_ray_iff hs hs).mp hd).1 (bool_ne_not c)
    · exact .inl ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩
    · exact .inr ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩
    · exact absurd ((dual_ray_iff ht ht).mp hd).1 (bool_ne_not _)
  have hN : P.SupportBelow 2 := fun n hn => by
    rcases oneU_occ hn with h | ⟨h1, h2⟩
    · omega
    · have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
  have hone : P.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c' v w w' ha hb hc hd hd' => by
      rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links a c' ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega
  obtain ⟨α, β, e⟩ := hu
  have hκ : LinksSolvedByS P selectStable (fun n => if n = 0 then α else β) := by
    intro i j q q' hd
    have e' : Term.subst α (Term.underlying (ray c ℓ s)) =
        Term.subst β (Term.underlying (ray (!c) ℓ t)) := by
      rw [subst_underlying_ray _ _ _ hs, subst_underlying_ray _ _ _ ht, e]
    rcases links (i, q.index.val) (j, q'.index.val) ⟨_, _, q.rayRef_eq, q'.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [val_of q h1 v0, val_of q' h2 v1]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact e'
    · rw [val_of q h1 v1, val_of q' h2 v0]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact e'.symm
  have hac : DependencyAcyclic P selectStable := by
    refine acyclic_of_grading hone (fun n => n % 2) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' _ _ => ?_) (fun i p q j p' k q' h h' _ _ => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  have reach0 : ∀ o : P.Occurrence, P.LinkReach selectStable 0 o.val := fun o => by
    rcases oneU_occ o.property with h | ⟨h1, h2⟩
    · rw [h]; exact .refl
    · have := RawConstellation.ofList_isSome_iff.mp h2
      simp at this
      rw [show o.val = 1 by omega]
      exact .single (RawConstellation.linked_of_rayRef (a := (0, 0)) (b := (1, 0)) v0 v1 hd)
  refine ⟨⟨⟨⟨_, hN⟩, hone, finiteClasses_of_acyclicS hN hone hκ hac⟩, fun n p x hx => ?_⟩,
    (singleClass_iffS hN hone hκ hac).mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' =>
      (reach0 o).symm.trans (reach0 o')⟩⟩
  rcases pair_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact .inl ⟨_, _, _, rfl, hs, rfl⟩
  · exact .inl ⟨_, _, _, rfl, ht, rfl⟩

/-- **A one-ray star is in `𝒰ᵒ_ℓ`.** -/
theorem one_OU {c : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    OU (· = ℓ) (one c ℓ t) := by
  have hN : (one c ℓ t).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
  · obtain ⟨-, -, rfl⟩ := unary_rayRef hx
    obtain ⟨-, -, rfl⟩ := unary_rayRef hy
    exact fun hd => bool_ne_not c ((dual_ray_iff ht ht).mp hd).1
  · obtain ⟨-, -, rfl⟩ := unary_rayRef hx
    exact .inl ⟨_, _, _, rfl, ht, rfl⟩

theorem empty_OU (L : StableSite → Prop) : OU L (emptyConstellation signature) := by
  have hN : (emptyConstellation signature).SupportBelow 0 := fun n hn => by
    simp [emptyConstellation] at hn
  refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
  · exact absurd (occ_of_rayRef hx) (by simp [emptyConstellation])
  · exact absurd (occ_of_rayRef hx) (by simp [emptyConstellation])

end Pair

/-! ## The basis `Ωᵒ_i = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` in `𝒰ᵒ`, its tests and members -/

section Basis

/-- **(V0)'s basis in the objective universe.** -/
def OΩ (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  oneg (· = ℓ) (oneg (· = ℓ) (gens i ℓ))

theorem gens_OU {i : Nat} {ℓ : StableSite} : ∀ Φ, gens i ℓ Φ → OU (· = ℓ) Φ := by
  rintro _ (rfl | rfl)
  · exact one_OU (c := true) plainTerm_X
  · exact one_OU (c := true) (plainTerm_idxX i)

theorem gens_memO {i : Nat} {ℓ : StableSite} : ∀ Φ, gens i ℓ Φ → OΩ i ℓ Φ :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) gens_OU

theorem test_of_gensTestO {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : oneg (· = ℓ) (gens i ℓ) a) : oneg (· = ℓ) (OΩ i ℓ) a :=
  ⟨h.1, fun _ hm => (hm.2 _ h).symm⟩

/-- **`[−ℓ(t)]` is a test of `Ωᵒ_i`** for every plain `t` (any variables) unifying with `i·Y`. -/
theorem negS_gensTestO {i : Nat} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hu : Unif t (dot (idxTerm i) X)) : oneg (· = ℓ) (gens i ℓ) (one false ℓ t) := by
  refine ⟨one_OU ht, fun ψ hψ => ?_⟩
  rcases hψ with rfl | rfl
  · exact pair_oneAt (c := true) plainTerm_X ht (unif_X t)
  · exact pair_oneAt (c := true) (plainTerm_idxX i) ht hu.symm

theorem negS_testO {i : Nat} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hu : Unif t (dot (idxTerm i) X)) : oneg (· = ℓ) (OΩ i ℓ) (one false ℓ t) :=
  test_of_gensTestO (negS_gensTestO ht hu)

/-- **`∅` is a test of `Ωᵒ_i`.** -/
theorem empty_gensTestO {i : Nat} {ℓ : StableSite} :
    oneg (· = ℓ) (gens i ℓ) (emptyConstellation signature) := by
  refine ⟨empty_OU _, fun ψ hψ => ?_⟩
  have hg := gens_OU ψ hψ
  have hsc : ψ.SingleClass selectStable := by
    rcases hψ with rfl | rfl <;>
      exact ((noLinks_facts (N := 1)
        (fun n hn => by have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega)
        fun a b x y hx hy => by
          obtain ⟨-, -, rfl⟩ := unary_rayRef hx
          obtain ⟨-, -, rfl⟩ := unary_rayRef hy
          exact fun hd => bool_ne_not _ ((dual_ray_iff (by first | exact plainTerm_X |
            exact plainTerm_idxX i) (by first | exact plainTerm_X | exact plainTerm_idxX i)).mp
            hd).1).2.mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' => by
              rw [one_star_occ _ o.property, one_star_occ _ o'.property]⟩)
  exact ⟨hg.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right ψ).symm,
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right ψ).symm hsc⟩

theorem side_empty {Φ : RawConstellation signature} {ℓ : StableSite} {c : Bool} {t : Term signature}
    {r : Nat × Nat} (h : Side Φ ℓ c t r) (hne : ¬ (Φ r.1).isSome) : Side Φ ℓ c X r := by
  have none : ∀ k, ¬ (Φ k).isSome := fun k hk => hne (by rw [← h.occ k hk]; exact hk)
  exact ⟨plainTerm_X, h.loc, h.occ, fun h' => (hne h').elim,
    fun k p t' h' => (none k (occ_of_rayRef h')).elim, fun k p s h' => (none k (occ_of_rayRef h')).elim⟩

/-- **Tests of `Ωᵒ_i` (classification used by gate 1).** A test is a side with negative special
ray `−ℓ(t)`: no star, or one star whose one negative ray is `−ℓ(t)`, with `t` unifying with
`i·Y`, and no positive ray unifying with `t`. -/
theorem test_side {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : oneg (· = ℓ) (OΩ i ℓ) a) :
    ∃ t r, Side a ℓ false t r ∧ ((a r.1).isSome → Unif (dot (idxTerm i) X) t) := by
  have h1 := h.2 _ (gens_memO _ (.inl rfl))
  have h2 := h.2 _ (gens_memO _ (.inr rfl))
  obtain ⟨t, r, hS⟩ := side_of_orth (c := false) h.1.2 h1.1.1.1.choose_spec h1.1.1.2.1 h1.2
  exact ⟨t, r, hS, fun hr => unif_of_orth (c := false) hS hr (plainTerm_idxX i)
    h2.1.1.1.choose_spec h2.2⟩

/-- **Members (classification used by gates 1 and 3).** A constellation of `𝒰ᵒ_ℓ` orthogonal to
every test of the generators is one star whose one positive ray `+ℓ(s)` unifies with every plain
`t` that unifies with `i·Y`, and no negative ray of it unifies with `s`. -/
theorem member_side_of {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (hb : OU (· = ℓ) b) (htest : ∀ c, oneg (· = ℓ) (gens i ℓ) c → OOneAt (· = ℓ) c b) :
    ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s := by
  have h1 := htest _ (negS_gensTestO (i := i) (ℓ := ℓ) plainTerm_X (unif_X _))
  obtain ⟨s, r, hS⟩ := side_of_orth (c := true) hb.2 h1.1.1.1.choose_spec h1.1.1.2.1 h1.2
  have hne : (b r.1).isSome := by
    obtain ⟨⟨n, hn⟩⟩ := (htest _ (empty_gensTestO (i := i) (ℓ := ℓ))).2.nonempty
    unfold RawConstellation.disjointUnion at hn
    by_cases hn2 : n % 2 = 0
    · simp [hn2, emptyConstellation] at hn
    · simp only [hn2, ↓reduceIte] at hn
      rw [← hS.occ _ hn]; exact hn
  exact ⟨s, r, hS, hne, fun t ht hu => unif_of_orth (c := true) hS hne ht
    (htest _ (negS_gensTestO ht hu)).1.1.1.choose_spec (htest _ (negS_gensTestO ht hu)).2⟩

/-- Members of `¬¬Ωᵒ_i` (gate 1). -/
theorem member_side {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (h : oneg (· = ℓ) (oneg (· = ℓ) (OΩ i ℓ)) b) :
    ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s :=
  member_side_of h.1 fun c hc => h.2 c (test_of_gensTestO hc)

/-- Members of `Ωᵒ_i` (gate 3). -/
theorem member_sideΩ {i : Nat} {ℓ : StableSite} {b : RawConstellation signature} (h : OΩ i ℓ b) :
    ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s :=
  member_side_of h.1 fun c hc => h.2 c hc

end Basis

/-! ## Gate 1: the typed atomic axiom over `Ωᵒ` -/

section Axiom

variable {u v : SequentVertex}

/-- **The tests of `Xᵢ` at `u`**: `¬Ωᵒ_i`. -/
def otests (i : Nat) (u : SequentVertex) : PreBehaviour signature :=
  oneg (addressSite u) (OΩ i (.address u))

/-- **The tests of `Xⱼ^⊥` at `v`**: `¬¬Ωᵒ_j`. -/
def otestsNeg (j : Nat) (v : SequentVertex) : PreBehaviour signature :=
  oneg (addressSite v) (oneg (addressSite v) (OΩ j (.address v)))

/-- **`⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v` over `Ωᵒ` in `𝒰ᵒ`**: #350's `AxiomRealised` membership
(`OneClassBasis.placed` for `[(Xᵢ, u), (Xⱼ^⊥, v)]`), with `OU`, `OOneAt`, `oneg` in place of `𝒰`,
`O¹`, `negOneAt`. `i = j` is the typed axiom. -/
def oaxiomPar (i j : Nat) (u v : SequentVertex) : PreBehaviour signature :=
  oneg (placedSites [(.atom i, u), (.negAtom j, v)])
    ((otests i u).pretensor ((otestsNeg j v).pretensor fun Φ => Φ = emptyConstellation signature))

theorem wire_eq (u v : SequentVertex) :
    wire u v = mid true (.address u) X false (.address v) X := rfl

theorem wire_OU (huv : u ≠ v) :
    OU (placedSites [(.atom i, u), (.negAtom j, v)]) (wire u v) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hN : (wire u v).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
  · rw [wire_eq] at hx hy
    obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
    all_goals
      exact mid_dual (c₁ := true) (c₂ := false) hne plainTerm_X plainTerm_X
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · rw [wire_eq] at hx
    obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
    · exact .inl ⟨_, _, _, placed_of_union (j := j) _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placed_of_union (i := i) _ (.inr rfl), plainTerm_X, rfl⟩

/-- **Gate 1 (the gluing theorem at the axiom).** For every test `a` of `Xᵢ` at `u` and every
member `b` of `¬¬Ωᵒ_i` at `v`, `[a] ⊎ (W_{u,v} ⊎ [b])` is in `𝒰ᵒ_{u,v}` with one class. -/
theorem wire_glue (huv : u ≠ v) {i : Nat} {a b : RawConstellation signature}
    (ha : otests i u a) (hb : otestsNeg i v b) :
    OOneAt (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a ((wire u v).disjointUnion b) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  obtain ⟨t, ra, hA, hAu⟩ := test_side ha
  obtain ⟨s, rb, hB, hBne, hBu⟩ := member_side hb
  -- a joint solution: one substitution per star
  have joint : ∃ t' α μ β, Side a (.address u) false t' ra ∧
      Term.subst α t' = Term.subst μ X ∧ Term.subst μ X = Term.subst β s := by
    by_cases hr : (a ra.1).isSome
    · obtain ⟨α, β, e⟩ := hBu t hA.plain (hAu hr).symm
      exact ⟨t, α, fun _ => Term.subst α t, β, hA, rfl, e⟩
    · exact ⟨X, fun _ => Term.subst Term.var s, fun _ => Term.subst Term.var s, Term.var,
        side_empty hA hr, rfl, rfl⟩
  obtain ⟨t', α, μ, β, hA', hj⟩ := joint
  exact glue_oneClass (c₁ := true) (c₂ := false) hA' hB hBne hne plainTerm_X plainTerm_X
    ha.1.1.1.choose_spec hb.1.1.1.choose_spec hj

/-- **Gate 1: the typed atomic axiom is realised over `Ωᵒ`**, for every `i` and `u ≠ v`: the
wire is in `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v`, against all tests `a ⊎ (b ⊎ ∅)`. -/
theorem typed_realised (huv : u ≠ v) (i : Nat) : oaxiomPar i i u v (wire u v) := by
  refine ⟨wire_OU huv, ?_⟩
  rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
  exact (wire_glue huv ha hb).of_equiv (axiomEquiv a b (wire u v)).symm placed_of_union

/-- **Atom discrimination over `Ωᵒ`**: for `i ≠ j` the mistyped wire is rejected, failing
`[−u(i·U)] ⊎ ([+v(j·V)] ⊎ ∅)`. -/
theorem mistyped_rejectedO (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    ¬ oaxiomPar i j u v (wire u v) := by
  intro h
  have ha : otests i u (negS (.address u) (dot (idxTerm i) X)) :=
    negS_testO (plainTerm_idxX i) ⟨Term.var, Term.var, rfl⟩
  have hb : otestsNeg j v (posS (.address v) (dot (idxTerm j) X)) :=
    PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _
      (gens_memO _ (.inr rfl))
  have hT := h.2 _ ⟨_, _, ha, ⟨_, _, hb, rfl, rfl⟩, rfl⟩
  obtain ⟨D, -⟩ := RawConstellation.SingleClass.of_presentationEquiv (axiomEquiv _ _ _) hT.2
  exact mistyped_no_class huv hij D

end Axiom

/-! ## Gate 3 in `𝒰ᵒ`: `hT` proved, crossed rejection unconditional

The compound interpretation is `ProbeV0C`'s (#350's shape), with `OU`, `OOneAt`, `oneg`, `Ωᵒ`. -/

section Sequent

open ProbeV0C OneClassBasis

/-- `(A ⊙ B)^⊥⊥` in `𝒰ᵒ_{L₁ ∪ L₂}`. -/
def oitensor (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  oneg (sitesUnion L₁ L₂) (oneg (sitesUnion L₁ L₂) (A.pretensor B))

/-- **The interpretation over `Ωᵒ`** (`ProbeV0C.iinterp` with `𝒰ᵒ`). -/
def ointerp : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => OΩ i (.address w)
  | .negAtom i, w => oneg (addressSite w) (OΩ i (.address w))
  | .tensor a b, w => oitensor (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (ointerp a (child w .left)) (ointerp b (child w .right))
  | .par a b, w => oneg (sitesUnion (formulaSites a (child w .left))
        (formulaSites b (child w .right)))
      (oitensor (formulaSites a (child w .left)) (formulaSites b (child w .right))
        (oneg (formulaSites a (child w .left)) (ointerp a (child w .left)))
        (oneg (formulaSites b (child w .right)) (ointerp b (child w .right))))

def oitests (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  oneg (formulaSites C w) (ointerp C w)

def oplacedTests : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (oitests C w).pretensor (oplacedTests Θ)

/-- **`⟦⊢ Γ⟧ᵒ`.** -/
def osequent (Γ : List Formula) : PreBehaviour signature :=
  oneg (placedSites (rootPlacement Γ 0)) (oplacedTests (rootPlacement Γ 0))

theorem listStar_two (a b : Term signature) : listStar [a, b] = binaryStar a b := by
  unfold listStar binaryStar
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem tensorTest_eq (t₀ t₁ : Term signature) :
    tensorTest t₀ t₁ = mid false (.address lu₀) t₀ false (.address lu₁) t₁ := by
  show RawConstellation.ofList [listStar _] = RawConstellation.ofList [binaryStar _ _]
  rw [listStar_two]

theorem mem_biorthO {L : StableSite → Prop} {A : PreBehaviour signature}
    {Φ : RawConstellation signature} (hU : OU L Φ) (hA : A Φ) : oneg L (oneg L A) Φ :=
  ⟨hU, fun _ hy => (hy.2 Φ hA).symm⟩

theorem lu_ne : StableSite.address lu₀ ≠ .address lu₁ := by decide

/-- **`hT` in `𝒰ᵒ`: `[−u₀(0·U), −u₁(1·U)]` is a test of `X₀ ⊗ X₁`.** Against every pair of
members `m₀ ∈ Ωᵒ_0(u₀)`, `m₁ ∈ Ωᵒ_1(u₁)`: each member is one star with one positive ray `+uᵢ(sᵢ)`,
and `sᵢ` unifies with `i·g` for the ground `g = r` (`member_sideΩ`), so `U := g` solves both links
(`glue_oneClass`). Then `A^⊥ ⊆ A^⊥⊥⊥`. -/
theorem hT_O : oitests (.tensor (.atom 0) (.atom 1)) r₀
    (tensorTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)) := by
  let L := formulaSites (.tensor (.atom 0) (.atom 1)) r₀
  let T := tensorTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)
  have hTOU : OU L T := by
    have hN : T.SupportBelow 1 := fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
    · rw [show T = _ from tensorTest_eq _ _] at hx hy
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
      all_goals
        exact mid_dual (c₁ := false) (c₂ := false) lu_ne (plainTerm_idxX 0) (plainTerm_idxX 1)
          (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
    · rw [show T = _ from tensorTest_eq _ _] at hx
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
      · exact .inl ⟨_, _, _, .inl rfl, plainTerm_idxX 0, rfl⟩
      · exact .inl ⟨_, _, _, .inr rfl, plainTerm_idxX 1, rfl⟩
  have core : oneg L ((OΩ 0 (.address lu₀)).pretensor (OΩ 1 (.address lu₁))) T := by
    refine ⟨hTOU, ?_⟩
    rintro _ ⟨m₀, m₁, h₀, h₁, rfl⟩
    obtain ⟨s₀, q₀, hS₀, hn₀, hu₀⟩ := member_sideΩ h₀
    obtain ⟨s₁, q₁, hS₁, hn₁, hu₁⟩ := member_sideΩ h₁
    let g : Term signature := idxTerm 0
    have hg : ∀ i, PlainTerm (dot (idxTerm i) g) := fun i =>
      plainTerm_dot (plainTerm_idxTerm i) (plainTerm_idxTerm 0)
    have hgi : ∀ i, Unif (dot (idxTerm i) g) (dot (idxTerm i) X) := fun i =>
      ⟨Term.var, fun _ => g, by rw [subst_var_self, subst_idxX]⟩
    obtain ⟨α₀, β₀, e₀⟩ := hu₀ _ (hg 0) (hgi 0)
    obtain ⟨α₁, β₁, e₁⟩ := hu₁ _ (hg 1) (hgi 1)
    have gnd : ∀ (i : Nat) (α : Nat → Term signature),
        Term.subst α (dot (idxTerm i) g) = dot (idxTerm i) g := fun i α => by
      rw [subst_dot, subst_idxTerm, subst_idxTerm]
    rw [gnd] at e₀ e₁
    have hj : Term.subst β₀ s₀ = Term.subst (fun _ => g) (dot (idxTerm 0) X) ∧
        Term.subst (fun _ => g) (dot (idxTerm 1) X) = Term.subst β₁ s₁ := by
      rw [subst_idxX, subst_idxX]; exact ⟨e₀.symm, e₁⟩
    have hglue := glue_oneClass (c₁ := false) (c₂ := false) hS₀ hS₁ hn₁ lu_ne (plainTerm_idxX 0)
      (plainTerm_idxX 1) h₀.1.1.1.choose_spec h₁.1.1.1.choose_spec hj
    rw [← tensorTest_eq] at hglue
    exact OOneAt.of_equiv (X := m₀) (Y := T.disjointUnion m₁)
      ((RawConstellation.disjointUnion_assoc m₀ m₁ T).trans
        ((RawConstellation.PresentationEquiv.refl m₀).disjointUnion
          (RawConstellation.disjointUnion_comm m₁ T))).symm (fun _ h => h) hglue
  exact PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _ core

/-- **The par part is a test** in `𝒰ᵒ` (as `ProbeV0C.parTest_mem`). -/
theorem parTest_memO : oitests (.par (.negAtom 0) (.negAtom 1)) r₁
    (parTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)) := by
  have hiu : OU (formulaSites (.par (.negAtom 0) (.negAtom 1)) r₁)
      (parTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)) := by
    have hN : (parTest (dot (idxTerm 0) X) (dot (idxTerm 1) X)).SupportBelow 2 := fun n hn => by
      change ((posS _ _).disjointUnion (posS _ _) n).isSome = true at hn
      unfold RawConstellation.disjointUnion at hn
      by_cases hk : n % 2 = 0
      · simp only [hk, ↓reduceIte] at hn
        have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
      · simp only [hk, ↓reduceIte] at hn
        have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
    · rcases posPair_rayRef hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
        rcases posPair_rayRef hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
        exact not_dual_same_sign (by first | exact plainTerm_idxX 0 | exact plainTerm_idxX 1)
          (by first | exact plainTerm_idxX 0 | exact plainTerm_idxX 1)
    · rcases posPair_rayRef hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact .inl ⟨_, _, _, .inl rfl, plainTerm_idxX 0, rfl⟩
      · exact .inl ⟨_, _, _, .inr rfl, plainTerm_idxX 1, rfl⟩
  refine mem_biorthO hiu (mem_biorthO hiu ⟨_, _, ?_, ?_, rfl⟩)
  · exact PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _
      (gens_memO (i := 0) _ (.inr rfl))
  · exact PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _
      (gens_memO (i := 1) _ (.inr rfl))

theorem discTest_memO : oplacedTests (rootPlacement Γc 0) discTest :=
  ⟨_, _, hT_O, ⟨_, _, parTest_memO, rfl, rfl⟩, rfl⟩

/-- **Gate 3, crossed rejected in `𝒰ᵒ`, without `hT`**: the crossed vehicle is not in
`⟦⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥⟧ᵒ`. The failing test is `T*`; its failure is the class count of
`ProbeV0C.crossed_fails_disc`, which does not depend on the universe. -/
theorem crossed_rejectedO : ¬ osequent Γc crossedV := fun h =>
  crossed_fails_disc ⟨(h.2 _ discTest_memO).1.iu, (h.2 _ discTest_memO).2⟩

/-- **The typed vehicle passes `T*` in `𝒰ᵒ`** (`ProbeV0C.typed_passes_disc`, with the union's
rays objective). -/
theorem typed_passes_discO : OOneAt (placedSites (rootPlacement Γc 0)) discTest typedV := by
  have h := typed_passes_disc
  have hloc : OLocated (fourSites lu₀ lu₁ lv₀ lv₁)
      (twoWires lu₀ lu₁ lv₀ lv₁ (dot (idxTerm 0) X) (dot (idxTerm 1) X) (dot (idxTerm 0) X)
        (dot (idxTerm 1) X)) := fun k p x hx => by
    rcases twoWires_rayRef hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, .inl (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, .inl (.inr rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, .inl (.inr rfl), plainTerm_idxX 0, rfl⟩
    · exact .inl ⟨_, _, _, .inr (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, .inr (.inr rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, .inr (.inr rfl), plainTerm_idxX 1, rfl⟩
    · exact .inl ⟨_, _, _, .inl (.inl rfl), plainTerm_idxX 0, rfl⟩
    · exact .inl ⟨_, _, _, .inr (.inl rfl), plainTerm_idxX 1, rfl⟩
  exact ⟨⟨h.1.1, (hloc.of_presentationEquiv (typedEquiv _ _ _ _).symm).mono
    (fourSites_placed (.inl rfl) (.inr rfl))⟩, h.2⟩

end Sequent

end TranscendentalSyntax.MLL.ProbeV0Obj
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.typed_realised
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.wire_glue
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.glue_oneClass
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.test_side
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.member_side
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.member_sideΩ
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.mistyped_rejectedO
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.ghost_not_OU
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.OU.iu
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.OU.objective
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.acyclic_of_grading
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.singleClass_iffS
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.pair_oneAt
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.hT_O
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.parTest_memO
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.crossed_rejectedO
#print axioms TranscendentalSyntax.MLL.ProbeV0Obj.typed_passes_discO
