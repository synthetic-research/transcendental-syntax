import Probe.TreeExecutionPreservation

/-!
# Probe (#58, C3, track C), task C3: reflection

Research probe, never merged. In the model's located setting (`R`, `u` located, `B₁ = siteColours L₁`,
`u` with no ray of `B₁`), under `hMGU`:

**C3** (`reflection`, and for the explicit `Ψ = contracted hMGU R B₁`, `reflection_contracted`).
Assume that `R`'s components for `B₁` are solvable trees (`SolvableForest`, as in C1), that
`R ⊎ u` is acyclic for `selectStable`, and that `Ex_{B₁}(R) ⊎ u` has at most one partner per ray,
every two stars reaching each other, and exactly one class. Then `R ⊎ u` has at most one partner
per ray, finitely many classes and exactly one class.

The brief also assumes `Ex_{B₁}(R) ⊎ u` acyclic; that is not needed here, as it follows from the
acyclicity of `R ⊎ u` (`reflection_of_brief` takes it, unused, for the record).

The proof:
- every link of `G = Ψ ⊎ u` is a link of the free-ray contraction `Hc = Fr ⊎ u`, as instances that
  unify have originals that unify (`hc_linkedRefs_of_g`);
- `R ⊎ u` contracts to `Hc` (`contraction`), so `Hc` is acyclic;
- **no link is lost** (`linkedRefs_of_connected_of_acyclic`): `G` is connected, so a link of `Hc`
  missing from `G` would close a cycle of `Hc`; so `G` and `Hc` have the same links;
- `G` is then acyclic, and its one class gives one substitution per star solving its links
  (`exists_linksSolvedBySubstitutions_of_singleClass`); composed with each class's principal
  solution, they solve the links of `R ⊎ u`: the internal ones by the principal solution
  (`vertexSubst_solves`), the external ones as links of `G`;
- at most one partner and connectivity come back along the contraction (`f_atMostOnePartner`,
  `f_linkReach`), and so `R ⊎ u` has exactly one class, and finitely many.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

/-! ## Reach along an equivalence of presentations -/

section Transport

variable {σ : Signature} {Φ Φ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Reach is carried by an equivalence of presentations**: a link is carried with its rays
renamed. -/
theorem linkReach_of_presentationEquiv (e : Φ.PresentationEquiv Φ') {i j : Nat}
    (hi : (Φ i).isSome) (hj : (Φ j).isSome) (h : Φ.LinkReach S i j) :
    Φ'.LinkReach S (e.occurrence.forward ⟨i, hi⟩).val (e.occurrence.forward ⟨j, hj⟩).val := by
  induction h with
  | refl => exact .refl
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      have hj' : (Φ j).isSome := r.isSome
      refine (ih hj').tail ?_
      have er : r.occurrence = ⟨j, hj'⟩ := rfl
      have es : s.occurrence = ⟨k, hj⟩ := rfl
      refine ⟨(er ▸ e.ray r : IndexedRay Φ' (e.occurrence.forward r.occurrence).val).castOcc
        (by rw [er]), (e.ray s).castOcc (by rw [es]), ?_⟩
      simp only [IndexedRay.castOcc_value]
      rw [e.ray_value, e.ray_value]
      exact dual_rename S _ _ _ _ hd

/-- **Connectivity is carried by an equivalence of presentations.** -/
theorem connected_of_presentationEquiv (e : Φ.PresentationEquiv Φ')
    (h : ∀ o o' : Φ.Occurrence, Φ.LinkReach S o.val o'.val) :
    ∀ o o' : Φ'.Occurrence, Φ'.LinkReach S o.val o'.val := by
  intro o o'
  have := linkReach_of_presentationEquiv e (e.occurrence.backward o).property
    (e.occurrence.backward o').property (h (e.occurrence.backward o) (e.occurrence.backward o'))
  rwa [e.occurrence.rightInv, e.occurrence.rightInv] at this

end Transport

/-! ## C3 -/

section Reflection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}

/-- **C3 for the explicit contraction `Ψ`.** If `R` is a solvable forest for `B₁`, `R ⊎ u` is
acyclic, and `G = Ψ ⊎ u` has at most one partner, every two stars reaching each other and exactly
one class, then `R ⊎ u` has at most one partner, finitely many classes and exactly one class; and
`G` has exactly the links of the free-ray contraction (no link is lost). -/
theorem reflection_contracted (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {N : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hGone : ((contracted hMGU R (siteColours L₁)).disjointUnion u).AtMostOnePartner selectStable)
    (hGconn : ∀ o o' : ((contracted hMGU R (siteColours L₁)).disjointUnion u).Occurrence,
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkReach selectStable o.val o'.val)
    (hGsc : ((contracted hMGU R (siteColours L₁)).disjointUnion u).SingleClass selectStable) :
    (R.disjointUnion u).AtMostOnePartner selectStable ∧
      (R.disjointUnion u).FiniteClasses selectStable ∧
      (R.disjointUnion u).SingleClass selectStable ∧
      ∀ a b, ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b →
        ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b := by
  have C := contraction H hR hu hu₁
  have hGH := fun a b (h : ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs
    selectStable a b) => hc_linkedRefs_of_g hMGU h
  have hcacyc := (acyclic_iff H hR hu hu₁).mp hacyc
  have hGacyc : DependencyAcyclic ((contracted hMGU R (siteColours L₁)).disjointUnion u)
      selectStable := dependencyAcyclic_of_linkedRefs hGH hcacyc
  obtain ⟨M, hM⟩ := supportBelow_of_singleClass hGone hGsc hGconn
  obtain ⟨κG, hκG⟩ := hGone.exists_linksSolvedBySubstitutions_of_singleClass hM hGacyc hGsc hGconn
  -- no link is lost
  have hHG := linkedRefs_of_connected_of_acyclic hGH
    (fun a x hx => let ⟨α, _, hα⟩ := g_rayRef_of_hc hMGU hx; ⟨_, hα⟩) hcacyc
    (fun i j hi hj => hGconn ⟨i, hi⟩ ⟨j, hj⟩)
  have hcone : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner
      selectStable := atMostOnePartner_of_linkedRefs hHG hGone
  have hFone : (R.disjointUnion u).AtMostOnePartner selectStable :=
    f_atMostOnePartner H hR hu hu₁ hcone
  -- connectivity comes back
  have hFconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val := by
    intro o o'
    have h := hGconn ⟨_, (isSome_g_iff hMGU _).mpr (isSome_starOcc H o.property)⟩
      ⟨_, (isSome_g_iff hMGU _).mpr (isSome_starOcc H o'.property)⟩
    exact f_linkReach H hR hu hu₁ (linkReach_of_linkedRefs hGH h) o.property o'.property rfl rfl
  -- the solution of `R ⊎ u`: each star's principal substitution, then `G`'s solution
  let κF : Nat → Nat → Term signature := fun i z =>
    Term.subst (κG (starOcc H i)) (thetaF hMGU H i z)
  have hunfold : ∀ (i : Nat) (t : Term signature),
      Term.subst (κF i) (Term.underlying t) =
        Term.subst (κG (starOcc H i)) (Term.underlying (Term.subst (thetaF hMGU H i) t)) := by
    intro i t
    rw [underlying_subst_plain (thetaF_plain hMGU H i), SourceDualDescent.subst_subst]
  have hκF : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κF := by
    refine LinksSolved.of_refs fun a b v w ha hb hd => ?_
    by_cases hvI : HasSelectedColour (siteColours L₁) v
    · -- an internal link: the class's principal solution solves it
      have hwI := C.closed _ _ _ _ ha hb hd hvI
      obtain ⟨ea, ha₂⟩ := internal_even hu₁ ha hvI
      obtain ⟨eb, hb₂⟩ := internal_even hu₁ hb hwI
      let oa : R.Occurrence := ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha₂⟩
      let ob : R.Occurrence := ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb₂⟩
      have hx : R.rayRef ((classOf H oa).onRaw.presentation.map.vertex (vertexOf H oa)) a.2 =
          some v := by
        rw [vertexOf_spec H oa]
        exact ha₂
      obtain ⟨w', hw', he⟩ := vertexSubst_solves hMGU H.partner (classOf H oa) hx hb₂
        ⟨hvI, hwI, hd.2.2⟩
      have hθa : thetaF hMGU H a.1 = vertexSubst hMGU (classOf H oa) (vertexOf H oa) := by
        rw [show a.1 = 2 * oa.val by simp only [oa]; omega, thetaF_even hMGU H oa]
      have hθb : thetaF hMGU H b.1 = vertexSubst hMGU (classOf H oa) w' := by
        rw [show b.1 = 2 * ob.val by simp only [ob]; omega, thetaF_even hMGU H ob]
        exact (eq_vertexOf H (fun d w => vertexSubst hMGU d w) (o := ob) hw').symm
      have hs : starOcc H a.1 = starOcc H b.1 := C.inside a b v w ha hb hd hvI
      rw [hunfold, hunfold, ← hs, underlying_subst_plain (thetaF_plain hMGU H a.1),
        underlying_subst_plain (thetaF_plain hMGU H b.1), hθa, hθb, he]
    · -- an external link: no link is lost, and `G`'s solution solves it
      have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
        hvI (C.closed _ _ _ _ hb ha hd.symm hw)
      obtain ⟨-, hca⟩ := refF_external H ha hvI
      obtain ⟨-, hcb⟩ := refF_external H hb hwI
      obtain ⟨y, y', hy, hy', hdy⟩ := hHG _ _ ⟨v, w, hca, hcb, hd⟩
      rw [g_rayRef_refF hMGU H ha hvI] at hy
      rw [g_rayRef_refF hMGU H hb hwI] at hy'
      cases hy
      cases hy'
      have := LinksSolved.refs hκG (g_rayRef_refF hMGU H ha hvI) (g_rayRef_refF hMGU H hb hwI) hdy
      rw [C.star a v ha hd.1 hvI, C.star b w hb hd.2.1 hwI] at this
      unfold starF at this
      rw [hunfold, hunfold]
      exact this
  have hFN : (R.disjointUnion u).SupportBelow (2 * (N + M)) :=
    supportBelow_union H.support (supportBelow_right hM)
  have hne : Nonempty (R.disjointUnion u).Occurrence := by
    obtain ⟨d, -⟩ := hGsc
    let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    obtain ⟨i, hi, -⟩ := exists_starOcc H ((isSome_g_iff hMGU _).mp
      (d.onRaw.presentation.map.vertexDefined v))
    exact ⟨⟨i, hi⟩⟩
  exact ⟨hFone,
    RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions hFN hFone hκF
      hacyc,
    (RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions hFN hFone hκF
      hacyc).mpr ⟨hne, hFconn⟩,
    hHG⟩

/-- **C3, reflection.** If `R` is a solvable forest for `B₁` (bounded support, at most one partner,
acyclic, links jointly solvable), `R ⊎ u` is acyclic for `selectStable`, and `Ex_{B₁}(R) ⊎ u` has
at most one partner per ray, every two stars reaching each other and exactly one class, then
`R ⊎ u` has at most one partner per ray, finitely many classes and exactly one class. -/
theorem reflection (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {N : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hEone : ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).AtMostOnePartner
      selectStable)
    (hEconn : ∀ o o' : ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).Occurrence,
      ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).LinkReach selectStable
        o.val o'.val)
    (hEsc : ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).SingleClass
      selectStable) :
    (R.disjointUnion u).AtMostOnePartner selectStable ∧
      (R.disjointUnion u).FiniteClasses selectStable ∧
      (R.disjointUnion u).SingleClass selectStable := by
  obtain ⟨e₀⟩ := execution_presentationEquivalent hMGU (R := R) (B := siteColours L₁)
  let e := e₀.disjointUnion (RawConstellation.PresentationEquiv.refl u)
  obtain ⟨h₁, h₂, h₃, -⟩ := reflection_contracted hMGU hR hu hu₁ H hacyc
    (hEone.of_presentationEquiv e) (connected_of_presentationEquiv e hEconn)
    (RawConstellation.SingleClass.of_presentationEquiv e hEsc)
  exact ⟨h₁, h₂, h₃⟩

/-- **C3 with the brief's hypotheses as stated**, `Ex_{B₁}(R) ⊎ u` acyclic among them: that
hypothesis is not used (`reflection`). -/
theorem reflection_of_brief (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {N : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (_hEacyc : DependencyAcyclic ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u)
      selectStable)
    (hEone : ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).AtMostOnePartner
      selectStable)
    (hEconn : ∀ o o' : ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).Occurrence,
      ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).LinkReach selectStable
        o.val o'.val)
    (hEsc : ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u).SingleClass
      selectStable) :
    (R.disjointUnion u).AtMostOnePartner selectStable ∧
      (R.disjointUnion u).FiniteClasses selectStable ∧
      (R.disjointUnion u).SingleClass selectStable :=
  reflection hMGU hR hu hu₁ H hacyc hEone hEconn hEsc

end Reflection

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
