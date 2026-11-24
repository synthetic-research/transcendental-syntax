import Probe.TreeExecutionContraction

/-!
# Probe (#58, C3, track C), task C2: preservation

Research probe, never merged. In the model's located setting (`R`, `u` located, `B₁ = siteColours L₁`,
`u` with no ray of `B₁`), under `hMGU`:

**C2** (`preservation`, and for the explicit `Ψ = contracted hMGU R B₁`, `preservation_contracted`).
If `R ⊎ u` has at most one partner per ray, an acyclic dependency graph, every two stars reaching
each other, and exactly one class, all for `selectStable`, then `Ex_{B₁}(R) ⊎ u` has at most one
partner per ray, finitely many classes and exactly one class. Bounded support is not assumed: one
class, connectivity and at most one partner give it (`supportBelow_of_singleClass`).

The proof:
- one class of the tree `R ⊎ u` gives one substitution per star solving its links (the library's
  `exists_linksSolvedBySubstitutions_of_singleClass`), so `R` is a solvable forest for `B₁`;
- **no link is lost** (`preservation_links`): on the stars of each class, that solution factors
  through the class's principal solution (`exists_factor`), so the instances of two linked free
  rays still unify; every link of the free-ray contraction `Hc = Fr ⊎ u` is then a link of
  `G = Ψ ⊎ u`, and conversely (instances that unify have originals that unify), and the factors
  solve the links of `G`;
- `R ⊎ u` contracts to `Hc` (`contraction`), so `Hc` is acyclic, has at most one partner, and is
  connected; `G` has the same links, so the same; with its solving family, `G` has exactly one
  class, and finitely many (`singleClass_iff_of_linksSolvedBySubstitutions`,
  `finiteClasses_of_linksSolvedBySubstitutions`);
- `G` presents `Ex_{B₁}(R) ⊎ u` (`execution_presentationEquivalent`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

/-! ## Solving families, by reference -/

section Refs

variable {σ : Signature} {Φ : RawConstellation σ} {S : Bool → Nat → Prop} {κ : Nat → Nat → Term σ}

theorem LinksSolved.refs (h : Φ.LinksSolvedBySubstitutions S κ) {a b : Nat × Nat} {v w : Term σ}
    (ha : Φ.rayRef a.1 a.2 = some v) (hb : Φ.rayRef b.1 b.2 = some w) (hd : Dual S v w) :
    Term.subst (κ a.1) (Term.underlying v) = Term.subst (κ b.1) (Term.underlying w) := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  exact h r s hd

theorem LinksSolved.of_refs
    (h : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual S v w →
        Term.subst (κ a.1) (Term.underlying v) = Term.subst (κ b.1) (Term.underlying w)) :
    Φ.LinksSolvedBySubstitutions S κ :=
  fun s s' hd => h (_, s.index.val) (_, s'.index.val) _ _ s.rayRef_eq s'.rayRef_eq hd

end Refs

/-! ## No link is lost, when the whole interaction is solved -/

section Links

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}
  (H : SolvableForest R (siteColours L₁) N) (hR : Located L R) (hu : Located L' u)
  (hu₁ : u.NoSelectedRay (siteColours L₁))

/-- **A solution of `R ⊎ u` solves the links of `R` for `B₁`.** -/
theorem linksSolved_left {κ : Nat → Nat → Term signature}
    (hκ : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κ) :
    R.LinksSolvedBySubstitutions (siteColours L₁) (fun i => κ (2 * i)) :=
  fun s s' hd => hκ (s.relabel (RawConstellation.disjointUnion_even R u _))
    (s'.relabel (RawConstellation.disjointUnion_even R u _)) (Dual.mono (siteColours_le L₁) hd)

include H hR hu hu₁ in
/-- **C2's key step: no link is lost.** A solution `κ` of `R ⊎ u` factors, on the stars of each
class, through the class's principal solution (`exists_factor`). So the factors solve the links of
`G = Ψ ⊎ u`, and every link of `Hc = Fr ⊎ u` is a link of `G`: the instances of two linked free rays
unify under the factors, as the rays do under `κ`. -/
theorem preservation_links {κ : Nat → Nat → Term signature}
    (hκ : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κ) :
    ∃ κG : Nat → Nat → Term signature,
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinksSolvedBySubstitutions
        selectStable κG ∧
      ∀ a b, ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b →
        ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b := by
  have C := contraction H hR hu hu₁
  have hκR : R.LinksSolvedBySubstitutions (siteColours L₁) (fun i => κ (2 * i)) :=
    linksSolved_left hκ
  let τ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁) →
      Nat → Term signature := fun d => Classical.choose (exists_factor hMGU d hκR)
  have hτ : ∀ d v x, Term.subst (τ d) (vertexSubst hMGU d v x) =
      κ (2 * d.onRaw.presentation.map.vertex v) x :=
    fun d => Classical.choose_spec (exists_factor hMGU d hκR)
  classical
  let κG : Nat → Nat → Term signature := fun k =>
    if k % 2 = 0 then
      (if h : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
          d.val.val.natCode = k / 2 then τ (Classical.choose h) else Term.var)
    else κ k
  -- the factors invert the principal substitutions
  have hspec : ∀ (a : Nat × Nat) (v : Term signature),
      (R.disjointUnion u).rayRef a.1 a.2 = some v → ∀ z,
        Term.subst (κG (starOcc H a.1)) (thetaF hMGU H a.1 z) = κ a.1 z := by
    intro a v ha z
    rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
    · obtain ⟨i, hi⟩ : ∃ i, a.1 = 2 * i := ⟨a.1 / 2, by omega⟩
      have hocc : ((R.disjointUnion u) (2 * i)).isSome := by
        rw [← hi]; exact RawConstellation.isSome_of_rayRef ha
      let o : R.Occurrence := ⟨i, by rwa [RawConstellation.disjointUnion_even] at hocc⟩
      rw [hi, starOcc_even H i hocc, thetaF_even hMGU H o]
      have hex : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
          d.val.val.natCode = 2 * (classOf H o).val.val.natCode / 2 :=
        ⟨classOf H o, by omega⟩
      have hκG : κG (2 * (classOf H o).val.val.natCode) = τ (classOf H o) := by
        simp only [κG]
        rw [ite_eq_left (by omega), dite_eq_left hex]
        congr 1
        exact RayInjectiveCorrectSaturatedDiagram.natCode_injective
          ((Classical.choose_spec hex).trans
            (show 2 * (classOf H o).val.val.natCode / 2 = (classOf H o).val.val.natCode by omega))
      rw [hκG, hτ, vertexOf_spec H o]
    · have hs : starOcc H a.1 = a.1 := by
        unfold starOcc
        rw [ite_eq_right (by omega)]
      rw [hs, thetaF_odd hMGU H e]
      simp only [κG]
      rw [ite_eq_right (by omega)]
      rfl
  -- the principal instance of an external ray, under the factor, is the ray under `κ`
  have hfac : ∀ (a : Nat × Nat) (v : Term signature),
      (R.disjointUnion u).rayRef a.1 a.2 = some v →
        Term.subst (κG (starOcc H a.1)) (Term.underlying (Term.subst (thetaF hMGU H a.1) v)) =
          Term.subst (κ a.1) (Term.underlying v) := by
    intro a v ha
    rw [underlying_subst_plain (thetaF_plain hMGU H a.1), SourceDualDescent.subst_subst]
    congr 1
    funext z
    exact hspec a v ha z
  -- each link of `Hc` lifts, and its rays' principal instances unify under the factors
  have key : ∀ (a' b' : Nat × Nat) (v' w' : Term signature),
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u).rayRef a'.1 a'.2 = some v' →
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u).rayRef b'.1 b'.2 = some w' →
      Dual selectStable v' w' →
      ∃ (v w : Term signature) (α β : Nat → Term signature), (∀ z, PlainTerm (α z)) ∧
        (∀ z, PlainTerm (β z)) ∧ LocatedRay (fun ℓ => L ℓ ∨ L' ℓ) v ∧
        LocatedRay (fun ℓ => L ℓ ∨ L' ℓ) w ∧ Dual selectStable v w ∧
        ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef a'.1 a'.2 =
          some (Term.subst α v) ∧
        ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef b'.1 b'.2 =
          some (Term.subst β w) ∧
        Term.subst (κG a'.1) (Term.underlying (Term.subst α v)) =
          Term.subst (κG b'.1) (Term.underlying (Term.subst β w)) := by
    intro a' b' v' w' ha' hb' hd'
    obtain ⟨a, b, v, w, ha, hb, hd, hvI, rfl, rfl⟩ := lifts H hR hu hu₁ _ _ _ _ ha' hb' hd'
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
      hvI (C.closed _ _ _ _ hb ha hd.symm hw)
    have hsa : (refF R (siteColours L₁) a).1 = starOcc H a.1 := C.star a v ha hd.1 hvI
    have hsb : (refF R (siteColours L₁) b).1 = starOcc H b.1 := C.star b w hb hd.2.1 hwI
    refine ⟨v, w, thetaF hMGU H a.1, thetaF hMGU H b.1, thetaF_plain hMGU H a.1,
      thetaF_plain hMGU H b.1, Located.disjointUnion hR hu _ _ _ ha,
      Located.disjointUnion hR hu _ _ _ hb, hd, g_rayRef_refF hMGU H ha hvI,
      g_rayRef_refF hMGU H hb hwI, ?_⟩
    rw [hsa, hsb, hfac a v ha, hfac b w hb]
    exact LinksSolved.refs hκ ha hb hd
  refine ⟨κG, LinksSolved.of_refs fun a' b' y y' ha' hb' hd' => ?_, fun a' b' hl => ?_⟩
  · obtain ⟨v', w', hv', hw', hdvw⟩ := hc_linkedRefs_of_g hMGU ⟨y, y', ha', hb', hd'⟩
    obtain ⟨v, w, α, β, -, -, -, -, -, hga, hgb, he⟩ := key a' b' v' w' hv' hw' hdvw
    rw [hga] at ha'
    rw [hgb] at hb'
    cases ha'
    cases hb'
    exact he
  · obtain ⟨v', w', hv', hw', hdvw⟩ := hl
    obtain ⟨v, w, α, β, hα, hβ, hlv, hlw, hd, hga, hgb, he⟩ := key a' b' v' w' hv' hw' hdvw
    exact ⟨_, _, hga, hgb, dual_subst_of_unify hlv hlw hd hα hβ he⟩

end Links

/-! ## C2 -/

section Preservation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}

/-- **A one-class tree gives a solvable forest on its left side**, for `B₁`. -/
theorem solvableForest_of_tree {N : Nat} (hN : (R.disjointUnion u).SupportBelow N)
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    {κ : Nat → Nat → Term signature}
    (hκ : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κ) :
    SolvableForest R (siteColours L₁) N :=
  ⟨supportBelow_left hN,
    RawConstellation.AtMostOnePartner.mono (siteColours_le L₁)
      ((RawConstellation.RayEmbedding.inl R u).atMostOnePartner hone),
    (DependencyAcyclic.left_of_disjointUnion hacyc).mono (siteColours_le L₁),
    ⟨_, linksSolved_left hκ⟩⟩

/-- **The support of `G = Ψ ⊎ u` is bounded**: `Ψ` has one star per class, finitely many. -/
theorem supportBelow_g {N N' : Nat} (H : SolvableForest R (siteColours L₁) N)
    (hNu : u.SupportBelow N') :
    ∃ M, ((contracted hMGU R (siteColours L₁)).disjointUnion u).SupportBelow M := by
  obtain ⟨κ, hκ⟩ := H.solvable
  obtain ⟨l, hl⟩ := RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions
    H.support H.partner hκ H.acyclic
  exact ⟨_, supportBelow_union (supportBelow_ofFamily hl) hNu⟩

/-- **C2 for the explicit contraction `Ψ`**, with what the assembly also uses: `G = Ψ ⊎ u` has
at most one partner, an acyclic dependency graph, every two stars reaching each other, finitely
many classes and exactly one class, for `selectStable`. -/
theorem preservation_contracted (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    let G := (contracted hMGU R (siteColours L₁)).disjointUnion u
    G.AtMostOnePartner selectStable ∧ DependencyAcyclic G selectStable ∧
      (∀ o o' : G.Occurrence, G.LinkReach selectStable o.val o'.val) ∧
      G.FiniteClasses selectStable ∧ G.SingleClass selectStable := by
  intro G
  obtain ⟨N, hN⟩ := supportBelow_of_singleClass hone hsc hconn
  obtain ⟨κ, hκ⟩ := hone.exists_linksSolvedBySubstitutions_of_singleClass hN hacyc hsc hconn
  have H : SolvableForest R (siteColours L₁) N := solvableForest_of_tree hN hone hacyc hκ
  obtain ⟨κG, hκG, hHG⟩ := preservation_links hMGU H hR hu hu₁ hκ
  have hGH := fun a b (h : G.LinkedRefs selectStable a b) => hc_linkedRefs_of_g hMGU h
  have hcacyc := (acyclic_iff H hR hu hu₁).mp hacyc
  have hcone : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner
      selectStable := hc_atMostOnePartner H hR hu hu₁ hone
  have hGone : G.AtMostOnePartner selectStable := atMostOnePartner_of_linkedRefs hGH hcone
  have hGacyc : DependencyAcyclic G selectStable := dependencyAcyclic_of_linkedRefs hGH hcacyc
  have hGconn : ∀ o o' : G.Occurrence, G.LinkReach selectStable o.val o'.val := by
    intro o o'
    obtain ⟨i, hi, hik⟩ := exists_starOcc H ((isSome_g_iff hMGU o.val).mp o.property)
    obtain ⟨j, hj, hjk⟩ := exists_starOcc H ((isSome_g_iff hMGU o'.val).mp o'.property)
    have := hc_linkReach H hR hu hu₁ (hconn ⟨i, hi⟩ ⟨j, hj⟩)
    rw [hik, hjk] at this
    exact linkReach_of_linkedRefs hHG this
  obtain ⟨M, hM⟩ := supportBelow_g hMGU H (supportBelow_right hN)
  have hne : Nonempty G.Occurrence := by
    obtain ⟨d, -⟩ := hsc
    let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    have hi : ((R.disjointUnion u) (d.onRaw.presentation.map.vertex v)).isSome :=
      d.onRaw.presentation.map.vertexDefined v
    exact ⟨⟨_, (isSome_g_iff hMGU _).mpr (isSome_starOcc H hi)⟩⟩
  exact ⟨hGone, hGacyc, hGconn,
    RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions hM hGone hκG
      hGacyc,
    (RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions hM hGone hκG
      hGacyc).mpr ⟨hne, hGconn⟩⟩

/-- **C2, preservation.** If `R ⊎ u` has at most one partner per ray, an acyclic dependency graph,
every two stars reaching each other, and exactly one class, for `selectStable`, then
`Ex_{B₁}(R) ⊎ u` has at most one partner per ray, finitely many classes and exactly one class. -/
theorem preservation (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    let E := (rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u
    E.AtMostOnePartner selectStable ∧ E.FiniteClasses selectStable ∧ E.SingleClass selectStable := by
  intro E
  obtain ⟨hGone, -, -, hGfin, hGsc⟩ :=
    preservation_contracted hMGU hR hu hu₁ hone hacyc hconn hsc
  obtain ⟨e₀⟩ := execution_presentationEquivalent hMGU (R := R) (B := siteColours L₁)
  let e := (e₀.disjointUnion (RawConstellation.PresentationEquiv.refl u)).symm
  exact ⟨hGone.of_presentationEquiv e, hGfin.of_presentationEquiv e,
    RawConstellation.SingleClass.of_presentationEquiv e hGsc⟩

end Preservation

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
