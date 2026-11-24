import Experiments.LocalisedStellar.OneClassTrees
import Experiments.LocalisedStellar.UnionContraction
import TranscendentalSyntax.LinearCutTransport

/-!
# The localised stellar model: preservation and reflection of one class by partial execution

Executing one side of an interaction for the colours of some sites keeps its one class, and gives it
back, when the interaction is a tree, in the localised stellar model ((V0) in #58, C3). Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

**What it proves.** Let `R` be located, and let `u` be located with no ray at the sites of `L₁`.
Write `Ψ = contracted hMGU R (siteColours L₁)`, the execution of `R` for the colours of `L₁`, and
`Fr` for its free-ray presentation, with the rays uninstantiated
(`LocalisedStellar.UnionContraction`). Links, trees and classes of `R ⊎ u` and `Ψ ⊎ u` are for
`selectStable`.
- *No link is lost when `R ⊎ u` is solved* (`exists_linksSolved_contracted_union`). If `R` is a
  solvable forest for the colours of `L₁`, and one substitution per star solves the links of
  `R ⊎ u`, then one per star solves those of `Ψ ⊎ u`, and every link of `Fr ⊎ u` is one of `Ψ ⊎ u`.
- *Preservation.* If `R ⊎ u` has at most one partner per ray, no cycle, every star reaching every
  star and exactly one class, so does `Ψ ⊎ u`, which has finitely many classes:
  ```lean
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
        G.FiniteClasses selectStable ∧ G.SingleClass selectStable
  ```
  Such a union has bounded support and a solution of its links, and every union with at most one
  partner per ray, no cycle, bounded support and a solution of its links makes `R` a solvable forest
  for the colours of any `L₁` (`solvableForest_of_tree`).
- *Reflection.* If `R` is a solvable forest for the colours of `L₁`, `R ⊎ u` is acyclic, and
  `Ψ ⊎ u` has at most one partner per ray, every star reaching every star and exactly one class,
  then `R ⊎ u` has at most one partner per ray, finitely many classes and exactly one class, and no
  link is lost:
  ```lean
  theorem reflection_contracted (hR : Located L R) (hu : Located L' u)
      (hu₁ : u.NoSelectedRay (siteColours L₁)) {N : Nat}
      (H : SolvableForest R (siteColours L₁) N)
      (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
      (hGone : ((contracted hMGU R (siteColours L₁)).disjointUnion u).AtMostOnePartner
        selectStable)
      (hGconn : ∀ o o' : ((contracted hMGU R (siteColours L₁)).disjointUnion u).Occurrence,
        ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkReach selectStable
          o.val o'.val)
      (hGsc : ((contracted hMGU R (siteColours L₁)).disjointUnion u).SingleClass selectStable) :
      (R.disjointUnion u).AtMostOnePartner selectStable ∧
        (R.disjointUnion u).FiniteClasses selectStable ∧
        (R.disjointUnion u).SingleClass selectStable ∧
        ∀ a b, ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkedRefs selectStable
            a b →
          ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b
  ```
  The union `Ψ ⊎ u` has bounded support when `u` has (`exists_supportBelow_contracted_union`).

**The proof** (#58 issuecomment-7124530485 and issuecomment-7127004433).
- *Preservation.* A solution of `R ⊎ u` factors, on the stars of each class of `R`, through the
  principal solution of the class (`exists_factor_vertexSubst`). The factors solve the links of
  `Ψ ⊎ u`, and unify the instances of every two linked rays of `Fr ⊎ u`, so no link is lost. The
  tree then passes to `Fr ⊎ u` by contraction, and to `Ψ ⊎ u`, whose links are the same; a tree with
  a solution of its links has one class.
- *Reflection.* `Fr ⊎ u` is acyclic, and its subgraph `Ψ ⊎ u` connects all its stars, so the two
  have the same links (`linkedRefs_of_connected_of_acyclic`). At most one partner and connectivity
  come back along the contraction. The solution of `R ⊎ u` is the principal substitution of each
  star followed by the solution of `Ψ ⊎ u`.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, counted, and the
  dependency graph, its acyclicity and its reach.
- Item 2 [H4]: located rays and their links, through `LocalisedStellar.SiteColours`.
No universe, orthogonality, behaviour or test enters. Most general unifiers (`hMGU`, as in the
library's execution) are used wherever `Ψ` is mentioned.

**Changes from the research proofs.** The statements are those of the probes, with these renamings:
`linksSolvedBySubstitutions_left` (the probe's `linksSolved_left`),
`exists_linksSolved_contracted_union` (`preservation_links`) and
`exists_supportBelow_contracted_union` (`supportBelow_g`). The probes also state preservation and
reflection for the execution itself, in place of its presentation `Ψ` (`preservation`, `reflection`,
and `reflection_of_brief` with a hypothesis it does not use); these are not promoted.

**Scope.** Located constellations of `LocalisedStellar.Core`, under the library's ray-injective
execution, with one-class counting. Not ES2022 as printed, and no equivalence with ES2022's
semantics is claimed. Nothing is claimed for an `R ⊎ u` with a cycle, or with several classes.

**Not here.** The leftover rays at the sites of `L₁`, which have no partner in `Ψ ⊎ u` but may be
rays of it: `LocalisedStellar.Freezing` erases them. Statements of the research probes
`Probe/TreeExecutionPreservation.lean` and `Probe/TreeExecutionReflection.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## No link is lost when the whole interaction is solved -/

section Links

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}
  (H : SolvableForest R (siteColours L₁) N) (hR : Located L R) (hu : Located L' u)
  (hu₁ : u.NoSelectedRay (siteColours L₁))

/-- **A solution of `R ⊎ u` solves the links of `R` for `L₁`.** -/
theorem linksSolvedBySubstitutions_left {κ : Nat → Nat → Term signature}
    (hκ : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κ) :
    R.LinksSolvedBySubstitutions (siteColours L₁) (fun i => κ (2 * i)) :=
  fun s s' hd => hκ (s.relabel (RawConstellation.disjointUnion_even R u _))
    (s'.relabel (RawConstellation.disjointUnion_even R u _))
    (Dual.mono (siteColours_le_selectStable L₁) hd)

include H hR hu hu₁ in
/-- **No link is lost when `R ⊎ u` is solved.** Let `Ψ` be the contracted constellation of `R` for
the colours of `L₁`, and `Fr` the free-ray presentation. A solution `κ` of the links of `R ⊎ u`
factors, on the stars of each class of `R`, through the class's principal solution
(`exists_factor_vertexSubst`). So the factors solve the links of `Ψ ⊎ u`, and every link of `Fr ⊎ u`
is a link of `Ψ ⊎ u`: the instances of two linked free rays unify under the factors, as the rays do
under `κ`. -/
theorem exists_linksSolved_contracted_union {κ : Nat → Nat → Term signature}
    (hκ : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κ) :
    ∃ κG : Nat → Nat → Term signature,
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinksSolvedBySubstitutions
        selectStable κG ∧
      ∀ a b, ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b →
        ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs selectStable a b := by
  have C := unionContraction H hR hu hu₁
  have hκR : R.LinksSolvedBySubstitutions (siteColours L₁) (fun i => κ (2 * i)) :=
    linksSolvedBySubstitutions_left hκ
  let τ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁) →
      Nat → Term signature := fun d => Classical.choose (exists_factor_vertexSubst hMGU d hκR)
  have hτ : ∀ d v x, Term.subst (τ d) (vertexSubst hMGU d v x) =
      κ (2 * d.onRaw.presentation.map.vertex v) x :=
    fun d => Classical.choose_spec (exists_factor_vertexSubst hMGU d hκR)
  classical
  let κG : Nat → Nat → Term signature := fun k =>
    if k % 2 = 0 then
      (if h : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
          d.val.val.natCode = k / 2 then τ (Classical.choose h) else Term.var)
    else κ k
  -- the factors invert the principal substitutions
  have hspec : ∀ (a : Nat × Nat) (v : Term signature),
      (R.disjointUnion u).rayRef a.1 a.2 = some v → ∀ z,
        Term.subst (κG (unionIndex H a.1)) (unionSubst hMGU H a.1 z) = κ a.1 z := by
    intro a v ha z
    rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
    · obtain ⟨i, hi⟩ : ∃ i, a.1 = 2 * i := ⟨a.1 / 2, by omega⟩
      have hocc : ((R.disjointUnion u) (2 * i)).isSome := by
        rw [← hi]; exact RawConstellation.isSome_of_rayRef ha
      let o : R.Occurrence := ⟨i, by rwa [RawConstellation.disjointUnion_even] at hocc⟩
      rw [hi, unionIndex_even H i hocc, unionSubst_of_even hMGU H (by omega),
        show 2 * i / 2 = o.val by simp only [o]; omega,
        ← vertexSubst_eq_principalSubst hMGU H (o := o) (forestVertex_spec H o)]
      have hex : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
          d.val.val.natCode = 2 * (forestClass H o).val.val.natCode / 2 :=
        ⟨forestClass H o, by omega⟩
      have hκG : κG (2 * (forestClass H o).val.val.natCode) = τ (forestClass H o) := by
        simp only [κG]
        rw [ite_eq_left (by omega), dite_eq_left hex]
        congr 1
        exact RayInjectiveCorrectSaturatedDiagram.natCode_injective
          ((Classical.choose_spec hex).trans
            (show 2 * (forestClass H o).val.val.natCode / 2 =
              (forestClass H o).val.val.natCode by omega))
      rw [hκG, hτ, forestVertex_spec H o]
    · have hs : unionIndex H a.1 = a.1 := by
        unfold unionIndex
        rw [ite_eq_right (by omega)]
      rw [hs, unionSubst_of_odd hMGU H e]
      simp only [κG]
      rw [ite_eq_right (by omega)]
      rfl
  -- the principal instance of a ray that stays, under the factor, is the ray under `κ`
  have hfac : ∀ (a : Nat × Nat) (v : Term signature),
      (R.disjointUnion u).rayRef a.1 a.2 = some v →
        Term.subst (κG (unionIndex H a.1))
            (Term.underlying (Term.subst (unionSubst hMGU H a.1) v)) =
          Term.subst (κ a.1) (Term.underlying v) := by
    intro a v ha
    rw [underlying_subst_plain (plainTerm_unionSubst hMGU H a.1), SourceDualDescent.subst_subst]
    congr 1
    funext z
    exact hspec a v ha z
  -- each link of `Fr ⊎ u` lifts, and its rays' principal instances unify under the factors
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
    obtain ⟨a, b, v, w, ha, hb, hd, hvI, rfl, rfl⟩ :=
      unionContraction_lifts H hR hu hu₁ _ _ _ _ ha' hb' hd'
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
      hvI (C.closed _ _ _ _ hb ha hd.symm hw)
    have hsa : (unionRef R (siteColours L₁) a).1 = unionIndex H a.1 := C.star a v ha hd.1 hvI
    have hsb : (unionRef R (siteColours L₁) b).1 = unionIndex H b.1 := C.star b w hb hd.2.1 hwI
    refine ⟨v, w, unionSubst hMGU H a.1, unionSubst hMGU H b.1, plainTerm_unionSubst hMGU H a.1,
      plainTerm_unionSubst hMGU H b.1, Located.disjointUnion hR hu _ _ _ ha,
      Located.disjointUnion hR hu _ _ _ hb, hd, contracted_union_rayRef_unionRef hMGU H ha hvI,
      contracted_union_rayRef_unionRef hMGU H hb hwI, ?_⟩
    rw [hsa, hsb, hfac a v ha, hfac b w hb]
    exact linksSolvedBySubstitutions_refs hκ ha hb hd
  refine ⟨κG, linksSolvedBySubstitutions_of_refs fun a' b' y y' ha' hb' hd' => ?_,
    fun a' b' hl => ?_⟩
  · obtain ⟨v', w', hv', hw', hdvw⟩ :=
      freeRayExecution_union_linkedRefs_of_contracted hMGU ⟨y, y', ha', hb', hd'⟩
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

/-! ## Preservation -/

section Preservation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}

/-- **A solved forest `R ⊎ u` makes `R` a solvable forest** for the colours of any `L₁`. -/
theorem solvableForest_of_tree {N : Nat} (hN : (R.disjointUnion u).SupportBelow N)
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    {κ : Nat → Nat → Term signature}
    (hκ : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κ) :
    SolvableForest R (siteColours L₁) N :=
  ⟨supportBelow_left hN,
    RawConstellation.AtMostOnePartner.mono (siteColours_le_selectStable L₁)
      ((RawConstellation.RayEmbedding.inl R u).atMostOnePartner hone),
    (DependencyAcyclic.left_of_disjointUnion hacyc).mono (siteColours_le_selectStable L₁),
    ⟨_, linksSolvedBySubstitutions_left hκ⟩⟩

/-- **The contracted constellation beside `u` has bounded support**, if `u` has: it has one star
per class, finitely many. -/
theorem exists_supportBelow_contracted_union {N N' : Nat}
    (H : SolvableForest R (siteColours L₁) N) (hNu : u.SupportBelow N') :
    ∃ M, ((contracted hMGU R (siteColours L₁)).disjointUnion u).SupportBelow M := by
  obtain ⟨M, hM⟩ := exists_supportBelow_contracted hMGU H
  exact ⟨_, RawConstellation.SupportBelow.disjointUnion hM hNu⟩

/-- **Preservation**: let `R` and `u` be located, `u` with no ray at the sites of `L₁`. If `R ⊎ u`
has at most one partner per ray, no cycle, every star reaching every star and exactly one class, for
`selectStable`, then so does the union of `u` with the contracted constellation of `R` for the
colours of `L₁`, which has finitely many classes too. -/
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
  obtain ⟨κG, hκG, hHG⟩ := exists_linksSolved_contracted_union hMGU H hR hu hu₁ hκ
  have hGH := fun a b (h : G.LinkedRefs selectStable a b) =>
    freeRayExecution_union_linkedRefs_of_contracted hMGU h
  have hcacyc := (dependencyAcyclic_freeRayExecution_union_iff H hR hu hu₁).mp hacyc
  have hcone : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner
      selectStable := atMostOnePartner_freeRayExecution_union H hR hu hu₁ hone
  have hGone : G.AtMostOnePartner selectStable := atMostOnePartner_of_linkedRefs hGH hcone
  have hGacyc : DependencyAcyclic G selectStable :=
    DependencyAcyclic.of_linkedRefs (fun a b v w ha hb hd => hGH a b ⟨v, w, ha, hb, hd⟩) hcacyc
  have hGconn : ∀ o o' : G.Occurrence, G.LinkReach selectStable o.val o'.val := by
    intro o o'
    obtain ⟨i, hi, hik⟩ :=
      exists_unionIndex_eq H ((contracted_union_isSome_iff hMGU o.val).mp o.property)
    obtain ⟨j, hj, hjk⟩ :=
      exists_unionIndex_eq H ((contracted_union_isSome_iff hMGU o'.val).mp o'.property)
    have := linkReach_freeRayExecution_union H hR hu hu₁ (hconn ⟨i, hi⟩ ⟨j, hj⟩)
    rw [hik, hjk] at this
    exact RawConstellation.LinkReach.of_linkedRefs
      (fun a b v w ha hb hd => hHG a b ⟨v, w, ha, hb, hd⟩) this
  obtain ⟨M, hM⟩ := exists_supportBelow_contracted_union hMGU H
    (RawConstellation.SupportBelow.right hN)
  have hne : Nonempty G.Occurrence := by
    obtain ⟨⟨i, hi⟩⟩ := hsc.nonempty
    exact ⟨⟨_, (contracted_union_isSome_iff hMGU _).mpr (isSome_unionIndex H hi)⟩⟩
  exact ⟨hGone, hGacyc, hGconn,
    RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions hM hGone hκG
      hGacyc,
    (RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions hM hGone hκG
      hGacyc).mpr ⟨hne, hGconn⟩⟩

end Preservation

/-! ## Reflection -/

section Reflection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}

/-- **Reflection**: let `R` and `u` be located, `u` with no ray at the sites of `L₁`, and let `R` be
a solvable forest for the colours of `L₁` with `R ⊎ u` acyclic. If the union of `u` with the
contracted constellation `Ψ` of `R` has at most one partner per ray, every star reaching every star
and exactly one class, for `selectStable`, then `R ⊎ u` has at most one partner per ray, finitely
many classes and exactly one class. And no link is lost: every link of `Fr ⊎ u`, with the free-ray
presentation `Fr` in place of `Ψ`, is one of `Ψ ⊎ u`. -/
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
  have C := unionContraction H hR hu hu₁
  have hGH := fun a b (h : ((contracted hMGU R (siteColours L₁)).disjointUnion u).LinkedRefs
    selectStable a b) => freeRayExecution_union_linkedRefs_of_contracted hMGU h
  have hGH' := fun (a b : Nat × Nat) (v w : Term signature)
    (ha : ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef a.1 a.2 = some v)
    (hb : ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef b.1 b.2 = some w)
    (hd : Dual selectStable v w) => hGH a b ⟨v, w, ha, hb, hd⟩
  have hcacyc := (dependencyAcyclic_freeRayExecution_union_iff H hR hu hu₁).mp hacyc
  have hGacyc : DependencyAcyclic ((contracted hMGU R (siteColours L₁)).disjointUnion u)
      selectStable := DependencyAcyclic.of_linkedRefs hGH' hcacyc
  obtain ⟨M, hM⟩ := supportBelow_of_singleClass hGone hGsc hGconn
  obtain ⟨κG, hκG⟩ := hGone.exists_linksSolvedBySubstitutions_of_singleClass hM hGacyc hGsc hGconn
  -- no link is lost
  have hHG := linkedRefs_of_connected_of_acyclic hGH
    (fun a x hx =>
      let ⟨α, _, hα⟩ := contracted_union_rayRef_of_freeRayExecution hMGU hx; ⟨_, hα⟩)
    hcacyc (fun i j hi hj => hGconn ⟨i, hi⟩ ⟨j, hj⟩)
  have hcone : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner
      selectStable := atMostOnePartner_of_linkedRefs hHG hGone
  have hFone : (R.disjointUnion u).AtMostOnePartner selectStable :=
    atMostOnePartner_of_freeRayExecution_union H hR hu hu₁ hcone
  -- connectivity comes back
  have hFconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val := by
    intro o o'
    have h := hGconn
      ⟨_, (contracted_union_isSome_iff hMGU _).mpr (isSome_unionIndex H o.property)⟩
      ⟨_, (contracted_union_isSome_iff hMGU _).mpr (isSome_unionIndex H o'.property)⟩
    exact linkReach_of_freeRayExecution_union H hR hu hu₁
      (RawConstellation.LinkReach.of_linkedRefs hGH' h) o.property o'.property rfl rfl
  -- the solution of `R ⊎ u`: each star's principal substitution, then the solution of `Ψ ⊎ u`
  let κF : Nat → Nat → Term signature := fun i z =>
    Term.subst (κG (unionIndex H i)) (unionSubst hMGU H i z)
  have hunfold : ∀ (i : Nat) (t : Term signature),
      Term.subst (κF i) (Term.underlying t) =
        Term.subst (κG (unionIndex H i))
          (Term.underlying (Term.subst (unionSubst hMGU H i) t)) := by
    intro i t
    rw [underlying_subst_plain (plainTerm_unionSubst hMGU H i), SourceDualDescent.subst_subst]
  have hκF : (R.disjointUnion u).LinksSolvedBySubstitutions selectStable κF := by
    refine linksSolvedBySubstitutions_of_refs fun a b v w ha hb hd => ?_
    by_cases hvI : HasSelectedColour (siteColours L₁) v
    · -- a link for `L₁`: the principal substitutions solve it
      have hwI := C.closed _ _ _ _ ha hb hd hvI
      obtain ⟨ea, ha₂⟩ := rayRef_left_of_siteColours hu₁ ha hvI
      obtain ⟨eb, hb₂⟩ := rayRef_left_of_siteColours hu₁ hb hwI
      have he := principalSubst_solves hMGU H (a := (a.1 / 2, a.2)) (b := (b.1 / 2, b.2)) ha₂ hb₂
        ⟨hvI, hwI, hd.2.2⟩
      have hs : unionIndex H a.1 = unionIndex H b.1 := C.inside a b v w ha hb hd hvI
      rw [hunfold, hunfold, ← hs, underlying_subst_plain (plainTerm_unionSubst hMGU H a.1),
        underlying_subst_plain (plainTerm_unionSubst hMGU H b.1), unionSubst_of_even hMGU H ea,
        unionSubst_of_even hMGU H eb, he]
    · -- another link: it is not lost, and the solution of `Ψ ⊎ u` solves it
      have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
        hvI (C.closed _ _ _ _ hb ha hd.symm hw)
      obtain ⟨-, hca⟩ := unionRef_of_external H ha hvI
      obtain ⟨-, hcb⟩ := unionRef_of_external H hb hwI
      obtain ⟨y, y', hy, hy', hdy⟩ := hHG _ _ ⟨v, w, hca, hcb, hd⟩
      rw [contracted_union_rayRef_unionRef hMGU H ha hvI] at hy
      rw [contracted_union_rayRef_unionRef hMGU H hb hwI] at hy'
      cases hy
      cases hy'
      have := linksSolvedBySubstitutions_refs hκG (contracted_union_rayRef_unionRef hMGU H ha hvI)
        (contracted_union_rayRef_unionRef hMGU H hb hwI) hdy
      rw [C.star a v ha hd.1 hvI, C.star b w hb hd.2.1 hwI] at this
      rw [hunfold, hunfold]
      exact this
  have hFN := RawConstellation.SupportBelow.disjointUnion H.support
    (RawConstellation.SupportBelow.right hM)
  have hne : Nonempty (R.disjointUnion u).Occurrence := by
    obtain ⟨⟨k, hk⟩⟩ := hGsc.nonempty
    obtain ⟨i, hi, -⟩ := exists_unionIndex_eq H ((contracted_union_isSome_iff hMGU _).mp hk)
    exact ⟨⟨i, hi⟩⟩
  exact ⟨hFone,
    RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions hFN hFone hκF
      hacyc,
    (RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions hFN hFone hκF
      hacyc).mpr ⟨hne, hFconn⟩,
    hHG⟩

end Reflection

end TranscendentalSyntax.MLL.LocalisedStellar
