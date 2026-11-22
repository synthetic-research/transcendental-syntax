import TranscendentalSyntax.RelativeConnectives
import TranscendentalSyntax.LinearLocated
import Calibration.LocatedBehavioursExamples
import Calibration.StuckStarCounterexample
import Calibration.LinearLocatedExamples

/-! Probes for the Lemma 5.2 conditions study (#58, C3). Not for merge. -/

namespace TranscendentalSyntax.SourceStellar.L52Probe

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {S : Bool → Nat → Prop}

/-- Lemma 5.2's identity for one pair, on sets of entries. -/
def Lemma52Pair (S : Bool → Nat → Prop) (X Ψ : RawConstellation σ) : Prop :=
  rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU X S).disjointUnion Ψ) S =
    rayInjectiveExecutionEntries hMGU (X.disjointUnion Ψ) S

/-- P0: the identity gives `SeesExecution` for `⊥^1` too (main has it for `⊥^fin` only). -/
theorem seesExecution_one_of_lemma52Pair {X Ψ : RawConstellation σ}
    (h : Lemma52Pair hMGU S X Ψ) :
    SeesExecution (OrthogonalOne hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) X Ψ := by
  show SingleEntry (rayInjectiveExecutionEntries hMGU (X.disjointUnion Ψ) S) ↔
    SingleEntry (rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU X S).disjointUnion Ψ) S)
  rw [h]

/-- P1: #290's pair (links split, one partner per ray by `partner_of_dual`, no renaming links)
fails the identity. -/
theorem not_lemma52Pair_renaming
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists LocatedBehavioursExamples.σ (Fin n)) :
    ¬ Lemma52Pair hMGU LocatedBehavioursExamples.S LocatedBehavioursExamples.P
      LocatedBehavioursExamples.R :=
  fun h => LocatedBehavioursExamples.not_seesExecution hMGU
    (seesExecution_one_of_lemma52Pair hMGU h)

/-- P2: #291's stuck-star pair (located, links split, H1′) fails the identity. -/
theorem not_lemma52Pair_stuck
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists StuckStarCounterexample.σ (Fin n)) :
    ¬ Lemma52Pair hMGU StuckStarCounterexample.S StuckStarCounterexample.P
      StuckStarCounterexample.R :=
  fun h => StuckStarCounterexample.not_seesExecution hMGU (seesExecution_of_entries hMGU h)

/-- P3: a colour-separated linear pair satisfies the identity (#292). -/
theorem lemma52Pair_of_linearPair {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    {X Ψ : RawConstellation σ} (h : Λ.LinearPair S L X Ψ) : Lemma52Pair hMGU S X Ψ :=
  h.entries_eq hMGU

/-! P4: `LinearPair` depends on the union only, so it holds for every bracketing of a triple. -/

/-- Transfer a linear pair along a presentation of its union. -/
theorem linearPair_of_union {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    {X Ψ X' Ψ' : RawConstellation σ} (h : Λ.LinearPair S L X Ψ)
    (e : (X.disjointUnion Ψ).PresentationEquiv (X'.disjointUnion Ψ'))
    (hX' : X'.Objective) (hΨ' : Ψ'.Objective) : Λ.LinearPair S L X' Ψ' :=
  let ⟨_, hN⟩ := h.support
  ⟨h.opClosed, h.separated, hX', hΨ',
    RawConstellation.SupportBelow.exists_of_presentationEquiv e hN,
    RawConstellation.AtMostOnePartner.of_presentationEquiv e h.linear,
    Locations.LocatedAt.of_presentationEquiv e h.located⟩

variable {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop} {Φf Φa Φb : RawConstellation σ}

/-- P5: ES2022 Thm 5.20 (execution associativity), on sets of entries, for a triple whose union
(bracketed `(Φf ⊎ Φa) ⊎ Φb`) is a colour-separated linear pair. -/
theorem thm5_20_entries (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb) (hf : Φf.Objective)
    (ha : Φa.Objective) (hb : Φb.Objective) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S).disjointUnion Φb) S =
      rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S).disjointUnion Φf) S := by
  have e : ((Φf.disjointUnion Φa).disjointUnion Φb).PresentationEquiv
      ((Φa.disjointUnion Φb).disjointUnion Φf) :=
    (RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
      (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb))
  have h' := linearPair_of_union h e (ha.disjointUnion hb) hf
  rw [h.entries_eq hMGU, h'.entries_eq hMGU, rayInjectiveExecutionEntries_presentationEquiv hMGU e]

/-- P6: ES2022 Thm 5.21 (the trefoil) and Cor 5.22 (the adjunction) for `⊥^fin` on sets of
entries, for such a triple. -/
theorem trefoil_adjunction_fin (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hf : Φf.Objective) (ha : Φa.Objective) (hb : Φb.Objective) :
    (OrthogonalFin hMGU S Φf (Φa.disjointUnion Φb) ↔
        OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb) ∧
      (OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb ↔
        OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) Φf) := by
  have hP := isPole_normalisingEntries (S := S) hMGU
  refine ⟨((hP.rel_congr (RawConstellation.disjointUnion_assoc Φf Φa Φb)).symm).trans
    (h.seesExecution_orthogonalFin hMGU), ?_⟩
  unfold OrthogonalFin
  rw [thm5_20_entries hMGU h hf ha hb]

/-- P7: the same for `⊥^1` on sets of entries. -/
theorem trefoil_one (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hf : Φf.Objective) (ha : Φa.Objective) (hb : Φb.Objective) :
    OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb ↔
      OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) Φf := by
  unfold OrthogonalOne
  rw [thm5_20_entries hMGU h hf ha hb]

/-- P8: the trefoil and the adjunction for `⊥^fin` counting classes, for such a triple (no
hypothesis on classes: #292's `seesExecution_orthogonalFinClasses`). -/
theorem trefoil_adjunction_classes (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hf : Φf.Objective) (ha : Φa.Objective) (hb : Φb.Objective) :
    (OrthogonalFinClasses S Φf (Φa.disjointUnion Φb) ↔
        OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb) ∧
      (OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb ↔
        OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) Φf) := by
  have hP := isPole_normalisingClasses (σ := σ) (S := S)
  have e : ((Φf.disjointUnion Φa).disjointUnion Φb).PresentationEquiv
      ((Φa.disjointUnion Φb).disjointUnion Φf) :=
    (RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
      (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb))
  have h' := linearPair_of_union h e (ha.disjointUnion hb) hf
  have adj := ((hP.rel_congr (RawConstellation.disjointUnion_assoc Φf Φa Φb)).symm).trans
    (h.seesExecution_orthogonalFinClasses hMGU)
  refine ⟨adj, ?_⟩
  exact (h.seesExecution_orthogonalFinClasses hMGU).symm.trans
    ((hP.rel_congr e).trans (h'.seesExecution_orthogonalFinClasses hMGU))

/-- P11: ES2022 Thm 5.20 counting classes (multiplicities included), for such a triple with
finitely many classes. -/
theorem thm5_20_classes (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hf : Φf.Objective) (ha : Φa.Objective) (hb : Φb.Objective)
    (hc : ((Φf.disjointUnion Φa).disjointUnion Φb).FiniteClasses S) :
    (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S).disjointUnion Φb) S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S).disjointUnion Φf) S) := by
  have e : ((Φf.disjointUnion Φa).disjointUnion Φb).PresentationEquiv
      ((Φa.disjointUnion Φb).disjointUnion Φf) :=
    (RawConstellation.disjointUnion_assoc Φf Φa Φb).trans
      (RawConstellation.disjointUnion_comm Φf (Φa.disjointUnion Φb))
  have h' := linearPair_of_union h e (ha.disjointUnion hb) hf
  obtain ⟨e₁⟩ := h.execution_presentationEquivalent hMGU hc
  obtain ⟨e₂⟩ := h'.execution_presentationEquivalent hMGU
    (RawConstellation.FiniteClasses.of_presentationEquiv e hc)
  obtain ⟨e₃⟩ := rayInjectiveExecutionRaw_presentationEquiv (A := S) hMGU e
  exact ⟨e₁.trans (e₃.trans e₂.symm)⟩

end TranscendentalSyntax.SourceStellar.L52Probe

/-! P9: #290's pair has at most one partner for each ray, so linearity without renaming links
(candidate (b) alone) does not give the identity (P1). -/

namespace TranscendentalSyntax.SourceStellar.LocatedBehavioursExamples

theorem Q_atMostOnePartner : Q.AtMostOnePartner S := by
  intro i j j' r s s' hs hs'
  obtain ⟨kr, vr⟩ := Q_ray_cases r
  obtain ⟨ks, vs⟩ := Q_ray_cases s
  obtain ⟨ks', vs'⟩ := Q_ray_cases s'
  have h1 := partner_of_dual kr ks (.inl (vr ▸ vs ▸ hs))
  have h2 := partner_of_dual kr ks' (.inl (vr ▸ vs' ▸ hs'))
  have := h1.trans h2.symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem Dc_atMostOnePartner : Dc.AtMostOnePartner S :=
  fun r _ _ hs _ => (Dc_noSelectedRay r hs.1).elim

theorem union_atMostOnePartner : (P.disjointUnion R).AtMostOnePartner S :=
  RawConstellation.AtMostOnePartner.of_presentationEquiv
    ((RawConstellation.ofListAppend [starCE, starCA, starEB] [starD]).symm.trans
      (RawConstellation.ofListAppend [starCE, starCA] [starEB, starD]))
    (RawConstellation.AtMostOnePartner.disjointUnion Dc_noSelectedRay.noLinkAcross
      Q_atMostOnePartner Dc_atMostOnePartner)

end TranscendentalSyntax.SourceStellar.LocatedBehavioursExamples

/-! P10: relative to one pole, Prop 5.23 from left to right, with (L) at `Φf = ∅`, forces
`A ⊆ B`; so discharging (L) in `𝒰_SN` buys Prop 5.23 only for `A ⊆ B`. -/

namespace TranscendentalSyntax.SourceStellar.L52Probe

theorem prop5_23_forces_subset {σ : Signature} {U : PreBehaviour σ}
    {O : RawConstellation σ → RawConstellation σ → Prop} (hP : PreBehaviour.IsPole U O)
    {A B : PreBehaviour σ} (hAU : ∀ Φ, A Φ → U Φ) (hB : PreBehaviour.IsBehaviourIn U O B)
    {ex : RawConstellation σ → RawConstellation σ}
    (hL : ∀ Φa Φb, A Φa → PreBehaviour.orthogonalIn U O B Φb →
      SeesExecution O ex ((emptyConstellation σ).disjointUnion Φa) Φb)
    (h : ∀ Φf, PreBehaviour.limpIn U O A B Φf → ∀ Φa, A Φa → B (ex (Φf.disjointUnion Φa))) :
    ∀ Φ, A Φ → B Φ :=
  (hP.pretensor_orthogonalIn_subset_iff hAU hB).mp (hP.pretensor_subset_of_prop5_23 hB hL h)

end TranscendentalSyntax.SourceStellar.L52Probe

/-! P12: non-vacuity for a triple: `Φf = [−c(X), +e(X)]`, `Φa = [+c(X)]`, `Φb = [−e(X)]`, from
#292's `LinearLocatedExamples.pair`. -/

namespace TranscendentalSyntax.SourceStellar.L52Probe

open LocatedBehavioursExamples (σ S starCE starPC Λ)

theorem objective_of_equiv {σ : Signature} {Φ Φ' : RawConstellation σ}
    (e : Φ.PresentationEquiv Φ') (h : Φ.Objective) : Φ'.Objective := fun r => by
  have hv := e.symm.ray_value r
  have ho := h (e.symm.ray r)
  rw [hv] at ho
  exact ObjectiveRay.of_rename _ ho

theorem objective_left {σ : Signature} {X Y : RawConstellation σ}
    (h : (X.disjointUnion Y).Objective) : X.Objective := fun {a} u =>
  h (u.relabel (RawConstellation.disjointUnion_even X Y a))

theorem objective_right {σ : Signature} {X Y : RawConstellation σ}
    (h : (X.disjointUnion Y).Objective) : Y.Objective := fun {a} u =>
  h (u.relabel (RawConstellation.disjointUnion_odd X Y a))

noncomputable def splitP : LinearLocatedExamples.P.PresentationEquiv
    ((RawConstellation.ofList [starCE]).disjointUnion (RawConstellation.ofList [starPC])) :=
  RawConstellation.ofListAppend [starCE] [starPC]

theorem triple_pair : Λ.LinearPair S (fun _ => True)
    ((RawConstellation.ofList [starCE]).disjointUnion (RawConstellation.ofList [starPC]))
    LinearLocatedExamples.R :=
  linearPair_of_union LinearLocatedExamples.pair
    (splitP.disjointUnion (RawConstellation.PresentationEquiv.refl _))
    (objective_of_equiv splitP LinearLocatedExamples.P_objective)
    LinearLocatedExamples.R_objective

theorem split_objective :
    ((RawConstellation.ofList [starCE]).disjointUnion (RawConstellation.ofList [starPC])).Objective :=
  objective_of_equiv splitP LinearLocatedExamples.P_objective

theorem triple_trefoil (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    let Φf := RawConstellation.ofList [starCE]
    let Φa := RawConstellation.ofList [starPC]
    let Φb := LinearLocatedExamples.R
    (OrthogonalFin hMGU S Φf (Φa.disjointUnion Φb) ↔
        OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb) ∧
      (OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb ↔
        OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Φa.disjointUnion Φb) S) Φf) :=
  trefoil_adjunction_fin hMGU triple_pair (objective_left split_objective)
    (objective_right split_objective) LinearLocatedExamples.R_objective

end TranscendentalSyntax.SourceStellar.L52Probe
