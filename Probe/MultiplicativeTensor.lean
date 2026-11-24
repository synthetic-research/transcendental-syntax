import Probe.MultiplicativePar

/-!
# Probe (research only, #58 C3): the tensor of morphisms (M1)

Track M, stage M1: the tensor and the par of two morphisms of the localised stellar model, as
members, with their admissibility, and the comparison with the composite through the canonical
identity of `B ⊗ B'`. The setting is M0 (`Probe/MultiplicativePar.lean`), the tree of three members
(T3, `three_members_oneClassTree`), the admissible morphisms (I1–I3) and the category at the roots
(CAT, `Probe/AdmissibleCategory.lean`).

**The semantic `⊗`-rule** (`placed_tensor`). For arbitrary members `Φ` of `⊢ C, Γ`, with `C` at the
left child of `w`, and `Ψ` of `⊢ D, Δ`, with `D` at the right child, all apart, the union `Φ ⊎ Ψ` is
a member of `⊢ C ⊗ D, Γ, Δ`, with the tensor at `w`. No execution and no admissibility. A test of
`C ⊗ D` is a member of `⊢ C^⊥, D^⊥` at the children (M0), so the union with a test of the conclusion
is the one-class tree of three members with two cuts.

**The tensor and the par of two morphisms** (`tensor_isMorphism`, `par_isMorphism`). For
`f : A → B` at the left children of `s` and `t`, and `f' : A' → B'` at the right ones, the union
`f ⊎ f'` is a morphism `A ⊗ A' → B ⊗ B'` at `s` and `t`, and also `A ⅋ A' → B ⅋ B'`: the rule at the
output and M0 at the input, or the other way. It is admissible exactly when both are
(`tensor_isAdmissible_iff`, `par_isAdmissible_iff`), end by end
(`tensor_admissibleAt_input`, `tensor_admissibleAt_output`).

**The tensor's wires** `T` (`tensorWires`, `placed_tensorWires`, `tensorWires_equivalent`). The
canonical identity of `B ⊗ B'`, with `(B ⊗ B')^⊥` at `x`, is a member of `⊢ B^⊥, B'^⊥, B ⊗ B'`, with
the first two at the children of `x`, and presents the canonical identities of `B` and of `B'` side
by side.

**The composite of `T` with two members** (`tensorCut`), by two wired cuts, at `B` and at `B'`:
- it is a member of `⊢ Δ, Γ, B ⊗ B'`, for any members of `⊢ B, Γ` and `⊢ B', Δ` (`tensorCut_mem`),
  and a morphism `A ⊗ A' → B ⊗ B'` for two morphisms (`tensorCut_isMorphism`);
- it presents the union of the two members, each cut with the canonical identity of its own formula
  (`tensorCut_equivalent`, `tensorCut_equivalent_tensor`): the tensor of their *completions* at the
  output (`completion_isMorphism`). No admissibility is asked: each cut leaves the other side alone
  (C7a). So it is always admissible at its output, and admissible exactly when the two morphisms are
  admissible at their inputs (`tensorCut_isAdmissible_iff`);
- if the two members are admissible at `B` and at `B'`, it presents their union, with `B` and `B'`
  relocated to the children of `t` (`tensorCut_equivalent_union`, by `wiredCut_identity`, the left
  identity law with any context);
- for two morphisms, it is the relocated union, up to `PlainSiteEquivalent`, exactly when the two
  are admissible at their outputs (`tensorCut_plainSite_union_iff`).

So the tensor of morphisms is the union, for all morphisms; the composite through `T` is the tensor
of the completions, and is the union exactly for operands that are admissible at their outputs
(`Probe/MultiplicativeExamples.lean` has one that is not).

**At the roots** (`tensorMor`). The tensor of two morphisms at the roots `0` and `1` is the union of
the two, put under the left and the right branches (`childReloc`). It is a morphism, for the tensor
and for the par (`tensorMor_isMorphism`, `parMor_isMorphism`), admissible exactly when both are
(`tensorMor_isAdmissible_iff`, `parMor_isAdmissible_iff`), it respects the equality of morphisms
(`tensorMor_congr`), and it sends the canonical identities to the canonical identity
(`tensorMor_rootIdent`, `parMor_rootIdent`). On operands that are admissible at their outputs it is
the composite through `T`, at any fresh addresses, as a presentation
(`tensorCut_equivalent_tensorMor`).

`hMGU` is explicit where a membership uses M0 or T3, or an execution is mentioned. **Not claimed:**
interchange, so no functor; duality; symmetry and associativity of the tensor; units, which MLL here
has not. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL
without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.BlockFacts (placedSites_singleton placedSites_append)
open LocalisedStellar.CutWiring (etaWires wires etaWires_eq_ofPairs placed_etaWires
  relocate_etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_comm apart_of_index
  exists_moves_head relocate_congr_located)
open LocalisedStellar.FrozenCutCoherence (frozenCut frozenContraction_equivalent
  frozenContraction_disjointUnion_left frozenContraction_disjointUnion_right)
open LocalisedStellar.TreeExecution (siteColours noSelectedRay_of_apart)
open ProbeFormulaAssociativity (OneClassTree located_disjointUnion)
open ProbeFrozenCut (placed_perm placedApart_perm placedApart_of_snd_sublist
  three_members_oneClassTree IsMorphism IsAdmissible AdmissibleAt admissibleAt_iff_leafSign
  HasSiteRay hasSiteRay_disjointUnion wiredCut wiredCut_mem wiring placedApart_of_snd_perm
  frozenCut_congr frozenCut_wiring_equivalent canonicalIdentity_equivalent_wiring
  admissibleAt_relocate admissibleAt_plainSite admissibleAt_input admissibleAt_output comp_closure
  canonicalIdentity_isAdmissible movesBelow_of_moves_pair rootIdent relocate_eq_of_moves)

/-! ## The semantic tensor rule: unions of arbitrary members -/

section Rule

variable {C D : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **A one-class tree of two located constellations is an orthogonality.** -/
theorem orthogonal_of_oneClassTree {L : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : Located L X) (hY : Located L Y) (h : OneClassTree (X.disjointUnion Y)) :
    Orthogonal L X Y := by
  obtain ⟨d, hd⟩ := h.single
  exact ⟨⟨⟨h.supportBelow, h.partner, ⟨[d], fun d' => List.mem_singleton.mpr (hd d')⟩⟩,
    located_disjointUnion hX hY⟩, d, hd⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The semantic `⊗`-rule**: the union of any member of `⊢ C, Γ`, with `C` at the left child of
`w`, and any member of `⊢ D, Δ`, with `D` at the right child, is a member of `⊢ C ⊗ D, Γ, Δ`, with
the tensor at `w`. A test of `C ⊗ D` is a member of `⊢ C^⊥, D^⊥` at the children
(`tests_tensor_eq_placed`): the union, with a test of the conclusion, is the three-member tree of
the two members cut against it (T3). -/
theorem placed_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ Δ)))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((C, child w .left) :: Γ) Φ)
    (hΨ : placed ((D, child w .right) :: Δ) Ψ) :
    placed ((.tensor C D, w) :: (Γ ++ Δ)) (Φ.disjointUnion Ψ) := by
  have hap' : PlacedApart ((C, child w .left) :: (D.dual, child w .right) ::
      (Γ ++ ([] ++ Δ))) := placedApart_children hap
  have hLΦ : ∀ ℓ, placedSites ((C, child w .left) :: Γ) ℓ →
      placedSites ((.tensor C D, w) :: (Γ ++ Δ)) ℓ := fun ℓ h => by
    rw [← placedSites_tensor, placedSites_cons, placedSites_cons, placedSites_append]
    rw [placedSites_cons] at h
    exact h.elim .inl fun h => .inr (.inr (.inl h))
  have hLΨ : ∀ ℓ, placedSites ((D, child w .right) :: Δ) ℓ →
      placedSites ((.tensor C D, w) :: (Γ ++ Δ)) ℓ := fun ℓ h => by
    rw [← placedSites_tensor, placedSites_cons, placedSites_cons, placedSites_append]
    rw [placedSites_cons] at h
    exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))
  have hloc : Located (placedSites ((.tensor C D, w) :: (Γ ++ Δ))) (Φ.disjointUnion Ψ) :=
    located_disjointUnion (hΦ.1.2.mono hLΦ) (hΨ.1.2.mono hLΨ)
  have hsites : MLL.Apart (placedSites ((C, child w .left) :: Γ))
      (placedSites ((D, child w .right) :: Δ)) := by
    have p : ((C, child w .left) :: Γ ++ (D, child w .right) :: Δ).Perm
        ((C, child w .left) :: (D, child w .right) :: (Γ ++ Δ)) :=
      List.Perm.cons _ List.perm_middle
    exact ProbeBlockDecomposition.placedSites_append_apart
      (placedApart_perm p.symm (placedApart_children hap))
  refine ⟨(Universe.union hsites hΦ.1 hΨ.1).of_equiv
    (fun ℓ h => h.elim (hLΦ ℓ) (hLΨ ℓ)) (RawConstellation.PresentationEquiv.refl _), ?_⟩
  rintro _ ⟨t, T, ht, hT, rfl⟩
  have ht' : placed ((C.dual, child w .left) :: (D.dual, child w .right) :: []) t := by
    rw [← tests_tensor_eq_placed]
    exact ht
  have hΨ' : placed ((D.dual.dual, child w .right) :: Δ) Ψ := by
    rw [Formula.dual_dual]
    exact hΨ
  have tree := three_members_oneClassTree hMGU hap' hΦ ht' hΨ' hT
  have hTloc : Located (placedSites ((.tensor C D, w) :: (Γ ++ Δ))) (t.disjointUnion T) := by
    refine located_disjointUnion (ht.1.2.mono fun ℓ h => ?_)
      ((placedTests_located _ hT).mono fun ℓ h => ?_)
    · rw [placedSites_cons]
      exact .inl h
    · rw [placedSites_cons]
      exact .inr h
  -- `((Φ ⊎ t) ⊎ Ψ) ⊎ T`, regrouped
  refine orthogonal_of_oneClassTree hTloc hloc (tree.of_presentationEquiv ?_)
  exact ((((RawConstellation.disjointUnion_comm Φ t).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ)).trans
      (RawConstellation.disjointUnion_assoc t Φ Ψ)).disjointUnion
        (RawConstellation.PresentationEquiv.refl T)).trans
    ((RawConstellation.disjointUnion_assoc t (Φ.disjointUnion Ψ) T).trans
      (((RawConstellation.PresentationEquiv.refl t).disjointUnion
        (RawConstellation.disjointUnion_comm (Φ.disjointUnion Ψ) T)).trans
        (RawConstellation.disjointUnion_assoc t T (Φ.disjointUnion Ψ)).symm))

end Rule

/-! ## The tensor and the par of two morphisms -/

section Morphisms

variable {A A' B B' : Formula} {s t : SequentVertex} {f f' g g' : RawConstellation signature}

theorem placedApart_pair {X Y : Formula} (h : MLL.Apart (Below s) (Below t)) :
    PlacedApart [(X, s), (Y, t)] :=
  List.pairwise_cons.mpr ⟨fun d hd => by
    rw [List.mem_singleton.mp hd]
    exact h, List.pairwise_singleton _ _⟩

/-- **Two pairs of children of two apart addresses make an apart placement.** -/
theorem placedApart_four {X X' Y Y' : Formula} (h : MLL.Apart (Below s) (Below t)) :
    PlacedApart [(X, child s .left), (X', child s .right), (Y, child t .left),
      (Y', child t .right)] := by
  have h₁ : PlacedApart ((X, s) :: [(Y, child t .left), (Y', child t .right)]) :=
    List.pairwise_cons.mpr ⟨fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact apart_comm (apart_child (apart_comm h))
      · rw [List.mem_singleton.mp hd]
        exact apart_comm (apart_child (apart_comm h)),
      placedApart_pair (apart_children t)⟩
  exact placedApart_children h₁

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The tensor of two morphisms, as a member**: for `f : A → B` at the left children of `s` and
`t`, and `f' : A' → B'` at the right ones, the union of `f` and `f'` is a morphism
`A ⊗ A' → B ⊗ B'` at `s` and `t`. No admissibility is asked. -/
theorem tensor_isMorphism (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    IsMorphism (.tensor A A') (.tensor B B') s t (f.disjointUnion f') := by
  refine ⟨placedApart_pair hst, ?_⟩
  have hap : PlacedApart ((.tensor B B', t) ::
      ([(A.dual, child s .left)] ++ [(A'.dual, child s .right)])) :=
    List.pairwise_cons.mpr ⟨fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact apart_comm (apart_child hst)
      · rw [List.mem_singleton.mp hd]
        exact apart_comm (apart_child hst),
      placedApart_pair (apart_children s)⟩
  have h := placed_tensor hMGU hap (placed_perm (List.Perm.swap _ _ _) hf.mem)
    (placed_perm (List.Perm.swap _ _ _) hf'.mem)
  have h' : placed ((A.dual, child s .left) :: (A'.dual, child s .right) ::
      [(.tensor B B', t)]) (f.disjointUnion f') :=
    placed_perm (List.perm_append_singleton (Formula.tensor B B', t)
      [(A.dual, child s .left), (A'.dual, child s .right)]).symm h
  rw [placed_par_cons hMGU (placedApart_pair hst)] at h'
  exact h'

include hMGU in
/-- **The par of two morphisms, as a member**: the same union is a morphism `A ⅋ A' → B ⅋ B'`. -/
theorem par_isMorphism (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    IsMorphism (.par A A') (.par B B') s t (f.disjointUnion f') := by
  refine ⟨placedApart_pair hst, ?_⟩
  have hap : PlacedApart ((.tensor A.dual A'.dual, s) ::
      ([(B, child t .left)] ++ [(B', child t .right)])) :=
    List.pairwise_cons.mpr ⟨fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact apart_comm (apart_child (apart_comm hst))
      · rw [List.mem_singleton.mp hd]
        exact apart_comm (apart_child (apart_comm hst)),
      placedApart_pair (apart_children t)⟩
  have h := placed_tensor hMGU hap hf.mem hf'.mem
  have e := placed_par_middle hMGU (C := B) (D := B') (w := t)
    (Γ := [(Formula.tensor A.dual A'.dual, s)]) (Δ := []) (placedApart_pair hst)
  rw [← show placed ([(Formula.tensor A.dual A'.dual, s)] ++ [(Formula.par B B', t)]) =
    placed [((Formula.par A A').dual, s), (.par B B', t)] from rfl, ← e]
  exact h

end Morphisms

/-! ## Admissibility of a union at a tensor and at a par -/

section Admissible

variable {C D : Formula} {w : SequentVertex} {Φ Ψ : RawConstellation signature}

/-- **The sign of a leaf of the left premise.** -/
theorem leafSign_left {ℓ : StableSite} (h : formulaSites C (child w .left) ℓ) :
    leafSign (.tensor C D) w ℓ = leafSign C (child w .left) ℓ ∧
      leafSign (.par C D) w ℓ = leafSign C (child w .left) ℓ := by
  have hD : isNegativeLeaf D (child w .right) ℓ = false :=
    isNegativeLeaf_of_not_formulaSites _ _ _ fun h' => formulaSites_apart C D w ℓ h h'
  constructor <;> simp only [leafSign, isNegativeLeaf, hD, Bool.or_false]

/-- **And of the right one.** -/
theorem leafSign_right {ℓ : StableSite} (h : formulaSites D (child w .right) ℓ) :
    leafSign (.tensor C D) w ℓ = leafSign D (child w .right) ℓ ∧
      leafSign (.par C D) w ℓ = leafSign D (child w .right) ℓ := by
  have hC : isNegativeLeaf C (child w .left) ℓ = false :=
    isNegativeLeaf_of_not_formulaSites _ _ _ fun h' => formulaSites_apart C D w ℓ h' h
  constructor <;> simp only [leafSign, isNegativeLeaf, hC, Bool.false_or]

/-- **A union is admissible at a connective exactly when each part is at its premise**, when neither
part has an active ray at the other's. The connective is either one: `sign` is its leaf sign. -/
theorem admissible_union {sign : StableSite → Bool}
    (hl : ∀ ℓ, formulaSites C (child w .left) ℓ → sign ℓ = leafSign C (child w .left) ℓ)
    (hr : ∀ ℓ, formulaSites D (child w .right) ℓ → sign ℓ = leafSign D (child w .right) ℓ)
    (hΦ : ∀ s ℓ, formulaSites D (child w .right) ℓ → ¬ HasSiteRay Φ s ℓ)
    (hΨ : ∀ s ℓ, formulaSites C (child w .left) ℓ → ¬ HasSiteRay Ψ s ℓ) :
    (∀ ℓ, sitesUnion (formulaSites C (child w .left)) (formulaSites D (child w .right)) ℓ →
        ∀ s, (HasSiteRay (Φ.disjointUnion Ψ) s ℓ ↔ s = sign ℓ)) ↔
      AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Ψ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  constructor
  · intro h
    refine ⟨fun ℓ hℓ s => ?_, fun ℓ hℓ s => ?_⟩
    · rw [← hl ℓ hℓ, ← h ℓ (.inl hℓ) s, hasSiteRay_disjointUnion]
      exact ⟨.inl, fun h => h.resolve_right (hΨ s ℓ hℓ)⟩
    · rw [← hr ℓ hℓ, ← h ℓ (.inr hℓ) s, hasSiteRay_disjointUnion]
      exact ⟨.inr, fun h => h.resolve_left (hΦ s ℓ hℓ)⟩
  · rintro ⟨hC, hD⟩ ℓ (hℓ | hℓ) s
    · rw [hl ℓ hℓ, ← hC ℓ hℓ s, hasSiteRay_disjointUnion]
      exact ⟨fun h => h.resolve_right (hΨ s ℓ hℓ), .inl⟩
    · rw [hr ℓ hℓ, ← hD ℓ hℓ s, hasSiteRay_disjointUnion]
      exact ⟨fun h => h.resolve_left (hΦ s ℓ hℓ), .inr⟩

/-- **At a tensor.** -/
theorem admissibleAt_tensor (hΦ : ∀ s ℓ, formulaSites D (child w .right) ℓ → ¬ HasSiteRay Φ s ℓ)
    (hΨ : ∀ s ℓ, formulaSites C (child w .left) ℓ → ¬ HasSiteRay Ψ s ℓ) :
    AdmissibleAt (.tensor C D) w (Φ.disjointUnion Ψ) ↔
      AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Ψ := by
  rw [admissibleAt_iff_leafSign]
  exact admissible_union (fun _ h => (leafSign_left h).1) (fun _ h => (leafSign_right h).1) hΦ hΨ

/-- **At a par.** -/
theorem admissibleAt_par (hΦ : ∀ s ℓ, formulaSites D (child w .right) ℓ → ¬ HasSiteRay Φ s ℓ)
    (hΨ : ∀ s ℓ, formulaSites C (child w .left) ℓ → ¬ HasSiteRay Ψ s ℓ) :
    AdmissibleAt (.par C D) w (Φ.disjointUnion Ψ) ↔
      AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Ψ := by
  rw [admissibleAt_iff_leafSign]
  exact admissible_union (fun _ h => (leafSign_left h).2) (fun _ h => (leafSign_right h).2) hΦ hΨ

variable {A A' B B' : Formula} {s t : SequentVertex} {f f' : RawConstellation signature}

/-- **A morphism has no active ray below an address apart from its two.** -/
theorem IsMorphism.no_siteRay {u v x : SequentVertex} {E : Formula} (hf : IsMorphism A B u v f)
    (hu : MLL.Apart (Below x) (Below u)) (hv : MLL.Apart (Below x) (Below v)) (b : Bool)
    (ℓ : StableSite) (hℓ : formulaSites E x ℓ) : ¬ HasSiteRay f b ℓ := by
  intro h
  have h' := h.mem hf.mem.1.2
  rw [placedSites_cons, placedSites_singleton] at h'
  rcases h' with h' | h'
  · exact hu ℓ (formulaSites_below _ _ hℓ) (formulaSites_below _ _ h')
  · exact hv ℓ (formulaSites_below _ _ hℓ) (formulaSites_below _ _ h')

/-- **The four children are apart.** -/
theorem apart_children_four (hst : MLL.Apart (Below s) (Below t)) (b b' : Branch) :
    MLL.Apart (Below (child s b)) (Below (child t b')) :=
  apart_child (apart_comm (apart_child (apart_comm hst)))

/-- **The union is admissible at the input of the tensor** exactly when the two morphisms are at
theirs. -/
theorem tensor_admissibleAt_input (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    AdmissibleAt (Formula.tensor A A').dual s (f.disjointUnion f') ↔
      AdmissibleAt A.dual (child s .left) f ∧ AdmissibleAt A'.dual (child s .right) f' :=
  admissibleAt_par
    (fun b ℓ h => IsMorphism.no_siteRay hf (apart_comm (apart_children s))
      (apart_children_four hst _ _) b ℓ h)
    (fun b ℓ h => IsMorphism.no_siteRay hf' (apart_children s)
      (apart_children_four hst _ _) b ℓ h)

/-- **And at its output.** -/
theorem tensor_admissibleAt_output (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    AdmissibleAt (.tensor B B') t (f.disjointUnion f') ↔
      AdmissibleAt B (child t .left) f ∧ AdmissibleAt B' (child t .right) f' :=
  admissibleAt_tensor
    (fun b ℓ h => IsMorphism.no_siteRay hf (apart_children_four (apart_comm hst) _ _)
      (apart_comm (apart_children t)) b ℓ h)
    (fun b ℓ h => IsMorphism.no_siteRay hf' (apart_children_four (apart_comm hst) _ _)
      (apart_children t) b ℓ h)

/-- **The same at the par of the two.** -/
theorem par_admissibleAt_input (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    AdmissibleAt (Formula.par A A').dual s (f.disjointUnion f') ↔
      AdmissibleAt A.dual (child s .left) f ∧ AdmissibleAt A'.dual (child s .right) f' :=
  admissibleAt_tensor
    (fun b ℓ h => IsMorphism.no_siteRay hf (apart_comm (apart_children s))
      (apart_children_four hst _ _) b ℓ h)
    (fun b ℓ h => IsMorphism.no_siteRay hf' (apart_children s)
      (apart_children_four hst _ _) b ℓ h)

theorem par_admissibleAt_output (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    AdmissibleAt (.par B B') t (f.disjointUnion f') ↔
      AdmissibleAt B (child t .left) f ∧ AdmissibleAt B' (child t .right) f' :=
  admissibleAt_par
    (fun b ℓ h => IsMorphism.no_siteRay hf (apart_children_four (apart_comm hst) _ _)
      (apart_comm (apart_children t)) b ℓ h)
    (fun b ℓ h => IsMorphism.no_siteRay hf' (apart_children_four (apart_comm hst) _ _)
      (apart_children t) b ℓ h)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The tensor of two morphisms is admissible exactly when both are.** -/
theorem tensor_isAdmissible_iff (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    IsAdmissible (.tensor A A') (.tensor B B') s t (f.disjointUnion f') ↔
      IsAdmissible A B (child s .left) (child t .left) f ∧
        IsAdmissible A' B' (child s .right) (child t .right) f' := by
  constructor
  · intro h
    have hi := (tensor_admissibleAt_input hst hf hf').mp h.input
    have ho := (tensor_admissibleAt_output hst hf hf').mp h.output
    exact ⟨⟨hf, hi.1, ho.1⟩, hf', hi.2, ho.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨tensor_isMorphism hMGU hst hf hf',
      (tensor_admissibleAt_input hst hf hf').mpr ⟨h.input, h'.input⟩,
      (tensor_admissibleAt_output hst hf hf').mpr ⟨h.output, h'.output⟩⟩

include hMGU in
/-- **And so is their par.** -/
theorem par_isAdmissible_iff (hst : MLL.Apart (Below s) (Below t))
    (hf : IsMorphism A B (child s .left) (child t .left) f)
    (hf' : IsMorphism A' B' (child s .right) (child t .right) f') :
    IsAdmissible (.par A A') (.par B B') s t (f.disjointUnion f') ↔
      IsAdmissible A B (child s .left) (child t .left) f ∧
        IsAdmissible A' B' (child s .right) (child t .right) f' := by
  constructor
  · intro h
    have hi := (par_admissibleAt_input hst hf hf').mp h.input
    have ho := (par_admissibleAt_output hst hf hf').mp h.output
    exact ⟨⟨hf, hi.1, ho.1⟩, hf', hi.2, ho.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨par_isMorphism hMGU hst hf hf',
      (par_admissibleAt_input hst hf hf').mpr ⟨h.input, h'.input⟩,
      (par_admissibleAt_output hst hf hf').mpr ⟨h.output, h'.output⟩⟩

end Admissible

/-! ## The wires of the tensor -/

section Wires

variable {B B' : Formula} {x t : SequentVertex}

/-- **The tensor's wires**: the canonical identity of `B ⊗ B'`, with `(B ⊗ B')^⊥` at `x` and
`B ⊗ B'` at `t`. Read at the children of `x`, it has the conclusions `B^⊥`, `B'^⊥`, `B ⊗ B'`. -/
noncomputable abbrev tensorWires (B B' : Formula) (x t : SequentVertex) :
    RawConstellation signature :=
  etaWires (Formula.tensor B B').dual x t

/-- **The tensor's wires are those of the two formulas, side by side.** -/
theorem tensorWires_equivalent (B B' : Formula) (x t : SequentVertex) :
    (tensorWires B B' x t).PresentationEquivalent
      ((etaWires B.dual (child x .left) (child t .left)).disjointUnion
        (etaWires B'.dual (child x .right) (child t .right))) := by
  show (etaWires (Formula.par B.dual B'.dual) x t).PresentationEquivalent _
  rw [etaWires_eq_ofPairs, etaWires_eq_ofPairs, etaWires_eq_ofPairs]
  show (ofPairs (((wires B.dual _ _) ++ (wires B'.dual _ _)).map oneLinkPair)
    ).PresentationEquivalent _
  rw [List.map_append]
  exact ⟨ofPairsAppend _ _⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The tensor's wires, as a member of `⊢ B^⊥, B'^⊥, B ⊗ B'`**: by the merge, at the children of
`x`. -/
theorem placed_tensorWires (hxt : MLL.Apart (Below x) (Below t)) :
    placed [(B.dual, child x .left), (B'.dual, child x .right), (.tensor B B', t)]
      (tensorWires B B' x t) := by
  have h := placed_etaWires (Formula.tensor B B').dual hxt
  rw [Formula.dual_dual] at h
  rw [placed_par_cons hMGU (C := B.dual) (D := B'.dual) (w := x) (Θ := [(Formula.tensor B B', t)])
    (placedApart_pair hxt)]
  exact h

end Wires

/-! ## The composite of the tensor's wires with two members -/

section Composite

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' : Formula} {a a' b b' s t x : SequentVertex} {Γ Δ : Placement}
  {f f' : RawConstellation signature}

/-- **The composite of the tensor's wires** (at `x` and `t`) with `f`, whose `B` is at `b`, and
`f'`, whose `B'` is at `b'`, by two wired cuts: with `f` at the left child of `x`, and with `f'` at
the right child. -/
noncomputable abbrev tensorCut (B B' : Formula) (b b' x t : SequentVertex)
    (f f' : RawConstellation signature) : RawConstellation signature :=
  wiredCut hMGU B' b' (child x .right) f'
    (wiredCut hMGU B b (child x .left) f (tensorWires B B' x t))

/-- **The addresses of the two cuts of the composite.** -/
theorem tensorCut_apart
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ))) :
    PlacedApart ((B, b) :: (B, child x .left) :: (Γ ++ [(B'.dual, child x .right),
        (.tensor B B', t)])) ∧
      PlacedApart ((B', b') :: (B', child x .right) :: (Δ ++ (Γ ++ [(.tensor B B', t)]))) := by
  -- the children of `x` in the place of `x`
  have h₀ : PlacedApart ((B, b) :: (B', b') :: (B, child x .left) :: (B', child x .right) ::
      (.tensor B B', t) :: (Γ ++ Δ)) := by
    have p : ((B, b) :: (B', b') :: (Formula.tensor B B', x) :: (Formula.tensor B B', t) ::
        (Γ ++ Δ)).Perm ((Formula.tensor B B', x) :: (B, b) :: (B', b') ::
          (Formula.tensor B B', t) :: (Γ ++ Δ)) :=
      List.perm_middle (l₁ := [(B, b), (B', b')])
    have h₁ : PlacedApart ((B, child x .left) :: (B', child x .right) :: (B, b) :: (B', b') ::
        (Formula.tensor B B', t) :: (Γ ++ Δ)) := placedApart_children (placedApart_perm p hap)
    exact placedApart_perm (List.perm_append_comm_assoc [(B, child x .left),
      (B', child x .right)] [(B, b), (B', b')] ((Formula.tensor B B', t) :: (Γ ++ Δ))) h₁
  have key : ∀ {l : List SequentVertex}, l.Sublist (b :: b' :: child x .left :: child x .right ::
      t :: (Γ.map Prod.snd ++ Δ.map Prod.snd)) → ∀ {Θ : Placement}, (Θ.map Prod.snd).Perm l →
      PlacedApart Θ := by
    intro l hl Θ hΘ
    have hs : (l.map fun v => (B, v)).map Prod.snd = l := by
      rw [List.map_map]
      exact List.map_id _
    have : PlacedApart (l.map fun v => (B, v)) := placedApart_of_snd_sublist (by
      rw [hs]
      simpa only [List.map_cons, List.map_append] using hl) h₀
    exact placedApart_of_snd_perm this (by rw [hs]; exact hΘ.symm)
  constructor
  · refine key (l := b :: child x .left :: child x .right :: t :: Γ.map Prod.snd)
      (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.sublist_append_left _ _)))))) ?_
    simp only [List.map_cons, List.map_append, List.map_nil]
    exact .cons _ (.cons _ List.perm_append_comm)
  · refine key (l := b' :: child x .right :: t :: (Γ.map Prod.snd ++ Δ.map Prod.snd))
      (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _))))) ?_
    simp only [List.map_cons, List.map_append, List.map_nil]
    refine .cons _ (.cons _ ?_)
    refine (List.perm_append_comm (l₁ := Δ.map Prod.snd)).trans ?_
    rw [List.append_assoc]
    exact (List.perm_middle (l₁ := Γ.map Prod.snd) (a := t) (l₂ := Δ.map Prod.snd))

/-- **The composite, as a member**: for `f` of `⊢ B, Γ` and `f'` of `⊢ B', Δ`, the composite is a
member of `⊢ Δ, Γ, B ⊗ B'`: the closure of the wired cut, twice. -/
theorem tensorCut_mem
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ)))
    (hf : placed ((B, b) :: Γ) f) (hf' : placed ((B', b') :: Δ) f') :
    placed (Δ ++ (Γ ++ [(.tensor B B', t)])) (tensorCut hMGU B B' b b' x t f f') := by
  obtain ⟨h₁, h₂⟩ := tensorCut_apart hap
  have hxt : MLL.Apart (Below x) (Below t) := hap.tail.tail.head _ List.mem_cons_self
  have hT := placed_tensorWires hMGU (B := B) (B' := B') hxt
  have hY : placed (Γ ++ [(B'.dual, child x .right), (.tensor B B', t)])
      (wiredCut hMGU B b (child x .left) f (tensorWires B B' x t)) :=
    wiredCut_mem hMGU (Γ := Γ) (Δ₀ := [(B'.dual, child x .right), (.tensor B B', t)]) h₁ hf hT
  have hY' : placed ((B'.dual, child x .right) :: (Γ ++ [(.tensor B B', t)]))
      (wiredCut hMGU B b (child x .left) f (tensorWires B B' x t)) :=
    placed_perm List.perm_middle hY
  exact wiredCut_mem hMGU (Γ := Δ) (Δ₀ := Γ ++ [(.tensor B B', t)]) h₂ hf' hY'

/-- **The wires of one formula have no ray at sites apart from their two ends.** -/
theorem etaWires_noSelectedRay {C : Formula} {u v : SequentVertex} {L : StableSite → Prop}
    (huv : MLL.Apart (Below u) (Below v)) (hu : ∀ ℓ, L ℓ → ¬ formulaSites C u ℓ)
    (hv : ∀ ℓ, L ℓ → ¬ formulaSites C v ℓ) :
    (etaWires C.dual u v).NoSelectedRay (siteColours L) := by
  refine noSelectedRay_of_apart (L₂₃ := placedSites [(C.dual, u), (C.dual.dual, v)])
    (fun ℓ hL h => ?_) (placed_etaWires C.dual huv).1.2
  rw [placedSites_cons, placedSites_singleton, formulaSites_dual, formulaSites_dual,
    formulaSites_dual] at h
  exact h.elim (hu ℓ hL) (hv ℓ hL)

/-- **The composite is the union of the two composites with the canonical identities**, as a
presentation: `f` followed by the identity of `B`, beside `f'` followed by the identity of `B'`. No
admissibility is asked. The tensor's wires are those of `B` and `B'` side by side
(`tensorWires_equivalent`), and each of the two cuts leaves the other side alone (C7a). -/
theorem tensorCut_equivalent
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ)))
    (hf : placed ((B, b) :: Γ) f) :
    (tensorCut hMGU B B' b b' x t f f').PresentationEquivalent
      ((wiredCut hMGU B b (child x .left) f
          (etaWires B.dual (child x .left) (child t .left))).disjointUnion
        (wiredCut hMGU B' b' (child x .right) f'
          (etaWires B'.dual (child x .right) (child t .right)))) := by
  obtain ⟨h₁, h₂⟩ := tensorCut_apart hap
  have hxt : MLL.Apart (Below x) (Below t) := hap.tail.tail.head _ List.mem_cons_self
  have hchild : ∀ d d' : Branch, MLL.Apart (Below (child x d)) (Below (child t d')) :=
    apart_children_four hxt
  -- the wires of `B'` have no ray at `B` at the left child of `x`
  have hT₂ : (etaWires B'.dual (child x .right) (child t .right)).NoSelectedRay
      (siteColours (formulaSites B (child x .left))) :=
    etaWires_noSelectedRay (hchild _ _)
      (fun ℓ h h' => apart_children x ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h'))
      (fun ℓ h h' => hchild .left .right ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h'))
  -- the first cut leaves them alone
  obtain ⟨e₁⟩ : (wiredCut hMGU B b (child x .left) f (tensorWires B B' x t)).PresentationEquivalent
      ((wiredCut hMGU B b (child x .left) f
        (etaWires B.dual (child x .left) (child t .left))).disjointUnion
          (etaWires B'.dual (child x .right) (child t .right))) := by
    obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites B (child x .left))
      ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites B b) f
        (wiring B b (child x .left)))⟩ (tensorWires_equivalent B B' x t)
    obtain ⟨c⟩ := frozenContraction_equivalent hMGU (L := formulaSites B (child x .left))
      ⟨(RawConstellation.disjointUnion_assoc (frozenCut hMGU (formulaSites B b) f
        (wiring B b (child x .left))) (etaWires B.dual (child x .left) (child t .left))
        (etaWires B'.dual (child x .right) (child t .right))).symm⟩
    obtain ⟨d⟩ := frozenContraction_disjointUnion_right hMGU (X := (frozenCut hMGU
      (formulaSites B b) f (wiring B b (child x .left))).disjointUnion
        (etaWires B.dual (child x .left) (child t .left))) hT₂
    exact ⟨(a.trans c).trans d⟩
  -- the first composite has no ray at `B'` at the right child of `x`
  have hZ : placed (Γ ++ [(B, child t .left)]) (wiredCut hMGU B b (child x .left) f
      (etaWires B.dual (child x .left) (child t .left))) := by
    have hT : placed [(B.dual, child x .left), (B, child t .left)]
        (etaWires B.dual (child x .left) (child t .left)) := by
      have h := placed_etaWires B.dual (hchild .left .left)
      rwa [Formula.dual_dual] at h
    refine wiredCut_mem hMGU (Γ := Γ) (Δ₀ := [(B, child t .left)]) ?_ hf hT
    have h₃ : PlacedApart ((B, b) :: (B, child x .left) :: (Γ ++ [(.tensor B B', t)])) :=
      placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append, List.map_nil]
        exact .cons_cons _ (.cons_cons _ ((List.Sublist.refl _).append (.cons _
          (List.Sublist.refl _))))) h₁
    have p : ((B, b) :: (B, child x .left) :: (Γ ++ [(Formula.tensor B B', t)])).Perm
        ((Formula.tensor B B', t) :: (B, b) :: (B, child x .left) :: Γ) :=
      (List.perm_append_singleton (Formula.tensor B B', t)
        ((B, b) :: (B, child x .left) :: Γ))
    have h₄ : PlacedApart ((B, child t .left) :: (B', child t .right) :: (B, b) ::
        (B, child x .left) :: Γ) := placedApart_children (placedApart_perm p h₃)
    have h₅ : PlacedApart ((B, child t .left) :: (B, b) :: (B, child x .left) :: Γ) :=
      h₄.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
    exact placedApart_perm (List.perm_append_singleton (B, child t .left)
      ((B, b) :: (B, child x .left) :: Γ)).symm h₅
  have hZn : (wiredCut hMGU B b (child x .left) f
      (etaWires B.dual (child x .left) (child t .left))).NoSelectedRay
        (siteColours (formulaSites B' (child x .right))) := by
    refine noSelectedRay_of_apart (fun ℓ h h' => ?_) hZ.1.2
    have hΓ := (h₂.tail.head)
    rw [placedSites_append, placedSites_singleton] at h'
    rcases h' with ⟨c, hc, hℓ⟩ | h'
    · exact hΓ c (List.mem_append_right _ (List.mem_append_left _ hc)) ℓ
        (formulaSites_below _ _ h) (formulaSites_below _ _ hℓ)
    · exact hchild .right .left ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h')
  -- the second cut leaves it alone
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites B' (child x .right))
    ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites B' b') f'
      (wiring B' b' (child x .right)))⟩ ⟨e₁⟩
  obtain ⟨c⟩ := frozenContraction_equivalent hMGU (L := formulaSites B' (child x .right))
    ⟨unionLeftComm (frozenCut hMGU (formulaSites B' b') f' (wiring B' b' (child x .right)))
      (wiredCut hMGU B b (child x .left) f (etaWires B.dual (child x .left) (child t .left)))
      (etaWires B'.dual (child x .right) (child t .right))⟩
  obtain ⟨d⟩ := frozenContraction_disjointUnion_left hMGU (Y := (frozenCut hMGU
    (formulaSites B' b') f' (wiring B' b' (child x .right))).disjointUnion
      (etaWires B'.dual (child x .right) (child t .right))) hZn
  exact ⟨(a.trans c).trans d⟩

end Composite

/-! ## The composite on operands that are admissible at their outputs -/

section Relocated

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' : Formula} {a a' b b' c s t x : SequentVertex} {Γ Δ : Placement}
  {Φ f f' : RawConstellation signature} {ρ ρ' : SiteRelocation}

/-- **The identity law, with any context**: a member of `⊢ B, Γ` that is admissible at `B`, cut with
the canonical identity of `B`, is the member with `B` relocated and `Γ` kept, as a presentation.
(`wiredCut_canonicalIdentity_left` is the case of a morphism, where `Γ` is one formula.) -/
theorem wiredCut_identity (hap : PlacedApart ((B, b) :: (B, x) :: (B, c) :: Γ))
    (hΦ : placed ((B, b) :: Γ) Φ) (hB : AdmissibleAt B b Φ)
    (hρ : Moves ρ ((B, b) :: Γ) ((B, c) :: Γ)) :
    (wiredCut hMGU B b x Φ (etaWires B.dual x c)).PresentationEquivalent (ρ.relocate Φ) := by
  have hap₁ : PlacedApart ((B, b) :: (B, x) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))
  have hap₂ : PlacedApart ((B, x) :: (B, c) :: Γ) := hap.tail
  obtain ⟨ρ₁, h₁⟩ := exists_moves_head (C := B) (w := b) (w' := x) (Γ := Γ)
    (hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₁.tail
  obtain ⟨ρ₂, h₂⟩ := exists_moves_head (C := B) (w := x) (w' := c) (Γ := Γ)
    (hap₂.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₂.tail
  have hm : ρ₁.MovesBelow b x := by
    cases h₁ with
    | cons _ h _ => exact h
  have hΦ₁ : placed ((B, x) :: Γ) (ρ₁.relocate Φ) := h₁.placed_iff.mpr hΦ
  have hB₁ : AdmissibleAt B x (ρ₁.relocate Φ) := (admissibleAt_relocate hΦ.1.2 hm).mpr hB
  obtain ⟨e₁⟩ := frozenCut_wiring_equivalent hMGU hap₁ hΦ hB h₁
  obtain ⟨e₂⟩ := frozenCut_wiring_equivalent hMGU hap₂ hΦ₁ hB₁ h₂
  obtain ⟨e⟩ := frozenCut_congr hMGU (L := formulaSites B x) ⟨e₁⟩
    (canonicalIdentity_equivalent_wiring B x c)
  have hrel : ρ₂.relocate (ρ₁.relocate Φ) = ρ.relocate Φ := by
    rw [SiteRelocation.relocate_comp]
    exact relocate_congr_located hΦ.1.2 (h₁.map_eq h₂ hρ)
  rw [hrel] at e₂
  exact ⟨e.trans e₂⟩

/-- **The addresses of the two composites with the identities.** -/
theorem tensorCut_apart_identities
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ))) :
    PlacedApart ((B, b) :: (B, child x .left) :: (B, child t .left) :: Γ) ∧
      PlacedApart ((B', b') :: (B', child x .right) :: (B', child t .right) :: Δ) := by
  have h₀ : PlacedApart ((B, child x .left) :: (B', child x .right) :: (B, child t .left) ::
      (B', child t .right) :: (B, b) :: (B', b') :: (Γ ++ Δ)) := by
    have p : ((B, b) :: (B', b') :: (Formula.tensor B B', x) :: (Formula.tensor B B', t) ::
        (Γ ++ Δ)).Perm ((Formula.tensor B B', x) :: (Formula.tensor B B', t) :: (B, b) ::
          (B', b') :: (Γ ++ Δ)) :=
      List.perm_append_comm_assoc [(B, b), (B', b')]
        [(Formula.tensor B B', x), (Formula.tensor B B', t)] (Γ ++ Δ)
    have h₁ := placedApart_perm p hap
    have h₂ : PlacedApart ((B, child x .left) :: (B', child x .right) ::
        (Formula.tensor B B', t) :: (B, b) :: (B', b') :: (Γ ++ Δ)) := placedApart_children h₁
    have p₂ : ((B, child x .left) :: (B', child x .right) :: (Formula.tensor B B', t) ::
        (B, b) :: (B', b') :: (Γ ++ Δ)).Perm ((Formula.tensor B B', t) ::
          (B, child x .left) :: (B', child x .right) :: (B, b) :: (B', b') :: (Γ ++ Δ)) :=
      List.perm_middle (l₁ := [(B, child x .left), (B', child x .right)])
    have h₃ : PlacedApart ((B, child t .left) :: (B', child t .right) :: (B, child x .left) ::
        (B', child x .right) :: (B, b) :: (B', b') :: (Γ ++ Δ)) :=
      placedApart_children (placedApart_perm p₂ h₂)
    exact placedApart_perm (List.perm_append_comm_assoc [(B, child t .left), (B', child t .right)]
      [(B, child x .left), (B', child x .right)] ((B, b) :: (B', b') :: (Γ ++ Δ))) h₃
  constructor
  · have h : PlacedApart ((B, child x .left) :: (B, child t .left) :: (B, b) :: Γ) :=
      h₀.sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _
        (List.sublist_append_left _ _)))))))
    exact placedApart_perm (List.perm_middle (l₁ := [(B, child x .left), (B, child t .left)])) h
  · have h : PlacedApart ((B', child x .right) :: (B', child t .right) :: (B', b') :: Δ) :=
      h₀.sublist (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _
        (List.sublist_append_right _ _)))))))
    exact placedApart_perm (List.perm_middle (l₁ := [(B', child x .right), (B', child t .right)])) h

/-- **The composite, when both operands are admissible at the tensor's premises, is their union**,
with `B` and `B'` relocated to the children of `t` and the contexts kept, as a presentation. -/
theorem tensorCut_equivalent_union
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ)))
    (hf : placed ((B, b) :: Γ) f) (hf' : placed ((B', b') :: Δ) f') (hB : AdmissibleAt B b f)
    (hB' : AdmissibleAt B' b' f') (hρ : Moves ρ ((B, b) :: Γ) ((B, child t .left) :: Γ))
    (hρ' : Moves ρ' ((B', b') :: Δ) ((B', child t .right) :: Δ)) :
    (tensorCut hMGU B B' b b' x t f f').PresentationEquivalent
      ((ρ.relocate f).disjointUnion (ρ'.relocate f')) := by
  obtain ⟨h₁, h₂⟩ := tensorCut_apart_identities hap
  obtain ⟨e⟩ := tensorCut_equivalent hMGU (f' := f') hap hf
  obtain ⟨a⟩ := wiredCut_identity hMGU h₁ hf hB hρ
  obtain ⟨a'⟩ := wiredCut_identity hMGU h₂ hf' hB' hρ'
  exact ⟨e.trans (a.disjointUnion a')⟩

end Relocated

/-! ## The composite, for two morphisms -/

section CompositeMorphisms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' : Formula} {b b' s t x : SequentVertex} {f f' : RawConstellation signature}
  {ρ ρ' : SiteRelocation}

/-- **The four addresses of a morphism followed by a canonical identity**, from those of a cut with
the identity's wires. -/
theorem identity_addresses {a c : SequentVertex}
    (h : PlacedApart ((B, b) :: (B, x) :: (B, c) :: [(A.dual, a)])) :
    PlacedApart [(A.dual, a), (B, b), (B.dual, x), (B, c)] :=
  placedApart_of_snd_perm h (List.perm_append_singleton a [b, x, c])

/-- **The completion at the output is a morphism, admissible there**: a morphism followed by the
canonical identity of its output. -/
theorem completion_isMorphism {a c : SequentVertex}
    (h : PlacedApart [(A.dual, a), (B, b), (B.dual, x), (B, c)]) (hf : IsMorphism A B a b f) :
    IsMorphism A B a c (wiredCut hMGU B b x f (etaWires B.dual x c)) ∧
      AdmissibleAt B c (wiredCut hMGU B b x f (etaWires B.dual x c)) := by
  have hid : IsAdmissible B B x c (etaWires B.dual x c) :=
    canonicalIdentity_isAdmissible B (h.tail.tail.head (B, c) List.mem_cons_self)
  exact ⟨comp_closure hMGU h hf hid.morphism,
    (admissibleAt_output hMGU h hf hid.morphism).mpr hid.output⟩

/-- **The addresses are apart**, for the composite of two morphisms at the children of `s`. -/
theorem composite_addresses
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)]) :
    MLL.Apart (Below s) (Below t) ∧
      PlacedApart [(A.dual, child s .left), (B, b), (B.dual, child x .left), (B, child t .left)] ∧
        PlacedApart [(A'.dual, child s .right), (B', b'), (B'.dual, child x .right),
          (B', child t .right)] := by
  obtain ⟨h₁, h₂⟩ := tensorCut_apart_identities (Γ := [(A.dual, child s .left)])
    (Δ := [(A'.dual, child s .right)]) hap
  have ht := hap.tail.tail.tail
  exact ⟨apart_of_children
      (apart_comm (ht.head (A.dual, child s .left) List.mem_cons_self))
      (apart_comm (ht.head (A'.dual, child s .right)
        (List.mem_cons_of_mem _ List.mem_cons_self))),
    identity_addresses h₁, identity_addresses h₂⟩

/-- **The composite of the tensor's wires with two morphisms is the tensor of their completions**,
as a presentation: of `f` followed by the identity of `B`, and of `f'` followed by the identity of
`B'`. No admissibility is asked. -/
theorem tensorCut_equivalent_tensor
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) :
    (tensorCut hMGU B B' b b' x t f f').PresentationEquivalent
      ((wiredCut hMGU B b (child x .left) f
          (etaWires B.dual (child x .left) (child t .left))).disjointUnion
        (wiredCut hMGU B' b' (child x .right) f'
          (etaWires B'.dual (child x .right) (child t .right)))) :=
  tensorCut_equivalent hMGU (Γ := [(A.dual, child s .left)]) (Δ := [(A'.dual, child s .right)])
    hap (placed_perm (List.Perm.swap _ _ _) hf.mem)

/-- **The composite of the tensor's wires with two morphisms is a morphism** `A ⊗ A' → B ⊗ B'`,
admissible at its output. No admissibility of the two is asked. -/
theorem tensorCut_isMorphism
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) (hf' : IsMorphism A' B' (child s .right) b' f') :
    IsMorphism (.tensor A A') (.tensor B B') s t (tensorCut hMGU B B' b b' x t f f') ∧
      AdmissibleAt (.tensor B B') t (tensorCut hMGU B B' b b' x t f f') := by
  obtain ⟨hst, h₁, h₂⟩ := composite_addresses hap
  obtain ⟨z, hz⟩ := completion_isMorphism hMGU h₁ hf
  obtain ⟨z', hz'⟩ := completion_isMorphism hMGU h₂ hf'
  have e := PlainSiteEquivalent.of_equivalent
    (tensorCut_equivalent_tensor hMGU (f' := f') hap hf)
  exact ⟨(IsMorphism.congr e).mpr (tensor_isMorphism hMGU hst z z'),
    (admissibleAt_plainSite e).mpr ((tensor_admissibleAt_output hst z z').mpr ⟨hz, hz'⟩)⟩

/-- **The composite is admissible exactly when the two morphisms are at their inputs.** -/
theorem tensorCut_isAdmissible_iff
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) (hf' : IsMorphism A' B' (child s .right) b' f') :
    IsAdmissible (.tensor A A') (.tensor B B') s t (tensorCut hMGU B B' b b' x t f f') ↔
      AdmissibleAt A.dual (child s .left) f ∧ AdmissibleAt A'.dual (child s .right) f' := by
  obtain ⟨hst, h₁, h₂⟩ := composite_addresses hap
  obtain ⟨z, hz⟩ := completion_isMorphism hMGU h₁ hf
  obtain ⟨z', hz'⟩ := completion_isMorphism hMGU h₂ hf'
  have hid : IsAdmissible B B (child x .left) (child t .left)
      (etaWires B.dual (child x .left) (child t .left)) :=
    canonicalIdentity_isAdmissible B (h₁.tail.tail.head _ List.mem_cons_self)
  have hid' : IsAdmissible B' B' (child x .right) (child t .right)
      (etaWires B'.dual (child x .right) (child t .right)) :=
    canonicalIdentity_isAdmissible B' (h₂.tail.tail.head _ List.mem_cons_self)
  rw [IsAdmissible.congr (PlainSiteEquivalent.of_equivalent
      (tensorCut_equivalent_tensor hMGU (f' := f') hap hf)),
    tensor_isAdmissible_iff hMGU hst z z']
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(admissibleAt_input hMGU h₁ hf hid.morphism).mp h.input,
      (admissibleAt_input hMGU h₂ hf' hid'.morphism).mp h'.input⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨z, (admissibleAt_input hMGU h₁ hf hid.morphism).mpr h, hz⟩,
      z', (admissibleAt_input hMGU h₂ hf' hid'.morphism).mpr h', hz'⟩

/-- **The composite is the relocated union exactly when the two morphisms are admissible at their
outputs.** In general it is the tensor of their completions (`tensorCut_equivalent_tensor`), which
is admissible at its output; the union of the two, relocated, is admissible there only if they
are. -/
theorem tensorCut_plainSite_union_iff
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) (hf' : IsMorphism A' B' (child s .right) b' f')
    (hρ : Moves ρ [(A.dual, child s .left), (B, b)] [(A.dual, child s .left), (B, child t .left)])
    (hρ' : Moves ρ' [(A'.dual, child s .right), (B', b')]
      [(A'.dual, child s .right), (B', child t .right)]) :
    PlainSiteEquivalent (tensorCut hMGU B B' b b' x t f f')
        ((ρ.relocate f).disjointUnion (ρ'.relocate f')) ↔
      AdmissibleAt B b f ∧ AdmissibleAt B' b' f' := by
  obtain ⟨hst, -, -⟩ := composite_addresses hap
  have m : Moves ρ ((B, b) :: [(A.dual, child s .left)])
      ((B, child t .left) :: [(A.dual, child s .left)]) :=
    .cons _ (movesBelow_of_moves_pair hρ).2 (.cons _ (movesBelow_of_moves_pair hρ).1 .nil)
  have m' : Moves ρ' ((B', b') :: [(A'.dual, child s .right)])
      ((B', child t .right) :: [(A'.dual, child s .right)]) :=
    .cons _ (movesBelow_of_moves_pair hρ').2 (.cons _ (movesBelow_of_moves_pair hρ').1 .nil)
  have hg : IsMorphism A B (child s .left) (child t .left) (ρ.relocate f) :=
    ⟨hρ.placedApart hf.apart, hρ.placed_iff.mpr hf.mem⟩
  have hg' : IsMorphism A' B' (child s .right) (child t .right) (ρ'.relocate f') :=
    ⟨hρ'.placedApart hf'.apart, hρ'.placed_iff.mpr hf'.mem⟩
  constructor
  · intro h
    have hu := (admissibleAt_plainSite h).mp (tensorCut_isMorphism hMGU hap hf hf').2
    obtain ⟨hB, hB'⟩ := (tensor_admissibleAt_output hst hg hg').mp hu
    exact ⟨(admissibleAt_relocate hf.mem.1.2 (movesBelow_of_moves_pair hρ).2).mp hB,
      (admissibleAt_relocate hf'.mem.1.2 (movesBelow_of_moves_pair hρ').2).mp hB'⟩
  · rintro ⟨hB, hB'⟩
    exact PlainSiteEquivalent.of_equivalent (tensorCut_equivalent_union hMGU
      (Γ := [(A.dual, child s .left)]) (Δ := [(A'.dual, child s .right)]) hap
      (placed_perm (List.Perm.swap _ _ _) hf.mem) (placed_perm (List.Perm.swap _ _ _) hf'.mem)
      hB hB' m m')

end CompositeMorphisms

/-! ## The tensor of morphisms at the root addresses -/

section Root

/-- **The relocation that puts every address under a branch**: the route of each address is prefixed
with the branch. It moves the root of each index to its child. -/
def childReloc (d : Branch) : SiteRelocation where
  map
    | .address v => .address (v.1, d :: v.2)
    | .position w => .position w
  injective {ℓ ℓ'} h := by
    cases ℓ with
    | address v =>
        cases ℓ' with
        | address v' =>
            obtain ⟨h₁, h₂⟩ := Prod.mk.inj (StableSite.address.inj h)
            exact congrArg StableSite.address (Prod.ext h₁ (List.cons.inj h₂).2)
        | position w' => cases h
    | position w =>
        cases ℓ' with
        | address v' => cases h
        | position w' => exact h

theorem childReloc_movesBelow (d : Branch) (n : Nat) :
    (childReloc d).MovesBelow (n, []) (child (n, []) d) := fun π => by
  show StableSite.address (n, d :: ([] ++ π)) = .address (n, ([] ++ [d]) ++ π)
  simp

theorem childReloc_moves (d : Branch) (C D : Formula) (n m : Nat) :
    Moves (childReloc d) [(C, (n, [])), (D, (m, []))]
      [(C, child (n, []) d), (D, child (m, []) d)] :=
  .cons C (childReloc_movesBelow d n) (.cons D (childReloc_movesBelow d m) .nil)

/-- **The tensor of two morphisms at the roots** `0` and `1`: the union of the two, put under the
left and under the right children of the roots. It is also their par. -/
noncomputable def tensorMor (f f' : RawConstellation signature) : RawConstellation signature :=
  ((childReloc .left).relocate f).disjointUnion ((childReloc .right).relocate f')

variable {A A' B B' : Formula} {f f' g g' : RawConstellation signature}

theorem roots_apart_below : MLL.Apart (Below ((0 : Nat), ([] : List Branch))) (Below (1, [])) :=
  apart_of_index (by decide)

/-- **A morphism at the roots, under a branch.** -/
theorem IsMorphism.childReloc (d : Branch) (hf : IsMorphism A B (0, []) (1, []) f) :
    IsMorphism A B (child (0, []) d) (child (1, []) d)
      ((ProbeMultiplicative.childReloc d).relocate f) :=
  ⟨(childReloc_moves d A.dual B 0 1).placedApart hf.apart,
    (childReloc_moves d A.dual B 0 1).placed_iff.mpr hf.mem⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The tensor of two morphisms is a morphism**, at the roots. -/
theorem tensorMor_isMorphism (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') :
    IsMorphism (.tensor A A') (.tensor B B') (0, []) (1, []) (tensorMor f f') :=
  tensor_isMorphism hMGU roots_apart_below (IsMorphism.childReloc .left hf)
    (IsMorphism.childReloc .right hf')

include hMGU in
/-- **So is their par**, the same union. -/
theorem parMor_isMorphism (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') :
    IsMorphism (.par A A') (.par B B') (0, []) (1, []) (tensorMor f f') :=
  par_isMorphism hMGU roots_apart_below (IsMorphism.childReloc .left hf)
    (IsMorphism.childReloc .right hf')

/-- **Admissibility does not see the branch.** -/
theorem isAdmissible_childReloc (d : Branch) (hf : IsMorphism A B (0, []) (1, []) f) :
    IsAdmissible A B (child (0, []) d) (child (1, []) d)
        ((ProbeMultiplicative.childReloc d).relocate f) ↔
      IsAdmissible A B (0, []) (1, []) f :=
  ⟨fun h => ⟨hf, (admissibleAt_relocate hf.mem.1.2 (childReloc_movesBelow d 0)).mp h.input,
      (admissibleAt_relocate hf.mem.1.2 (childReloc_movesBelow d 1)).mp h.output⟩,
    fun h => h.relocate (childReloc_moves d A.dual B 0 1)⟩

include hMGU in
/-- **The tensor of two morphisms is admissible exactly when both are.** -/
theorem tensorMor_isAdmissible_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') :
    IsAdmissible (.tensor A A') (.tensor B B') (0, []) (1, []) (tensorMor f f') ↔
      IsAdmissible A B (0, []) (1, []) f ∧ IsAdmissible A' B' (0, []) (1, []) f' := by
  rw [← isAdmissible_childReloc .left hf, ← isAdmissible_childReloc .right hf']
  exact tensor_isAdmissible_iff hMGU roots_apart_below (IsMorphism.childReloc .left hf)
    (IsMorphism.childReloc .right hf')

include hMGU in
/-- **And so is their par.** -/
theorem parMor_isAdmissible_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') :
    IsAdmissible (.par A A') (.par B B') (0, []) (1, []) (tensorMor f f') ↔
      IsAdmissible A B (0, []) (1, []) f ∧ IsAdmissible A' B' (0, []) (1, []) f' := by
  rw [← isAdmissible_childReloc .left hf, ← isAdmissible_childReloc .right hf']
  exact par_isAdmissible_iff hMGU roots_apart_below (IsMorphism.childReloc .left hf)
    (IsMorphism.childReloc .right hf')

/-- **The tensor respects the equality of morphisms.** -/
theorem tensorMor_congr (hf : PlainSiteEquivalent f g) (hf' : PlainSiteEquivalent f' g') :
    PlainSiteEquivalent (tensorMor f f') (tensorMor g g') :=
  (hf.relocate _).disjointUnion (hf'.relocate _)

/-- **The tensor of the canonical identities is the canonical identity of the tensor**, as a
presentation. -/
theorem tensorMor_rootIdent (B B' : Formula) :
    (tensorMor (rootIdent B) (rootIdent B')).PresentationEquivalent
      (rootIdent (.tensor B B')) := by
  have e₁ : (childReloc .left).relocate (rootIdent B) =
      etaWires B.dual (child (0, []) .left) (child (1, []) .left) :=
    relocate_etaWires B.dual (childReloc_movesBelow .left 0) (childReloc_movesBelow .left 1)
  have e₂ : (childReloc .right).relocate (rootIdent B') =
      etaWires B'.dual (child (0, []) .right) (child (1, []) .right) :=
    relocate_etaWires B'.dual (childReloc_movesBelow .right 0) (childReloc_movesBelow .right 1)
  unfold tensorMor
  rw [e₁, e₂]
  obtain ⟨e⟩ := tensorWires_equivalent B B' (0, []) (1, [])
  exact ⟨e.symm⟩

/-- **And the canonical identity of the par**, as a presentation. -/
theorem parMor_rootIdent (B B' : Formula) :
    (tensorMor (rootIdent B) (rootIdent B')).PresentationEquivalent (rootIdent (.par B B')) := by
  obtain ⟨e⟩ := tensorMor_rootIdent B B'
  exact ⟨e⟩

/-- **The tensor is the composite of the tensor's wires with the two morphisms**, when they are
admissible at their outputs: for the morphisms put with their inputs under the children of the root
`0` and their outputs at any fresh addresses `b` and `b'`, and the wires from `x` to the root `1`,
as a presentation. -/
theorem tensorCut_equivalent_tensorMor {b b' x : SequentVertex} {σ σ' : SiteRelocation}
    (hf : IsMorphism A B (0, []) (1, []) f) (hf' : IsMorphism A' B' (0, []) (1, []) f')
    (hB : AdmissibleAt B (1, []) f) (hB' : AdmissibleAt B' (1, []) f')
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', (1, [])),
      (A.dual, child (0, []) .left), (A'.dual, child (0, []) .right)])
    (hσ : Moves σ [(A.dual, (0, [])), (B, (1, []))] [(A.dual, child (0, []) .left), (B, b)])
    (hσ' : Moves σ' [(A'.dual, (0, [])), (B', (1, []))]
      [(A'.dual, child (0, []) .right), (B', b')]) :
    (tensorCut hMGU B B' b b' x (1, []) (σ.relocate f) (σ'.relocate f')).PresentationEquivalent
      (tensorMor f f') := by
  -- the two relocations that put the outputs under the root `1`
  obtain ⟨h₁, h₂⟩ := tensorCut_apart_identities (Γ := [(A.dual, child (0, []) .left)])
    (Δ := [(A'.dual, child (0, []) .right)]) hap
  obtain ⟨ρ, hρ⟩ := exists_moves_head (C := B) (w := b) (w' := child (1, []) .left)
    (Γ := [(A.dual, child (0, []) .left)])
    (h₁.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))) h₁.tail.tail
  obtain ⟨ρ', hρ'⟩ := exists_moves_head (C := B') (w := b') (w' := child (1, []) .right)
    (Γ := [(A'.dual, child (0, []) .right)])
    (h₂.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))) h₂.tail.tail
  have m := movesBelow_of_moves_pair hρ
  have m' := movesBelow_of_moves_pair hρ'
  have e := tensorCut_equivalent_union hMGU (Γ := [(A.dual, child (0, []) .left)])
    (Δ := [(A'.dual, child (0, []) .right)]) hap
    (placed_perm (List.Perm.swap _ _ _) (hσ.placed_iff.mpr hf.mem))
    (placed_perm (List.Perm.swap _ _ _) (hσ'.placed_iff.mpr hf'.mem))
    ((admissibleAt_relocate hf.mem.1.2 (movesBelow_of_moves_pair hσ).2).mpr hB)
    ((admissibleAt_relocate hf'.mem.1.2 (movesBelow_of_moves_pair hσ').2).mpr hB') hρ hρ'
  rw [relocate_eq_of_moves hσ (.cons _ m.2 (.cons _ m.1 .nil)) (childReloc_moves .left A.dual B 0 1)
      hf.mem.1.2,
    relocate_eq_of_moves hσ' (.cons _ m'.2 (.cons _ m'.1 .nil))
      (childReloc_moves .right A'.dual B' 0 1) hf'.mem.1.2] at e
  exact e

end Root

end TranscendentalSyntax.MLL.ProbeMultiplicative
