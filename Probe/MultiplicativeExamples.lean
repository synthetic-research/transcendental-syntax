import Probe.MultiplicativeTensor
import Probe.AtomIdentities

/-!
# Probe (research only, #58 C3): examples for the tensor of morphisms (M1)

- **No MIX** (`genericPairAt_tensor`, `genericPairAt_not_par`): the union of `[+ℓ(X)]` at the left
  child of `w` and `[+ℓ(X)]` at the right one is a member of `⊢ Xᵢ ⊗ Xⱼ`, by the semantic tensor
  rule, and not of `⊢ Xᵢ ⅋ Xⱼ`. So the rule is the tensor's: a union of members is not a member of
  the par in general.
- **The composite through the tensor's wires is not the union** for an operand that is not
  admissible at its output (`tensorCut_inertStar_not_union`): the star with an inert ray of
  `Probe/AtomIdentities.lean`, a morphism `Xᵢ^⊥ → Xⱼ^⊥` with an active ray of the tests' sign at its
  output, on the left, and any morphism on the right. The composite is admissible at its output, as
  it is the tensor of the completions; the union is not.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.BlockFacts (placed_singleton)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open ProbeFrozenCut (IsMorphism AdmissibleAt HasSiteRay inertStar inertStar_mem
  hasSiteRay_inertStar)

/-! ## The union is a member of the tensor, not of the par -/

section Mix

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (i j : Nat) (w : SequentVertex)

/-- **The two generic members**, `[+ℓ(X)]` at the left child of `w` and at the right one. -/
noncomputable abbrev genericPairAt (w : SequentVertex) : RawConstellation signature :=
  (oneRay true (.address (child w .left)) X).disjointUnion
    (oneRay true (.address (child w .right)) X)

include hMGU in
/-- **Their union is a member of `⊢ Xᵢ ⊗ Xⱼ`**, by the semantic tensor rule. -/
theorem genericPairAt_tensor : placed [(.tensor (.atom i) (.atom j), w)] (genericPairAt w) := by
  have h : ∀ (k : Nat) (d : Branch), placed [(Formula.atom k, child w d)]
      (oneRay true (.address (child w d)) X) := fun k d => by
    rw [placed_singleton]
    exact generators_mem _ (.inl rfl)
  exact placed_tensor hMGU (Γ := []) (Δ := []) (List.pairwise_singleton _ _) (h i .left)
    (h j .right)

/-- **And not of `⊢ Xᵢ ⅋ Xⱼ`**: `∅` is a test of both atoms, and alone the union has two classes. So
there is no MIX: the tensor and the par of two members differ. -/
theorem genericPairAt_not_par :
    ¬ placed [(.par (.atom i) (.atom j), w)] (genericPairAt w) := by
  intro h
  have hE : ∀ (k : Nat) (d : Branch), tests (.atom k) (child w d) (emptyConstellation signature) :=
    fun _ _ => empty_test
  have h' : placed [(Formula.atom i, child w .left), (Formula.atom j, child w .right)]
      (genericPairAt w) := by
    rw [← interp_par_eq_placed, ← placed_singleton]
    exact h
  obtain ⟨-, hsc⟩ := h'.2 _ ⟨_, _, hE i .left, ⟨_, _, hE j .right, rfl, rfl⟩, rfl⟩
  have hsc' : (genericPairAt w).SingleClass selectStable :=
    RawConstellation.SingleClass.of_presentationEquiv
      ((((RawConstellation.PresentationEquiv.refl _).disjointUnion
        (RawConstellation.disjointUnion_empty_left _)).trans
        (RawConstellation.disjointUnion_empty_left _)).disjointUnion
          (RawConstellation.PresentationEquiv.refl _) |>.trans
        (RawConstellation.disjointUnion_empty_left _)) hsc
  obtain ⟨N, hN⟩ := h.1.1.1
  have hnd : ∀ (a b : Nat × Nat) (x y : Term signature),
      (genericPairAt w).rayRef a.1 a.2 = some x → (genericPairAt w).rayRef b.1 b.2 = some y →
        ¬ Dual selectStable x y := by
    have key : ∀ (a : Nat × Nat) (x : Term signature), (genericPairAt w).rayRef a.1 a.2 = some x →
        ∃ ℓ, x = siteRay true ℓ X := by
      intro a x hx
      rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · exact ⟨_, (oneRay_rayRef hx).2.2⟩
      · exact ⟨_, (oneRay_rayRef hx).2.2⟩
    intro a b x y hx hy hd
    obtain ⟨ℓ, rfl⟩ := key a x hx
    obtain ⟨ℓ', rfl⟩ := key b y hy
    exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  have hocc := ((RawConstellation.singleClass_iff_of_noLink hnd hN).mp hsc').2
  have := hocc ⟨0, rfl⟩ ⟨1, rfl⟩
  simp at this

end Mix

/-! ## The composite with the tensor's wires is not the union in general -/

section Inert

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A' B' : Formula} {b b' s t x : SequentVertex} {f' : RawConstellation signature}
  {ρ ρ' : SiteRelocation}

/-- **The star with an inert ray is a morphism `Xᵢ^⊥ → Xⱼ^⊥`**, at any two apart addresses, and it
is not admissible at its output. -/
theorem inertStar_isMorphism_at {u v : SequentVertex} (i j : Nat)
    (huv : MLL.Apart (Below u) (Below v)) :
    IsMorphism (.negAtom i) (.negAtom j) u v (inertStar u v j) ∧
      ¬ AdmissibleAt (.negAtom j) v (inertStar u v j) := by
  have h : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)] := placedApart_pair huv
  exact ⟨⟨h, inertStar_mem h⟩, fun h =>
    h.rightSigns [] (List.mem_singleton.mpr rfl) (by
      show HasSiteRay (inertStar u v j) true (.address (v.1, v.2 ++ []))
      rw [List.append_nil]
      exact hasSiteRay_inertStar)⟩

/-- **For it, the composite with the tensor's wires is not the relocated union**, with any morphism
`f'` on the other side: the composite is admissible at its output, and the union is not. The union
itself is a morphism all the same (`tensor_isMorphism`). -/
theorem tensorCut_inertStar_not_union (i j : Nat)
    (hap : PlacedApart [(.negAtom j, b), (B', b'), (.tensor (.negAtom j) B', x),
      (.tensor (.negAtom j) B', t), ((Formula.negAtom i).dual, child s .left),
      (A'.dual, child s .right)])
    (hf' : IsMorphism A' B' (child s .right) b' f')
    (hρ : Moves ρ [((Formula.negAtom i).dual, child s .left), (.negAtom j, b)]
      [((Formula.negAtom i).dual, child s .left), (.negAtom j, child t .left)])
    (hρ' : Moves ρ' [(A'.dual, child s .right), (B', b')]
      [(A'.dual, child s .right), (B', child t .right)]) :
    ¬ PlainSiteEquivalent
      (tensorCut hMGU (.negAtom j) B' b b' x t (inertStar (child s .left) b j) f')
      ((ρ.relocate (inertStar (child s .left) b j)).disjointUnion (ρ'.relocate f')) := by
  obtain ⟨-, h₁, -⟩ := composite_addresses hap
  obtain ⟨hf, hna⟩ := inertStar_isMorphism_at i j (h₁.head _ List.mem_cons_self)
  exact fun h => hna ((tensorCut_plainSite_union_iff hMGU hap hf hf' hρ hρ').mp h).1

end Inert

end TranscendentalSyntax.MLL.ProbeMultiplicative
