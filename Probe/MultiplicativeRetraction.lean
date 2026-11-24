import Probe.MultiplicativeCut
import Probe.CanonicalRetraction

/-!
# Probe (research only, #58 C3): the canonical retraction and the tensor (P1, corollary)

Track P, after the interchange of `Probe/MultiplicativeCut.lean`. `N f` is the composite of a
morphism `f` with the canonical identities of its two ends (`Probe/CanonicalRetraction.lean`,
track A). For **all** morphisms, with no admissibility, `N (f ⊗ f')` is `N f ⊗ N f'`:
- at addresses (`canonicalComposite_tensor`), with the two morphisms under the left and under the
  right children, **up to presentation**;
- at the roots (`rootRetract_tensorMor`), up to `PlainSiteEquivalent`.

The same holds for the par (`canonicalComposite_par`, `rootRetract_parMor`): the par of two
morphisms is the same constellation as their tensor, and the wired cut does not see the connective.
The proof is interchange, twice, and that the canonical identity of `A ⊗ A'` is the tensor of those
of `A` and of `A'` (`tensorWires_equivalent`).

`hMGU` appears where a cut does. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeFrozenCut (IsMorphism canonicalComposite canonicalIdentity_isMorphism
  identity_comp_isMorphism placedApart_of_snd_sublist wiredCut wiredCut_congr_equivalent rootRetract
  rootComp rootComp_congr rootComp_isMorphism rootIdent rootIdent_isAdmissible)

section Retraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' : Formula} {a₀ a₁ a b b' c : SequentVertex} {f f' : RawConstellation signature}

/-- **The children of an apart placement, on one side, are apart.** -/
theorem placedApart_branch (d : Branch) {Θ : Placement} (hap : PlacedApart Θ) :
    PlacedApart (Θ.map fun e => (e.1, child e.2 d)) :=
  List.Pairwise.map _ (fun _ _ h => apart_children_four h d d) hap

/-- **The canonical composite of a tensor is the tensor of the canonical composites**, at
addresses, up to presentation: for morphisms `f : A → B` under the left children of `a` and `b`, and
`f' : A' → B'` under the right ones. No admissibility. -/
theorem canonicalComposite_tensor
    (hap : PlacedApart [((Formula.tensor A A').dual, a₀), (.tensor A A', a₁),
      ((Formula.tensor A A').dual, a), (.tensor B B', b), ((Formula.tensor B B').dual, b'),
      (.tensor B B', c)])
    (hf : IsMorphism A B (child a .left) (child b .left) f)
    (hf' : IsMorphism A' B' (child a .right) (child b .right) f') :
    (canonicalComposite hMGU (.tensor A A') (.tensor B B') a₀ a₁ a b b' c
        (f.disjointUnion f')).PresentationEquivalent
      ((canonicalComposite hMGU A B (child a₀ .left) (child a₁ .left) (child a .left)
          (child b .left) (child b' .left) (child c .left) f).disjointUnion
        (canonicalComposite hMGU A' B' (child a₀ .right) (child a₁ .right) (child a .right)
          (child b .right) (child b' .right) (child c .right) f')) := by
  have hap₁ : PlacedApart [((Formula.tensor A A').dual, a₀), (.tensor A A', a₁),
      ((Formula.tensor A A').dual, a), (.tensor B B', b)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hap₂ : PlacedApart [((Formula.tensor A A').dual, a₀), (.tensor B B', b),
      ((Formula.tensor B B').dual, b'), (.tensor B B', c)] :=
    hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  -- the canonical identities under the children
  have hA : ∀ (d : Branch) (E : Formula), IsMorphism E E (child a₀ d) (child a₁ d)
      (etaWires E.dual (child a₀ d) (child a₁ d)) := fun d E => canonicalIdentity_isMorphism E
    (apart_children_four (hap.head _ List.mem_cons_self) d d)
  have hB : ∀ (d : Branch) (E : Formula), IsMorphism E E (child b' d) (child c d)
      (etaWires E.dual (child b' d) (child c d)) := fun d E => canonicalIdentity_isMorphism E
    (apart_children_four (hap.tail.tail.tail.tail.head _ List.mem_cons_self) d d)
  -- the composites with the first identities
  have hX : ∀ (d : Branch) {E E' : Formula} {k : RawConstellation signature},
      IsMorphism E E' (child a d) (child b d) k →
      IsMorphism E E' (child a₀ d) (child b d) (wiredCut hMGU E (child a₁ d) (child a d)
        (etaWires E.dual (child a₀ d) (child a₁ d)) k) := fun d E E' k hk =>
    identity_comp_isMorphism hMGU (by
      refine placedApart_of_snd_sublist ?_ (placedApart_branch d hap₁)
      exact List.Sublist.refl _) hk
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := .tensor A A') (b := a₁) (b' := a)
    (tensorWires_equivalent A A' a₀ a₁)
    ⟨RawConstellation.PresentationEquiv.refl (f.disjointUnion f')⟩
  obtain ⟨e₂⟩ := tensor_interchange hMGU hap₁ (hA .left A).mem.1.2 (hA .right A').mem.1.2
    hf.mem.1.2 hf'.mem.1.2
  obtain ⟨e₃⟩ := wiredCut_congr_equivalent hMGU (B := .tensor B B') (b := b) (b' := b')
    ⟨e₁.trans e₂⟩ (tensorWires_equivalent B B' b' c)
  obtain ⟨e₄⟩ := tensor_interchange hMGU hap₂ (hX .left hf).mem.1.2 (hX .right hf').mem.1.2
    (hB .left B).mem.1.2 (hB .right B').mem.1.2
  exact ⟨e₃.trans e₄⟩

/-- **And of a par**, the same constellations. -/
theorem canonicalComposite_par
    (hap : PlacedApart [((Formula.tensor A A').dual, a₀), (.tensor A A', a₁),
      ((Formula.tensor A A').dual, a), (.tensor B B', b), ((Formula.tensor B B').dual, b'),
      (.tensor B B', c)])
    (hf : IsMorphism A B (child a .left) (child b .left) f)
    (hf' : IsMorphism A' B' (child a .right) (child b .right) f') :
    (canonicalComposite hMGU (.par A A') (.par B B') a₀ a₁ a b b' c
        (f.disjointUnion f')).PresentationEquivalent
      ((canonicalComposite hMGU A B (child a₀ .left) (child a₁ .left) (child a .left)
          (child b .left) (child b' .left) (child c .left) f).disjointUnion
        (canonicalComposite hMGU A' B' (child a₀ .right) (child a₁ .right) (child a .right)
          (child b .right) (child b' .right) (child c .right) f')) :=
  canonicalComposite_tensor hMGU hap hf hf'

/-- **`N (f ⊗ f')` is `N f ⊗ N f'`, at the roots**, for all morphisms. -/
theorem rootRetract_tensorMor (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') :
    PlainSiteEquivalent (rootRetract hMGU (.tensor A A') (.tensor B B') (tensorMor f f'))
      (tensorMor (rootRetract hMGU A B f) (rootRetract hMGU A' B' f')) := by
  have hi : ∀ E : Formula, IsMorphism E E (0, []) (1, []) (rootIdent E) := fun E =>
    (rootIdent_isAdmissible E).morphism
  have e₁ : PlainSiteEquivalent
      (rootComp hMGU (.tensor A A') (rootIdent (.tensor A A')) (tensorMor f f'))
      (tensorMor (rootComp hMGU A (rootIdent A) f) (rootComp hMGU A' (rootIdent A') f')) :=
    (rootComp_congr hMGU (PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent A A')).symm
      (PlainSiteEquivalent.refl _)).trans (tensorMor_rootComp hMGU (hi A) (hi A') hf hf')
  exact (rootComp_congr hMGU e₁
    (PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent B B')).symm).trans
    (tensorMor_rootComp hMGU (rootComp_isMorphism hMGU (hi A) hf)
      (rootComp_isMorphism hMGU (hi A') hf') (hi B) (hi B'))

/-- **And for the par**, the same constellations. -/
theorem rootRetract_parMor (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A' B' (0, []) (1, []) f') :
    PlainSiteEquivalent (rootRetract hMGU (.par A A') (.par B B') (tensorMor f f'))
      (tensorMor (rootRetract hMGU A B f) (rootRetract hMGU A' B' f')) :=
  rootRetract_tensorMor hMGU hf hf'

end Retraction

end TranscendentalSyntax.MLL.ProbeMultiplicative
