import Probe.MorphismDuality

/-!
# Probe (research only, #58 C3): the two cuts on an admissible interface (S)

There are two cuts of members `Φ` of `⊢ A, Γ` and `Ψ` of `⊢ A^⊥, Δ`: the *wired* cut
(`wiredCut hMGU A w w'`), with `A` at `w`, `A^⊥` at `w'` and a wiring between them, and the *frozen
cut at one address* (`frozenCut hMGU (formulaSites A w)`), of members that have `A` and `A^⊥` at one
address. Each is the other as soon as one of the two members is admissible at the interface, up to
presentation:
- `wiredCut_of_admissible_left`: if `Φ` is admissible at `A`, the wired cut is the frozen cut, at
  the address `w'` of `Ψ`, of `Φ` relocated there with `Ψ`. Nothing is asked of `Ψ`. This is I3's
  lemma (`frozenCut_wiring_equivalent`), and congruence;
- `wiredCut_of_admissible_right`: if `Ψ` is admissible at `A^⊥`, it is the frozen cut, at the
  address `w` of `Φ`, of `Φ` with `Ψ` relocated there. By the symmetry of the wired cut
  (`wiredCut_swap`, hence `two_cuts_coherent`).

So a composite `f ; g` along `B` is the frozen cut at one address when `f` is admissible at its
output, or `g` at its input (`comp_of_admissible_output`, `comp_of_admissible_input`), and in the
category of the admissible morphisms it can be read with either cut, at either address
(`admissible_comp_cuts`).

**The general case is open in Lean.** When neither member is admissible at the interface, by hand
the two cuts are expected to agree up to the sites of plain rays (`PlainSiteEquivalent`), and not up
to presentation. The expected argument, leaf by leaf of `A`, not checked in Lean:
- at a leaf that both members hold, the wire lengthens the link and changes nothing;
- at a leaf that one member holds, what is left over is frozen with one payload, in the wired cut
  the far end of the wire, in the frozen cut the ray itself: the two may be at different sites;
- a leaf that neither holds would leave its wire as a star of its own in the wired cut; collective
  coverage (`coverage_cut`) excludes it;
- at each leaf at most one of the two members has rays of the wrong sign, as they are only at leaves
  of negative literals (`placed_no_negativeRay_at_atom`); they are linked in neither cut.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.FrozenCutRelocation (Moves)

section Cuts

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {w w' a b b' c : SequentVertex} {Γ Δ : Placement}
  {Φ Ψ f g : RawConstellation signature} {ρ σ : SiteRelocation}

/-- **S, on the left**: the wired cut of a member `Φ` of `⊢ A, Γ` that is admissible at `A` with any
constellation is the frozen cut at one address of `Φ`, relocated to the second interface address,
with it, as a presentation. -/
theorem wiredCut_of_admissible_left (hap : PlacedApart ((A, w) :: (A, w') :: Γ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hA : AdmissibleAt A w Φ)
    (hρ : Moves ρ ((A, w) :: Γ) ((A, w') :: Γ)) (Ψ : RawConstellation signature) :
    (wiredCut hMGU A w w' Φ Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) Ψ) :=
  frozenCut_congr hMGU (frozenCut_wiring_equivalent hMGU hap hΦ hA hρ)
    ⟨RawConstellation.PresentationEquiv.refl Ψ⟩

/-- **S, on the right**: the wired cut of a member `Φ` of `⊢ A, Γ` with a member `Ψ` of `⊢ A^⊥, Δ`
that is admissible at `A^⊥` is the frozen cut at one address of `Φ` with `Ψ`, relocated to the first
interface address, as a presentation. -/
theorem wiredCut_of_admissible_right (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w') :: Δ) Ψ)
    (hA : AdmissibleAt A.dual w' Ψ) (hρ : Moves ρ ((A.dual, w') :: Δ) ((A.dual, w) :: Δ)) :
    (wiredCut hMGU A w w' Φ Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ (ρ.relocate Ψ)) := by
  have hap' : PlacedApart ((A.dual, w') :: (A.dual, w) :: Δ) := placedApart_of_snd_perm
    (hap.sublist (.cons_cons _ (.cons_cons _ (List.sublist_append_right Γ Δ))) :
      PlacedApart ((A, w) :: (A, w') :: Δ)) (List.Perm.swap w' w _)
  obtain ⟨e₁⟩ := wiredCut_swap hMGU hap hΦ hΨ
  obtain ⟨e₂⟩ := wiredCut_of_admissible_left hMGU hap' hΨ hA hρ Φ
  obtain ⟨e₃⟩ := frozenCut_comm hMGU (formulaSites A.dual w) (ρ.relocate Ψ) Φ
  rw [formulaSites_dual] at e₂ e₃
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- **For a morphism `f : A → B` that is admissible at its output**, the composite with `g` is the
frozen cut at the address `b'` of `g`. -/
theorem comp_of_admissible_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hB : AdmissibleAt B b f)
    (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, b')]) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b') (ρ.relocate f) g) :=
  wiredCut_of_admissible_left hMGU (Γ := [(A.dual, a)])
    (placedApart_of_snd_perm
      (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
      ((List.Perm.swap b a [b']).trans ((List.Perm.swap b' a []).cons b)))
    (placed_perm (List.Perm.swap _ _ _) hf.mem) hB
    (.cons B (movesBelow_of_moves_pair hρ).2 (.cons _ (movesBelow_of_moves_pair hρ).1 .nil)) g

/-- **For a morphism `g : B → C` that is admissible at its input**, the composite of `f : A → B`
with it is the frozen cut at the address `b` of `f`. -/
theorem comp_of_admissible_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) (hB : AdmissibleAt B.dual b' g)
    (hσ : Moves σ [(B.dual, b'), (C, c)] [(B.dual, b), (C, c)]) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b) f (σ.relocate g)) :=
  wiredCut_of_admissible_right hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
    (placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b)))
    (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem hB hσ

/-- **S, in the category**: the composite of two admissible morphisms can be read with either cut,
at either of the two interface addresses, up to presentation. -/
theorem admissible_comp_cuts (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsAdmissible A B a b f) (hg : IsAdmissible B C b' c g)
    (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, b')])
    (hσ : Moves σ [(B.dual, b'), (C, c)] [(B.dual, b), (C, c)]) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent
        (frozenCut hMGU (formulaSites B b') (ρ.relocate f) g) ∧
      (wiredCut hMGU B b b' f g).PresentationEquivalent
        (frozenCut hMGU (formulaSites B b) f (σ.relocate g)) :=
  ⟨comp_of_admissible_output hMGU hap hf.morphism hf.output hρ,
    comp_of_admissible_input hMGU hap hf.morphism hg.morphism hg.input hσ⟩

end Cuts

end TranscendentalSyntax.MLL.ProbeFrozenCut
