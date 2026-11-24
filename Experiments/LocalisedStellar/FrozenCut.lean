import Experiments.LocalisedStellar.Cut
import Experiments.LocalisedStellar.CutTrees

/-!
# The localised stellar model: the frozen cut

The frozen cut of two members of sequents, in the localised stellar model ((V0) in #58, C3): the
execution of their union for the colours of the sites of the cut formula, with the rays left there
frozen. It is a member of the conclusion, for arbitrary members, under the library's assumption on
unification (`hMGU`). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it defines and proves.**
- *The frozen contraction and the frozen cut* (`frozenContraction`, `frozenCut`): the contraction of
  `X` for the colours of the sites of `L`, which presents the execution for these colours, frozen at
  these sites; and the frozen contraction of `X ⊎ Y`.
- *Closure* (`cut_closure`): the frozen cut, at the sites of `A`, of a member of `⊢ A, Γ` and a
  member of `⊢ A^⊥, Δ` is a member of `⊢ Γ, Δ`, for `A` and `A^⊥` at one address, and `A`, `Γ` and
  `Δ` apart.
  ```lean
  theorem cut_closure (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) {Φ Ψ : RawConstellation signature}
      (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
      placed (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) Φ Ψ)
  ```
  The members are arbitrary, and the contexts too. With `Γ` empty the conclusion is `⊢ Δ`, with `Δ`
  empty `⊢ Γ`. With both empty it is the empty sequent, whose members (`placed []`) are the
  constellations of `𝒰ᵒ` at no site with exactly one class (`LocalisedStellar.EmptySequent`): the
  theorem says that the frozen cut of a member of `⟦A⟧` and a test of `A` is one.
- *Conservativity* (`frozen_cut_conservative`, `frozen_cut_conservative_nets`): freezing the
  executed cut of the vehicles of two MIX-free derivations, or of two MLL proof nets, through the
  polarised cut wiring (`LocalisedStellar.Cut`), at any sites apart from those of the conclusion,
  changes nothing: an equality of constellations.

**The proof** (#58 issuecomment-7127816790 and issuecomment-7129265830). *Closure*: with every test
of `⊢ Γ, Δ` the two members make a one-class tree (`cut_oneClassTree`), so the frozen contraction at
the sites of `A` is orthogonal to every test (`frozen_mem`). *Conservativity*: the executed cut of
two vehicles lies in `⟦⊢ Γ, Δ⟧ᵒ` (`cut_mem_sequent`, `cut_mem_sequent_nets`), so it has no ray at
the frozen sites (`freeze_eq_self`). It uses these theorems, and is not another proof of them.

**What it does not say.** In the closure theorem the two occurrences of the cut formula share their
sites, and there is no wiring (with the wiring, `LocalisedStellar.WiredCut`). The execution of a cut
through the polarised wiring, with nothing frozen, is not a member of the conclusion for arbitrary
members (`naive_cut_fails`, `LocalisedStellar.Cut`); nothing here is about the wiring but
conservativity. Freezing is an operation of the model: it erases the colours of the rays left at the
sites of the cut formula, which stay in their stars as padding. It is not ES2022's. The closest
precedent is Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace
residual colours by uncoloured duplicates: there for the residues of all correct diagrams, with one
duplicate for each colour, here only for what the saturated classes leave, with the site kept and
the sign dropped. With them Girard states the Church–Rosser property for several cuts and
anticipates the compositionality of cut (§4.2). That the cut is frozen is a choice of the model,
which the model does not derive from another principle.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, and the contraction of solvable
  forests.
- Item 2 [H4]: located rays and their links.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2]: the interpretation of formulas and its duality.
- Item 9: the n-ary interpretation of placements and of sequents.
- Item 10: the vehicles of derivations and proof nets, in conservativity only.
Item 3 (the selection) enters only through the colours of some sites in `frozenContraction`, and
through `selectStable` in conservativity.

**Changes from the research proofs.** The closure theorem asks the configuration
`(A, w) :: (Γ ++ Δ)` to be apart, where the probe asks it of the two placements and of `Γ ++ Δ`; and
it is stated with `frozenCut`, as the probe's later modules write it. The probe's corollaries for
empty contexts are the instances above.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units. Not ES2022's Thm 4.19 or
thesis cut elimination.

**Not here.** The coherence of two cuts (`LocalisedStellar.CutCoherence`, and for members
`LocalisedStellar.TwoCuts`), the cut through the wiring, with its associativity
(`LocalisedStellar.WiredCut`), and what a relocation does to a cut
(`LocalisedStellar.CutRelocation`). The results that bound the closure theorem: the configuration of
`naive_cut_fails` frozen (`wired_cut_naive`, the probes' `frozen_naive_cut_mem` too) and the strict
identity law (`frozen_identity_fails`), in `LocalisedStellar.IdentityFailures`, and the members of
the empty sequent, in `LocalisedStellar.EmptySequent`. The rules for the connectives on arbitrary
members, which the research has since proved (`placed_tensor` and `placed_par_cons`), are another
package. Statements of the research probes `Probe/CutClosure.lean`, `Probe/FrozenCut.lean` (its
conservativity) and `Probe/FrozenCutCoherence.lean` (its definitions), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The frozen contraction and the frozen cut -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen contraction** of `X` at the sites of `L`: contracted for their colours, and frozen
at them. -/
noncomputable abbrev frozenContraction (L : StableSite → Prop) (X : RawConstellation signature) :
    RawConstellation signature :=
  freeze L (contracted hMGU X (siteColours L))

/-- **The frozen cut** of `X` and `Y` at the sites of `L`: the frozen contraction of `X ⊎ Y`. -/
noncomputable abbrev frozenCut (L : StableSite → Prop) (X Y : RawConstellation signature) :
    RawConstellation signature :=
  frozenContraction hMGU L (X.disjointUnion Y)

end Frozen

/-! ## The closure of the frozen cut -/

section Closure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **The closure of the frozen cut**: the frozen cut, at the sites of `A`, of a member of `⊢ A, Γ`
and a member of `⊢ A^⊥, Δ`, with `A` and `A^⊥` at one address and `A`, `Γ` and `Δ` apart, is a
member of `⊢ Γ, Δ`. `Γ` and `Δ` may be empty. -/
theorem cut_closure (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) {Φ Ψ : RawConstellation signature}
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    placed (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  have hΦ' : Located (sitesUnion (formulaSites A w) (placedSites (Γ ++ Δ))) Φ :=
    hΦ.1.2.mono fun ℓ h => by
      rw [placedSites_cons] at h
      rw [placedSites_append]
      exact h.imp_right .inl
  have hΨ' : Located (sitesUnion (formulaSites A w) (placedSites (Γ ++ Δ))) Ψ :=
    hΨ.1.2.mono fun ℓ h => by
      rw [placedSites_cons, formulaSites_dual] at h
      rw [placedSites_append]
      exact h.imp_right .inr
  exact frozen_mem hMGU (formulaSites_apart_placed hap.head)
    (Located.disjointUnion_same hΦ' hΨ') (T := placedTests (Γ ++ Δ))
    (fun _ hT => placedTests_located _ hT) (fun _ hU hO => ⟨hU, hO⟩)
    (fun _ hT => cut_oneClassTree hMGU hap hΦ hΨ hT) (exists_placedTests (Γ ++ Δ))

end Closure

/-! ## Conservativity -/

section Conservativity

open ProofLikeStructure

variable {Γ Δ : List Formula} {A : Formula}
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L : StableSite → Prop}

/-- **Conservativity, derivations**: freezing the executed cut of the vehicles of two MIX-free
derivations, at any sites apart from the conclusion's, changes nothing. -/
theorem frozen_cut_conservative (hap : Apart L (placedSites (rootPlacement (Γ ++ Δ) 0)))
    (d' : Derivation (A :: Γ)) (hm' : d'.MixFree) (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    freeze L (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) =
      rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable :=
  freeze_eq_self hap (cut_mem_sequent hMGU d' hm' d hm).1.2

/-- **Conservativity, proof nets**: the same for the executed cut of two MLL proof nets. -/
theorem frozen_cut_conservative_nets (hap : Apart L (placedSites (rootPlacement (Γ ++ Δ) 0)))
    {L₁ L₂ : Links} (hL₁ : IsLinking (A :: Γ) L₁) (hd₁ : JoinsDual (A :: Γ) L₁)
    (hc₁ : (structureOf (A :: Γ) L₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) L₂) (hd₂ : JoinsDual (A.dual :: Δ) L₂)
    (hc₂ : (structureOf (A.dual :: Δ) L₂).CorrectMLL = true) :
    freeze L (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂)))) selectStable) =
      rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂)))) selectStable :=
  freeze_eq_self hap (cut_mem_sequent_nets hMGU hL₁ hd₁ hc₁ hL₂ hd₂ hc₂).1.2

end Conservativity

end TranscendentalSyntax.MLL.LocalisedStellar
