import Experiments.LocalisedStellar.CutCoherence
import Experiments.LocalisedStellar.SelectionIndependence
import Experiments.LocalisedStellar.TwoCutTrees

/-!
# The localised stellar model: two cuts

Two frozen cuts of three members of sequents, in the localised stellar model ((V0) in #58, C3),
under the library's assumption on unification (`hMGU`): they may be made in either order, at once,
or by executing the three members and freezing, with one result up to presentation, which is a
member of the conclusion. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it defines and proves.** Let `Φ` be a member of `⊢ A, Γ`, `Ψ` one of `⊢ A^⊥, B, Δ'` and `Ω`
one of `⊢ B^⊥, Δ`, with all addresses apart. The members are arbitrary and the contexts may be
empty: with `Δ'` empty, `Ψ` is a member of `⊢ A^⊥, B`; with all three empty, the conclusion is the
empty sequent, whose members `LocalisedStellar.FrozenCut` and `LocalisedStellar.EmptySequent`
describe.
- *The staged cut* (`two_cuts_staged`): the frozen cut at `A` of `Φ` and `Ψ`, cut at `B` with `Ω`,
  is a member of `⊢ Γ, Δ', Δ`.
- *Coherence* (`two_cuts_coherent`): the cut at `A` and then at `B`, the cut at `B` and then at `A`,
  and the frozen contraction of `(Φ ⊎ Ψ) ⊎ Ω` at the sites of both are equivalent, up to
  presentation. So the last is a member too (`two_cuts_closure_contracted`).
- *The executed cut* (`two_cuts_closure`, `two_cuts_staged_equiv`): the execution of `(Φ ⊎ Ψ) ⊎ Ω`
  with every stable site selected, frozen at the sites of both cut formulas (`frozenExecution`), is
  a member of `⊢ Γ, Δ', Δ`, and the staged cut is equivalent to it.
  ```lean
  theorem two_cuts_closure
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
      (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
      (hΩ : placed ((B.dual, v) :: Δ) Ω) :
      placed (Γ ++ (Δ' ++ Δ)) (frozenExecution hMGU
        (sitesUnion (formulaSites A w) (formulaSites B v))
        ((Φ.disjointUnion Ψ).disjointUnion Ω))
  ```
- *Links at given sites* (`LinksAt`): a test side has no link inside it (`TestSide.linksAt`), a link
  of a union is inside a side or at a common site of the two (`LinksAt.disjointUnion`), and so every
  link of the three members is at a site of a cut (`two_cuts_linksAt`). When every link of `X` is at
  a site of `L`, the frozen execution of `X` at `L` is its frozen contraction, up to presentation
  (`frozenExecution_equiv_frozenContraction`).

**The proof** (#58 issuecomment-7130001595 and issuecomment-7130223751). The staged cut is the
closure theorem, twice, with exchange (`cut_closure`, `placed_perm`). Coherence is
`two_cuts_of_tree`, with the tree of the two cuts and a test (`two_cuts_oneClassTree`). The executed
form is that executing with every stable site selected is executing for the colours of the sites
that carry every link (`execution_selectStable_equiv_contracted`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, and its classes.
- Item 2 [H4]: located rays and their links.
- Item 3: the selection, immaterial here, since every link is at a cut's site.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Items 6–8 [H1, H2] and item 9: the interpretation of formulas and of placements.
Item 10 (the vehicles) is not used.

**Changes from the research proofs.** The statements are those of the probe, with `LinksAt` stated
by references, `two_cuts_linksAt` and `two_cuts_staged_equiv` its `three_members_linksAt` and
`two_cuts_staged_equivalent`, `TestSide.linksAt` its `testSide_not_dual`, and
`frozenExecution_congr` and `frozenExecution_equiv_frozenContraction` its
`frozenExecution_equivalent` and `frozenExecution_equivalent_frozenContraction`.
`LinksAt.disjointUnion` is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units. The equivalences are of
presentations.

**Not here.** Cuts through a wiring, in `LocalisedStellar.WiredCut`. The results that bound these:
selection independence, behind the executed form, fails for a constellation with a link at another
site (`selection_not_equivalent`, in `LocalisedStellar.ContractionCounterexamples`); and the members
of the empty sequent, the conclusion with all three contexts empty, are in
`LocalisedStellar.EmptySequent`. Statements of the research probes `Probe/TwoCutsClosure.lean` and
`Probe/FrozenCutCoherence.lean` (its executed form), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Links at given sites, and the frozen execution -/

section Links

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L S S' : StableSite → Prop} {X Y : RawConstellation signature}

/-- **Every link of `X` is at a site of `L`**, for `selectStable`. -/
def LinksAt (L : StableSite → Prop) (X : RawConstellation signature) : Prop :=
  ∀ (a b : Nat × Nat) (x y : Term signature), X.rayRef a.1 a.2 = some x →
    X.rayRef b.1 b.2 = some y → Dual selectStable x y → HasSelectedColour (siteColours L) x

/-- **Every link of a union is at a site of `L`** when those of the two sides are, and the common
sites of the two sides are in `L`. -/
theorem LinksAt.disjointUnion (hX : LinksAt L X) (hY : LinksAt L Y) (lX : Located S X)
    (lY : Located S' Y) (h : ∀ ℓ, S ℓ → S' ℓ → L ℓ) : LinksAt L (X.disjointUnion Y) := by
  intro a b x y hx hy hd
  have key : ∀ {x y : Term signature}, LocatedRay S x → LocatedRay S' y → Dual selectStable x y →
      HasSelectedColour (siteColours L) x ∧ HasSelectedColour (siteColours L) y := by
    intro x y hx hy hd
    obtain ⟨c, ℓ, t, s, hℓ, hℓ', ht, hs, rfl, rfl, -⟩ := dual_located hx hy hd
    exact ⟨(hasSelectedColour_siteRay_iff ht).mpr (h ℓ hℓ hℓ'),
      (hasSelectedColour_siteRay_iff hs).mpr (h ℓ hℓ hℓ')⟩
  rw [RawConstellation.rayRef_disjointUnion] at hx hy
  split at hx <;> split at hy
  · exact hX (a.1 / 2, a.2) (b.1 / 2, b.2) x y hx hy hd
  · exact (key (lX _ _ _ hx) (lY _ _ _ hy) hd).1
  · exact (key (lX _ _ _ hy) (lY _ _ _ hx) hd.symm).2
  · exact hY (a.1 / 2, a.2) (b.1 / 2, b.2) x y hx hy hd

/-- **A test side has no link inside it**: no ray of sign `!σℓ` at a site `ℓ` unifies with a ray of
sign `σℓ` there. -/
theorem TestSide.linksAt {σ : StableSite → Bool} (h : TestSide X S σ) : LinksAt L X := by
  intro a b x y hx hy hd
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, hu⟩ :=
    dual_located (h.loc _ _ _ hx) (h.loc _ _ _ hy) hd
  have hc : c = σ ℓ ∨ c = !σ ℓ := by
    cases c <;> cases σ ℓ <;> simp
  rcases hc with rfl | rfl
  · exact (h.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (h.free hx hy hu).elim

/-- **The frozen execution** of `X` at `L`: the execution of `X` with every stable site selected,
frozen at the sites of `L`. -/
noncomputable abbrev frozenExecution (L : StableSite → Prop) (X : RawConstellation signature) :
    RawConstellation signature :=
  freeze L (rayInjectiveExecutionRaw hMGU X selectStable)

/-- **The frozen execution respects presentations.** -/
theorem frozenExecution_congr (h : X.PresentationEquivalent Y) :
    (frozenExecution hMGU L X).PresentationEquivalent (frozenExecution hMGU L Y) := by
  obtain ⟨x⟩ := h
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) x
  exact ⟨freeze_presentationEquiv L e⟩

/-- **The frozen execution is the frozen contraction**, up to presentation, when every link is at a
site of `L`. -/
theorem frozenExecution_equiv_frozenContraction (h : LinksAt L X) :
    (frozenExecution hMGU L X).PresentationEquivalent (frozenContraction hMGU L X) := by
  obtain ⟨e⟩ := (execution_selectStable_equiv_contracted hMGU fun r s hd =>
    h (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd).2
  exact ⟨freeze_presentationEquiv L e⟩

end Links

/-! ## Two cuts of members -/

section Members

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement} {Φ Ψ Ω : RawConstellation signature}

/-- **Every link of three members with two cuts is at a cut's sites**: no link is inside a member,
and the common sites of two members are those of the cut between them. -/
theorem two_cuts_linksAt (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    LinksAt (sitesUnion (formulaSites A w) (formulaSites B v))
      ((Φ.disjointUnion Ψ).disjointUnion Ω) := by
  have hapΦ : PlacedApart ((A, w) :: Γ) := placedApart_of_addresses hap
  have hapΨ : PlacedApart ((A.dual, w) :: (B, v) :: Δ') := placedApart_of_addresses hap
  have hapΩ : PlacedApart ((B.dual, v) :: Δ) := placedApart_of_addresses hap
  have f₁ : Apart (placedSites Γ) (placedSites ((A.dual, w) :: (B, v) :: Δ')) :=
    placedSites_apart_of_addresses hap
  have f₂ : Apart (placedSites Δ) (placedSites ((A, w) :: (B, v) :: (Γ ++ Δ'))) :=
    placedSites_apart_of_addresses hap
  refine ((placed_testSide hapΦ hΦ).linksAt.disjointUnion (placed_testSide hapΨ hΨ).linksAt
    hΦ.1.2 hΨ.1.2 fun ℓ h h' => ?_).disjointUnion (placed_testSide hapΩ hΩ).linksAt
      (Located.disjointUnion hΦ.1.2 hΨ.1.2) hΩ.1.2 fun ℓ h h' => ?_
  · rw [placedSites_cons] at h
    exact h.elim .inl fun h => (f₁ ℓ h h').elim
  · simp only [placedSites_cons, sitesUnion, formulaSites_dual] at h h'
    refine h'.elim .inr fun hΔ => (f₂ ℓ hΔ ?_).elim
    simp only [placedSites_cons, placedSites_append, sitesUnion]
    rcases h with (h | h) | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- **The staged cut**: the frozen cut at `A` of `Φ` and `Ψ`, cut at `B` with `Ω`, is a member of
`⊢ Γ, Δ', Δ`: the closure theorem, twice, with exchange. -/
theorem two_cuts_staged (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (frozenCut hMGU (formulaSites B v)
      (frozenCut hMGU (formulaSites A w) Φ Ψ) Ω) := by
  have h₁ : placed ((B, v) :: (Γ ++ Δ')) (frozenCut hMGU (formulaSites A w) Φ Ψ) :=
    placed_perm List.perm_middle (cut_closure hMGU (Γ := Γ) (Δ := (B, v) :: Δ')
      (placedApart_of_addresses hap) hΦ hΨ)
  have h₂ := cut_closure hMGU (Γ := Γ ++ Δ') (Δ := Δ) (placedApart_of_addresses hap) h₁ hΩ
  rwa [List.append_assoc] at h₂

/-- **Coherence of two frozen cuts of members**: the cut at `A` first and then at `B`, the cut at
`B` first and then at `A`, and the frozen contraction of `(Φ ⊎ Ψ) ⊎ Ω` at the sites of both, are
equivalent, up to presentation. The tree that this needs is that of two cuts and a test
(`two_cuts_oneClassTree`). -/
theorem two_cuts_coherent (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    (frozenCut hMGU (formulaSites B v) (frozenCut hMGU (formulaSites A w) Φ Ψ)
        Ω).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion (formulaSites A w) (formulaSites B v))
          ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU (formulaSites A w) Φ (frozenCut hMGU (formulaSites B v) Ψ
        Ω)).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion (formulaSites A w) (formulaSites B v))
          ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU (formulaSites B v) (frozenCut hMGU (formulaSites A w) Φ Ψ)
        Ω).PresentationEquivalent
        (frozenCut hMGU (formulaSites A w) Φ (frozenCut hMGU (formulaSites B v) Ψ Ω)) := by
  obtain ⟨T, hT⟩ := exists_placedTests (Γ ++ (Δ' ++ Δ))
  have fB : Apart (placedSites [(B, v)]) (placedSites ((A, w) :: Γ)) :=
    placedSites_apart_of_addresses hap
  have fA : Apart (placedSites [(A, w)]) (placedSites ((B.dual, v) :: Δ)) :=
    placedSites_apart_of_addresses hap
  rw [placedSites_singleton] at fA fB
  exact two_cuts_of_tree hMGU hΦ.1.2 hΨ.1.2 hΩ.1.2 (noSelectedRay_of_apart fB hΦ.1.2)
    (noSelectedRay_of_apart fA hΩ.1.2) (two_cuts_oneClassTree hMGU hap hΦ hΨ hΩ hT)

/-- **The closure of two cuts, contracted**: the frozen contraction of `(Φ ⊎ Ψ) ⊎ Ω` at the sites of
both cut formulas is a member of `⊢ Γ, Δ', Δ`. -/
theorem two_cuts_closure_contracted (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (frozenContraction hMGU
      (sitesUnion (formulaSites A w) (formulaSites B v))
      ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨⟨e⟩, -, -⟩ := two_cuts_coherent hMGU hap hΦ hΨ hΩ
  exact placed_of_equiv (two_cuts_staged hMGU hap hΦ hΨ hΩ) e

/-- **The closure of two cuts, executed**: the execution of `(Φ ⊎ Ψ) ⊎ Ω`, with every stable site
selected, frozen at the sites of both cut formulas, is a member of `⊢ Γ, Δ', Δ`. -/
theorem two_cuts_closure (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (frozenExecution hMGU
      (sitesUnion (formulaSites A w) (formulaSites B v))
      ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e⟩ := frozenExecution_equiv_frozenContraction hMGU (two_cuts_linksAt hap hΦ hΨ hΩ)
  exact placed_of_equiv (two_cuts_closure_contracted hMGU hap hΦ hΨ hΩ) e.symm

/-- **The staged cut is the executed cut**, up to presentation: the frozen cut at `A` and then at
`B` is equivalent to the execution of `(Φ ⊎ Ψ) ⊎ Ω`, with every stable site selected, frozen at the
sites of both cut formulas. -/
theorem two_cuts_staged_equiv (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ)
    (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    (frozenCut hMGU (formulaSites B v) (frozenCut hMGU (formulaSites A w) Φ Ψ)
      Ω).PresentationEquivalent
      (frozenExecution hMGU (sitesUnion (formulaSites A w) (formulaSites B v))
        ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨⟨e₁⟩, -, -⟩ := two_cuts_coherent hMGU hap hΦ hΨ hΩ
  obtain ⟨e₂⟩ := frozenExecution_equiv_frozenContraction hMGU (two_cuts_linksAt hap hΦ hΨ hΩ)
  exact ⟨e₁.trans e₂.symm⟩

end Members

end TranscendentalSyntax.MLL.LocalisedStellar
