import Probe.WiredAssoc
import Probe.FrozenCutRelocation
import Probe.FrozenCutIdentity

/-!
# Probe (research only, #58 C3): the semicategory of the wired frozen cut

**What this module is.** An assembly of the established laws of the wired composition of members of
the localised stellar model, in one place, with their hypotheses. It proves nothing new: each law
is the statement of another probe module, or that statement through the bridge named below. `hMGU`
is explicit throughout, and the addresses are apart throughout.

**Objects and morphisms** (`IsMorphism`). The objects are the formulas. A *morphism* from `A` to `B`
at the addresses `a` and `b` is a member of `⊢ A^⊥, B`, with `A^⊥` at `a` and `B` at `b`, the two
addresses apart. Two morphisms at the same addresses are **equal when they are
`PlainSiteEquivalent`** (track B, `FrozenCutRelocation`): their presentations agree up to a
bijection of the stars, of the rays of each star, and a renaming of variables, and up to the sites
of plain rays. Being a morphism respects this (`IsMorphism.congr`). Nothing here is a quotient: the
equality is the relation, stated as such.

**Composition.** The composite of `f : A → B` (with `B` at `b`) and `g : B → C` (with `B^⊥` at `b'`)
is the staged wired cut `wiredCut hMGU B b b' f g`: cut `f` with the wiring at the sites of `B` at
`b`, then with `g` at those of `B` at `b'`. The two interface addresses are fresh: apart from `a`
and `c`, and from each other. The simultaneous wired cut of track B (`FrozenCutRelocation.wiredCut`)
is the frozen contraction of `f ⊎ K ⊎ g` at once; on members at apart addresses the two are
equivalent presentations (`wiredCut_equivalent_simultaneous`, the bridge between the two names
`wiredCut`). So is the execution of the same configuration with every stable site selected, frozen
at the interface (`exWiredCut_equivalent`, W).

**The laws** (`semicategory_laws`, the structure `SemicategoryLaws`):
- *Closure*: the composite of morphisms `A → B` and `B → C` is a morphism `A → C`.
- *Congruence*: composition respects `PlainSiteEquivalent` in both arguments. No hypothesis on
  membership or apartness is needed.
- *Associativity*: the two bracketings of three composable morphisms are equivalent presentations,
  hence `PlainSiteEquivalent`, at one set of apart addresses for both bracketings
  (`wiredCut_assoc_morphisms`).
- *Independence of the fresh addresses*: composites of the same two morphisms, each relocated to
  put its interface at fresh addresses and to keep its other address, are `PlainSiteEquivalent`
  whatever the two choices (track B's `wiredCut_independent`, through the bridge). For fresh roots,
  track B's `comp_independent` is the same in its own form.

**The boundary.** What is not a law of this composition, with the statements that show it. In both
counterexamples the left member is `∅`, a member of the one-formula sequent `⊢ Xᵢ^⊥` (a premise with
empty context), not a two-formula morphism: they show that the strict laws are not valid for wired
cuts of members in general. The identity one is in the configuration of `naive_cut_fails` (and of
W); the relocation one is at general addresses. That the identity law fails for two-formula
morphisms as well is `identity_law_fails_morphism` (`Probe/IdentityMorphismFails.lean`, which
imports this module); the strict relocation law for them is not claimed.
- The strict identity fails, up to presentation and up to `PlainSiteEquivalent`
  (`identity_law_fails`, `identity_law_fails_sites`): `∅` cut with the identity of `Xᵢ^⊥` (the
  axiom's vehicle) is not `∅`.
- The choice of the interface addresses is visible up to presentation alone
  (`relocation_law_fails`, for track B's simultaneous wired cut): in the general form of the
  independence law, `PresentationEquivalent` cannot replace `PlainSiteEquivalent`. The staged form
  of the same failure, at apart addresses, follows by the bridge (`relocation_law_fails_staged`).

**Not claimed.** No category. The canonical identity (the η-expanded axiom) fails the identity
law (`identity_law_fails_morphism`, in `Probe/IdentityMorphismFails.lean`). Whether another
morphism could be an identity for some object is not decided here: `Probe/NoIdentity.lean`, which
imports this module, excludes every left identity at `Xⱼ ⊗ X_k^⊥` (`no_left_identity_tensor`) and
every right identity at its dual (`no_right_identity_par`), and leaves open the other objects and
the other sides of these two; a criterion for every object is in `Probe/IdentityAdmissible.lean`,
and the category of the admissible morphisms in `Probe/AdmissibleCategory.lean`. No monoidal
structure. No quotient, and no claim that `PlainSiteEquivalent` is the coarsest such equality. The
laws are for the given addresses and their fresh choices; no coherence of the independence over
different choices is claimed beyond the statements here. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (freeze)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)

/-! ## Morphisms and their equality -/

section Morphisms

/-- **A morphism** from `A` to `B` at the addresses `a` and `b`: a member of `⊢ A^⊥, B`, with `A^⊥`
at `a` and `B` at `b`, and the addresses apart. Two morphisms at the same addresses are equal when
they are `PlainSiteEquivalent`. -/
structure IsMorphism (A B : Formula) (a b : SequentVertex)
    (f : RawConstellation signature) : Prop where
  apart : PlacedApart [(A.dual, a), (B, b)]
  mem : placed [(A.dual, a), (B, b)] f

/-- **Being a morphism respects the equality of morphisms.** -/
theorem IsMorphism.congr {A B : Formula} {a b : SequentVertex} {f f' : RawConstellation signature}
    (h : PlainSiteEquivalent f f') : IsMorphism A B a b f ↔ IsMorphism A B a b f' :=
  ⟨fun hf => ⟨hf.apart, h.placed_iff.mp hf.mem⟩, fun hf => ⟨hf.apart, h.placed_iff.mpr hf.mem⟩⟩

/-- **Apartness does not see the labels or the order of a placement.** -/
theorem placedApart_of_snd_perm {Θ Θ' : Placement} (h : PlacedApart Θ)
    (p : (Θ.map Prod.snd).Perm (Θ'.map Prod.snd)) : PlacedApart Θ' := by
  have h' := (List.pairwise_map (f := Prod.snd)
    (R := fun w v => MLL.Apart (Below w) (Below v)) (l := Θ)).mpr h
  exact (List.pairwise_map (f := Prod.snd)
    (R := fun w v => MLL.Apart (Below w) (Below v)) (l := Θ')).mp
    ((List.Perm.pairwise_iff (R := fun w v => MLL.Apart (Below w) (Below v))
      (fun {_ _} hxy ℓ h h' => hxy ℓ h' h) p).mp h')

end Morphisms

/-! ## Composition: the bridge and the laws, one by one -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C D : Formula} {a b b' b₀ b₀' c c' d : SequentVertex} {f g h : RawConstellation signature}

/-- **The bridge**: on members at apart addresses, the staged wired cut (this branch's `wiredCut`)
and the simultaneous one (track B's) are equivalent presentations. It is `two_cuts_coherent` (T3
with C7b), with the wiring as the middle member. -/
theorem wiredCut_equivalent_simultaneous {w w' : SequentVertex} {Γ Δ₀ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀))) {X Y : RawConstellation signature}
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ₀) Y) :
    (wiredCut hMGU A w w' X Y).PresentationEquivalent
      (FrozenCutRelocation.wiredCut hMGU A w w' X Y) := by
  obtain ⟨e, -, -⟩ := two_cuts_coherent hMGU (Δ' := []) (by rw [List.nil_append]; exact hap) hX
    (placed_wiring hap) hY
  exact e

/-- **Closure**: the composite of morphisms `f : A → B` and `g : B → C`, `B` at `b` and `B^⊥` at
`b'`, the four addresses apart, is a morphism `A → C` at `a` and `c`. (`wiredCut_mem`.) -/
theorem comp_closure (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    IsMorphism A C a c (wiredCut hMGU B b b' f g) := by
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b))
  have h := wiredCut_mem hMGU (A := B) (w := b) (w' := b') (Γ := [(A.dual, a)]) (Δ₀ := [(C, c)])
    hap' hf' hg.mem
  exact ⟨hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ .slnil)))), h⟩

/-- **Congruence**: composition respects the equality of morphisms in both arguments. Neither
membership nor apartness is needed. -/
theorem comp_congr {f' g' : RawConstellation signature} {b b' : SequentVertex}
    (hf : PlainSiteEquivalent f f') (hg : PlainSiteEquivalent g g') :
    PlainSiteEquivalent (wiredCut hMGU B b b' f g) (wiredCut hMGU B b b' f' g') :=
  PlainSiteEquivalent.frozenCut hMGU
    (PlainSiteEquivalent.frozenCut hMGU hf (PlainSiteEquivalent.refl _)) hg

/-- **Associativity**, for morphisms `f : A → B`, `g : B → C`, `h : C → D` at six apart addresses:
the two bracketings are equivalent presentations, hence equal as morphisms. Both are morphisms
`A → D` (`wiredCut_assoc_mem`). -/
theorem comp_assoc
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c), (C.dual, c'), (D, d)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) (hh : IsMorphism C D c' d h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      PlainSiteEquivalent (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h)
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  obtain ⟨e, -, -⟩ := wiredCut_assoc_morphisms hMGU (A := A) (D := D) (a := a) (d := d)
    (placedApart_of_snd_perm hap (List.Perm.refl _)) hf.mem hg.mem hh.mem
  exact ⟨e, PlainSiteEquivalent.of_equivalent e⟩

/-- **Independence of the fresh addresses**: relocate `f : A → B` and `g : B → C` in two ways, `ρ₁`
and `ρ₂` putting the interfaces of `B` and `B^⊥` at `b` and `b'` and keeping the other addresses,
and `ρ₁'` and `ρ₂'` putting them at `b₁` and `b₁'` and keeping the others too, each choice apart.
The two composites are equal as morphisms `A → C` (`wiredCut_independent` of track B, by the
bridge). -/
theorem comp_independent_of_addresses {b₁ b₁' : SequentVertex}
    {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}
    (hf : IsMorphism A B a b₀ f) (hg : IsMorphism B C b₀' c g)
    (h₁ : Moves ρ₁ [(B, b₀), (A.dual, a)] [(B, b), (A.dual, a)])
    (h₂ : Moves ρ₂ [(B.dual, b₀'), (C, c)] [(B.dual, b'), (C, c)])
    (h₁' : Moves ρ₁' [(B, b₀), (A.dual, a)] [(B, b₁), (A.dual, a)])
    (h₂' : Moves ρ₂' [(B.dual, b₀'), (C, c)] [(B.dual, b₁'), (C, c)])
    (hap : PlacedApart [(B, b), (B.dual, b'), (A.dual, a), (C, c)])
    (hap' : PlacedApart [(B, b₁), (B.dual, b₁'), (A.dual, a), (C, c)]) :
    PlainSiteEquivalent (wiredCut hMGU B b b' (ρ₁.relocate f) (ρ₂.relocate g))
      (wiredCut hMGU B b₁ b₁' (ρ₁'.relocate f) (ρ₂'.relocate g)) := by
  have hf₀ : placed ((B, b₀) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  -- the interfaces, apart from the contexts
  have key : ∀ {v v' : SequentVertex},
      PlacedApart [(B, v), (B.dual, v'), (A.dual, a), (C, c)] →
      PlacedApart ((B, v) :: (B, v') :: ([(A.dual, a)] ++ [(C, c)])) := fun h =>
    placedApart_of_snd_perm h (List.Perm.refl _)
  have hap₁ := key hap
  have hap₂ := key hap'
  have hwv : MLL.Apart (Below b) (Below b') := hap₁.head _ List.mem_cons_self
  have hwv' : MLL.Apart (Below b₁) (Below b₁') := hap₂.head _ List.mem_cons_self
  have ctx : ∀ {v v' : SequentVertex},
      PlacedApart ((B, v) :: (B, v') :: ([(A.dual, a)] ++ [(C, c)])) →
      (∀ x ∈ ([(A.dual, a)] ++ [(C, c)] : Placement), MLL.Apart (Below x.2) (Below v)) ∧
        ∀ x ∈ ([(A.dual, a)] ++ [(C, c)] : Placement), MLL.Apart (Below x.2) (Below v') :=
    fun h => ⟨fun x hx => FrozenCutRelocation.apart_comm
        (h.head x (List.mem_cons_of_mem _ hx)),
      fun x hx => FrozenCutRelocation.apart_comm (h.tail.head x hx)⟩
  -- the two simultaneous composites
  have hind := FrozenCutRelocation.wiredCut_independent hMGU (A := B) (w₀ := b₀) (v₀ := b₀')
    (w := b) (v := b') (w' := b₁) (v' := b₁') (Γ₀ := [(A.dual, a)]) (Δ₀ := [(C, c)])
    (Γ := [(A.dual, a)]) (Δ := [(C, c)]) hf₀ hg.mem h₁ h₂ h₁' h₂' hwv hwv'
    (ctx hap₁).1 (ctx hap₁).2 (ctx hap₂).1 (ctx hap₂).2
  -- the staged ones are the simultaneous ones, up to presentation
  have e₁ := wiredCut_equivalent_simultaneous hMGU hap₁ (h₁.placed_iff.mpr hf₀)
    (h₂.placed_iff.mpr hg.mem)
  have e₂ := wiredCut_equivalent_simultaneous hMGU hap₂ (h₁'.placed_iff.mpr hf₀)
    (h₂'.placed_iff.mpr hg.mem)
  exact (PlainSiteEquivalent.of_equivalent e₁).trans
    (hind.trans (PlainSiteEquivalent.of_equivalent e₂).symm)

end Laws

/-! ## The summary -/

section Summary

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The laws of the wired frozen composition of morphisms**, for the given addresses, up to
`PlainSiteEquivalent` (and associativity up to presentation as well). Closure, congruence,
associativity, and independence of the fresh addresses. The identity law is stated only as a
boundary: it fails for the canonical identity. -/
structure SemicategoryLaws : Prop where
  /-- The composite of morphisms is a morphism. -/
  closure : ∀ {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] → IsMorphism A B a b f →
      IsMorphism B C b' c g → IsMorphism A C a c (wiredCut hMGU B b b' f g)
  /-- Composition respects the equality of morphisms in both arguments. -/
  congruence : ∀ {B : Formula} {b b' : SequentVertex} {f f' g g' : RawConstellation signature},
    PlainSiteEquivalent f f' → PlainSiteEquivalent g g' →
      PlainSiteEquivalent (wiredCut hMGU B b b' f g) (wiredCut hMGU B b b' f' g')
  /-- The two bracketings of three composable morphisms are equal, and already equivalent
  presentations. -/
  associativity : ∀ {A B C D : Formula} {a b b' c c' d : SequentVertex}
    {f g h : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c), (C.dual, c'), (D, d)] →
      IsMorphism A B a b f → IsMorphism B C b' c g → IsMorphism C D c' d h →
        (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
            (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
          PlainSiteEquivalent (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h)
            (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h))
  /-- The composite does not depend on the choice of the fresh interface addresses. -/
  independence : ∀ {A B C : Formula} {a b₀ b₀' b b' b₁ b₁' c : SequentVertex}
    {f g : RawConstellation signature} {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation},
    IsMorphism A B a b₀ f → IsMorphism B C b₀' c g →
      Moves ρ₁ [(B, b₀), (A.dual, a)] [(B, b), (A.dual, a)] →
      Moves ρ₂ [(B.dual, b₀'), (C, c)] [(B.dual, b'), (C, c)] →
      Moves ρ₁' [(B, b₀), (A.dual, a)] [(B, b₁), (A.dual, a)] →
      Moves ρ₂' [(B.dual, b₀'), (C, c)] [(B.dual, b₁'), (C, c)] →
      PlacedApart [(B, b), (B.dual, b'), (A.dual, a), (C, c)] →
      PlacedApart [(B, b₁), (B.dual, b₁'), (A.dual, a), (C, c)] →
        PlainSiteEquivalent (wiredCut hMGU B b b' (ρ₁.relocate f) (ρ₂.relocate g))
          (wiredCut hMGU B b₁ b₁' (ρ₁'.relocate f) (ρ₂'.relocate g))

/-- **SC, the summary**: the wired frozen composition satisfies the laws. -/
theorem semicategory_laws : SemicategoryLaws hMGU where
  closure hap hf hg := comp_closure hMGU hap hf hg
  congruence hf hg := comp_congr hMGU hf hg
  associativity hap hf hg hh := comp_assoc hMGU hap hf hg hh
  independence hf hg h₁ h₂ h₁' h₂' hap hap' :=
    comp_independent_of_addresses hMGU hf hg h₁ h₂ h₁' h₂' hap hap'

end Summary

/-! ## The boundary -/

section Boundary

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The strict identity fails, up to presentation** (`frozen_identity_fails`): the frozen cut of
`∅`, a member of `⊢ Xᵢ^⊥`, with the identity of `Xᵢ^⊥` (the axiom's vehicle) is not equivalent to
`∅`. -/
theorem identity_law_fails (L₁ : StableSite → Prop) (i : Nat) :
    ¬ (freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)).PresentationEquivalent (emptyConstellation signature) :=
  FrozenCutChecks.frozen_identity_fails hMGU L₁ i

/-- **And up to `PlainSiteEquivalent`** (`frozen_identity_fails_sites`). -/
theorem identity_law_fails_sites (L₁ : StableSite → Prop) (i : Nat) :
    ¬ PlainSiteEquivalent (freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)) (emptyConstellation signature) :=
  FrozenCutChecks.frozen_identity_fails_sites hMGU L₁ i

/-- **Independence of the interface addresses fails up to presentation alone** (track B's
`wiredCut_address_dependent`, for its simultaneous wired cut): with `∅`, a member of `⊢ Xᵢ^⊥` at
`w` and at `w'`, and the axiom's vehicle of `⊢ Xᵢ, Xᵢ^⊥` at `(v, u)` and at `(v', u)`, the wired
cuts at the interfaces `w`, `v` and `w'`, `v'` are not equivalent presentations. So, for members
with any contexts, independence holds for `PlainSiteEquivalent` (track B's `wiredCut_independent`)
and not for `PresentationEquivalent`. -/
theorem relocation_law_fails (i : Nat) {w v w' v' u : SequentVertex} (hwv : w ≠ v)
    (hwu : w ≠ u) (hvu : v ≠ u) (hwv' : w' ≠ v') (hwu' : w' ≠ u) (hvu' : v' ≠ u) (hne : w ≠ w') :
    (placed [(.negAtom i, w)] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), v), (.negAtom i, u)] (wire v u)) ∧
      (placed [(.negAtom i, w')] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), v'), (.negAtom i, u)] (wire v' u)) ∧
      ¬ (FrozenCutRelocation.wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
          (wire v u)).PresentationEquivalent
        (FrozenCutRelocation.wiredCut hMGU (.negAtom i) w' v' (emptyConstellation signature)
          (wire v' u)) :=
  FrozenCutRelocation.wiredCut_address_dependent hMGU i hwv hwu hvu hwv' hwu' hvu' hne

/-- **The same for the staged wired cut**, at apart addresses: by the bridge, from
`wiredCut_address_dependent`. -/
theorem relocation_law_fails_staged (i : Nat) {w v w' v' u : SequentVertex}
    (hap : PlacedApart ((Formula.negAtom i, w) :: (Formula.negAtom i, v) ::
      [(Formula.negAtom i, u)]))
    (hap' : PlacedApart ((Formula.negAtom i, w') :: (Formula.negAtom i, v') ::
      [(Formula.negAtom i, u)])) (hne : w ≠ w') :
    ¬ (wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
        (wire v u)).PresentationEquivalent
      (wiredCut hMGU (.negAtom i) w' v' (emptyConstellation signature) (wire v' u)) := by
  have dist : ∀ {x y : SequentVertex}, MLL.Apart (Below x) (Below y) → x ≠ y := @fun x y h e => by
    subst e
    exact h (.address x) ⟨[], by simp⟩ ⟨[], by simp⟩
  have hwv : w ≠ v := dist (hap.head _ List.mem_cons_self)
  have hwu : w ≠ u := dist (hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvu : v ≠ u := dist (hap.tail.head _ List.mem_cons_self)
  have hwv' : w' ≠ v' := dist (hap'.head _ List.mem_cons_self)
  have hwu' : w' ≠ u := dist (hap'.head _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvu' : v' ≠ u := dist (hap'.tail.head _ List.mem_cons_self)
  obtain ⟨⟨hE, hW⟩, ⟨hE', hW'⟩, hnot⟩ :=
    relocation_law_fails hMGU i hwv hwu hvu hwv' hwu' hvu' hne
  rintro ⟨e⟩
  obtain ⟨b₁⟩ := wiredCut_equivalent_simultaneous hMGU (A := .negAtom i) (w := w) (w' := v)
    (Γ := []) (Δ₀ := [(Formula.negAtom i, u)]) hap hE hW
  obtain ⟨b₂⟩ := wiredCut_equivalent_simultaneous hMGU (A := .negAtom i) (w := w') (w' := v')
    (Γ := []) (Δ₀ := [(Formula.negAtom i, u)]) hap' hE' hW'
  exact hnot ⟨b₁.symm.trans (e.trans b₂)⟩

end Boundary

end TranscendentalSyntax.MLL.ProbeFrozenCut
