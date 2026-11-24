import Experiments.LocalisedStellar.AddressIndependence

/-!
# The localised stellar model: the laws of the composition of two-formula members

The members of two-formula sequents compose by the wired cut, and the composition satisfies the laws
of a semicategory up to the sites of plain rays, at apart addresses, in the localised stellar model
((V0) in #58, C3), under the library's assumption on unification (`hMGU`). Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

**What it defines and proves.** The objects are the formulas. A *morphism* from `A` to `B` at the
addresses `a` and `b` is a member of `⊢ A^⊥, B`, with `A^⊥` at `a` and `B` at `b`, the two addresses
apart (`IsMorphism`). Two morphisms at the same addresses are *equal* when they are
`PlainSiteEquivalent`, which being a morphism respects (`IsMorphism.congr`). The *composite* of
`f : A → B`, with `B` at `b`, and `g : B → C`, with `B^⊥` at `b'`, is the wired cut
`wiredCut hMGU B b b' f g`.
- *Closure* (`comp_closure`): the composite of two morphisms, at four apart addresses, is a morphism
  `A → C`.
- *Congruence* (`PlainSiteEquivalent.wiredCut`): composition respects the equality of morphisms, in
  both arguments. Neither membership nor apartness is needed.
- *Associativity* (`comp_assoc`): the two bracketings of three composable morphisms, at six apart
  addresses, the same in both, are equivalent presentations, so equal.
- *Independence of the interface addresses* (`comp_independent_of_addresses`, and at roots
  `comp_independent`): relocate two morphisms in two ways that put `B` and `B^⊥` at two choices of
  addresses and keep `A^⊥` and `C`, each choice apart. The two composites are equal.
They are put together in `SemicategoryLaws`, which holds (`semicategory_laws`).

**What is not claimed.** No category: no identity is given, and none of the laws is an identity law.
The equality is the relation `PlainSiteEquivalent`, stated as such: no quotient is taken, and it is
not claimed to be complete, or the coarsest one with these laws. The addresses are given: the
composite of two morphisms is the wired cut at the addresses that they have, and the choice of
others is immaterial up to the equality; no canonical choice is made, and no coherence of the
choices beyond these statements is claimed. No monoidal structure.

**The boundary**, in `LocalisedStellar.IdentityFailures` and `LocalisedStellar.AddressDependence`.
The canonical identity, the vehicle of the η-expanded axiom (`etaWires`,
`LocalisedStellar.CanonicalIdentity`), fails the identity law: for morphisms in
`identity_law_fails_morphism`, stated with the wiring of the cut (`wiring`), which presents it
(`canonicalIdentity_equivalent_wiring`), and for a one-formula member in `frozen_identity_fails`.
The admissible morphisms, among them the canonical identity, are closed under composition
(`LocalisedStellar.Admissibility`), and the canonical identity is a unit, up to presentation,
exactly for the morphisms that are admissible at the interface (`LocalisedStellar.UnitLaws`): with
the canonical identities they satisfy the laws of a category at the root addresses
(`LocalisedStellar.AdmissibleCategory`). The choice of the interface addresses is visible up to
presentation alone, for one-formula members (`wiredCut_address_dependent`) and for two-formula
members (`comp_address_dependent`): a composite with a morphism that misses a leaf of the interface
keeps a plain ray with the symbol of that leaf, which moves with the interface.

**The proof.** The laws are `wiredCut_mem`, `PlainSiteEquivalent.wiredCut`,
`wiredCut_assoc_morphisms` and `wiredCut_independent`, for two-formula sequents. The executed wired
cut gives equal composites (`exWiredCut_equiv`, `LocalisedStellar.WiredCut`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.WiredCut` and `LocalisedStellar.AddressIndependence`.

**Changes from the research proofs.** The statements are those of the probe, whose `comp_congr` is
`PlainSiteEquivalent.wiredCut`. It goes through the frozen contraction of the two members and the
wiring, for which it has independence, by a bridge (`wiredCut_equivalent_simultaneous`); here
independence is for the staged wired cut itself. `comp_independent` is an instance of
`comp_independent_of_addresses`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

Statements of the research probes `Probe/SemicategorySummary.lean` (its laws) and
`Probe/FrozenCutRelocation.lean` (its `comp_independent`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Morphisms -/

section Morphisms

/-- **A morphism** from `A` to `B` at the addresses `a` and `b`: a member of `⊢ A^⊥, B`, with `A^⊥`
at `a` and `B` at `b`, the two addresses apart. Two morphisms at the same addresses are equal when
they are `PlainSiteEquivalent`. -/
structure IsMorphism (A B : Formula) (a b : SequentVertex) (f : RawConstellation signature) :
    Prop where
  apart : PlacedApart [(A.dual, a), (B, b)]
  mem : placed [(A.dual, a), (B, b)] f

/-- **Being a morphism respects the equality of morphisms.** -/
theorem IsMorphism.congr {A B : Formula} {a b : SequentVertex} {f f' : RawConstellation signature}
    (h : PlainSiteEquivalent f f') : IsMorphism A B a b f ↔ IsMorphism A B a b f' :=
  ⟨fun hf => ⟨hf.apart, h.placed_iff.mp hf.mem⟩, fun hf => ⟨hf.apart, h.placed_iff.mpr hf.mem⟩⟩

end Morphisms

/-! ## The laws of composition, one by one -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C D : Formula} {a b b' b₀ b₀' b₁ b₁' c c' d : SequentVertex}
  {f g h : RawConstellation signature} {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}

/-- **Closure**: the composite of `f : A → B`, with `B` at `b`, and `g : B → C`, with `B^⊥` at `b'`,
the four addresses apart, is a morphism `A → C`. -/
theorem comp_closure (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    IsMorphism A C a c (wiredCut hMGU B b b' f g) :=
  ⟨placedApart_of_addresses hap, wiredCut_mem hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
    (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem⟩

/-- **Associativity**: for `f : A → B`, `g : B → C` and `h : C → D` at six apart addresses, the two
bracketings are equivalent presentations, so equal as morphisms. -/
theorem comp_assoc
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c), (C.dual, c'), (D, d)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) (hh : IsMorphism C D c' d h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      PlainSiteEquivalent (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h)
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have e := (wiredCut_assoc_morphisms hMGU (placedApart_of_addresses hap) hf.mem hg.mem hh.mem).1
  exact ⟨e, .of_equivalent e⟩

/-- **Independence of the interface addresses**: relocate `f : A → B` and `g : B → C` in two ways,
`ρ₁` and `ρ₂` putting `B` and `B^⊥` at `b` and `b'`, and `ρ₁'` and `ρ₂'` at `b₁` and `b₁'`, all of
them keeping the other address, each choice apart. The two composites are equal as morphisms
`A → C`. -/
theorem comp_independent_of_addresses (hf : IsMorphism A B a b₀ f) (hg : IsMorphism B C b₀' c g)
    (h₁ : MovesPlacement ρ₁ [(B, b₀), (A.dual, a)] [(B, b), (A.dual, a)])
    (h₂ : MovesPlacement ρ₂ [(B.dual, b₀'), (C, c)] [(B.dual, b'), (C, c)])
    (h₁' : MovesPlacement ρ₁' [(B, b₀), (A.dual, a)] [(B, b₁), (A.dual, a)])
    (h₂' : MovesPlacement ρ₂' [(B.dual, b₀'), (C, c)] [(B.dual, b₁'), (C, c)])
    (hap : PlacedApart [(B, b), (B.dual, b'), (A.dual, a), (C, c)])
    (hap' : PlacedApart [(B, b₁), (B.dual, b₁'), (A.dual, a), (C, c)]) :
    PlainSiteEquivalent (wiredCut hMGU B b b' (ρ₁.relocate f) (ρ₂.relocate g))
      (wiredCut hMGU B b₁ b₁' (ρ₁'.relocate f) (ρ₂'.relocate g)) := by
  have key : ∀ {u u' : SequentVertex}, PlacedApart [(B, u), (B.dual, u'), (A.dual, a), (C, c)] →
      Apart (Below u) (Below u') ∧
        (∀ x ∈ [(A.dual, a)] ++ [(C, c)], Apart (Below x.2) (Below u)) ∧
          ∀ x ∈ [(A.dual, a)] ++ [(C, c)], Apart (Below x.2) (Below u') := fun hap =>
    ⟨hap.head _ List.mem_cons_self,
      fun x hx ℓ h₁ h₂ => hap.head x (List.mem_cons_of_mem _ hx) ℓ h₂ h₁,
      fun x hx ℓ h₁ h₂ => hap.tail.head x hx ℓ h₂ h₁⟩
  obtain ⟨k, l, m⟩ := key hap
  obtain ⟨k', l', m'⟩ := key hap'
  exact wiredCut_independent hMGU (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem h₁ h₂ h₁' h₂'
    k k' l m l' m'

/-- **At the roots**: for `f` in `⊢ A^⊥, B` and `g` in `⊢ B^⊥, C`, at the roots `0` and `1`, put `B`
at a conclusion `n` past them, `B^⊥` at another one `m`, and keep `A^⊥` and `C`. Two choices of `n`
and `m`, and of the relocations, give equal composites. -/
theorem comp_independent (hf : placed [(A.dual, (0, [])), (B, (1, []))] f)
    (hg : placed [(B.dual, (0, [])), (C, (1, []))] g) {n m n' m' : Nat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hnm : n ≠ m) (hn' : 2 ≤ n') (hm' : 2 ≤ m') (hnm' : n' ≠ m')
    (a₁ : ρ₁.MovesBelow (0, []) (0, [])) (b₁ : ρ₁.MovesBelow (1, []) (n, []))
    (b₂ : ρ₂.MovesBelow (0, []) (m, [])) (c₂ : ρ₂.MovesBelow (1, []) (1, []))
    (a₁' : ρ₁'.MovesBelow (0, []) (0, [])) (b₁' : ρ₁'.MovesBelow (1, []) (n', []))
    (b₂' : ρ₂'.MovesBelow (0, []) (m', [])) (c₂' : ρ₂'.MovesBelow (1, []) (1, [])) :
    PlainSiteEquivalent (wiredCut hMGU B (n, []) (m, []) (ρ₁.relocate f) (ρ₂.relocate g))
      (wiredCut hMGU B (n', []) (m', []) (ρ₁'.relocate f) (ρ₂'.relocate g)) := by
  have ne : ∀ {u u' : SequentVertex}, u.1 ≠ u'.1 → Apart (Below u) (Below u') :=
    fun hne _ h₁ h₂ => hne ((index_of_below h₁).symm.trans (index_of_below h₂))
  have hap : ∀ {n m : Nat}, 2 ≤ n → 2 ≤ m → n ≠ m →
      PlacedApart [(B, (n, [])), (B.dual, (m, [])), (A.dual, (0, [])), (C, (1, []))] :=
    fun hn hm hnm => by
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr
        (ne Nat.zero_ne_one)⟩⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact ne (by simp only; omega)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ne (by simp only; omega)
  exact comp_independent_of_addresses hMGU ⟨List.pairwise_pair.mpr (ne Nat.zero_ne_one), hf⟩
    ⟨List.pairwise_pair.mpr (ne Nat.zero_ne_one), hg⟩ (.cons B b₁ (.cons _ a₁ .nil))
    (.cons _ b₂ (.cons C c₂ .nil)) (.cons B b₁' (.cons _ a₁' .nil)) (.cons _ b₂' (.cons C c₂' .nil))
    (hap hn hm hnm) (hap hn' hm' hnm')

end Laws

/-! ## The summary -/

section Summary

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The laws of the composition of morphisms by the wired cut**, at given apart addresses, up to
`PlainSiteEquivalent`: closure, congruence, associativity, and independence of the interface
addresses. No identity. -/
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
  /-- The composite does not depend on the choice of the interface addresses. -/
  independence : ∀ {A B C : Formula} {a b₀ b₀' b b' b₁ b₁' c : SequentVertex}
    {f g : RawConstellation signature} {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation},
    IsMorphism A B a b₀ f → IsMorphism B C b₀' c g →
      MovesPlacement ρ₁ [(B, b₀), (A.dual, a)] [(B, b), (A.dual, a)] →
      MovesPlacement ρ₂ [(B.dual, b₀'), (C, c)] [(B.dual, b'), (C, c)] →
      MovesPlacement ρ₁' [(B, b₀), (A.dual, a)] [(B, b₁), (A.dual, a)] →
      MovesPlacement ρ₂' [(B.dual, b₀'), (C, c)] [(B.dual, b₁'), (C, c)] →
      PlacedApart [(B, b), (B.dual, b'), (A.dual, a), (C, c)] →
      PlacedApart [(B, b₁), (B.dual, b₁'), (A.dual, a), (C, c)] →
        PlainSiteEquivalent (wiredCut hMGU B b b' (ρ₁.relocate f) (ρ₂.relocate g))
          (wiredCut hMGU B b₁ b₁' (ρ₁'.relocate f) (ρ₂'.relocate g))

/-- **The wired cut satisfies the laws.** -/
theorem semicategory_laws : SemicategoryLaws hMGU where
  closure hap hf hg := comp_closure hMGU hap hf hg
  congruence hf hg := hf.wiredCut hMGU hg
  associativity hap hf hg hh := comp_assoc hMGU hap hf hg hh
  independence hf hg h₁ h₂ h₁' h₂' hap hap' :=
    comp_independent_of_addresses hMGU hf hg h₁ h₂ h₁' h₂' hap hap'

end Summary

end TranscendentalSyntax.MLL.LocalisedStellar
