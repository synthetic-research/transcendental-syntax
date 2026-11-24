import Probe.IdentityAdmissible

/-!
# Probe (research only, #58 C3): the category of admissible morphisms (CAT)

**What this module is.** An assembly of proved facts, in the style of
`Probe/SemicategorySummary.lean`: closure (I1), the canonical identities and their laws (I2, I3),
associativity, congruence and independence (SC), with two facts on relocations that the assembly
needs (`comp_relocate`, `exists_moves`). The objects are the formulas. A morphism `A → B` is an
*admissible* morphism (`IsAdmissible`). Two morphisms are the same when they are
`PlainSiteEquivalent`. `hMGU` is explicit where the execution is used.

**At addresses** (`AddressedLaws`, `addressed_laws`). Each law holds at every choice of apart
addresses, and says which relocation it uses:
- the admissible morphisms respect the equality, and are moved by a relocation of their two
  addresses;
- closure; the canonical identity is admissible; congruence;
- associativity, up to presentation (`admissible_assoc`);
- the unit laws, up to presentation (`admissible_unit_left`, `admissible_unit_right`): the morphism
  is relocated, by any relocation that moves the address that is cut and keeps the other one;
- independence of the interface addresses;
- naturality: composition commutes with a relocation that moves its four addresses
  (`comp_relocate`).

**At the roots, with no quotient** (`CategoryLaws`, `admissible_category`). `CategoryLaws` states
the laws of a category whose arrows are compared by an equivalence relation. They hold for:
- the arrows `A → B`, the admissible morphisms with `A^⊥` at the root `0` and `B` at the root `1`,
  compared by `PlainSiteEquivalent`;
- the composition `rootComp B f g`, the wired cut at the roots `2` and `3` of `f`, with its output
  relocated from `1` to `2` (`rootOut`), and `g`, with its input relocated from `0` to `3`
  (`rootIn`);
- the canonical identities, at the roots `0` and `1` (`rootIdent`).

The relocations are fixed tables of root indices (`tableReloc`). At the roots the unit laws need no
relocation and hold up to presentation (`rootComp_ident`, `rootIdent_comp`). Associativity holds for
all morphisms (`rootComp_assoc`): by independence and naturality, the two bracketings are brought to
six root addresses, where they are equivalent presentations.

**The roots are no restriction** (`comp_root`). For morphisms at any apart addresses, their
composite, relocated to the roots, is the root composite of the two, relocated to the roots,
whatever the relocations. Any apart placement can be moved onto any other one of the same formulas
(`exists_moves`).

By I2 (`isAdmissible_iff_invariant`), the admissible morphisms are the largest class of morphisms on
which the canonical identities are units on both sides.

**Not claimed.** No monoidal structure, no duality. No quotient is taken. For morphisms that are not
admissible there are the laws of the semicategory only (`semicategory_laws`, `rootComp_assoc`); the
retraction of all morphisms onto this category is in `Probe/CanonicalRetraction.lean`. Scope: the
localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires relocate_etaWires)
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves frozenCut_relocate_sites
  relocate_cutWires located_frozenCut relocate_congr_located relocate_fixed apart_of_index
  apart_comm movesBelow_comp exists_reloc_moving_one)
open LocalisedStellar.BlockFacts (relocTrans freshIndex lt_freshIndex)

/-! ## Composition and relocation -/

section Relocation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a a₁ b b₁ b' b₁' c c₁ : SequentVertex} {f g : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **The four addresses of a composition, moved.** -/
theorem movesBelow_of_moves_four {w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ : SequentVertex} {C₁ C₂ C₃ C₄ : Formula}
    (h : Moves ρ [(C₁, w₁), (C₂, w₂), (C₃, w₃), (C₄, w₄)]
      [(C₁, v₁), (C₂, v₂), (C₃, v₃), (C₄, v₄)]) :
    ρ.MovesBelow w₁ v₁ ∧ ρ.MovesBelow w₂ v₂ ∧ ρ.MovesBelow w₃ v₃ ∧ ρ.MovesBelow w₄ v₄ := by
  cases h with
  | cons _ h₁ t =>
    cases t with
    | cons _ h₂ t =>
      cases t with
      | cons _ h₃ t =>
        cases t with
        | cons _ h₄ _ => exact ⟨h₁, h₂, h₃, h₄⟩

/-- **Composition commutes with relocation**, as morphisms: for a relocation that moves the four
addresses, the composite of the relocated morphisms, at the moved interface, is the relocated
composite, up to the sites of plain rays. -/
theorem comp_relocate (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g)
    (hρ : Moves ρ [(A.dual, a), (B, b), (B.dual, b'), (C, c)]
      [(A.dual, a₁), (B, b₁), (B.dual, b₁'), (C, c₁)]) :
    PlainSiteEquivalent (wiredCut hMGU B b₁ b₁' (ρ.relocate f) (ρ.relocate g))
      (ρ.relocate (wiredCut hMGU B b b' f g)) := by
  obtain ⟨-, hb, hb', -⟩ := movesBelow_of_moves_four hρ
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  have hK : placed ((B.dual, b) :: [(B, b')]) (wiring B b b') := placed_wiring
    (Γ := [(A.dual, a)]) (placedApart_of_snd_perm
      (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
      ((List.Perm.swap b a [b']).trans ((List.Perm.swap b' a []).cons b)))
  have h₁ : PlainSiteEquivalent
      (frozenCut hMGU (formulaSites B b₁) (ρ.relocate f) (wiring B b₁ b₁'))
      (ρ.relocate (frozenCut hMGU (formulaSites B b) f (wiring B b b'))) := by
    have h := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites B b) hf'.1.2 hK.1.2
    rwa [SiteRelocation.imageSites_formulaSites B hb, relocate_cutWires B hb hb'] at h
  have h₂ := frozenCut_relocate_sites hMGU (ρ := ρ) (L := formulaSites B b')
    (located_frozenCut hMGU hf' hK) hg.mem.1.2
  rw [SiteRelocation.imageSites_formulaSites B hb'] at h₂
  exact (PlainSiteEquivalent.frozenCut hMGU h₁ (PlainSiteEquivalent.refl _)).trans h₂

end Relocation

/-! ## The laws, at addresses -/

section Addressed

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C D : Formula} {a a₀ a₁ b b' b₀ b₀' b₁ b₁' c c' d : SequentVertex}
  {f g h : RawConstellation signature} {ρ ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}

/-- **Associativity of admissible morphisms**, at six apart addresses: the two bracketings are
equivalent presentations, hence equal, and both are admissible morphisms. -/
theorem admissible_assoc
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c), (C.dual, c'), (D, d)])
    (hf : IsAdmissible A B a b f) (hg : IsAdmissible B C b' c g) (hh : IsAdmissible C D c' d h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      PlainSiteEquivalent (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h)
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      IsAdmissible A D a d (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
      IsAdmissible A D a d (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have h₁ : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have h₂ : PlacedApart [(A.dual, a), (C, c), (C.dual, c'), (D, d)] :=
    hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  have h₃ : PlacedApart [(B.dual, b'), (C, c), (C.dual, c'), (D, d)] := hap.tail.tail
  have h₄ : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (D, d)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _
      (List.Sublist.refl _))))))
  obtain ⟨e, e'⟩ := comp_assoc hMGU hap hf.morphism hg.morphism hh.morphism
  exact ⟨e, e', IsAdmissible.comp hMGU h₂ (IsAdmissible.comp hMGU h₁ hf hg) hh,
    IsAdmissible.comp hMGU h₄ hf (IsAdmissible.comp hMGU h₃ hg hh)⟩

/-- **The left unit law**: the composite with the canonical identity of `B`, at apart addresses, is
the morphism, with its output relocated by any relocation that moves it there and keeps the input;
as a presentation, hence as a morphism. -/
theorem admissible_unit_left (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsAdmissible A B a b f) (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)]) :
    (wiredCut hMGU B b b' f (etaWires B.dual b' c)).PresentationEquivalent (ρ.relocate f) ∧
      PlainSiteEquivalent (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (ρ.relocate f) :=
  have e := wiredCut_canonicalIdentity_left hMGU hap hf.morphism hf.output hρ
  ⟨e, PlainSiteEquivalent.of_equivalent e⟩

/-- **The right unit law**: the composite of the canonical identity of `A` with the morphism, at
apart addresses, is the morphism, with its input relocated. -/
theorem admissible_unit_right (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
    (hf : IsAdmissible A B a b f) (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)]) :
    (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f).PresentationEquivalent (ρ.relocate f) ∧
      PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (ρ.relocate f) :=
  have e := wiredCut_canonicalIdentity_right hMGU hap hf.morphism hf.input hρ
  ⟨e, PlainSiteEquivalent.of_equivalent e⟩

/-- **The laws of the category of admissible morphisms**, at addresses. The objects are the
formulas; a morphism `A → B` is an admissible morphism at two apart addresses, and the equality is
`PlainSiteEquivalent`. Each law says at which addresses it holds, and by which relocation. -/
structure AddressedLaws : Prop where
  /-- Admissible morphisms respect the equality. -/
  equality : ∀ {A B : Formula} {a b : SequentVertex} {f f' : RawConstellation signature},
    PlainSiteEquivalent f f' → (IsAdmissible A B a b f ↔ IsAdmissible A B a b f')
  /-- A relocation that moves the two addresses moves the admissible morphisms. -/
  relocation : ∀ {A B : Formula} {a b a₁ b₁ : SequentVertex} {f : RawConstellation signature}
    {ρ : SiteRelocation}, Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₁), (B, b₁)] →
      IsAdmissible A B a b f → IsAdmissible A B a₁ b₁ (ρ.relocate f)
  /-- The composite of admissible morphisms is admissible. -/
  closure : ∀ {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] → IsAdmissible A B a b f →
      IsAdmissible B C b' c g → IsAdmissible A C a c (wiredCut hMGU B b b' f g)
  /-- The canonical identity is admissible. -/
  identity : ∀ (B : Formula) {b' c : SequentVertex}, MLL.Apart (Below b') (Below c) →
    IsAdmissible B B b' c (etaWires B.dual b' c)
  /-- Composition respects the equality. -/
  congruence : ∀ {B : Formula} {b b' : SequentVertex} {f f' g g' : RawConstellation signature},
    PlainSiteEquivalent f f' → PlainSiteEquivalent g g' →
      PlainSiteEquivalent (wiredCut hMGU B b b' f g) (wiredCut hMGU B b b' f' g')
  /-- The two bracketings of three composable morphisms are equal, and already equivalent
  presentations. -/
  associativity : ∀ {A B C D : Formula} {a b b' c c' d : SequentVertex}
    {f g h : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c), (C.dual, c'), (D, d)] →
      IsAdmissible A B a b f → IsAdmissible B C b' c g → IsAdmissible C D c' d h →
        (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
            (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
          PlainSiteEquivalent (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h)
            (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h))
  /-- The canonical identity of `B` is a unit on the left, up to the relocation of the output. -/
  unitLeft : ∀ {A B : Formula} {a b b' c : SequentVertex} {f : RawConstellation signature}
    {ρ : SiteRelocation}, PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] →
      IsAdmissible A B a b f → Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] →
        (wiredCut hMGU B b b' f (etaWires B.dual b' c)).PresentationEquivalent (ρ.relocate f) ∧
          PlainSiteEquivalent (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (ρ.relocate f)
  /-- The canonical identity of `A` is a unit on the right, up to the relocation of the input. -/
  unitRight : ∀ {A B : Formula} {a₀ a₁ a b : SequentVertex} {f : RawConstellation signature}
    {ρ : SiteRelocation}, PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)] →
      IsAdmissible A B a b f → Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)] →
        (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f).PresentationEquivalent (ρ.relocate f) ∧
          PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (ρ.relocate f)
  /-- The composite does not depend on the choice of the fresh interface addresses. -/
  independence : ∀ {A B C : Formula} {a b₀ b₀' b b' b₁ b₁' c : SequentVertex}
    {f g : RawConstellation signature} {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation},
    IsAdmissible A B a b₀ f → IsAdmissible B C b₀' c g →
      Moves ρ₁ [(B, b₀), (A.dual, a)] [(B, b), (A.dual, a)] →
      Moves ρ₂ [(B.dual, b₀'), (C, c)] [(B.dual, b'), (C, c)] →
      Moves ρ₁' [(B, b₀), (A.dual, a)] [(B, b₁), (A.dual, a)] →
      Moves ρ₂' [(B.dual, b₀'), (C, c)] [(B.dual, b₁'), (C, c)] →
      PlacedApart [(B, b), (B.dual, b'), (A.dual, a), (C, c)] →
      PlacedApart [(B, b₁), (B.dual, b₁'), (A.dual, a), (C, c)] →
        PlainSiteEquivalent (wiredCut hMGU B b b' (ρ₁.relocate f) (ρ₂.relocate g))
          (wiredCut hMGU B b₁ b₁' (ρ₁'.relocate f) (ρ₂'.relocate g))
  /-- Composition commutes with a relocation that moves the four addresses. -/
  naturality : ∀ {A B C : Formula} {a b b' c a₁ b₁ b₁' c₁ : SequentVertex}
    {f g : RawConstellation signature} {ρ : SiteRelocation},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] → IsAdmissible A B a b f →
      IsAdmissible B C b' c g →
      Moves ρ [(A.dual, a), (B, b), (B.dual, b'), (C, c)]
        [(A.dual, a₁), (B, b₁), (B.dual, b₁'), (C, c₁)] →
        PlainSiteEquivalent (wiredCut hMGU B b₁ b₁' (ρ.relocate f) (ρ.relocate g))
          (ρ.relocate (wiredCut hMGU B b b' f g))

/-- **CAT, at addresses**: the admissible morphisms satisfy the laws. -/
theorem addressed_laws : AddressedLaws hMGU where
  equality h := IsAdmissible.congr h
  relocation hρ hf := hf.relocate hρ
  closure hap hf hg := IsAdmissible.comp hMGU hap hf hg
  identity B := canonicalIdentity_isAdmissible B
  congruence hf hg := comp_congr hMGU hf hg
  associativity hap hf hg hh :=
    have e := admissible_assoc hMGU hap hf hg hh
    ⟨e.1, e.2.1⟩
  unitLeft hap hf hρ := admissible_unit_left hMGU hap hf hρ
  unitRight hap hf hρ := admissible_unit_right hMGU hap hf hρ
  independence hf hg h₁ h₂ h₁' h₂' hap hap' :=
    comp_independent_of_addresses hMGU hf.morphism hg.morphism h₁ h₂ h₁' h₂' hap hap'
  naturality hap hf hg hρ := comp_relocate hMGU hap hf.morphism hg.morphism hρ

end Addressed

/-! ## Relocations by a table of root indices -/

section Table

/-- **The index map of a table**: the index `n` goes to the `n`-th entry, and an index past the
table to a large one. -/
def tableIndex (l : List Nat) (n : Nat) : Nat := (l[n]?).getD (n + 100)

theorem tableIndex_of_getElem? {l : List Nat} {n x : Nat} (h : l[n]? = some x) :
    tableIndex l n = x := by
  unfold tableIndex
  rw [h]
  rfl

theorem tableIndex_injective {l : List Nat} (hl : l.Nodup) (hb : ∀ x ∈ l, x < 100) {m n : Nat}
    (h : tableIndex l m = tableIndex l n) : m = n := by
  unfold tableIndex at h
  rcases hm : l[m]? with _ | x <;> rcases hn : l[n]? with _ | y <;> rw [hm, hn] at h
  · have h' : m + 100 = n + 100 := h
    omega
  · have h' : m + 100 = y := h
    have := hb y (List.mem_of_getElem? hn)
    omega
  · have h' : x = n + 100 := h
    have := hb x (List.mem_of_getElem? hm)
    omega
  · have h' : x = y := h
    subst h'
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hm).1 hl).mp (hm.trans hn.symm)

/-- **The relocation of a table of root indices**: the root `n` goes to the root of the `n`-th
entry. -/
def tableReloc (l : List Nat) (hl : l.Nodup) (hb : ∀ x ∈ l, x < 100) : SiteRelocation :=
  SiteRelocation.reindex (tableIndex l) (tableIndex_injective hl hb)

variable {l : List Nat} {hl : l.Nodup} {hb : ∀ x ∈ l, x < 100} {C₁ C₂ C₃ C₄ : Formula}
  {n₁ n₂ n₃ n₄ x₁ x₂ x₃ x₄ : Nat}

theorem tableReloc_movesBelow (h : l[n₁]? = some x₁) :
    (tableReloc l hl hb).MovesBelow (n₁, []) (x₁, []) := fun π => by
  show StableSite.address (tableIndex l n₁, [] ++ π) = _
  rw [tableIndex_of_getElem? h]

theorem tableReloc_moves_two (h₁ : l[n₁]? = some x₁) (h₂ : l[n₂]? = some x₂) :
    Moves (tableReloc l hl hb) [(C₁, (n₁, [])), (C₂, (n₂, []))]
      [(C₁, (x₁, [])), (C₂, (x₂, []))] :=
  .cons _ (tableReloc_movesBelow h₁) (.cons _ (tableReloc_movesBelow h₂) .nil)

theorem tableReloc_moves_four (h₁ : l[n₁]? = some x₁) (h₂ : l[n₂]? = some x₂)
    (h₃ : l[n₃]? = some x₃) (h₄ : l[n₄]? = some x₄) :
    Moves (tableReloc l hl hb) [(C₁, (n₁, [])), (C₂, (n₂, [])), (C₃, (n₃, [])), (C₄, (n₄, []))]
      [(C₁, (x₁, [])), (C₂, (x₂, [])), (C₃, (x₃, [])), (C₄, (x₄, []))] :=
  .cons _ (tableReloc_movesBelow h₁) (.cons _ (tableReloc_movesBelow h₂)
    (.cons _ (tableReloc_movesBelow h₃) (.cons _ (tableReloc_movesBelow h₄) .nil)))

/-- **Root addresses of distinct indices are apart.** -/
theorem placedApart_roots : ∀ (l : List (Formula × Nat)), (l.map Prod.snd).Nodup →
    PlacedApart (l.map fun c => (c.1, (c.2, [])))
  | [], _ => List.Pairwise.nil
  | (C, n) :: l, h => by
      rw [List.map_cons, List.nodup_cons] at h
      refine List.pairwise_cons.mpr ⟨fun d hd => ?_, placedApart_roots l h.2⟩
      obtain ⟨⟨D, m⟩, hm, rfl⟩ := List.mem_map.mp hd
      exact apart_of_index fun (e : n = m) => h.1 (List.mem_map.mpr ⟨(D, m), hm, e.symm⟩)

/-- **Two relocations, one after the other, are one**, on a constellation located at a placement
that they move alike. -/
theorem relocate_eq_of_moves {Θ Θ₁ Θ' : Placement} {σ τ ρ : SiteRelocation} (h : Moves σ Θ Θ₁)
    (h₁ : Moves τ Θ₁ Θ') (h' : Moves ρ Θ Θ') {Φ : RawConstellation signature}
    (hΦ : Located (placedSites Θ) Φ) : τ.relocate (σ.relocate Φ) = ρ.relocate Φ := by
  rw [SiteRelocation.relocate_comp]
  exact relocate_congr_located hΦ (h.map_eq h₁ h')

/-- **Back to the same placement is the same constellation.** -/
theorem relocate_back {Θ Θ₁ : Placement} {σ τ : SiteRelocation} (h : Moves σ Θ Θ₁)
    (h₁ : Moves τ Θ₁ Θ) {Φ : RawConstellation signature} (hΦ : Located (placedSites Θ) Φ) :
    τ.relocate (σ.relocate Φ) = Φ := by
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) Θ Θ :=
    Moves.of_fixed fun _ _ _ => rfl
  rw [relocate_eq_of_moves h h₁ hid hΦ]
  exact relocate_fixed hΦ hid.map_fixed

end Table

/-! ## The category at the root addresses -/

section Root

/-- **The laws of a category, with no quotient**: for objects `Obj` and arrows `Arr`, a notion of
arrow from an object to another, an equality of arrows, a composition through a middle object, and
identities. The equality is an equivalence relation that the notion of arrow and the composition
respect, and associativity and the unit laws hold up to it. -/
structure CategoryLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) : Prop where
  refl : ∀ f, Same f f
  symm : ∀ {f g}, Same f g → Same g f
  trans : ∀ {f g h}, Same f g → Same g h → Same f h
  hom_congr : ∀ {A B f f'}, Same f f' → (Hom A B f ↔ Hom A B f')
  ident_mem : ∀ B, Hom B B (ident B)
  comp_mem : ∀ {A B C f g}, Hom A B f → Hom B C g → Hom A C (comp B f g)
  comp_congr : ∀ {B f f' g g'}, Same f f' → Same g g' → Same (comp B f g) (comp B f' g')
  assoc : ∀ {A B C D f g h}, Hom A B f → Hom B C g → Hom C D h →
    Same (comp C (comp B f g) h) (comp B f (comp C g h))
  comp_ident : ∀ {A B f}, Hom A B f → Same (comp B f (ident B)) f
  ident_comp : ∀ {A B f}, Hom A B f → Same (comp A (ident A) f) f

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C D : Formula} {f g h : RawConstellation signature}

/-- **The relocation of the first morphism** of a composition: its output goes from the root `1` to
the root `2`. -/
def rootOut : SiteRelocation := tableReloc [0, 2] (by decide) (by decide)

/-- **The relocation of the second**: its input goes from the root `0` to the root `3`. -/
def rootIn : SiteRelocation := tableReloc [3, 1] (by decide) (by decide)

/-- **The composition at the roots**: for `f : A → B` and `g : B → C`, both at the roots `0` and
`1`, with `B` put at the root `2` and `B^⊥` at the root `3`. -/
noncomputable def rootComp (B : Formula) (f g : RawConstellation signature) :
    RawConstellation signature :=
  wiredCut hMGU B (2, []) (3, []) (rootOut.relocate f) (rootIn.relocate g)

/-- **The identity at the roots**: the canonical identity. -/
noncomputable def rootIdent (B : Formula) : RawConstellation signature :=
  etaWires B.dual (0, []) (1, [])

theorem rootOut_moves (C₁ C₂ : Formula) :
    Moves rootOut [(C₁, (0, [])), (C₂, (1, []))] [(C₁, (0, [])), (C₂, (2, []))] :=
  tableReloc_moves_two rfl rfl

theorem rootIn_moves (C₁ C₂ : Formula) :
    Moves rootIn [(C₁, (0, [])), (C₂, (1, []))] [(C₁, (3, [])), (C₂, (1, []))] :=
  tableReloc_moves_two rfl rfl

/-- **The four root addresses of a composition.** -/
theorem rootComp_apart (C₁ C₂ C₃ C₄ : Formula) : PlacedApart [(C₁, ((0 : Nat), ([] : List Branch))),
    (C₂, (2, [])), (C₃, (3, [])), (C₄, (1, []))] :=
  placedApart_roots [(C₁, 0), (C₂, 2), (C₃, 3), (C₄, 1)]
    (by show ([0, 2, 3, 1] : List Nat).Nodup; decide)

/-- **The composite is an admissible morphism at the roots.** -/
theorem rootComp_mem (hf : IsAdmissible A B (0, []) (1, []) f)
    (hg : IsAdmissible B C (0, []) (1, []) g) :
    IsAdmissible A C (0, []) (1, []) (rootComp hMGU B f g) :=
  IsAdmissible.comp hMGU (rootComp_apart _ _ _ _) (hf.relocate (rootOut_moves _ _))
    (hg.relocate (rootIn_moves _ _))

/-- **The left unit law at the roots**, as presentations. -/
theorem rootComp_ident (hf : IsAdmissible A B (0, []) (1, []) f) :
    (rootComp hMGU B f (rootIdent B)).PresentationEquivalent f := by
  have hin : rootIn.relocate (rootIdent B) = etaWires B.dual (3, []) (1, []) :=
    relocate_etaWires B.dual (movesBelow_of_moves_pair (rootIn_moves B.dual B)).1
      (movesBelow_of_moves_pair (rootIn_moves B.dual B)).2
  have hback : Moves (tableReloc [0, 5, 1] (by decide) (by decide))
      [(A.dual, (0, [])), (B, (2, []))] [(A.dual, (0, [])), (B, (1, []))] :=
    tableReloc_moves_two rfl rfl
  have hf' := hf.relocate (rootOut_moves A.dual B)
  have e := wiredCut_canonicalIdentity_left hMGU (rootComp_apart A.dual B B.dual B) hf'.morphism
    hf'.output hback
  rw [relocate_back (rootOut_moves A.dual B) hback hf.morphism.mem.1.2] at e
  unfold rootComp
  rw [hin]
  exact e

/-- **The right unit law at the roots**, as presentations. -/
theorem rootIdent_comp (hf : IsAdmissible A B (0, []) (1, []) f) :
    (rootComp hMGU A (rootIdent A) f).PresentationEquivalent f := by
  have hout : rootOut.relocate (rootIdent A) = etaWires A.dual (0, []) (2, []) :=
    relocate_etaWires A.dual (movesBelow_of_moves_pair (rootOut_moves A.dual A)).1
      (movesBelow_of_moves_pair (rootOut_moves A.dual A)).2
  have hback : Moves (tableReloc [5, 1, 6, 0] (by decide) (by decide))
      [(A.dual, (3, [])), (B, (1, []))] [(A.dual, (0, [])), (B, (1, []))] :=
    tableReloc_moves_two rfl rfl
  have hf' := hf.relocate (rootIn_moves A.dual B)
  have e := wiredCut_canonicalIdentity_right hMGU (rootComp_apart A.dual A A.dual B) hf'.morphism
    hf'.input hback
  rw [relocate_back (rootIn_moves A.dual B) hback hf.morphism.mem.1.2] at e
  unfold rootComp
  rw [hout]
  exact e

/-- **The composition at the roots respects the equality.** -/
theorem rootComp_congr {f' g' : RawConstellation signature} (hf : PlainSiteEquivalent f f')
    (hg : PlainSiteEquivalent g g') :
    PlainSiteEquivalent (rootComp hMGU B f g) (rootComp hMGU B f' g') :=
  comp_congr hMGU (hf.relocate rootOut) (hg.relocate rootIn)

/-- **The first bracketing, at six root addresses.** -/
theorem rootComp_left_equivalent (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) (hh : IsMorphism C D (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU C (rootComp hMGU B f g) h)
      (wiredCut hMGU C (6, []) (7, [])
        (wiredCut hMGU B (4, []) (5, []) ((tableReloc [0, 4] (by decide) (by decide)).relocate f)
          ((tableReloc [5, 6] (by decide) (by decide)).relocate g))
        ((tableReloc [7, 1] (by decide) (by decide)).relocate h)) := by
  have hX : IsMorphism A C (0, []) (1, []) (rootComp hMGU B f g) :=
    comp_closure hMGU (rootComp_apart A.dual B B.dual C)
      ⟨(rootOut_moves _ _).placedApart hf.apart, (rootOut_moves _ _).placed_iff.mpr hf.mem⟩
      ⟨(rootIn_moves _ _).placedApart hg.apart, (rootIn_moves _ _).placed_iff.mpr hg.mem⟩
  -- the interface of the outer composition, moved to `6` and `7`
  have e₁ := comp_independent_of_addresses hMGU (b := (2, [])) (b' := (3, [])) (b₁ := (6, []))
    (b₁' := (7, [])) (ρ₁ := rootOut) (ρ₂ := rootIn)
    (ρ₁' := tableReloc [0, 6, 4, 5] (by decide) (by decide))
    (ρ₂' := tableReloc [7, 1] (by decide) (by decide)) hX hh
    (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl)
    (tableReloc_moves_two rfl rfl)
    (placedApart_roots [(C, 2), (C.dual, 3), (A.dual, 0), (D, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide))
    (placedApart_roots [(C, 6), (C.dual, 7), (A.dual, 0), (D, 1)]
      (by show ([6, 7, 0, 1] : List Nat).Nodup; decide))
  -- the inner composition, relocated
  have e₂ := comp_relocate hMGU (rootComp_apart A.dual B B.dual C)
    (a₁ := (0, [])) (b₁ := (4, [])) (b₁' := (5, [])) (c₁ := (6, []))
    (ρ := tableReloc [0, 6, 4, 5] (by decide) (by decide))
    ⟨(rootOut_moves _ _).placedApart hf.apart, (rootOut_moves _ _).placed_iff.mpr hf.mem⟩
    ⟨(rootIn_moves _ _).placedApart hg.apart, (rootIn_moves _ _).placed_iff.mpr hg.mem⟩
    (tableReloc_moves_four rfl rfl rfl rfl)
  rw [relocate_eq_of_moves (rootOut_moves A.dual B)
      (tableReloc_moves_two (C₁ := A.dual) (C₂ := B) rfl rfl)
      (tableReloc_moves_two (l := [0, 4]) (hl := by decide) (hb := by decide) rfl rfl)
      hf.mem.1.2,
    relocate_eq_of_moves (rootIn_moves B.dual C)
      (tableReloc_moves_two (C₁ := B.dual) (C₂ := C) rfl rfl)
      (tableReloc_moves_two (l := [5, 6]) (hl := by decide) (hb := by decide) rfl rfl)
      hg.mem.1.2] at e₂
  exact e₁.trans (comp_congr hMGU e₂.symm (PlainSiteEquivalent.refl _))

/-- **The second bracketing, at the same six root addresses.** -/
theorem rootComp_right_equivalent (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) (hh : IsMorphism C D (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU B f (rootComp hMGU C g h))
      (wiredCut hMGU B (4, []) (5, []) ((tableReloc [0, 4] (by decide) (by decide)).relocate f)
        (wiredCut hMGU C (6, []) (7, []) ((tableReloc [5, 6] (by decide) (by decide)).relocate g)
          ((tableReloc [7, 1] (by decide) (by decide)).relocate h))) := by
  have hY : IsMorphism B D (0, []) (1, []) (rootComp hMGU C g h) :=
    comp_closure hMGU (rootComp_apart B.dual C C.dual D)
      ⟨(rootOut_moves _ _).placedApart hg.apart, (rootOut_moves _ _).placed_iff.mpr hg.mem⟩
      ⟨(rootIn_moves _ _).placedApart hh.apart, (rootIn_moves _ _).placed_iff.mpr hh.mem⟩
  -- the interface of the outer composition, moved to `4` and `5`
  have e₁ := comp_independent_of_addresses hMGU (b := (2, [])) (b' := (3, [])) (b₁ := (4, []))
    (b₁' := (5, [])) (ρ₁ := rootOut) (ρ₂ := rootIn)
    (ρ₁' := tableReloc [0, 4] (by decide) (by decide))
    (ρ₂' := tableReloc [5, 1, 6, 7] (by decide) (by decide)) hf hY
    (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl)
    (tableReloc_moves_two rfl rfl)
    (placedApart_roots [(B, 2), (B.dual, 3), (A.dual, 0), (D, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide))
    (placedApart_roots [(B, 4), (B.dual, 5), (A.dual, 0), (D, 1)]
      (by show ([4, 5, 0, 1] : List Nat).Nodup; decide))
  -- the inner composition, relocated
  have e₂ := comp_relocate hMGU (rootComp_apart B.dual C C.dual D)
    (a₁ := (5, [])) (b₁ := (6, [])) (b₁' := (7, [])) (c₁ := (1, []))
    (ρ := tableReloc [5, 1, 6, 7] (by decide) (by decide))
    ⟨(rootOut_moves _ _).placedApart hg.apart, (rootOut_moves _ _).placed_iff.mpr hg.mem⟩
    ⟨(rootIn_moves _ _).placedApart hh.apart, (rootIn_moves _ _).placed_iff.mpr hh.mem⟩
    (tableReloc_moves_four rfl rfl rfl rfl)
  rw [relocate_eq_of_moves (rootOut_moves B.dual C)
      (tableReloc_moves_two (C₁ := B.dual) (C₂ := C) rfl rfl)
      (tableReloc_moves_two (l := [5, 6]) (hl := by decide) (hb := by decide) rfl rfl)
      hg.mem.1.2,
    relocate_eq_of_moves (rootIn_moves C.dual D)
      (tableReloc_moves_two (C₁ := C.dual) (C₂ := D) rfl rfl)
      (tableReloc_moves_two (l := [7, 1]) (hl := by decide) (hb := by decide) rfl rfl)
      hh.mem.1.2] at e₂
  exact e₁.trans (comp_congr hMGU (PlainSiteEquivalent.refl _) e₂.symm)

/-- **Associativity at the roots**, for all morphisms. -/
theorem rootComp_assoc (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) (hh : IsMorphism C D (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU C (rootComp hMGU B f g) h)
      (rootComp hMGU B f (rootComp hMGU C g h)) := by
  have hF : Moves (tableReloc [0, 4] (by decide) (by decide))
      [(A.dual, (0, [])), (B, (1, []))] [(A.dual, (0, [])), (B, (4, []))] :=
    tableReloc_moves_two rfl rfl
  have hG : Moves (tableReloc [5, 6] (by decide) (by decide))
      [(B.dual, (0, [])), (C, (1, []))] [(B.dual, (5, [])), (C, (6, []))] :=
    tableReloc_moves_two rfl rfl
  have hH : Moves (tableReloc [7, 1] (by decide) (by decide))
      [(C.dual, (0, [])), (D, (1, []))] [(C.dual, (7, [])), (D, (1, []))] :=
    tableReloc_moves_two rfl rfl
  have hap : PlacedApart [(A.dual, ((0 : Nat), ([] : List Branch))), (B, (4, [])),
      (B.dual, (5, [])), (C, (6, [])), (C.dual, (7, [])), (D, (1, []))] :=
    placedApart_roots [(A.dual, 0), (B, 4), (B.dual, 5), (C, 6), (C.dual, 7), (D, 1)]
      (by show ([0, 4, 5, 6, 7, 1] : List Nat).Nodup; decide)
  have e := (comp_assoc hMGU hap ⟨hF.placedApart hf.apart, hF.placed_iff.mpr hf.mem⟩
    ⟨hG.placedApart hg.apart, hG.placed_iff.mpr hg.mem⟩
    ⟨hH.placedApart hh.apart, hH.placed_iff.mpr hh.mem⟩).2
  exact (rootComp_left_equivalent hMGU hf hg hh).trans
    (e.trans (rootComp_right_equivalent hMGU hf hg hh).symm)

/-- **CAT: the category of admissible morphisms**, at the root addresses, with no quotient. The
objects are the formulas; an arrow `A → B` is an admissible morphism with `A^⊥` at the root `0` and
`B` at the root `1`; two arrows are the same when they are `PlainSiteEquivalent`; the composition is
`rootComp`, through the roots `2` and `3`; the identities are the canonical ones. -/
theorem admissible_category : CategoryLaws
    (fun A B f => IsAdmissible A B (0, []) (1, []) f) PlainSiteEquivalent
    (rootComp hMGU) rootIdent where
  refl := PlainSiteEquivalent.refl
  symm e := e.symm
  trans e e' := e.trans e'
  hom_congr e := IsAdmissible.congr e
  ident_mem B := canonicalIdentity_isAdmissible B (apart_of_index (by decide))
  comp_mem hf hg := rootComp_mem hMGU hf hg
  comp_congr hf hg := rootComp_congr hMGU hf hg
  assoc hf hg hh := rootComp_assoc hMGU hf.morphism hg.morphism hh.morphism
  comp_ident hf := PlainSiteEquivalent.of_equivalent (rootComp_ident hMGU hf)
  ident_comp hf := PlainSiteEquivalent.of_equivalent (rootIdent_comp hMGU hf)

end Root

/-! ## The roots are no restriction -/

section Everywhere

/-- **A relocation that keeps a placement, then one that moves it.** -/
theorem moves_comp_of_keeps {σ τ : SiteRelocation} {Θ Θ' : Placement}
    (hσ : ∀ c ∈ Θ, σ.MovesBelow c.2 c.2) (hτ : Moves τ Θ Θ') : Moves (relocTrans σ τ) Θ Θ' := by
  induction hτ with
  | nil => exact .nil
  | cons C hw t ih =>
      exact .cons C (movesBelow_comp (hσ _ List.mem_cons_self) hw)
        (ih fun c hc => hσ c (List.mem_cons_of_mem _ hc))

/-- **An apart placement can be moved onto another one of the same formulas**, apart from it, and a
third placement, apart from both, kept. -/
theorem exists_moves_apart : ∀ {Θ Θ' Ξ : Placement}, Θ.map Prod.fst = Θ'.map Prod.fst →
    PlacedApart (Θ ++ (Θ' ++ Ξ)) →
      ∃ ρ : SiteRelocation, Moves ρ Θ Θ' ∧ ∀ c ∈ Ξ, ρ.MovesBelow c.2 c.2
  | [], [], _, _, _ => ⟨SiteRelocation.reindex (fun n => n) fun h => h, .nil, fun _ _ _ => rfl⟩
  | (C, w) :: Θ, (C', w') :: Θ', Ξ, h, hap => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hw : ∀ c ∈ Θ ++ (Θ' ++ Ξ), MLL.Apart (Below c.2) (Below w) := fun c hc =>
        apart_comm (hap.head c (by
          show c ∈ Θ ++ ((C, w') :: (Θ' ++ Ξ))
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ hc
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
      -- the same placement, with the second address first
      have hap' : PlacedApart ((C, w') :: (Θ ++ (Θ' ++ Ξ))) := by
        have p : (Θ ++ ((C, w') :: (Θ' ++ Ξ))).Perm ((C, w') :: (Θ ++ (Θ' ++ Ξ))) :=
          List.perm_middle
        exact placedApart_perm p hap.tail
      have hw' : ∀ c ∈ Θ ++ (Θ' ++ Ξ), MLL.Apart (Below c.2) (Below w') := fun c hc =>
        apart_comm (hap'.head c hc)
      obtain ⟨σ, hσ, hkeep⟩ := exists_reloc_moving_one (Θ ++ (Θ' ++ Ξ)) hw hw'
      have hap'' : PlacedApart (Θ ++ (Θ' ++ (C, w') :: Ξ)) := by
        have p : ((C, w') :: (Θ ++ (Θ' ++ Ξ))).Perm (Θ ++ (Θ' ++ (C, w') :: Ξ)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_middle.symm
        exact placedApart_perm p hap'
      obtain ⟨τ, hτ, hτΞ⟩ := exists_moves_apart (Θ := Θ) (Θ' := Θ') (Ξ := (C, w') :: Ξ) h hap''
      refine ⟨relocTrans σ τ, .cons C (movesBelow_comp hσ (hτΞ (C, w') List.mem_cons_self))
        (moves_comp_of_keeps (fun c hc => hkeep c (List.mem_append_left _ hc)) hτ), fun c hc => ?_⟩
      exact movesBelow_comp (hkeep c (List.mem_append_right _ (List.mem_append_right _ hc)))
        (hτΞ c (List.mem_cons_of_mem _ hc))
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

/-- **An apart placement can be moved onto any other one of the same formulas.** -/
theorem exists_moves {Θ Θ' : Placement} (h : Θ.map Prod.fst = Θ'.map Prod.fst)
    (hΘ : PlacedApart Θ) (hΘ' : PlacedApart Θ') : ∃ ρ : SiteRelocation, Moves ρ Θ Θ' := by
  let N := max (freshIndex Θ) (freshIndex Θ')
  let Ξ := rootPlacement (Θ.map Prod.fst) N
  have hΞ : PlacedApart Ξ := rootPlacement_apart _ _
  have hfst : Ξ.map Prod.fst = Θ.map Prod.fst := map_fst_rootPlacement _ _
  have hnew : ∀ {Φ : Placement}, freshIndex Φ ≤ N → ∀ c ∈ Φ, ∀ d ∈ Ξ,
      MLL.Apart (Below c.2) (Below d.2) := by
    intro Φ hN c hc d hd
    obtain ⟨j, hj, -⟩ := mem_rootPlacement _ _ hd
    refine apart_of_index ?_
    rw [hj]
    have := lt_freshIndex hc
    show c.2.1 ≠ N + j
    omega
  obtain ⟨σ, hσ, -⟩ := exists_moves_apart (Θ := Θ) (Θ' := Ξ) (Ξ := []) hfst.symm (by
    rw [List.append_nil]
    exact List.pairwise_append.mpr ⟨hΘ, hΞ, fun c hc d hd =>
      hnew (Nat.le_max_left _ _) c hc d hd⟩)
  obtain ⟨τ, hτ, -⟩ := exists_moves_apart (Θ := Ξ) (Θ' := Θ') (Ξ := []) (hfst.trans h) (by
    rw [List.append_nil]
    exact List.pairwise_append.mpr ⟨hΞ, hΘ', fun c hc d hd =>
      apart_comm (hnew (Nat.le_max_right _ _) d hd c hc)⟩)
  have hcomp : ∀ {Θ₁ Θ₂ Θ₃ : Placement}, Moves σ Θ₁ Θ₂ → Moves τ Θ₂ Θ₃ →
      Moves (relocTrans σ τ) Θ₁ Θ₃ := by
    intro Θ₁ Θ₂ Θ₃ h₁ h₂
    induction h₁ generalizing Θ₃ with
    | nil =>
        cases h₂
        exact .nil
    | cons C hw t ih =>
        cases h₂ with
        | cons _ hw' t' => exact .cons C (movesBelow_comp hw hw') (ih t')
  exact ⟨_, hcomp hσ hτ⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature}
  {ρ ρ₁ ρ₂ : SiteRelocation}

/-- **The composition at any addresses is the composition at the roots**: for morphisms `f : A → B`
and `g : B → C` at apart addresses, the composite, relocated to the roots, is the root composition
of the two, relocated to the roots. -/
theorem comp_root (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g)
    (h₁ : Moves ρ₁ [(A.dual, a), (B, b)] [(A.dual, (0, [])), (B, (1, []))])
    (h₂ : Moves ρ₂ [(B.dual, b'), (C, c)] [(B.dual, (0, [])), (C, (1, []))])
    (h : Moves ρ [(A.dual, a), (C, c)] [(A.dual, (0, [])), (C, (1, []))]) :
    PlainSiteEquivalent (ρ.relocate (wiredCut hMGU B b b' f g))
      (rootComp hMGU B (ρ₁.relocate f) (ρ₂.relocate g)) := by
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (Θ' := [(A.dual, ((0 : Nat), ([] : List Branch))), (B, (2, [])), (B.dual, (3, [])),
      (C, (1, []))]) rfl hap (rootComp_apart _ _ _ _)
  obtain ⟨s₁, s₂, s₃, s₄⟩ := movesBelow_of_moves_four hσ
  have e := comp_relocate hMGU hap hf hg hσ
  rw [← relocate_eq_of_moves h₁ (rootOut_moves A.dual B) (.cons _ s₁ (.cons _ s₂ .nil)) hf.mem.1.2,
    ← relocate_eq_of_moves h₂ (rootIn_moves B.dual C) (.cons _ s₃ (.cons _ s₄ .nil))
      hg.mem.1.2] at e
  have hX : IsMorphism A C a c (wiredCut hMGU B b b' f g) := comp_closure hMGU hap hf hg
  rw [relocate_congr_located (ρ' := σ) hX.mem.1.2 (fun ℓ hℓ => by
    have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) [(A.dual, a), (C, c)]
        [(A.dual, a), (C, c)] := Moves.of_fixed fun _ _ _ => rfl
    have e₁ := hid.map_eq h h ℓ hℓ
    have e₂ := hid.map_eq (.cons _ s₁ (.cons _ s₄ .nil)) h ℓ hℓ
    rw [hid.map_fixed ℓ hℓ] at e₁ e₂
    exact e₂.symm)]
  exact e.symm

end Everywhere

end TranscendentalSyntax.MLL.ProbeFrozenCut
