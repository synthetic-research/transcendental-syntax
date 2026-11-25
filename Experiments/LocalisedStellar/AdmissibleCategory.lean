import Experiments.LocalisedStellar.LawRecords
import Experiments.LocalisedStellar.UnitLaws

/-!
# The localised stellar model: the category of admissible morphisms

The admissible morphisms, composed by the wired cut and compared up to the sites of plain rays,
satisfy the laws of a category at the root addresses, with the canonical identities, in the
localised stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`).
At other addresses the same laws hold, each with the relocation that it states. Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

**What it defines and proves.** The objects are the formulas; a morphism `A → B` is an admissible
morphism (`IsAdmissible`, `LocalisedStellar.Admissibility`), and two morphisms are the same when
they are `PlainSiteEquivalent`.
- *At addresses* (`AddressedLaws`, `addressed_laws`). Each law holds at every choice of apart
  addresses, and says which relocation it uses: the admissible morphisms respect the equality and
  are moved by a relocation of their two addresses (`IsAdmissible.congr`, `IsAdmissible.relocate`);
  closure, and the canonical identity is admissible; congruence; associativity, up to presentation
  (`admissible_assoc`); the unit laws, up to presentation, with the morphism relocated by any
  relocation that moves the address that is cut and keeps the other one (`admissible_unit_left`,
  `admissible_unit_right`); independence of the interface addresses; and naturality: composition
  commutes with a relocation that moves its four addresses, up to the sites of plain rays.
- *At the roots, with no quotient* (`admissible_category`). The laws of a category whose arrows are
  compared by an equivalence relation (`CategoryLaws`, `LocalisedStellar.LawRecords`) hold for the
  admissible morphisms with `A^⊥` at the root `0` and `B` at the root `1` (`IsRootAdmissible`),
  compared by `PlainSiteEquivalent`; the composition `rootComp B f g` is the wired cut at the roots
  `2` and `3` of `f`, with its output moved from `1` to `2` (`rootOut`), and `g`, with its input
  moved from `0` to `3` (`rootIn`); the identities are the canonical ones, at the roots `0` and `1`
  (`rootIdent`).
  ```lean
  theorem admissible_category
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
      CategoryLaws IsRootAdmissible PlainSiteEquivalent (rootComp hMGU) rootIdent
  ```
  At the roots the unit laws need no relocation and hold up to presentation (`rootComp_ident`,
  `rootIdent_comp`). Associativity holds for all morphisms (`rootComp_assoc`), up to the sites of
  plain rays: by independence and naturality, the two bracketings are brought to six root addresses,
  where they are equivalent presentations. The relocations are fixed tables of root indices
  (`tableReloc`).
- *The roots are no restriction* (`comp_root`). For morphisms at any apart addresses, their
  composite, relocated to the roots, is the root composite of the two, relocated to the roots,
  whatever the relocations, up to the sites of plain rays; and any apart placement is moved onto any
  other one of the same formulas (`exists_movesPlacement`, `LocalisedStellar.PlacementRelocation`).
By the exact domain of the unit laws (`isAdmissible_iff_invariant`, `LocalisedStellar.UnitLaws`),
the admissible morphisms are the largest class of morphisms on which the canonical identities are
units on both sides.

**What it does not say.** The category is at the root addresses, where its laws are proved; at other
addresses there are the laws with their relocations, and no category is named. No quotient is taken:
the equality is the relation `PlainSiteEquivalent`, stated as such, and it is not claimed to be the
coarsest one with these laws. The addressed composition is partial, defined at apart addresses; at
the roots it is a total function, whose laws are asked of morphisms. For all morphisms only the laws
of the semicategory hold (`semicategory_laws`, and `rootComp_assoc` here): the canonical identity is
not a unit for them (`identity_law_fails_morphism`, `LocalisedStellar.IdentityFailures`).
Admissibility is a condition on the signs of rays, not provability. No functor to or from a
syntactic category, no monoidal structure, no units of a tensor, no coherence laws, no freeness, and
no cut elimination on derivations. The composition is the wired cut, whose two cuts freeze what the
saturated classes leave; freezing is the model's operation, not ES2022's. The closest precedent is
Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace residual
colours by uncoloured duplicates: there for the residues of all correct diagrams, with one duplicate
for each colour, here only for what the saturated classes leave, with the site kept and the sign
dropped. With them Girard states the Church–Rosser property for several cuts and anticipates the
compositionality of cut (§4.2). The model realises that programme locally: it is neither the
explicit-form construction nor ES2022's semantics, and this category is not the result that Eng and
Seiller state and omit (a ∗-autonomous category of conducts and vehicles, ES2020, p. 17), nor a
proof of it.

**The proof** (#58 issuecomment-7135098916). Closure, congruence, associativity and independence are
those of the semicategory (`LocalisedStellar.SemicategoryLaws`) with the admissibility of composites
(`IsAdmissible.comp`); the unit laws are the two-entry cases of (U1) and (U2)
(`wiredCut_canonicalIdentity_left`, `wiredCut_canonicalIdentity_right`); naturality is that of the
wired cut (`wiredCut_relocate_sites`, `LocalisedStellar.CutRelocation`). At the roots the tables
move the addresses, and two relocations that move a placement alike relocate a constellation located
there alike (`MovesPlacement.relocate_eq`, `MovesPlacement.relocate_self`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.UnitLaws` and `LocalisedStellar.CutRelocation`, through their theorems.

**Changes from the research proofs.** The relocation lemmas of the probe are the library's:
`MovesPlacement` is its `Moves`, `exists_movesPlacement` its `exists_moves`, and
`MovesPlacement.comp`, `MovesPlacement.relocate_eq` and `MovesPlacement.relocate_self` give its
`relocate_eq_of_moves` and `relocate_back`. Its naturality (`comp_relocate`) is the library's
`wiredCut_relocate_sites`, which needs only the two interface addresses moved, and its `comp_congr`
is `PlainSiteEquivalent.wiredCut`. A table asks no bound of its entries: an index past the table
goes past their sum (`tableIndex`), where the probe sends it to `n + 100` and asks the entries to be
below `100`, so `tableReloc` takes the table and its `Nodup` only, and the statements that name a
table (`rootComp_left_equivalent`, `rootComp_right_equivalent`) have one argument fewer. The probes'
`AllArrows` and `AdmissibleArrows` (`Probe/RetractionKernel.lean`) are `IsRootMorphism` and
`IsRootAdmissible`, and `admissible_category` names the second where the probe writes it out; the
probe's `rootComp_mem` is `rootComp_isAdmissible`. The records of laws are in
`LocalisedStellar.LawRecords`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The duality of morphisms (`LocalisedStellar.MorphismDuality`). The comparison of this
category with the unary hom-sets of Shulman's `∗`-polycategory of arrows
(`LocalisedStellar.ArrowStarPolycategory`). The retraction of all morphisms onto this category, its
kernel and its factorisation are in `LocalisedStellar.MorphismRetraction`, derived from
normalisation. Statements of the research probes `Probe/AdmissibleCategory.lean`,
`Probe/CanonicalRetraction.lean` (`rootComp_isMorphism`, `rootIdent_isAdmissible`) and
`Probe/RetractionKernel.lean` (the two classes at the roots), of branch
`research/c3-v0-formula-associativity`, unchanged but for the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The laws, at addresses -/

section Addressed

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C D : Formula} {a a₀ a₁ b b' c c' d : SequentVertex}
  {f g h : RawConstellation signature} {ρ : SiteRelocation}

/-- **Associativity of admissible morphisms**, at six apart addresses: the two bracketings are
equivalent presentations, so equal, and both are admissible morphisms. -/
theorem admissible_assoc
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c), (C.dual, c'), (D, d)])
    (hf : IsAdmissible A B a b f) (hg : IsAdmissible B C b' c g) (hh : IsAdmissible C D c' d h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      PlainSiteEquivalent (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h)
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      IsAdmissible A D a d (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
      IsAdmissible A D a d (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have h₁ : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] := placedApart_of_addresses hap
  have h₂ : PlacedApart [(A.dual, a), (C, c), (C.dual, c'), (D, d)] := placedApart_of_addresses hap
  have h₃ : PlacedApart [(B.dual, b'), (C, c), (C.dual, c'), (D, d)] := placedApart_of_addresses hap
  have h₄ : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (D, d)] := placedApart_of_addresses hap
  obtain ⟨e, e'⟩ := comp_assoc hMGU hap hf.morphism hg.morphism hh.morphism
  exact ⟨e, e', IsAdmissible.comp hMGU h₂ (IsAdmissible.comp hMGU h₁ hf hg) hh,
    IsAdmissible.comp hMGU h₄ hf (IsAdmissible.comp hMGU h₃ hg hh)⟩

/-- **The left unit law**: the composite of an admissible morphism `A → B` with the canonical
identity of `B`, at apart addresses, is the morphism with its output relocated, by any relocation
that moves it there and keeps the input; up to presentation, so up to the sites of plain rays. -/
theorem admissible_unit_left (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsAdmissible A B a b f)
    (hρ : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)]) :
    (wiredCut hMGU B b b' f (etaWires B.dual b' c)).PresentationEquivalent (ρ.relocate f) ∧
      PlainSiteEquivalent (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (ρ.relocate f) :=
  have e := wiredCut_canonicalIdentity_left hMGU hap hf.morphism hf.output hρ
  ⟨e, .of_equivalent e⟩

/-- **The right unit law**: the composite of the canonical identity of `A` with an admissible
morphism `A → B`, at apart addresses, is the morphism with its input relocated; up to presentation,
so up to the sites of plain rays. -/
theorem admissible_unit_right (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
    (hf : IsAdmissible A B a b f)
    (hρ : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)]) :
    (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f).PresentationEquivalent (ρ.relocate f) ∧
      PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (ρ.relocate f) :=
  have e := wiredCut_canonicalIdentity_right hMGU hap hf.morphism hf.input hρ
  ⟨e, .of_equivalent e⟩

/-- **The laws of the admissible morphisms, at addresses.** The objects are the formulas; a morphism
`A → B` is an admissible morphism at two apart addresses, and the equality is `PlainSiteEquivalent`.
Each law says at which addresses it holds, and by which relocation. -/
structure AddressedLaws : Prop where
  /-- Admissible morphisms respect the equality. -/
  equality : ∀ {A B : Formula} {a b : SequentVertex} {f f' : RawConstellation signature},
    PlainSiteEquivalent f f' → (IsAdmissible A B a b f ↔ IsAdmissible A B a b f')
  /-- A relocation that moves the two addresses moves the admissible morphisms. -/
  relocation : ∀ {A B : Formula} {a b a₁ b₁ : SequentVertex} {f : RawConstellation signature}
    {ρ : SiteRelocation}, MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₁), (B, b₁)] →
      IsAdmissible A B a b f → IsAdmissible A B a₁ b₁ (ρ.relocate f)
  /-- The composite of admissible morphisms is admissible. -/
  closure : ∀ {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] → IsAdmissible A B a b f →
      IsAdmissible B C b' c g → IsAdmissible A C a c (wiredCut hMGU B b b' f g)
  /-- The canonical identity is admissible. -/
  identity : ∀ (B : Formula) {b' c : SequentVertex}, Apart (Below b') (Below c) →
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
      IsAdmissible A B a b f → MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] →
        (wiredCut hMGU B b b' f (etaWires B.dual b' c)).PresentationEquivalent (ρ.relocate f) ∧
          PlainSiteEquivalent (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (ρ.relocate f)
  /-- The canonical identity of `A` is a unit on the right, up to the relocation of the input. -/
  unitRight : ∀ {A B : Formula} {a₀ a₁ a b : SequentVertex} {f : RawConstellation signature}
    {ρ : SiteRelocation}, PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)] →
      IsAdmissible A B a b f → MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)] →
        (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f).PresentationEquivalent (ρ.relocate f) ∧
          PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (ρ.relocate f)
  /-- The composite does not depend on the choice of the interface addresses. -/
  independence : ∀ {A B C : Formula} {a b₀ b₀' b b' b₁ b₁' c : SequentVertex}
    {f g : RawConstellation signature} {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation},
    IsAdmissible A B a b₀ f → IsAdmissible B C b₀' c g →
      MovesPlacement ρ₁ [(B, b₀), (A.dual, a)] [(B, b), (A.dual, a)] →
      MovesPlacement ρ₂ [(B.dual, b₀'), (C, c)] [(B.dual, b'), (C, c)] →
      MovesPlacement ρ₁' [(B, b₀), (A.dual, a)] [(B, b₁), (A.dual, a)] →
      MovesPlacement ρ₂' [(B.dual, b₀'), (C, c)] [(B.dual, b₁'), (C, c)] →
      PlacedApart [(B, b), (B.dual, b'), (A.dual, a), (C, c)] →
      PlacedApart [(B, b₁), (B.dual, b₁'), (A.dual, a), (C, c)] →
        PlainSiteEquivalent (wiredCut hMGU B b b' (ρ₁.relocate f) (ρ₂.relocate g))
          (wiredCut hMGU B b₁ b₁' (ρ₁'.relocate f) (ρ₂'.relocate g))
  /-- Composition commutes with a relocation that moves the four addresses. -/
  naturality : ∀ {A B C : Formula} {a b b' c a₁ b₁ b₁' c₁ : SequentVertex}
    {f g : RawConstellation signature} {ρ : SiteRelocation},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)] → IsAdmissible A B a b f →
      IsAdmissible B C b' c g →
      MovesPlacement ρ [(A.dual, a), (B, b), (B.dual, b'), (C, c)]
        [(A.dual, a₁), (B, b₁), (B.dual, b₁'), (C, c₁)] →
        PlainSiteEquivalent (wiredCut hMGU B b₁ b₁' (ρ.relocate f) (ρ.relocate g))
          (ρ.relocate (wiredCut hMGU B b b' f g))

/-- **The admissible morphisms satisfy the laws, at addresses.** -/
theorem addressed_laws : AddressedLaws hMGU where
  equality h := IsAdmissible.congr h
  relocation hρ hf := hf.relocate hρ
  closure hap hf hg := IsAdmissible.comp hMGU hap hf hg
  identity B := canonicalIdentity_isAdmissible B
  congruence hf hg := hf.wiredCut hMGU hg
  associativity hap hf hg hh :=
    have e := admissible_assoc hMGU hap hf hg hh
    ⟨e.1, e.2.1⟩
  unitLeft hap hf hρ := admissible_unit_left hMGU hap hf hρ
  unitRight hap hf hρ := admissible_unit_right hMGU hap hf hρ
  independence hf hg h₁ h₂ h₁' h₂' hap hap' :=
    comp_independent_of_addresses hMGU hf.morphism hg.morphism h₁ h₂ h₁' h₂' hap hap'
  naturality _ hf hg hρ := wiredCut_relocate_sites hMGU hf.morphism.mem.1.2 hg.morphism.mem.1.2
    hρ.tail.head hρ.tail.tail.head

end Addressed

/-! ## Relocations by a table of root indices -/

section Table

/-- **The index map of a table**: the index `n` goes to the `n`-th entry of `l`, and an index past
the table to one past all the entries. -/
def tableIndex (l : List Nat) (n : Nat) : Nat := (l[n]?).getD (n + l.sum + 1)

theorem tableIndex_of_getElem? {l : List Nat} {n x : Nat} (h : l[n]? = some x) :
    tableIndex l n = x := by
  unfold tableIndex
  rw [h]
  rfl

theorem tableIndex_injective {l : List Nat} (hl : l.Nodup) {m n : Nat}
    (h : tableIndex l m = tableIndex l n) : m = n := by
  have hsum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum := fun {l} {x} hx => by
    induction l with
    | nil => exact absurd hx List.not_mem_nil
    | cons y l ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := ih hx
          omega
  unfold tableIndex at h
  rcases hm : l[m]? with _ | x <;> rcases hn : l[n]? with _ | y <;> rw [hm, hn] at h
  · have h' : m + l.sum + 1 = n + l.sum + 1 := h
    omega
  · have h' : m + l.sum + 1 = y := h
    have := hsum (List.mem_of_getElem? hn)
    omega
  · have h' : x = n + l.sum + 1 := h
    have := hsum (List.mem_of_getElem? hm)
    omega
  · have h' : x = y := h
    subst h'
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hm).1 hl).mp (hm.trans hn.symm)

/-- **The relocation of a table of root indices**: the root `n` goes to the root of the `n`-th
entry. -/
def tableReloc (l : List Nat) (hl : l.Nodup) : SiteRelocation :=
  SiteRelocation.reindex (tableIndex l) (tableIndex_injective hl)

variable {l : List Nat} {hl : l.Nodup} {C₁ C₂ : Formula} {n₁ n₂ x₁ x₂ : Nat}

theorem tableReloc_movesBelow (h : l[n₁]? = some x₁) :
    (tableReloc l hl).MovesBelow (n₁, []) (x₁, []) := fun π => by
  show StableSite.address (tableIndex l n₁, [] ++ π) = _
  rw [tableIndex_of_getElem? h]

theorem tableReloc_moves_two (h₁ : l[n₁]? = some x₁) (h₂ : l[n₂]? = some x₂) :
    MovesPlacement (tableReloc l hl) [(C₁, (n₁, [])), (C₂, (n₂, []))]
      [(C₁, (x₁, [])), (C₂, (x₂, []))] :=
  .cons _ (tableReloc_movesBelow h₁) (.cons _ (tableReloc_movesBelow h₂) .nil)

/-- **Root addresses of distinct indices are apart.** -/
theorem placedApart_roots : ∀ (l : List (Formula × Nat)), (l.map Prod.snd).Nodup →
    PlacedApart (l.map fun c => (c.1, (c.2, [])))
  | [], _ => List.Pairwise.nil
  | (C, n) :: l, h => by
      rw [List.map_cons, List.nodup_cons] at h
      refine List.pairwise_cons.mpr ⟨fun d hd => ?_, placedApart_roots l h.2⟩
      obtain ⟨⟨D, m⟩, hm, rfl⟩ := List.mem_map.mp hd
      exact apart_of_index fun (e : n = m) => h.1 (List.mem_map.mpr ⟨(D, m), hm, e.symm⟩)

end Table

/-! ## The category at the root addresses -/

section Root

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C D : Formula} {f g h : RawConstellation signature}

/-- **The relocation of the first morphism** of a composition: its output goes from the root `1` to
the root `2`, and its input stays at `0`. -/
def rootOut : SiteRelocation := tableReloc [0, 2] (by decide)

/-- **The relocation of the second**: its input goes from the root `0` to the root `3`, and its
output stays at `1`. -/
def rootIn : SiteRelocation := tableReloc [3, 1] (by decide)

/-- **The composition at the roots**: for `f : A → B` and `g : B → C`, both at the roots `0` and
`1`, the wired cut with `B` put at the root `2` and `B^⊥` at the root `3`. -/
noncomputable def rootComp (B : Formula) (f g : RawConstellation signature) :
    RawConstellation signature :=
  wiredCut hMGU B (2, []) (3, []) (rootOut.relocate f) (rootIn.relocate g)

/-- **The identity at the roots**: the canonical identity, with `B^⊥` at `0` and `B` at `1`. -/
noncomputable def rootIdent (B : Formula) : RawConstellation signature :=
  etaWires B.dual (0, []) (1, [])

/-- **The morphisms at the roots**: `A^⊥` at the root `0` and `B` at the root `1`. -/
abbrev IsRootMorphism : Formula → Formula → RawConstellation signature → Prop :=
  fun A B f => IsMorphism A B (0, []) (1, []) f

/-- **The admissible morphisms at the roots.** -/
abbrev IsRootAdmissible : Formula → Formula → RawConstellation signature → Prop :=
  fun A B f => IsAdmissible A B (0, []) (1, []) f

theorem rootOut_moves (C₁ C₂ : Formula) :
    MovesPlacement rootOut [(C₁, (0, [])), (C₂, (1, []))] [(C₁, (0, [])), (C₂, (2, []))] :=
  tableReloc_moves_two rfl rfl

theorem rootIn_moves (C₁ C₂ : Formula) :
    MovesPlacement rootIn [(C₁, (0, [])), (C₂, (1, []))] [(C₁, (3, [])), (C₂, (1, []))] :=
  tableReloc_moves_two rfl rfl

/-- **The four root addresses of a composition.** -/
theorem rootComp_apart (C₁ C₂ C₃ C₄ : Formula) : PlacedApart [(C₁, ((0 : Nat), ([] : List Branch))),
    (C₂, (2, [])), (C₃, (3, [])), (C₄, (1, []))] :=
  placedApart_roots [(C₁, 0), (C₂, 2), (C₃, 3), (C₄, 1)]
    (by show ([0, 2, 3, 1] : List Nat).Nodup; decide)

/-- **The composite of morphisms at the roots is a morphism at the roots.** -/
theorem rootComp_isMorphism (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    IsMorphism A C (0, []) (1, []) (rootComp hMGU B f g) :=
  comp_closure hMGU (rootComp_apart A.dual B B.dual C) (hf.relocate (rootOut_moves _ _))
    (hg.relocate (rootIn_moves _ _))

/-- **And of admissible morphisms an admissible one.** -/
theorem rootComp_isAdmissible (hf : IsAdmissible A B (0, []) (1, []) f)
    (hg : IsAdmissible B C (0, []) (1, []) g) :
    IsAdmissible A C (0, []) (1, []) (rootComp hMGU B f g) :=
  IsAdmissible.comp hMGU (rootComp_apart _ _ _ _) (hf.relocate (rootOut_moves _ _))
    (hg.relocate (rootIn_moves _ _))

/-- **The canonical identity at the roots is admissible.** -/
theorem rootIdent_isAdmissible (B : Formula) : IsAdmissible B B (0, []) (1, []) (rootIdent B) :=
  canonicalIdentity_isAdmissible B (apart_of_index (by decide))

/-- **The left unit law at the roots**, up to presentation. -/
theorem rootComp_ident (hf : IsAdmissible A B (0, []) (1, []) f) :
    (rootComp hMGU B f (rootIdent B)).PresentationEquivalent f := by
  have hback : MovesPlacement (tableReloc [0, 5, 1] (by decide))
      [(A.dual, (0, [])), (B, (2, []))] [(A.dual, (0, [])), (B, (1, []))] :=
    tableReloc_moves_two rfl rfl
  have hf' := hf.relocate (rootOut_moves A.dual B)
  have e := wiredCut_canonicalIdentity_left hMGU (rootComp_apart A.dual B B.dual B) hf'.morphism
    hf'.output hback
  rw [SiteRelocation.relocate_comp,
    ((rootOut_moves A.dual B).comp hback).relocate_self hf.morphism.mem.1.2] at e
  unfold rootComp rootIdent
  rw [relocate_identity (rootIn_moves B.dual B)]
  exact e

/-- **The right unit law at the roots**, up to presentation. -/
theorem rootIdent_comp (hf : IsAdmissible A B (0, []) (1, []) f) :
    (rootComp hMGU A (rootIdent A) f).PresentationEquivalent f := by
  have hback : MovesPlacement (tableReloc [5, 1, 6, 0] (by decide))
      [(A.dual, (3, [])), (B, (1, []))] [(A.dual, (0, [])), (B, (1, []))] :=
    tableReloc_moves_two rfl rfl
  have hf' := hf.relocate (rootIn_moves A.dual B)
  have e := wiredCut_canonicalIdentity_right hMGU (rootComp_apart A.dual A A.dual B) hf'.morphism
    hf'.input hback
  rw [SiteRelocation.relocate_comp,
    ((rootIn_moves A.dual B).comp hback).relocate_self hf.morphism.mem.1.2] at e
  unfold rootComp rootIdent
  rw [relocate_identity (rootOut_moves A.dual A)]
  exact e

/-- **The composition at the roots respects the equality.** -/
theorem rootComp_congr {f' g' : RawConstellation signature} (hf : PlainSiteEquivalent f f')
    (hg : PlainSiteEquivalent g g') :
    PlainSiteEquivalent (rootComp hMGU B f g) (rootComp hMGU B f' g') :=
  (hf.relocate rootOut).wiredCut hMGU (hg.relocate rootIn)

/-- **The first bracketing, at six root addresses.** -/
theorem rootComp_left_equivalent (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) (hh : IsMorphism C D (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU C (rootComp hMGU B f g) h)
      (wiredCut hMGU C (6, []) (7, [])
        (wiredCut hMGU B (4, []) (5, []) ((tableReloc [0, 4] (by decide)).relocate f)
          ((tableReloc [5, 6] (by decide)).relocate g))
        ((tableReloc [7, 1] (by decide)).relocate h)) := by
  -- the interface of the outer composition, moved to `6` and `7`
  have e₁ := comp_independent_of_addresses hMGU (b := (2, [])) (b' := (3, [])) (b₁ := (6, []))
    (b₁' := (7, [])) (ρ₁ := rootOut) (ρ₂ := rootIn)
    (ρ₁' := tableReloc [0, 6, 4, 5] (by decide)) (ρ₂' := tableReloc [7, 1] (by decide))
    (rootComp_isMorphism hMGU hf hg) hh
    (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl)
    (tableReloc_moves_two rfl rfl)
    (placedApart_roots [(C, 2), (C.dual, 3), (A.dual, 0), (D, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide))
    (placedApart_roots [(C, 6), (C.dual, 7), (A.dual, 0), (D, 1)]
      (by show ([6, 7, 0, 1] : List Nat).Nodup; decide))
  -- the inner composition, relocated
  have e₂ := wiredCut_relocate_sites hMGU (A := B) (ρ := tableReloc [0, 6, 4, 5] (by decide))
    ((rootOut_moves A.dual B).placed_iff.mpr hf.mem).1.2
    ((rootIn_moves B.dual C).placed_iff.mpr hg.mem).1.2
    (tableReloc_movesBelow (n₁ := 2) (x₁ := 4) rfl) (tableReloc_movesBelow (n₁ := 3) (x₁ := 5) rfl)
  have ef : (tableReloc [0, 6, 4, 5] (by decide)).relocate (rootOut.relocate f) =
      (tableReloc [0, 4] (by decide)).relocate f := by
    rw [SiteRelocation.relocate_comp]
    exact ((rootOut_moves A.dual B).comp (tableReloc_moves_two rfl rfl)).relocate_eq
      (tableReloc_moves_two rfl rfl) hf.mem.1.2
  have eg : (tableReloc [0, 6, 4, 5] (by decide)).relocate (rootIn.relocate g) =
      (tableReloc [5, 6] (by decide)).relocate g := by
    rw [SiteRelocation.relocate_comp]
    exact ((rootIn_moves B.dual C).comp (tableReloc_moves_two rfl rfl)).relocate_eq
      (tableReloc_moves_two rfl rfl) hg.mem.1.2
  rw [ef, eg] at e₂
  exact e₁.trans (e₂.symm.wiredCut hMGU (.refl _))

/-- **The second bracketing, at the same six root addresses.** -/
theorem rootComp_right_equivalent (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) (hh : IsMorphism C D (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU B f (rootComp hMGU C g h))
      (wiredCut hMGU B (4, []) (5, []) ((tableReloc [0, 4] (by decide)).relocate f)
        (wiredCut hMGU C (6, []) (7, []) ((tableReloc [5, 6] (by decide)).relocate g)
          ((tableReloc [7, 1] (by decide)).relocate h))) := by
  -- the interface of the outer composition, moved to `4` and `5`
  have e₁ := comp_independent_of_addresses hMGU (b := (2, [])) (b' := (3, [])) (b₁ := (4, []))
    (b₁' := (5, [])) (ρ₁ := rootOut) (ρ₂ := rootIn)
    (ρ₁' := tableReloc [0, 4] (by decide)) (ρ₂' := tableReloc [5, 1, 6, 7] (by decide)) hf
    (rootComp_isMorphism hMGU hg hh)
    (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl)
    (tableReloc_moves_two rfl rfl)
    (placedApart_roots [(B, 2), (B.dual, 3), (A.dual, 0), (D, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide))
    (placedApart_roots [(B, 4), (B.dual, 5), (A.dual, 0), (D, 1)]
      (by show ([4, 5, 0, 1] : List Nat).Nodup; decide))
  -- the inner composition, relocated
  have e₂ := wiredCut_relocate_sites hMGU (A := C) (ρ := tableReloc [5, 1, 6, 7] (by decide))
    ((rootOut_moves B.dual C).placed_iff.mpr hg.mem).1.2
    ((rootIn_moves C.dual D).placed_iff.mpr hh.mem).1.2
    (tableReloc_movesBelow (n₁ := 2) (x₁ := 6) rfl) (tableReloc_movesBelow (n₁ := 3) (x₁ := 7) rfl)
  have eg : (tableReloc [5, 1, 6, 7] (by decide)).relocate (rootOut.relocate g) =
      (tableReloc [5, 6] (by decide)).relocate g := by
    rw [SiteRelocation.relocate_comp]
    exact ((rootOut_moves B.dual C).comp (tableReloc_moves_two rfl rfl)).relocate_eq
      (tableReloc_moves_two rfl rfl) hg.mem.1.2
  have eh : (tableReloc [5, 1, 6, 7] (by decide)).relocate (rootIn.relocate h) =
      (tableReloc [7, 1] (by decide)).relocate h := by
    rw [SiteRelocation.relocate_comp]
    exact ((rootIn_moves C.dual D).comp (tableReloc_moves_two rfl rfl)).relocate_eq
      (tableReloc_moves_two rfl rfl) hh.mem.1.2
  rw [eg, eh] at e₂
  exact e₁.trans ((PlainSiteEquivalent.refl _).wiredCut hMGU e₂.symm)

/-- **Associativity at the roots**, for all morphisms, up to the sites of plain rays. -/
theorem rootComp_assoc (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) (hh : IsMorphism C D (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU C (rootComp hMGU B f g) h)
      (rootComp hMGU B f (rootComp hMGU C g h)) := by
  have hF : MovesPlacement (tableReloc [0, 4] (by decide))
      [(A.dual, (0, [])), (B, (1, []))] [(A.dual, (0, [])), (B, (4, []))] :=
    tableReloc_moves_two rfl rfl
  have hG : MovesPlacement (tableReloc [5, 6] (by decide))
      [(B.dual, (0, [])), (C, (1, []))] [(B.dual, (5, [])), (C, (6, []))] :=
    tableReloc_moves_two rfl rfl
  have hH : MovesPlacement (tableReloc [7, 1] (by decide))
      [(C.dual, (0, [])), (D, (1, []))] [(C.dual, (7, [])), (D, (1, []))] :=
    tableReloc_moves_two rfl rfl
  have hap : PlacedApart [(A.dual, ((0 : Nat), ([] : List Branch))), (B, (4, [])),
      (B.dual, (5, [])), (C, (6, [])), (C.dual, (7, [])), (D, (1, []))] :=
    placedApart_roots [(A.dual, 0), (B, 4), (B.dual, 5), (C, 6), (C.dual, 7), (D, 1)]
      (by show ([0, 4, 5, 6, 7, 1] : List Nat).Nodup; decide)
  have e := (comp_assoc hMGU hap (hf.relocate hF) (hg.relocate hG) (hh.relocate hH)).2
  exact (rootComp_left_equivalent hMGU hf hg hh).trans
    (e.trans (rootComp_right_equivalent hMGU hf hg hh).symm)

/-- **The category of admissible morphisms**, at the root addresses, with no quotient. The objects
are the formulas; an arrow `A → B` is an admissible morphism with `A^⊥` at the root `0` and `B` at
the root `1`; two arrows are the same when they are `PlainSiteEquivalent`; the composition is
`rootComp`, through the roots `2` and `3`; the identities are the canonical ones. -/
theorem admissible_category :
    CategoryLaws IsRootAdmissible PlainSiteEquivalent (rootComp hMGU) rootIdent where
  refl := PlainSiteEquivalent.refl
  symm e := e.symm
  trans e e' := e.trans e'
  hom_congr e := IsAdmissible.congr e
  ident_mem B := rootIdent_isAdmissible B
  comp_mem hf hg := rootComp_isAdmissible hMGU hf hg
  comp_congr hf hg := rootComp_congr hMGU hf hg
  assoc hf hg hh := rootComp_assoc hMGU hf.morphism hg.morphism hh.morphism
  comp_ident hf := .of_equivalent (rootComp_ident hMGU hf)
  ident_comp hf := .of_equivalent (rootIdent_comp hMGU hf)

end Root

/-! ## The roots are no restriction -/

section Everywhere

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature}
  {ρ ρ₁ ρ₂ : SiteRelocation}

/-- **The composition at any addresses is the composition at the roots**: for morphisms `f : A → B`
and `g : B → C` at apart addresses, the composite, relocated to the roots, is the root composite of
the two, relocated to the roots, whatever the relocations; up to the sites of plain rays. -/
theorem comp_root (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g)
    (h₁ : MovesPlacement ρ₁ [(A.dual, a), (B, b)] [(A.dual, (0, [])), (B, (1, []))])
    (h₂ : MovesPlacement ρ₂ [(B.dual, b'), (C, c)] [(B.dual, (0, [])), (C, (1, []))])
    (h : MovesPlacement ρ [(A.dual, a), (C, c)] [(A.dual, (0, [])), (C, (1, []))]) :
    PlainSiteEquivalent (ρ.relocate (wiredCut hMGU B b b' f g))
      (rootComp hMGU B (ρ₁.relocate f) (ρ₂.relocate g)) := by
  -- one relocation that moves the four addresses onto the roots of the composite
  obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (Θ' := [(A.dual, ((0 : Nat), ([] : List Branch))), (B, (2, [])), (B.dual, (3, [])),
      (C, (1, []))]) rfl hap (rootComp_apart _ _ _ _) []
    (fun _ _ _ hc => absurd hc List.not_mem_nil)
  have e := wiredCut_relocate_sites hMGU (A := B) hf.mem.1.2 hg.mem.1.2 hσ.tail.head
    hσ.tail.tail.head
  have ef : rootOut.relocate (ρ₁.relocate f) = σ.relocate f := by
    rw [SiteRelocation.relocate_comp]
    exact (h₁.comp (rootOut_moves A.dual B)).relocate_eq
      (.cons _ hσ.head (.cons _ hσ.tail.head .nil)) hf.mem.1.2
  have eg : rootIn.relocate (ρ₂.relocate g) = σ.relocate g := by
    rw [SiteRelocation.relocate_comp]
    exact (h₂.comp (rootIn_moves B.dual C)).relocate_eq
      (.cons _ hσ.tail.tail.head (.cons _ hσ.tail.tail.tail.head .nil)) hg.mem.1.2
  have eX : ρ.relocate (wiredCut hMGU B b b' f g) = σ.relocate (wiredCut hMGU B b b' f g) :=
    h.relocate_eq (.cons _ hσ.head (.cons _ hσ.tail.tail.tail.head .nil))
      (comp_closure hMGU hap hf hg).mem.1.2
  unfold rootComp
  rw [ef, eg, eX]
  exact e.symm

end Everywhere

end TranscendentalSyntax.MLL.LocalisedStellar
