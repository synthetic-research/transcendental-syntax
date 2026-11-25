import Experiments.LocalisedStellar.CutWirings
import Experiments.LocalisedStellar.TwoCuts

/-!
# The localised stellar model: the cut through the wiring

The frozen cut of two members through the polarised wiring, in the localised stellar model ((V0) in
#58, C3), under the library's assumption on unification (`hMGU`). It is a member of the conclusion,
for arbitrary members; up to presentation, it is the execution of the two members and the wiring,
frozen; and it is associative, up to presentation, at apart addresses. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**What it defines and proves.** Let `X` be a member of `⊢ A, Γ` with `A` at `w`, and `Y` one of
`⊢ A^⊥, Δ` with `A^⊥` at `w'`, with `w`, `w'`, `Γ` and `Δ` apart.
- *The wired cut* (`wiredCut`): the frozen cut of `X` and the wiring at the sites of `A` at `w`, and
  then that of the result and `Y` at the sites of `A` at `w'`. *The executed wired cut*
  (`exWiredCut`): the execution of `X`, the wiring and `Y`, with every stable site selected, frozen
  at both sets of sites. They are equivalent, up to presentation (`exWiredCut_equiv`).
- *Closure* (`wiredCut_mem`, `exWiredCut_mem`): both are members of `⊢ Γ, Δ`. The contexts may be
  empty; with both empty, this is the empty sequent, whose members `LocalisedStellar.FrozenCut` and
  `LocalisedStellar.EmptySequent` describe.
- *A wired cut with a bystander* (`wiredCut_bystander`): a union whose second part has no ray at the
  sites of the two cut formulas is cut as its first part is, beside the second, up to presentation.
- *Closure in the model's own configuration* (`wired_cut_closure`): for arbitrary members `Φ` and
  `Ψ` of the two cut placements, the model's execution of the cut through the polarised wiring,
  frozen at the sites of the two cut formulas, is a member of `⟦⊢ Γ, Δ⟧ᵒ`.
  ```lean
  theorem wired_cut_closure
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {Φ Ψ : RawConstellation signature} (hΦ : placed (cutLeft Γ Δ A) Φ)
      (hΨ : placed (cutRight Γ Δ A) Ψ) :
      sequent (Γ ++ Δ) (freeze (sitesUnion (formulaSites A (Γ.length + Δ.length, []))
          (formulaSites A.dual (Γ.length + Δ.length + 1, [])))
        (rayInjectiveExecutionRaw hMGU (compose Φ
          (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) Ψ) selectStable))
  ```
  Nothing is asked of the members.
- *Associativity* (`wiredCut_assoc`, `exWiredCut_assoc`), up to presentation. For a member `f` of
  `⊢ B, Γ` with `B` at `b`, a member `g` of `⊢ B^⊥, C, Δ₁` with `B^⊥` at `b'` and `C` at `c`, and a
  member `h` of `⊢ C^⊥, Δ` with `C^⊥` at `c'`, with the four addresses and the contexts apart, the
  two bracketings of their wired cuts are equivalent, and both are members of `⊢ Γ, Δ₁, Δ`
  (`wiredCut_assoc_mem`). The contexts may be empty, the middle one too. For two-formula sequents
  (`wiredCut_assoc_morphisms`):
  ```lean
  theorem wiredCut_assoc_morphisms
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A : Formula} {a : SequentVertex}
      (hap : PlacedApart ((A.dual, a) :: (B, b) :: (B, b') :: (C, c) :: (C, c') :: [(D, d)]))
      {f g h : RawConstellation signature} (hf : placed [(A.dual, a), (B, b)] f)
      (hg : placed [(B.dual, b'), (C, c)] g) (hh : placed [(C.dual, c'), (D, d)] h) :
      (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
          (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
        placed [(A.dual, a), (D, d)] (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
          placed [(A.dual, a), (D, d)] (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h))
  ```
  Three frozen cuts of four members agree in two orders (`four_members_assoc`).
- *Conservativity for proof vehicles* (`wired_cut_conservative`), apart from the closure on members:
  in the model's configuration, freezing changes nothing in the executed cut of the vehicles of two
  MIX-free derivations. It is an instance of `frozen_cut_conservative`
  (`LocalisedStellar.FrozenCut`), which goes through `cut_mem_sequent`; it does not use the closure
  theorem, and is not another proof of `cut_mem_sequent`.

**The proof** (#58 issuecomment-7130223751 and issuecomment-7130371689). The wiring is a member of
`⊢ A^⊥, A` (`placed_cutWires`), so a wired cut is two cuts of three members, with the middle context
empty (`two_cuts_staged`, `two_cuts_closure`, `two_cuts_staged_equiv`). Associativity is the
coherence of two cuts, twice (`two_cuts_coherent`), since a frozen cut is a member; no tree of the
five constellations together (the three members and the two wirings) is used. Presentations are
respected (`frozenCut_congr`, `exWiredCut_congr`).

**What it does not say.** The addresses `b`, `b'`, `c` and `c'` are the same in the two bracketings.
Nothing is said of composites at other addresses, whose frozen rays keep other sites as plain terms:
they agree up to these sites (`LocalisedStellar.AddressIndependence`). The equivalences are of
presentations, frozen rays included. The wired cut is closed, coherent and associative on the stated
domains, and that is all.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`.
- Item 2 [H4] and item 3: located rays and their links, and the selection, immaterial here.
- Items 4–8 [H1–H4] and item 9: through the members of sequents and their cuts.
- Item 10: the polarised cut wiring, and the vehicles of derivations in conservativity.

**Changes from the research proofs.** The statements are those of the probes, with
`exWiredCut_equiv` their `exWiredCut_equivalent`. `exWiredCut_mem` is new: `wired_cut_closure` is
its instance, and the probe's staged forms in the model's configuration are those of `wiredCut_mem`
and `exWiredCut_equiv`. `placedApart_wired` is their `wired_apart`, without its empty middle
context.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed:
not Thms 4.19, 6.7 or 6.12. No equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** Composites at different addresses (`LocalisedStellar.AddressIndependence`), the laws
of composition for two-formula members (`LocalisedStellar.SemicategoryLaws`), and any canonical
choice of the addresses. The commutativity of the wired cut and its congruence up to presentation
(`wiredCut_swap`, `wiredCut_congr_equivalent`, `LocalisedStellar.CutArrows`), and the canonical
identity, which the wiring presents (`LocalisedStellar.CanonicalIdentity`). The results that bound
these: the dependence of the wired cut on the addresses, up to presentation
(`wiredCut_address_dependent`, in `LocalisedStellar.AddressDependence`); the failures of the
identity laws and the configuration of `naive_cut_fails` frozen (`frozen_identity_fails`,
`identity_law_fails_morphism` and `wired_cut_naive`, the probes' `frozen_naive_cut_mem` too, in
`LocalisedStellar.IdentityFailures`); and the members of the empty sequent
(`LocalisedStellar.EmptySequent`). The rules for the connectives on arbitrary members
(`placed_tensor`, `placed_par_cons`) are another package. Statements of the research probes
`Probe/WiredCut.lean`, `Probe/WiredAssoc.lean` and `Probe/ArrowNormalisationLaws.lean` (its
`wiredCut_bystander`), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The wired cut -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement} {X X' Y Y' : RawConstellation signature}

/-- **The wiring of the cut of `A`**, with `A^⊥` at `w` and `A` at `w'`. -/
abbrev wiring (A : Formula) (w w' : SequentVertex) : RawConstellation signature :=
  ofPairs (cutWirePairs A w w')

/-- **The wiring is a member** of `⊢ A^⊥, A`, at two apart addresses of a placement. -/
theorem placed_wiring (hap : PlacedApart ((A, w) :: (A, w') :: Γ)) :
    placed [(A.dual, w), (A, w')] (wiring A w w') :=
  placed_cutWires A (hap.head (A, w') List.mem_cons_self)

/-- **The wired cut** of `X`, with `A` at `w`, and `Y`, with `A^⊥` at `w'`: the frozen cut of `X`
and the wiring at the sites of `A` at `w`, then that of the result and `Y` at the sites of `A` at
`w'`. -/
noncomputable abbrev wiredCut (A : Formula) (w w' : SequentVertex)
    (X Y : RawConstellation signature) : RawConstellation signature :=
  frozenCut hMGU (formulaSites A w') (frozenCut hMGU (formulaSites A w) X (wiring A w w')) Y

/-- **The executed wired cut** of `X` and `Y`: the execution of `X`, the wiring and `Y`, with every
stable site selected, frozen at the sites of `A` at `w` and at `w'`. -/
noncomputable abbrev exWiredCut (A : Formula) (w w' : SequentVertex)
    (X Y : RawConstellation signature) : RawConstellation signature :=
  frozenExecution hMGU (sitesUnion (formulaSites A w) (formulaSites A w'))
    (compose X (wiring A w w') Y)

/-- **The closure of the wired cut**: for a member `X` of `⊢ A, Γ` with `A` at `w`, and a member `Y`
of `⊢ A^⊥, Δ` with `A^⊥` at `w'`, all apart, the wired cut is a member of `⊢ Γ, Δ`. -/
theorem wiredCut_mem (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y) :
    placed (Γ ++ Δ) (wiredCut hMGU A w w' X Y) :=
  two_cuts_staged hMGU (Δ' := []) hap hX (placed_wiring hap) hY

/-- **The closure of the executed wired cut.** -/
theorem exWiredCut_mem (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y) :
    placed (Γ ++ Δ) (exWiredCut hMGU A w w' X Y) :=
  two_cuts_closure hMGU (Δ' := []) hap hX (placed_wiring hap) hY

/-- **The executed wired cut is the staged one**, up to presentation. -/
theorem exWiredCut_equiv (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y) :
    (exWiredCut hMGU A w w' X Y).PresentationEquivalent (wiredCut hMGU A w w' X Y) := by
  obtain ⟨e⟩ := two_cuts_staged_equiv hMGU (Δ' := []) hap hX (placed_wiring hap) hY
  exact ⟨e.symm⟩

/-- **The executed wired cut respects presentations**, in both arguments. -/
theorem exWiredCut_congr (hX : X.PresentationEquivalent X') (hY : Y.PresentationEquivalent Y') :
    (exWiredCut hMGU A w w' X Y).PresentationEquivalent (exWiredCut hMGU A w w' X' Y') := by
  obtain ⟨e⟩ := hX
  obtain ⟨e'⟩ := hY
  exact frozenExecution_congr hMGU ⟨(e.disjointUnion
    (RawConstellation.PresentationEquiv.refl _)).disjointUnion e'⟩

end Wired

/-! ## A wired cut with a bystander -/

section Bystander

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C : Formula} {u x : SequentVertex} {f g h : RawConstellation signature}
  {S : StableSite → Prop}

/-- **A wired cut with a bystander.** -/
theorem wiredCut_bystander (hu : Apart (formulaSites C u) S)
    (hx : Apart (formulaSites C x) S) (hg : Located S g) :
    (wiredCut hMGU C u x (f.disjointUnion g) h).PresentationEquivalent
      ((wiredCut hMGU C u x f h).disjointUnion g) := by
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites C x)
    (frozenCut_bystander hMGU (f := f) (h := wiring C u x) hu hg)
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨b⟩ := frozenCut_bystander hMGU (L := formulaSites C x)
    (f := frozenCut hMGU (formulaSites C u) f (wiring C u x)) (h := h) hx hg
  exact ⟨a.trans b⟩

end Bystander

/-! ## Associativity -/

section Assoc

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B C D : Formula} {b b' c c' d : SequentVertex} {Γ Δ₁ Δ₂ Δ : Placement}

/-- **Three frozen cuts of four members, in two orders**:
`((X ⋆_b Y) ⋆_c Z) ⋆_d W ≃ X ⋆_b ((Y ⋆_c Z) ⋆_d W)`, up to presentation, for `X` with `B` at `b`,
`Y` with `B^⊥` at `b` and `C` at `c`, `Z` with `C^⊥` at `c` and `D` at `d`, and `W` with `D^⊥` at
`d`, all apart. The coherence of two cuts, twice. -/
theorem four_members_assoc
    (hap : PlacedApart ((B, b) :: (C, c) :: (D, d) :: (Γ ++ (Δ₁ ++ (Δ₂ ++ Δ)))))
    {X Y Z W : RawConstellation signature} (hX : placed ((B, b) :: Γ) X)
    (hY : placed ((B.dual, b) :: (C, c) :: Δ₁) Y) (hZ : placed ((C.dual, c) :: (D, d) :: Δ₂) Z)
    (hW : placed ((D.dual, d) :: Δ) W) :
    (frozenCut hMGU (formulaSites D d) (frozenCut hMGU (formulaSites C c)
      (frozenCut hMGU (formulaSites B b) X Y) Z) W).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b) X (frozenCut hMGU (formulaSites D d)
        (frozenCut hMGU (formulaSites C c) Y Z) W)) := by
  -- `Y ⋆_c Z` is a member, with `B^⊥` and `D`
  have hYZ : placed ((B.dual, b) :: (D, d) :: (Δ₁ ++ Δ₂))
      (frozenCut hMGU (formulaSites C c) Y Z) :=
    placed_perm (List.Perm.cons _ List.perm_middle)
      (cut_closure hMGU (Γ := (B.dual, b) :: Δ₁) (Δ := (D, d) :: Δ₂)
        (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hY) hZ)
  obtain ⟨-, -, e₁⟩ := two_cuts_coherent hMGU (Γ := Γ) (Δ' := Δ₁) (Δ := (D, d) :: Δ₂)
    (placedApart_of_addresses hap) hX hY hZ
  obtain ⟨-, -, ⟨e₂⟩⟩ := two_cuts_coherent hMGU (Γ := Γ) (Δ' := Δ₁ ++ Δ₂) (Δ := Δ)
    (placedApart_of_addresses hap) hX hYZ hW
  obtain ⟨e₁'⟩ := frozenCut_congr hMGU (L := formulaSites D d) e₁
    ⟨RawConstellation.PresentationEquiv.refl W⟩
  exact ⟨e₁'.trans e₂⟩

/-- **The associativity of the wired cut**, up to presentation: for `f` with `B` at `b`, `g` with
`B^⊥` at `b'` and `C` at `c`, and `h` with `C^⊥` at `c'`, the wirings joining `b` to `b'` and `c` to
`c'`, and all addresses and contexts apart, the two bracketings of the wired cuts of `f`, `g` and
`h` are equivalent. -/
theorem wiredCut_assoc
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ₁ ++ Δ))))
    {f g h : RawConstellation signature} (hf : placed ((B, b) :: Γ) f)
    (hg : placed ((B.dual, b') :: (C, c) :: Δ₁) g) (hh : placed ((C.dual, c') :: Δ) h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
      (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have hKB : placed ((B.dual, b) :: [(B, b')]) (wiring B b b') := placed_wiring hap
  have hKC : placed ((C.dual, c) :: (C, c') :: []) (wiring C c c') :=
    placed_wiring (Γ := []) (placedApart_of_addresses hap)
  have hX : placed ((B, b') :: Γ) (frozenCut hMGU (formulaSites B b) f (wiring B b b')) :=
    placed_perm (List.perm_append_singleton (B, b') Γ)
      (cut_closure hMGU (Γ := Γ) (Δ := [(B, b')]) (placedApart_of_addresses hap) hf hKB)
  exact four_members_assoc hMGU (D := C) (d := c') (Δ₂ := []) (placedApart_of_addresses hap) hX hg
    hKC hh

/-- **Both bracketings of the wired cuts of three members are members** of `⊢ Γ, Δ₁, Δ`. -/
theorem wiredCut_assoc_mem
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ₁ ++ Δ))))
    {f g h : RawConstellation signature} (hf : placed ((B, b) :: Γ) f)
    (hg : placed ((B.dual, b') :: (C, c) :: Δ₁) g) (hh : placed ((C.dual, c') :: Δ) h) :
    placed (Γ ++ (Δ₁ ++ Δ)) (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
      placed (Γ ++ (Δ₁ ++ Δ)) (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have hg' : placed ((C, c) :: (B.dual, b') :: Δ₁) g := placed_perm (List.Perm.swap _ _ _) hg
  have h₁ : placed ((C, c) :: (Γ ++ Δ₁)) (wiredCut hMGU B b b' f g) :=
    placed_perm List.perm_middle (wiredCut_mem hMGU (Γ := Γ) (Δ := (C, c) :: Δ₁)
      (placedApart_of_addresses hap) hf hg)
  have h₂ : placed ((B.dual, b') :: (Δ₁ ++ Δ)) (wiredCut hMGU C c c' g h) :=
    wiredCut_mem hMGU (Γ := (B.dual, b') :: Δ₁) (placedApart_of_addresses hap) hg' hh
  have left := wiredCut_mem hMGU (Γ := Γ ++ Δ₁) (placedApart_of_addresses hap) h₁ hh
  rw [List.append_assoc] at left
  exact ⟨left, wiredCut_mem hMGU (placedApart_of_addresses hap) hf h₂⟩

/-- **The associativity of the executed wired cut**, up to presentation. -/
theorem exWiredCut_assoc
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ₁ ++ Δ))))
    {f g h : RawConstellation signature} (hf : placed ((B, b) :: Γ) f)
    (hg : placed ((B.dual, b') :: (C, c) :: Δ₁) g) (hh : placed ((C.dual, c') :: Δ) h) :
    (exWiredCut hMGU C c c' (exWiredCut hMGU B b b' f g) h).PresentationEquivalent
      (exWiredCut hMGU B b b' f (exWiredCut hMGU C c c' g h)) := by
  have hg' : placed ((C, c) :: (B.dual, b') :: Δ₁) g := placed_perm (List.Perm.swap _ _ _) hg
  have h₁ : placed ((C, c) :: (Γ ++ Δ₁)) (exWiredCut hMGU B b b' f g) :=
    placed_perm List.perm_middle (exWiredCut_mem hMGU (Γ := Γ) (Δ := (C, c) :: Δ₁)
      (placedApart_of_addresses hap) hf hg)
  have h₂ : placed ((B.dual, b') :: (Δ₁ ++ Δ)) (exWiredCut hMGU C c c' g h) :=
    exWiredCut_mem hMGU (Γ := (B.dual, b') :: Δ₁) (placedApart_of_addresses hap) hg' hh
  -- the inner cuts, executed and staged
  have e₁ := exWiredCut_equiv hMGU (Γ := Γ) (Δ := (C, c) :: Δ₁) (placedApart_of_addresses hap) hf hg
  have e₂ := exWiredCut_equiv hMGU (Γ := (B.dual, b') :: Δ₁) (placedApart_of_addresses hap) hg' hh
  -- the outer cuts, executed and staged, over them
  obtain ⟨l₁⟩ := exWiredCut_equiv hMGU (Γ := Γ ++ Δ₁) (placedApart_of_addresses hap) h₁ hh
  obtain ⟨l₂⟩ := frozenCut_congr hMGU (L := formulaSites C c')
    (frozenCut_congr hMGU (L := formulaSites C c) e₁ ⟨RawConstellation.PresentationEquiv.refl _⟩)
    ⟨RawConstellation.PresentationEquiv.refl h⟩
  obtain ⟨m⟩ := wiredCut_assoc hMGU hap hf hg hh
  obtain ⟨r₁⟩ := exWiredCut_equiv hMGU (placedApart_of_addresses hap) hf h₂
  obtain ⟨r₂⟩ := frozenCut_congr hMGU (L := formulaSites B b')
    ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites B b) f (wiring B b b'))⟩
    e₂
  exact ⟨(l₁.trans l₂).trans (m.trans (r₁.trans r₂).symm)⟩

/-- **Two-formula sequents**: the case of `wiredCut_assoc` with `f` in `⊢ A^⊥, B`, `g` in `⊢ B^⊥, C`
and `h` in `⊢ C^⊥, D`, at six apart addresses. Both bracketings are members of `⊢ A^⊥, D`. This is
the associativity of the wired cut, up to presentation, and nothing more. -/
theorem wiredCut_assoc_morphisms {A : Formula} {a : SequentVertex}
    (hap : PlacedApart ((A.dual, a) :: (B, b) :: (B, b') :: (C, c) :: (C, c') :: [(D, d)]))
    {f g h : RawConstellation signature} (hf : placed [(A.dual, a), (B, b)] f)
    (hg : placed [(B.dual, b'), (C, c)] g) (hh : placed [(C.dual, c'), (D, d)] h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      placed [(A.dual, a), (D, d)] (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
        placed [(A.dual, a), (D, d)] (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf
  have hap' : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') ::
      ([(A.dual, a)] ++ ([] ++ [(D, d)]))) := placedApart_of_addresses hap
  exact ⟨wiredCut_assoc hMGU hap' hf' hg hh, wiredCut_assoc_mem hMGU hap' hf' hg hh⟩

end Assoc

/-! ## The model's own cut configuration -/

section Model

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Δ : List Formula} {A : Formula}

/-- **The configuration of the model's cut is apart**: with `n = |Γ| + |Δ|`, `A` at `(n, [])` and at
`(n + 1, [])`, and the conclusion at its roots. -/
theorem placedApart_wired (Γ Δ : List Formula) (A : Formula) :
    PlacedApart ((A, (Γ.length + Δ.length, [])) :: (A, (Γ.length + Δ.length + 1, [])) ::
      (rootPlacement Γ 0 ++ rootPlacement Δ Γ.length)) := by
  have h := cutAll_apart Γ Δ A
  rw [cutAll_eq] at h
  exact placedApart_of_addresses h

/-- **The closure of the model's own cut, frozen**: for members `Φ` and `Ψ` of the two cut
placements, the execution of `Φ`, the polarised cut wiring and `Ψ`, with every stable site selected,
frozen at the sites of the two cut formulas, is a member of `⟦⊢ Γ, Δ⟧ᵒ`. -/
theorem wired_cut_closure {Φ Ψ : RawConstellation signature} (hΦ : placed (cutLeft Γ Δ A) Φ)
    (hΨ : placed (cutRight Γ Δ A) Ψ) :
    sequent (Γ ++ Δ) (freeze (sitesUnion (formulaSites A (Γ.length + Δ.length, []))
        (formulaSites A.dual (Γ.length + Δ.length + 1, [])))
      (rayInjectiveExecutionRaw hMGU (compose Φ
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) Ψ) selectStable)) := by
  have h := exWiredCut_mem hMGU (placedApart_wired Γ Δ A) hΦ hΨ
  rw [formulaSites_dual, oneCutWiring_eq_ofPairs A (by omega)]
  show placed (rootPlacement (Γ ++ Δ) 0) _
  rw [rootPlacement_append, Nat.zero_add]
  exact h

end Model

/-! ## Conservativity for proof vehicles -/

section Vehicles

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Δ : List Formula} {A : Formula}

/-- **Conservativity, in the model's configuration**: freezing at the sites of the two cut formulas
changes nothing in the executed cut of the vehicles of two MIX-free derivations. This is about
proof vehicles, and does not use the closure of the cut on members. -/
theorem wired_cut_conservative (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    freeze (sitesUnion (formulaSites A (Γ.length + Δ.length, []))
        (formulaSites A.dual (Γ.length + Δ.length + 1, [])))
      (rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) =
      rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable := by
  refine frozen_cut_conservative hMGU ?_ d' hm' d hm
  have h := placedSites_apart_of_addresses
    (Θ₁ := [(A, (Γ.length + Δ.length, [])), (A, (Γ.length + Δ.length + 1, []))])
    (Θ₂ := rootPlacement Γ 0 ++ rootPlacement Δ Γ.length) (placedApart_wired Γ Δ A)
  rw [placedSites_cons, placedSites_singleton] at h
  rw [formulaSites_dual, rootPlacement_append, Nat.zero_add]
  exact h

end Vehicles

end TranscendentalSyntax.MLL.LocalisedStellar
