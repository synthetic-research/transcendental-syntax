import Probe.AdmissibleCategory

/-!
# Probe (research only, #58 C3): the canonical retraction

**The middle insertion** (`wiredCut_insert_identity`). For every morphism `f : A → B` and every
constellation `g`, inserting the canonical identity of `B` between them changes nothing, up to
presentation, when the two outer interface addresses are kept: `(f ; e_B) ; g ≅ f ; g`. Nothing is
asked of `f` or `g`, neither admissibility nor coverage. What is frozen at the interface in the one
is frozen at the same sites in the other: a leaf of `B` that `f` misses leaves the end of its wire
at `b`, one that `g` misses, at `b'`.

There is no new argument on the execution. Cutting any member with two wirings in a row is cutting
it with one (`frozenCut_wiring_wiring`): by the coherence of two cuts (`two_cuts_coherent`, T3 and
C7b) the two wirings are cut first, and two wirings cut against each other are one
(`wiring_wiring_equivalent`), which is the lemma of I3 for the wiring, an admissible member. And the
canonical identity is a wiring. So composing any morphism with it is cutting it with one wiring
(`wiredCut_canonicalIdentity_equivalent`).

**Why nothing more is asked.** The wired composite already contains a wiring of its interface, and a
wiring followed by a wiring is a wiring: the inserted identity only lengthens the wiring that is
there. So the insertion law is a fact about the wired composition. It is not claimed for the frozen
cut at one address, which contains no wiring. There, by hand, an inserted identity brings a wiring
where there was none: it needs that each leaf of the interface is held by one of the two members
(`coverage_cut`), for otherwise its wire is left as a star of its own, and it moves the site of what
is frozen, so the law would hold only up to the sites of plain rays. In semigroup terms, the
canonical identities are middle units of the composition: `x e y = x y`.

**The canonical composite** (`canonicalComposite`). `N f` is the composite of `f : A → B` with the
canonical identities of `A` and of `B`. With `f` at `a` and `b`, the identities at `a₀`, `a₁` and at
`b'`, `c`, it is at `a₀` and `c`. For every morphism `f`, at apart addresses:
- `N f` is admissible (`canonicalComposite_isAdmissible`, from `isAdmissible_wiredCut_iff`: the two
  outer ends are the identities');
- `N f` is `f`, with its two addresses relocated, exactly when `f` is admissible
  (`canonicalComposite_fixed_iff`), and then up to presentation (`canonicalComposite_equivalent`);
- `N (N f)` is `N f`, relocated, up to presentation (`canonicalComposite_idem`);
- `N` respects the equality of morphisms (`canonicalComposite_congr`);
- `N` respects composition (`canonicalComposite_comp`): `N f ; N g ≅ N (f ; g)`, up to presentation
  and with no relocation, at twelve apart addresses: `N f` ends at `b₂`, `N g` starts at `b₃`, and
  `f ; g` is through the addresses `b` and `b'` of `f` and `g`. By associativity and the middle
  insertion, twice.

**At the roots** (`RetractionLaws`, `canonical_retraction`). With the composition and the identities
of `Probe/AdmissibleCategory.lean`, and `N` as `rootRetract`, the same holds with no relocation at
all, up to the equality of morphisms: `N` is a retraction of the semicategory of all morphisms onto
the category of the admissible ones. It respects composition and the identities, and it fixes a
morphism exactly when it is admissible.

**Not claimed.** No universal property of `N f`, and no relation of `N` to any other completion. No
monoidal structure, no duality. `hMGU` appears where the composites do. Scope: the localised stellar
model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires relocate_etaWires)
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves exists_moves_head
  relocate_cutWires apart_of_index)

/-! ## Two wirings in a row -/

section Wirings

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B : Formula} {w w₁ w₂ : SequentVertex} {Γ : Placement} {Φ : RawConstellation signature}

/-- **The wiring is admissible at its second end.** -/
theorem admissibleAt_wiring (hap : MLL.Apart (Below w) (Below w₁)) :
    AdmissibleAt B w₁ (wiring B w w₁) :=
  (admissibleAt_plainSite (PlainSiteEquivalent.of_equivalent
    (canonicalIdentity_equivalent_wiring B w w₁))).mp (canonicalIdentity_isAdmissible B hap).output

/-- **Two wirings, cut against each other, are one.** -/
theorem wiring_wiring_equivalent (hap : PlacedApart ((B, w₁) :: (B, w₂) :: [(B.dual, w)])) :
    (frozenCut hMGU (formulaSites B w₁) (wiring B w w₁) (wiring B w₁ w₂)).PresentationEquivalent
      (wiring B w w₂) := by
  have hw₁ : MLL.Apart (Below w) (Below w₁) := FrozenCutRelocation.apart_comm
    (hap.head (B.dual, w) (List.mem_cons_of_mem _ List.mem_cons_self))
  have hK : placed ((B, w₁) :: [(B.dual, w)]) (wiring B w w₁) :=
    placed_perm (List.Perm.swap _ _ _)
      (placed_wiring (Γ := []) (placedApart_of_snd_perm
        (hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) (List.Perm.swap w w₁ [])))
  obtain ⟨ρ, hρ⟩ := exists_moves_head (C := B) (w := w₁) (w' := w₂) (Γ := [(B.dual, w)])
    (hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap.tail
  have e := frozenCut_wiring_equivalent hMGU hap hK (admissibleAt_wiring hw₁) hρ
  rwa [relocate_cutWires B (movesBelow_of_moves_pair hρ).2 (movesBelow_of_moves_pair hρ).1] at e

/-- **Cutting any member with two wirings in a row is cutting it with one.** No admissibility is
asked of the member: what its leaves miss is frozen at the first end of the wiring, in both. -/
theorem frozenCut_wiring_wiring (hap : PlacedApart ((B, w) :: (B, w₁) :: (B, w₂) :: Γ))
    (hΦ : placed ((B, w) :: Γ) Φ) :
    (frozenCut hMGU (formulaSites B w₁) (frozenCut hMGU (formulaSites B w) Φ (wiring B w w₁))
      (wiring B w₁ w₂)).PresentationEquivalent
        (frozenCut hMGU (formulaSites B w) Φ (wiring B w w₂)) := by
  have hap' : PlacedApart ((B, w) :: (B, w₁) :: (Γ ++ ([] ++ [(B, w₂)]))) := by
    refine placedApart_perm ?_ hap
    exact ((List.perm_append_singleton (B, w₂) Γ).symm.cons (B, w₁)).cons (B, w)
  have h₁ : placed ((B.dual, w) :: (B, w₁) :: []) (wiring B w w₁) := placed_wiring hap
  have h₂ : placed ((B.dual, w₁) :: [(B, w₂)]) (wiring B w₁ w₂) := placed_wiring hap.tail
  obtain ⟨e⟩ := (two_cuts_coherent hMGU hap' hΦ h₁ h₂).2.2
  have hap'' : PlacedApart ((B, w₁) :: (B, w₂) :: [(B.dual, w)]) := placedApart_of_snd_perm
    (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))) :
      PlacedApart [(B, w), (B, w₁), (B, w₂)])
    (List.perm_append_comm (l₁ := [w]) (l₂ := [w₁, w₂]))
  obtain ⟨e'⟩ := frozenCut_congr hMGU (L := formulaSites B w)
    ⟨RawConstellation.PresentationEquiv.refl Φ⟩ (wiring_wiring_equivalent hMGU hap'')
  exact ⟨e.trans e'⟩

end Wirings

/-! ## The middle insertion -/

section Insertion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b₁ b₂ b' c : SequentVertex} {f f' g g' : RawConstellation signature}

/-- **Composition respects presentations** in both arguments. -/
theorem wiredCut_congr_equivalent (hf : f.PresentationEquivalent f')
    (hg : g.PresentationEquivalent g') :
    (wiredCut hMGU B b b' f g).PresentationEquivalent (wiredCut hMGU B b b' f' g') :=
  frozenCut_congr hMGU (frozenCut_congr hMGU hf ⟨RawConstellation.PresentationEquiv.refl _⟩) hg

/-- **Composing any morphism with the canonical identity** is cutting it with one wiring. -/
theorem wiredCut_canonicalIdentity_equivalent
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b₁), (B, b₂)]) (hf : IsMorphism A B a b f) :
    (wiredCut hMGU B b b₁ f (etaWires B.dual b₁ b₂)).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b) f (wiring B b b₂)) := by
  have hap' : PlacedApart ((B, b) :: (B, b₁) :: (B, b₂) :: [(A.dual, a)]) :=
    placedApart_of_snd_perm hap (List.perm_append_comm (l₁ := [a]) (l₂ := [b, b₁, b₂]))
  obtain ⟨e⟩ := frozenCut_congr hMGU (L := formulaSites B b₁)
    (Φ := frozenCut hMGU (formulaSites B b) f (wiring B b b₁))
    ⟨RawConstellation.PresentationEquiv.refl _⟩ (canonicalIdentity_equivalent_wiring B b₁ b₂)
  obtain ⟨e'⟩ := frozenCut_wiring_wiring hMGU hap' (placed_perm (List.Perm.swap _ _ _) hf.mem)
  exact ⟨e.trans e'⟩

/-- **The middle insertion**: for a morphism `f : A → B` and any constellation `g`, inserting the
canonical identity of `B` between them changes nothing, as a presentation, when the two outer
interface addresses `b` and `b'` are kept. No admissibility is asked of `f` or `g`. -/
theorem wiredCut_insert_identity
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b₁), (B, b₂), (B.dual, b')])
    (hf : IsMorphism A B a b f) (g : RawConstellation signature) :
    (wiredCut hMGU B b₂ b' (wiredCut hMGU B b b₁ f (etaWires B.dual b₁ b₂))
      g).PresentationEquivalent (wiredCut hMGU B b b' f g) := by
  have hap₁ : PlacedApart [(A.dual, a), (B, b), (B.dual, b₁), (B, b₂)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hap₂ : PlacedApart ((B, b) :: (B, b₂) :: (B, b') :: [(A.dual, a)]) :=
    placedApart_of_snd_perm
      (hap.sublist (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _)))) :
        PlacedApart [(A.dual, a), (B, b), (B, b₂), (B.dual, b')])
      (List.perm_append_comm (l₁ := [a]) (l₂ := [b, b₂, b']))
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := b₂) (b' := b') (g := g) (g' := g)
    (wiredCut_canonicalIdentity_equivalent hMGU hap₁ hf) ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨e₂⟩ := frozenCut_congr hMGU (L := formulaSites B b') (Ψ := g)
    (frozenCut_wiring_wiring hMGU hap₂ (placed_perm (List.Perm.swap _ _ _) hf.mem))
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  exact ⟨e₁.trans e₂⟩

end Insertion

/-! ## The canonical composite -/

section Composite

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a a₀ a₁ b b' c : SequentVertex} {f f' g : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **The canonical composite** `N f` of `f : A → B`, with `A^⊥` at `a` and `B` at `b`: its
composite with the canonical identities of `A`, at `a₀` and `a₁`, and of `B`, at `b'` and `c`. A
constellation at `a₀` and `c`. -/
noncomputable def canonicalComposite (A B : Formula) (a₀ a₁ a b b' c : SequentVertex)
    (f : RawConstellation signature) : RawConstellation signature :=
  wiredCut hMGU B b b' (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (etaWires B.dual b' c)

/-- **The composite with the identity of `A` only**, a morphism `A → B` at `a₀` and `b`. -/
theorem identity_comp_isMorphism (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
    (hf : IsMorphism A B a b f) :
    IsMorphism A B a₀ b (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) :=
  comp_closure hMGU hap (canonicalIdentity_isMorphism A (hap.head (A, a₁) List.mem_cons_self)) hf

/-- **It is a morphism.** -/
theorem canonicalComposite_isMorphism
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) :
    IsMorphism A B a₀ c (canonicalComposite hMGU A B a₀ a₁ a b b' c f) :=
  comp_closure hMGU (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
    (identity_comp_isMorphism hMGU
      (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.nil_sublist _)))))) hf)
    (canonicalIdentity_isMorphism B
      (hap.tail.tail.tail.tail.head (B, c) List.mem_cons_self))

/-- **The canonical composite of every morphism is admissible.** From the exact form of the closure
(`isAdmissible_wiredCut_iff`): only the two outer ends count, and they are the identities'. -/
theorem canonicalComposite_isAdmissible
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) :
    IsAdmissible A B a₀ c (canonicalComposite hMGU A B a₀ a₁ a b b' c f) := by
  have hap₁ : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hA := canonicalIdentity_isAdmissible A (hap.head (A, a₁) List.mem_cons_self)
  have hB := canonicalIdentity_isAdmissible B
    (hap.tail.tail.tail.tail.head (B, c) List.mem_cons_self)
  exact (isAdmissible_wiredCut_iff hMGU
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
    (identity_comp_isMorphism hMGU hap₁ hf) hB.morphism).mpr
    ⟨(admissibleAt_input hMGU hap₁ hA.morphism hf).mpr hA.input, hB.output⟩

/-- **It respects the equality of morphisms.** -/
theorem canonicalComposite_congr (h : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (canonicalComposite hMGU A B a₀ a₁ a b b' c f)
      (canonicalComposite hMGU A B a₀ a₁ a b b' c f') :=
  comp_congr hMGU (comp_congr hMGU (PlainSiteEquivalent.refl _) h) (PlainSiteEquivalent.refl _)

/-- **The canonical composite of an admissible morphism is the morphism**, relocated, as a
presentation. -/
theorem canonicalComposite_equivalent
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsAdmissible A B a b f) (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, c)]) :
    (canonicalComposite hMGU A B a₀ a₁ a b b' c f).PresentationEquivalent (ρ.relocate f) := by
  have hap₁ : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hap₂ : PlacedApart [(A.dual, a₀), (B, b), (B.dual, b'), (B, c)] :=
    hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := [(A.dual, a), (B, b)]) (Θ' := [(A.dual, a₀), (B, b)]) rfl
    hf.morphism.apart (hap₂.sublist (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := [(A.dual, a₀), (B, b)]) (Θ' := [(A.dual, a₀), (B, c)]) rfl
    (hap₂.sublist (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
    (hap₂.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
  have hσf := hf.relocate hσ
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := b) (b' := b')
    (wiredCut_canonicalIdentity_right hMGU hap₁ hf.morphism hf.input hσ)
    ⟨RawConstellation.PresentationEquiv.refl (etaWires B.dual b' c)⟩
  obtain ⟨e₂⟩ := wiredCut_canonicalIdentity_left hMGU hap₂ hσf.morphism hσf.output hτ
  rw [relocate_eq_of_moves hσ hτ hρ hf.morphism.mem.1.2] at e₂
  exact ⟨e₁.trans e₂⟩

/-- **`N f` is `f` exactly when `f` is admissible**, up to the relocation of its two addresses. -/
theorem canonicalComposite_fixed_iff
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) :
    (∃ ρ : SiteRelocation, Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, c)] ∧
        PlainSiteEquivalent (canonicalComposite hMGU A B a₀ a₁ a b b' c f) (ρ.relocate f)) ↔
      IsAdmissible A B a b f := by
  constructor
  · rintro ⟨ρ, hρ, e⟩
    have h := (IsAdmissible.congr e).mp (canonicalComposite_isAdmissible hMGU hap hf)
    obtain ⟨h₁, h₂⟩ := movesBelow_of_moves_pair hρ
    exact ⟨hf, (admissibleAt_relocate hf.mem.1.2 h₁).mp h.input,
      (admissibleAt_relocate hf.mem.1.2 h₂).mp h.output⟩
  · intro h
    obtain ⟨ρ, hρ⟩ := exists_moves (Θ := [(A.dual, a), (B, b)]) (Θ' := [(A.dual, a₀), (B, c)]) rfl
      hf.apart (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _
        (List.Sublist.refl _)))))))
    exact ⟨ρ, hρ, PlainSiteEquivalent.of_equivalent
      (canonicalComposite_equivalent hMGU hap h hρ)⟩

/-- **`N` is idempotent**: `N (N f)` is `N f`, relocated, as a presentation. -/
theorem canonicalComposite_idem {x₀ x₁ y z : SequentVertex}
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hap' : PlacedApart [(A.dual, x₀), (A, x₁), (A.dual, a₀), (B, c), (B.dual, y), (B, z)])
    (hf : IsMorphism A B a b f) (hρ : Moves ρ [(A.dual, a₀), (B, c)] [(A.dual, x₀), (B, z)]) :
    (canonicalComposite hMGU A B x₀ x₁ a₀ c y z
        (canonicalComposite hMGU A B a₀ a₁ a b b' c f)).PresentationEquivalent
      (ρ.relocate (canonicalComposite hMGU A B a₀ a₁ a b b' c f)) :=
  canonicalComposite_equivalent hMGU hap' (canonicalComposite_isAdmissible hMGU hap hf) hρ

/-- **`N` respects composition**: for morphisms `f : A → B` and `g : B → C`, the composite of their
canonical composites is the canonical composite of their composite, as a presentation, with no
relocation. `N f` is at `a₀` and `b₂`, `N g` at `b₃` and `c₂`, and the composite `f` then `g` at `a`
and `c`, through `b` and `b'`. By associativity and the middle insertion, twice. -/
theorem canonicalComposite_comp {b₁ b₂ b₃ b₄ c₁ c₂ : SequentVertex}
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b₁), (B, b₂),
      (B.dual, b₃), (B, b₄), (B.dual, b'), (C, c), (C.dual, c₁), (C, c₂)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    (wiredCut hMGU B b₂ b₃ (canonicalComposite hMGU A B a₀ a₁ a b b₁ b₂ f)
        (canonicalComposite hMGU B C b₃ b₄ b' c c₁ c₂ g)).PresentationEquivalent
      (canonicalComposite hMGU A C a₀ a₁ a c c₁ c₂ (wiredCut hMGU B b b' f g)) := by
  -- the morphisms: `X` is `e_A` then `f`, `Y` is `e_B` then `g`
  have hX : IsMorphism A B a₀ b (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) :=
    identity_comp_isMorphism hMGU
      (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.nil_sublist _)))))) hf
  have hNf : IsMorphism A B a₀ b₂ (canonicalComposite hMGU A B a₀ a₁ a b b₁ b₂ f) :=
    canonicalComposite_isMorphism hMGU
      (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (.cons_cons _ (List.nil_sublist _)))))))) hf
  have hY : IsMorphism B C b₃ c (wiredCut hMGU B b₄ b' (etaWires B.dual b₃ b₄) g) :=
    identity_comp_isMorphism hMGU
      (hap.sublist (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _
        (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))))))))) hg
  have hap₃₄ : PlacedApart [(B.dual, b₃), (B, b₄)] :=
    hap.sublist (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _
      (.cons_cons _ (List.nil_sublist _)))))))))
  have hapC : PlacedApart [(C.dual, c₁), (C, c₂)] :=
    hap.sublist (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (.cons _ (.cons _ (List.Sublist.refl _)))))))))))
  have hE : IsMorphism B B b₃ b₄ (etaWires B.dual b₃ b₄) :=
    canonicalIdentity_isMorphism B (hap₃₄.head (B, b₄) List.mem_cons_self)
  have hEC : IsMorphism C C c₁ c₂ (etaWires C.dual c₁ c₂) :=
    canonicalIdentity_isMorphism C (hapC.head (C, c₂) List.mem_cons_self)
  have hEA : IsMorphism A A a₀ a₁ (etaWires A.dual a₀ a₁) :=
    canonicalIdentity_isMorphism A (hap.head (A, a₁) List.mem_cons_self)
  -- `N f ; (Y ; e_C)` is `(N f ; Y) ; e_C`
  obtain ⟨e₁⟩ := (comp_assoc hMGU (a := a₀) (b := b₂) (b' := b₃) (c := c) (c' := c₁) (d := c₂)
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _
      (.cons _ (.cons _ (List.Sublist.refl _)))))))))))
    hNf hY hEC).1
  -- `N f ; (e_B ; g)` is `(N f ; e_B) ; g`, and `e_B` can be removed
  obtain ⟨e₂⟩ := (comp_assoc hMGU (a := a₀) (b := b₂) (b' := b₃) (c := b₄) (c' := b') (d := c)
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))))))
    hNf hE hg).1
  obtain ⟨e₃⟩ := wiredCut_insert_identity hMGU (a := a₀) (b := b₂) (b₁ := b₃) (b₂ := b₄) (b' := b')
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))))) hNf g
  -- in `N f ; g`, which is `(X ; e_B) ; g`, too
  obtain ⟨e₄⟩ := wiredCut_insert_identity hMGU (a := a₀) (b := b) (b₁ := b₁) (b₂ := b₂) (b' := b')
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))))) hX g
  -- `(e_A ; f) ; g` is `e_A ; (f ; g)`
  obtain ⟨e₅⟩ := (comp_assoc hMGU (a := a₀) (b := a₁) (b' := a) (c := b) (c' := b') (d := c)
    (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _
      (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))))))
    hEA hf hg).1
  obtain ⟨e₆⟩ := wiredCut_congr_equivalent hMGU (B := C) (b := c) (b' := c₁)
    ⟨((e₂.symm.trans e₃).trans e₄).trans e₅⟩
    ⟨RawConstellation.PresentationEquiv.refl (etaWires C.dual c₁ c₂)⟩
  exact ⟨e₁.symm.trans e₆⟩

end Composite

/-! ## The retraction at the roots -/

section Root

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {f f' g : RawConstellation signature}

/-- **The composite of morphisms at the roots is a morphism at the roots.** -/
theorem rootComp_isMorphism (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    IsMorphism A C (0, []) (1, []) (rootComp hMGU B f g) :=
  comp_closure hMGU (rootComp_apart A.dual B B.dual C)
    ⟨(rootOut_moves _ _).placedApart hf.apart, (rootOut_moves _ _).placed_iff.mpr hf.mem⟩
    ⟨(rootIn_moves _ _).placedApart hg.apart, (rootIn_moves _ _).placed_iff.mpr hg.mem⟩

/-- **The composite at the roots is admissible exactly when** the first morphism is at its input and
the second at its output. -/
theorem isAdmissible_rootComp_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    IsAdmissible A C (0, []) (1, []) (rootComp hMGU B f g) ↔
      AdmissibleAt A.dual (0, []) f ∧ AdmissibleAt C (1, []) g := by
  rw [← admissibleAt_relocate hf.mem.1.2 (movesBelow_of_moves_pair (rootOut_moves A.dual B)).1,
    ← admissibleAt_relocate hg.mem.1.2 (movesBelow_of_moves_pair (rootIn_moves B.dual C)).2]
  exact isAdmissible_wiredCut_iff hMGU (rootComp_apart A.dual B B.dual C)
    ⟨(rootOut_moves _ _).placedApart hf.apart, (rootOut_moves _ _).placed_iff.mpr hf.mem⟩
    ⟨(rootIn_moves _ _).placedApart hg.apart, (rootIn_moves _ _).placed_iff.mpr hg.mem⟩

theorem rootIdent_isAdmissible (B : Formula) : IsAdmissible B B (0, []) (1, []) (rootIdent B) :=
  canonicalIdentity_isAdmissible B (apart_of_index (by decide))

/-- **The middle insertion at the roots**, for all morphisms. -/
theorem rootComp_insert (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU B f (rootIdent B)) g)
      (rootComp hMGU B f g) := by
  have hF : Moves (tableReloc [0, 4] (by decide) (by decide))
      [(A.dual, (0, [])), (B, (1, []))] [(A.dual, (0, [])), (B, (4, []))] :=
    tableReloc_moves_two rfl rfl
  have hE : Moves (tableReloc [5, 6] (by decide) (by decide))
      [(B.dual, (0, [])), (B, (1, []))] [(B.dual, (5, [])), (B, (6, []))] :=
    tableReloc_moves_two rfl rfl
  have e₁ := rootComp_left_equivalent hMGU hf (rootIdent_isAdmissible B).morphism hg
  have hid : (tableReloc [5, 6] (by decide) (by decide)).relocate (rootIdent B) =
      etaWires B.dual (5, []) (6, []) :=
    relocate_etaWires B.dual (movesBelow_of_moves_pair hE).1 (movesBelow_of_moves_pair hE).2
  rw [hid] at e₁
  have e₂ := wiredCut_insert_identity hMGU (A := A) (B := B) (a := (0, [])) (b := (4, []))
    (b₁ := (5, [])) (b₂ := (6, [])) (b' := (7, []))
    (placedApart_roots [(A.dual, 0), (B, 4), (B.dual, 5), (B, 6), (B.dual, 7)]
      (by show ([0, 4, 5, 6, 7] : List Nat).Nodup; decide))
    ⟨hF.placedApart hf.apart, hF.placed_iff.mpr hf.mem⟩
    ((tableReloc [7, 1] (by decide) (by decide)).relocate g)
  have e₃ := comp_independent_of_addresses hMGU (b := (2, [])) (b' := (3, [])) (b₁ := (4, []))
    (b₁' := (7, [])) (ρ₁ := rootOut) (ρ₂ := rootIn)
    (ρ₁' := tableReloc [0, 4] (by decide) (by decide))
    (ρ₂' := tableReloc [7, 1] (by decide) (by decide)) hf hg
    (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl) (tableReloc_moves_two rfl rfl)
    (tableReloc_moves_two rfl rfl)
    (placedApart_roots [(B, 2), (B.dual, 3), (A.dual, 0), (C, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide))
    (placedApart_roots [(B, 4), (B.dual, 7), (A.dual, 0), (C, 1)]
      (by show ([4, 7, 0, 1] : List Nat).Nodup; decide))
  exact e₁.trans ((PlainSiteEquivalent.of_equivalent e₂).trans e₃.symm)

/-- **`N f` at the roots**: the composite of `f` with the canonical identities of `A` and of `B`. -/
noncomputable def rootRetract (A B : Formula) (f : RawConstellation signature) :
    RawConstellation signature :=
  rootComp hMGU B (rootComp hMGU A (rootIdent A) f) (rootIdent B)

theorem rootRetract_isAdmissible (hf : IsMorphism A B (0, []) (1, []) f) :
    IsAdmissible A B (0, []) (1, []) (rootRetract hMGU A B f) := by
  have hA := rootIdent_isAdmissible A
  have hB := rootIdent_isAdmissible B
  have hX := rootComp_isMorphism hMGU hA.morphism hf
  refine (isAdmissible_rootComp_iff hMGU hX hB.morphism).mpr ⟨?_, hB.output⟩
  refine (admissibleAt_input hMGU (rootComp_apart A.dual A A.dual B)
    ⟨(rootOut_moves _ _).placedApart hA.morphism.apart,
      (rootOut_moves _ _).placed_iff.mpr hA.morphism.mem⟩
    ⟨(rootIn_moves _ _).placedApart hf.apart, (rootIn_moves _ _).placed_iff.mpr hf.mem⟩).mpr ?_
  exact (admissibleAt_relocate hA.morphism.mem.1.2
    (movesBelow_of_moves_pair (rootOut_moves A.dual A)).1).mpr hA.input

theorem rootRetract_congr (h : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (rootRetract hMGU A B f) (rootRetract hMGU A B f') :=
  rootComp_congr hMGU (rootComp_congr hMGU (PlainSiteEquivalent.refl _) h)
    (PlainSiteEquivalent.refl _)

/-- **`N f` is `f` exactly when `f` is admissible**, at the roots: with no relocation. -/
theorem rootRetract_fixed_iff (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootRetract hMGU A B f) f ↔ IsAdmissible A B (0, []) (1, []) f := by
  constructor
  · exact fun e => (IsAdmissible.congr e).mp (rootRetract_isAdmissible hMGU hf)
  · intro h
    exact (rootComp_congr hMGU (PlainSiteEquivalent.of_equivalent (rootIdent_comp hMGU h))
      (PlainSiteEquivalent.refl _)).trans
      (PlainSiteEquivalent.of_equivalent (rootComp_ident hMGU h))

/-- **`N` respects composition, at the roots**, for all morphisms. -/
theorem rootRetract_comp (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    PlainSiteEquivalent (rootRetract hMGU A C (rootComp hMGU B f g))
      (rootComp hMGU B (rootRetract hMGU A B f) (rootRetract hMGU B C g)) := by
  have hA := (rootIdent_isAdmissible A).morphism
  have hB := (rootIdent_isAdmissible B).morphism
  have hC := (rootIdent_isAdmissible C).morphism
  have hX := rootComp_isMorphism hMGU hA hf
  have hY := rootComp_isMorphism hMGU hB hg
  -- `N f ; N g` is `X ; (Y ; e_C)`, then `(X ; Y) ; e_C`
  have e₁ := rootComp_insert hMGU hX (rootComp_isMorphism hMGU hY hC)
  have e₂ := rootComp_assoc hMGU hX hY hC
  -- `X ; Y` is `(X ; e_B) ; g`, then `X ; g`, then `e_A ; (f ; g)`
  have e₃ := rootComp_assoc hMGU hX hB hg
  have e₄ := rootComp_insert hMGU hX hg
  have e₅ := rootComp_assoc hMGU hA hf hg
  have e₆ : PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU A (rootIdent A) f)
      (rootComp hMGU B (rootIdent B) g))
      (rootComp hMGU A (rootIdent A) (rootComp hMGU B f g)) :=
    (e₃.symm.trans e₄).trans e₅
  exact ((e₁.trans e₂.symm).trans (rootComp_congr hMGU e₆ (PlainSiteEquivalent.refl _))).symm

/-- **The laws of a retraction** of a semicategory onto a category of some of its arrows, with no
quotient: `N` sends every arrow to an arrow of the category, respects the equality, composition and
the identities, and is the identity exactly on the arrows of the category. -/
structure RetractionLaws {Obj Arr : Type} (All Hom : Obj → Obj → Arr → Prop)
    (Same : Arr → Arr → Prop) (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr)
    (N : Obj → Obj → Arr → Arr) : Prop where
  sub : ∀ {A B f}, Hom A B f → All A B f
  all_comp : ∀ {A B C f g}, All A B f → All B C g → All A C (comp B f g)
  mem : ∀ {A B f}, All A B f → Hom A B (N A B f)
  congr : ∀ {A B f f'}, Same f f' → Same (N A B f) (N A B f')
  fixed_iff : ∀ {A B f}, All A B f → (Same (N A B f) f ↔ Hom A B f)
  idem : ∀ {A B f}, All A B f → Same (N A B (N A B f)) (N A B f)
  respects_comp : ∀ {A B C f g}, All A B f → All B C g →
    Same (N A C (comp B f g)) (comp B (N A B f) (N B C g))
  respects_ident : ∀ B, Same (N B B (ident B)) (ident B)

/-- **The canonical retraction**: at the roots, `N` is a retraction of the semicategory of all
morphisms onto the category of the admissible ones. -/
theorem canonical_retraction : RetractionLaws
    (fun A B f => IsMorphism A B (0, []) (1, []) f)
    (fun A B f => IsAdmissible A B (0, []) (1, []) f) PlainSiteEquivalent (rootComp hMGU) rootIdent
    (rootRetract hMGU) where
  sub hf := hf.morphism
  all_comp hf hg := rootComp_isMorphism hMGU hf hg
  mem hf := rootRetract_isAdmissible hMGU hf
  congr e := rootRetract_congr hMGU e
  fixed_iff hf := rootRetract_fixed_iff hMGU hf
  idem hf := (rootRetract_fixed_iff hMGU (rootRetract_isAdmissible hMGU hf).morphism).mpr
    (rootRetract_isAdmissible hMGU hf)
  respects_comp hf hg := rootRetract_comp hMGU hf hg
  respects_ident B := (rootRetract_fixed_iff hMGU (rootIdent_isAdmissible B).morphism).mpr
    (rootIdent_isAdmissible B)

end Root

end TranscendentalSyntax.MLL.ProbeFrozenCut
