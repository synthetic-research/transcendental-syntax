import Experiments.LocalisedStellar.TensorRule
import Experiments.LocalisedStellar.IdentityCriterion

/-!
# The localised stellar model: the η-expanded cut at a tensor

The composite of two members with the canonical identity of `B ⊗ B'` (the tensor's wires, the
vehicle of the η-expanded axiom), by two wired cuts, is the union of the two members, each followed
by the canonical identity of its own formula: their completions. It is the union of the members
themselves exactly on the members admissible at the cut. This is the localised stellar model ((V0)
in #58, C3), under the library's assumption on unification (`hMGU`). Like the rest of the model, it
is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays
the established reconstruction in the main library.

**What it defines and proves.**
- *The tensor's wires* (`tensorWires`): the canonical identity of `B ⊗ B'`, with `(B ⊗ B')^⊥` at `x`
  and `B ⊗ B'` at `t`. Up to presentation they are the canonical identities of `B` and of `B'` at
  the children, side by side (`tensorWires_equivalent`).
- *The composite* (`tensorCut`): `f`, whose `B` is at `b`, and `f'`, whose `B'` is at `b'`, cut with
  the tensor's wires at the left and the right child of `x`. Up to presentation it is the union of
  the two completions, for any member `f` of `⊢ B, Γ` and any constellation `f'`, with no
  admissibility asked (`tensorCut_equivalent`: only the first operand need be a member), and when
  `f` and `f'` are members admissible at `B` and `B'` it is their union, with `B` and `B'` relocated
  to the children of `t` (`tensorCut_equivalent_union`). This concerns two separate premises, each
  with its own context; the tensor's universal property in arbitrary contexts is
  `LocalisedStellar.ArrowTensor`'s.
- *For two morphisms* `f : A → B` and `f' : A' → B'`: the composite is a morphism `A ⊗ A' → B ⊗ B'`,
  admissible at its output, as the tensor of the completions (`tensorCut_equivalent_tensor`,
  `completion_isMorphism`, `tensorCut_isMorphism`), and it is the relocated union up to the sites of
  plain rays exactly when the two are admissible at their outputs:
  ```lean
  theorem tensorCut_plainSite_union_iff
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A A' B B' : Formula} {b b' s t x : SequentVertex} {f f' : RawConstellation signature}
      {ρ ρ' : SiteRelocation}
      (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
        (A.dual, child s .left), (A'.dual, child s .right)])
      (hf : IsMorphism A B (child s .left) b f) (hf' : IsMorphism A' B' (child s .right) b' f')
      (hρ : MovesPlacement ρ [(A.dual, child s .left), (B, b)]
        [(A.dual, child s .left), (B, child t .left)])
      (hρ' : MovesPlacement ρ' [(A'.dual, child s .right), (B', b')]
        [(A'.dual, child s .right), (B', child t .right)]) :
      PlainSiteEquivalent (tensorCut hMGU B B' b b' x t f f')
          ((ρ.relocate f).disjointUnion (ρ'.relocate f')) ↔
        AdmissibleAt B b f ∧ AdmissibleAt B' b' f'
  ```
- *The exact domain is reached* (`tensorCut_inertStar_not_union`): with the star with an inert ray
  (`inertStar`, `LocalisedStellar.IdentityCriterion`), a morphism `Xᵢ^⊥ → Xⱼ^⊥` that is not
  admissible at its output (`inertStar_isMorphism_at`), the composite is not the relocated union,
  not even up to the sites of plain rays, whatever the morphism on the other side.

**What it does not say.** For members not admissible at the cut the composite is the tensor of their
completions, not their union. The comparison is with the union, at the children of `t`, up to
presentation or up to the sites of plain rays as each statement says; no other form of the tensor of
morphisms is compared here. No units of the tensor, no coherence laws, no freeness, no cut
elimination on derivations; admissibility is not provability. The cuts are frozen: freezing is the
model's operation, not ES2022's. The closest precedent is Girard's explicit forms (Transcendental
syntax I, revised 2016, §2.4), which replace residual colours by uncoloured duplicates: there for
the residues of all correct diagrams, with one duplicate for each colour, here only for what the
saturated classes leave, with the site kept and the sign dropped. With them Girard states the
Church–Rosser property for several cuts and anticipates the compositionality of cut (§4.2). The
model realises that programme locally: it is neither the explicit-form construction nor ES2022's
semantics, and it is not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous
category of conducts and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7135266845). The tensor's wires are the wires of `B` and `B'` side
by side; the first cut, at the sites of `B`, leaves the wires of `B'` alone, as they have no ray
there (`frozenContraction_disjointUnion_right`), and the second leaves the first composite alone
(`frozenContraction_disjointUnion_left`). On admissible members, the unit law (U1) on each side
(`comp_identity`, `LocalisedStellar.UnitLaws`). For morphisms: the composite is admissible at its
output, as the tensor of the completions is (`tensor_admissibleAt_output`), and the relocated union
is admissible there only if the two morphisms are.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.TensorRule`, `LocalisedStellar.UnitLaws` and `LocalisedStellar.IdentityCriterion`,
through their theorems.

**Changes from the research proofs.** The address bookkeeping of the probe (`tensorCut_apart`,
`tensorCut_apart_identities`, `identity_addresses`) is one statement here, `tensorCut_apart`: the
children of `x` and of `t` in their places, from the main library's `PlacedApart.children`, the
parts of which `placedApart_of_addresses` gives. The probe's `wiredCut_identity` is `comp_identity`
(layer 7b). `composite_addresses` uses `apart_of_children` (`LocalisedStellar.Placements`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The cut of a tensor against a par (`LocalisedStellar.TensorParStep`). The membership
of the composite for arbitrary members (`tensorCut_mem`), its admissibility at the input
(`tensorCut_isAdmissible_iff`) and the tensor of morphisms at the roots stay on the research branch.
Statements of the research probes `Probe/MultiplicativeTensor.lean` and
`Probe/MultiplicativeExamples.lean`, of branch `research/c3-v0-formula-associativity`, unchanged but
for the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The wires of a tensor -/

section Wires

/-- **The tensor's wires**: the canonical identity of `B ⊗ B'`, with `(B ⊗ B')^⊥` at `x` and
`B ⊗ B'` at `t`. Read at the children of `x`, it has the conclusions `B^⊥`, `B'^⊥`, `B ⊗ B'`. -/
noncomputable abbrev tensorWires (B B' : Formula) (x t : SequentVertex) :
    RawConstellation signature :=
  etaWires (Formula.tensor B B').dual x t

/-- **The tensor's wires are those of the two formulas, side by side**, up to presentation. -/
theorem tensorWires_equivalent (B B' : Formula) (x t : SequentVertex) :
    (tensorWires B B' x t).PresentationEquivalent
      ((etaWires B.dual (child x .left) (child t .left)).disjointUnion
        (etaWires B'.dual (child x .right) (child t .right))) := by
  show (etaWires (Formula.par B.dual B'.dual) x t).PresentationEquivalent _
  rw [etaWires_eq_ofPairs, etaWires_eq_ofPairs, etaWires_eq_ofPairs]
  show (ofPairs (((wires B.dual _ _) ++ (wires B'.dual _ _)).map oneLinkPair)
    ).PresentationEquivalent _
  rw [List.map_append]
  exact ⟨ofPairsAppend _ _⟩

/-- **The wires of one formula have no ray at sites apart from their two ends.** -/
theorem etaWires_noSelectedRay {C : Formula} {u v : SequentVertex} {L : StableSite → Prop}
    (huv : Apart (Below u) (Below v)) (hu : ∀ ℓ, L ℓ → ¬ formulaSites C u ℓ)
    (hv : ∀ ℓ, L ℓ → ¬ formulaSites C v ℓ) :
    (etaWires C.dual u v).NoSelectedRay (siteColours L) := by
  refine noSelectedRay_of_apart (L₂ := placedSites [(C.dual, u), (C.dual.dual, v)])
    (fun ℓ hL h => ?_) (placed_etaWires C.dual huv).1.2
  rw [placedSites_cons, placedSites_singleton, formulaSites_dual, formulaSites_dual,
    formulaSites_dual] at h
  exact h.elim (hu ℓ hL) (hv ℓ hL)

end Wires

/-! ## The composite of the tensor's wires with two members -/

section Composite

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B B' : Formula} {b b' t x : SequentVertex} {Γ Δ : Placement}
  {f f' : RawConstellation signature} {ρ ρ' : SiteRelocation}

/-- **The composite of the tensor's wires** (at `x` and `t`) with `f`, whose `B` is at `b`, and
`f'`, whose `B'` is at `b'`, by two wired cuts: with `f` at the left child of `x`, and with `f'` at
the right child. -/
noncomputable abbrev tensorCut (B B' : Formula) (b b' x t : SequentVertex)
    (f f' : RawConstellation signature) : RawConstellation signature :=
  wiredCut hMGU B' b' (child x .right) f'
    (wiredCut hMGU B b (child x .left) f (tensorWires B B' x t))

/-- **The addresses of the composite**: the children of `x` and of `t` in their places, all apart.
-/
theorem tensorCut_apart
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ))) :
    PlacedApart ((B, child t .left) :: (B', child t .right) :: (B, child x .left) ::
      (B', child x .right) :: (B, b) :: (B', b') :: (Γ ++ Δ)) := by
  have h₁ : PlacedApart ((.tensor B B', x) :: (.tensor B B', t) :: (B, b) :: (B', b') ::
      (Γ ++ Δ)) := placedApart_of_addresses hap
  have h₂ : PlacedApart ((.tensor B B', t) :: (B, child x .left) :: (B', child x .right) ::
      (B, b) :: (B', b') :: (Γ ++ Δ)) := placedApart_of_addresses (h₁.children (A := B) (B := B'))
  exact h₂.children

/-- **The composite is the union of the two composites with the canonical identities**, up to
presentation: `f` followed by the identity of `B`, beside `f'` followed by the identity of `B'`. No
admissibility is asked. The tensor's wires are those of `B` and `B'` side by side
(`tensorWires_equivalent`), and each of the two cuts leaves the other side alone. -/
theorem tensorCut_equivalent
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ)))
    (hf : placed ((B, b) :: Γ) f) :
    (tensorCut hMGU B B' b b' x t f f').PresentationEquivalent
      ((wiredCut hMGU B b (child x .left) f
          (etaWires B.dual (child x .left) (child t .left))).disjointUnion
        (wiredCut hMGU B' b' (child x .right) f'
          (etaWires B'.dual (child x .right) (child t .right)))) := by
  have H := tensorCut_apart hap
  have hxt : Apart (Below x) (Below t) := hap.tail.tail.head _ List.mem_cons_self
  have hchild : ∀ d d' : Branch, Apart (Below (child x d)) (Below (child t d')) :=
    apart_children_of_apart hxt
  -- the wires of `B'` have no ray at `B` at the left child of `x`
  have hT₂ : (etaWires B'.dual (child x .right) (child t .right)).NoSelectedRay
      (siteColours (formulaSites B (child x .left))) :=
    etaWires_noSelectedRay (hchild _ _)
      (fun ℓ h h' => apart_children x ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h'))
      (fun ℓ h h' => hchild .left .right ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h'))
  -- the first cut leaves them alone
  obtain ⟨e₁⟩ : (wiredCut hMGU B b (child x .left) f (tensorWires B B' x t)).PresentationEquivalent
      ((wiredCut hMGU B b (child x .left) f
        (etaWires B.dual (child x .left) (child t .left))).disjointUnion
          (etaWires B'.dual (child x .right) (child t .right))) := by
    obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites B (child x .left))
      ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites B b) f
        (wiring B b (child x .left)))⟩ (tensorWires_equivalent B B' x t)
    obtain ⟨c⟩ := frozenContraction_congr hMGU (L := formulaSites B (child x .left))
      ⟨(RawConstellation.disjointUnion_assoc (frozenCut hMGU (formulaSites B b) f
        (wiring B b (child x .left))) (etaWires B.dual (child x .left) (child t .left))
        (etaWires B'.dual (child x .right) (child t .right))).symm⟩
    obtain ⟨d⟩ := frozenContraction_disjointUnion_right hMGU (X := (frozenCut hMGU
      (formulaSites B b) f (wiring B b (child x .left))).disjointUnion
        (etaWires B.dual (child x .left) (child t .left))) hT₂
    exact ⟨(a.trans c).trans d⟩
  -- the first composite is a member, with no ray at `B'` at the right child of `x`
  have hZ : placed (Γ ++ [(B, child t .left)]) (wiredCut hMGU B b (child x .left) f
      (etaWires B.dual (child x .left) (child t .left))) := by
    have hT : placed [(B.dual, child x .left), (B, child t .left)]
        (etaWires B.dual (child x .left) (child t .left)) := by
      have h := placed_etaWires B.dual (hchild .left .left)
      rwa [Formula.dual_dual] at h
    exact wiredCut_mem hMGU (Γ := Γ) (Δ := [(B, child t .left)]) (placedApart_of_addresses H) hf hT
  have hZn : (wiredCut hMGU B b (child x .left) f
      (etaWires B.dual (child x .left) (child t .left))).NoSelectedRay
        (siteColours (formulaSites B' (child x .right))) := by
    have hΓ : PlacedApart ((B', child x .right) :: (Γ ++ [(B, child t .left)])) :=
      placedApart_of_addresses H
    have hsep : Apart (formulaSites B' (child x .right))
        (placedSites (Γ ++ [(B, child t .left)])) :=
      fun ℓ h ⟨c, hc, hℓ⟩ => hΓ.head c hc ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ hℓ)
    intro j
    exact noSelectedRay_of_apart hsep hZ.1.2
  -- the second cut leaves it alone
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites B' (child x .right))
    ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites B' b') f'
      (wiring B' b' (child x .right)))⟩ ⟨e₁⟩
  obtain ⟨c⟩ := frozenContraction_congr hMGU (L := formulaSites B' (child x .right))
    ⟨unionLeftComm (frozenCut hMGU (formulaSites B' b') f' (wiring B' b' (child x .right)))
      (wiredCut hMGU B b (child x .left) f (etaWires B.dual (child x .left) (child t .left)))
      (etaWires B'.dual (child x .right) (child t .right))⟩
  obtain ⟨d⟩ := frozenContraction_disjointUnion_left hMGU (Y := (frozenCut hMGU
    (formulaSites B' b') f' (wiring B' b' (child x .right))).disjointUnion
      (etaWires B'.dual (child x .right) (child t .right))) hZn
  exact ⟨(a.trans c).trans d⟩

/-- **The composite, when both operands are admissible at the tensor's premises, is their union**,
with `B` and `B'` relocated to the children of `t` and the contexts kept, up to presentation: the
unit law (U1) on each side (`comp_identity`). -/
theorem tensorCut_equivalent_union
    (hap : PlacedApart ((B, b) :: (B', b') :: (.tensor B B', x) :: (.tensor B B', t) ::
      (Γ ++ Δ)))
    (hf : placed ((B, b) :: Γ) f) (hf' : placed ((B', b') :: Δ) f') (hB : AdmissibleAt B b f)
    (hB' : AdmissibleAt B' b' f')
    (hρ : MovesPlacement ρ ((B, b) :: Γ) ((B, child t .left) :: Γ))
    (hρ' : MovesPlacement ρ' ((B', b') :: Δ) ((B', child t .right) :: Δ)) :
    (tensorCut hMGU B B' b b' x t f f').PresentationEquivalent
      ((ρ.relocate f).disjointUnion (ρ'.relocate f')) := by
  have H := tensorCut_apart hap
  obtain ⟨e⟩ := tensorCut_equivalent hMGU (f' := f') hap hf
  obtain ⟨a⟩ := comp_identity hMGU (x := child x .left) (placedApart_of_addresses H)
    ⟨placedApart_of_addresses H, hf⟩ hB hρ
  obtain ⟨a'⟩ := comp_identity hMGU (x := child x .right) (placedApart_of_addresses H)
    ⟨placedApart_of_addresses H, hf'⟩ hB' hρ'
  exact ⟨e.trans (a.disjointUnion a')⟩

end Composite

/-! ## The composite, for two morphisms -/

section CompositeMorphisms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A A' B B' : Formula} {b b' s t x : SequentVertex} {f f' : RawConstellation signature}
  {ρ ρ' : SiteRelocation}

/-- **A morphism followed by the canonical identity of its output** (its completion there) is a
morphism, admissible at its output. -/
theorem completion_isMorphism {a c : SequentVertex}
    (h : PlacedApart [(A.dual, a), (B, b), (B.dual, x), (B, c)]) (hf : IsMorphism A B a b f) :
    IsMorphism A B a c (wiredCut hMGU B b x f (etaWires B.dual x c)) ∧
      AdmissibleAt B c (wiredCut hMGU B b x f (etaWires B.dual x c)) := by
  have hid : IsAdmissible B B x c (etaWires B.dual x c) :=
    canonicalIdentity_isAdmissible B (h.tail.tail.head (B, c) List.mem_cons_self)
  exact ⟨comp_closure hMGU h hf hid.morphism,
    (admissibleAt_output hMGU h hf hid.morphism).mpr hid.output⟩

/-- **The composite of the tensor's wires with two morphisms is the tensor of their completions**,
up to presentation: of `f` followed by the identity of `B`, and of `f'` followed by the identity of
`B'`. No admissibility is asked. -/
theorem tensorCut_equivalent_tensor
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) :
    (tensorCut hMGU B B' b b' x t f f').PresentationEquivalent
      ((wiredCut hMGU B b (child x .left) f
          (etaWires B.dual (child x .left) (child t .left))).disjointUnion
        (wiredCut hMGU B' b' (child x .right) f'
          (etaWires B'.dual (child x .right) (child t .right)))) :=
  tensorCut_equivalent hMGU (Γ := [(A.dual, child s .left)]) (Δ := [(A'.dual, child s .right)])
    hap (placed_perm (List.Perm.swap _ _ _) hf.mem)

/-- **The addresses of the composite of two morphisms**: the interface of the tensor is apart from
the input, and the two completions have apart addresses. -/
theorem composite_addresses
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)]) :
    Apart (Below s) (Below t) ∧
      PlacedApart [(A.dual, child s .left), (B, b), (B.dual, child x .left), (B, child t .left)] ∧
        PlacedApart [(A'.dual, child s .right), (B', b'), (B'.dual, child x .right),
          (B', child t .right)] := by
  have H := tensorCut_apart (Γ := [(A.dual, child s .left)]) (Δ := [(A'.dual, child s .right)])
    hap
  have ht : PlacedApart [(B.tensor B', t), (A.dual, child s .left),
      (A'.dual, child s .right)] := placedApart_of_addresses hap
  exact ⟨apart_of_children
      (fun ℓ h₁ h₂ => ht.head (A.dual, child s .left) List.mem_cons_self ℓ h₂ h₁)
      (fun ℓ h₁ h₂ => ht.head (A'.dual, child s .right)
        (List.mem_cons_of_mem _ List.mem_cons_self) ℓ h₂ h₁),
    placedApart_of_addresses H, placedApart_of_addresses H⟩

/-- **The composite of the tensor's wires with two morphisms is a morphism** `A ⊗ A' → B ⊗ B'`,
admissible at its output. No admissibility of the two is asked. -/
theorem tensorCut_isMorphism
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) (hf' : IsMorphism A' B' (child s .right) b' f') :
    IsMorphism (.tensor A A') (.tensor B B') s t (tensorCut hMGU B B' b b' x t f f') ∧
      AdmissibleAt (.tensor B B') t (tensorCut hMGU B B' b b' x t f f') := by
  obtain ⟨hst, h₁, h₂⟩ := composite_addresses hap
  obtain ⟨z, hz⟩ := completion_isMorphism hMGU h₁ hf
  obtain ⟨z', hz'⟩ := completion_isMorphism hMGU h₂ hf'
  have e := PlainSiteEquivalent.of_equivalent
    (tensorCut_equivalent_tensor hMGU (f' := f') hap hf)
  exact ⟨(IsMorphism.congr e).mpr (tensor_isMorphism hMGU hst z z'),
    (admissibleAt_plainSite e).mpr ((tensor_admissibleAt_output hst z z').mpr ⟨hz, hz'⟩)⟩

/-- **The composite is the relocated union exactly when the two morphisms are admissible at their
outputs**, up to the sites of plain rays. In general it is the tensor of their completions
(`tensorCut_equivalent_tensor`), which is admissible at its output; the union of the two, relocated,
is admissible there only if they are. -/
theorem tensorCut_plainSite_union_iff
    (hap : PlacedApart [(B, b), (B', b'), (.tensor B B', x), (.tensor B B', t),
      (A.dual, child s .left), (A'.dual, child s .right)])
    (hf : IsMorphism A B (child s .left) b f) (hf' : IsMorphism A' B' (child s .right) b' f')
    (hρ : MovesPlacement ρ [(A.dual, child s .left), (B, b)]
      [(A.dual, child s .left), (B, child t .left)])
    (hρ' : MovesPlacement ρ' [(A'.dual, child s .right), (B', b')]
      [(A'.dual, child s .right), (B', child t .right)]) :
    PlainSiteEquivalent (tensorCut hMGU B B' b b' x t f f')
        ((ρ.relocate f).disjointUnion (ρ'.relocate f')) ↔
      AdmissibleAt B b f ∧ AdmissibleAt B' b' f' := by
  obtain ⟨hst, -, -⟩ := composite_addresses hap
  have hg := hf.relocate hρ
  have hg' := hf'.relocate hρ'
  constructor
  · intro h
    have hu := (admissibleAt_plainSite h).mp (tensorCut_isMorphism hMGU hap hf hf').2
    obtain ⟨hB, hB'⟩ := (tensor_admissibleAt_output hst hg hg').mp hu
    exact ⟨(admissibleAt_relocate hf.mem.1.2 hρ.tail.head).mp hB,
      (admissibleAt_relocate hf'.mem.1.2 hρ'.tail.head).mp hB'⟩
  · rintro ⟨hB, hB'⟩
    exact PlainSiteEquivalent.of_equivalent (tensorCut_equivalent_union hMGU
      (Γ := [(A.dual, child s .left)]) (Δ := [(A'.dual, child s .right)]) hap
      (placed_perm (List.Perm.swap _ _ _) hf.mem) (placed_perm (List.Perm.swap _ _ _) hf'.mem)
      hB hB' (.cons _ hρ.tail.head (.cons _ hρ.head .nil))
      (.cons _ hρ'.tail.head (.cons _ hρ'.head .nil)))

end CompositeMorphisms

/-! ## The composite is not the union in general -/

section Inert

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A' B' : Formula} {b b' s t x : SequentVertex} {f' : RawConstellation signature}
  {ρ ρ' : SiteRelocation}

/-- **The star with an inert ray is a morphism `Xᵢ^⊥ → Xⱼ^⊥`**, at any two apart addresses, and it
is not admissible at its output. -/
theorem inertStar_isMorphism_at {u v : SequentVertex} (i j : Nat)
    (huv : Apart (Below u) (Below v)) :
    IsMorphism (.negAtom i) (.negAtom j) u v (inertStar u v j) ∧
      ¬ AdmissibleAt (.negAtom j) v (inertStar u v j) := by
  have h : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)] := placedApart_pair huv
  exact ⟨⟨h, inertStar_mem h⟩, fun h =>
    h.rightSigns [] (List.mem_singleton.mpr rfl) (by
      show HasSiteRay (inertStar u v j) true (.address (v.1, v.2 ++ []))
      rw [List.append_nil]
      exact hasSiteRay_inertStar)⟩

/-- **For it, the composite with the tensor's wires is not the relocated union**, with any morphism
`f'` on the other side, not even up to the sites of plain rays: the composite is admissible at its
output, and the union is not. The union itself is a morphism all the same (`tensor_isMorphism`). -/
theorem tensorCut_inertStar_not_union (i j : Nat)
    (hap : PlacedApart [(.negAtom j, b), (B', b'), (.tensor (.negAtom j) B', x),
      (.tensor (.negAtom j) B', t), ((Formula.negAtom i).dual, child s .left),
      (A'.dual, child s .right)])
    (hf' : IsMorphism A' B' (child s .right) b' f')
    (hρ : MovesPlacement ρ [((Formula.negAtom i).dual, child s .left), (.negAtom j, b)]
      [((Formula.negAtom i).dual, child s .left), (.negAtom j, child t .left)])
    (hρ' : MovesPlacement ρ' [(A'.dual, child s .right), (B', b')]
      [(A'.dual, child s .right), (B', child t .right)]) :
    ¬ PlainSiteEquivalent
      (tensorCut hMGU (.negAtom j) B' b b' x t (inertStar (child s .left) b j) f')
      ((ρ.relocate (inertStar (child s .left) b j)).disjointUnion (ρ'.relocate f')) := by
  obtain ⟨-, h₁, -⟩ := composite_addresses hap
  obtain ⟨hf, hna⟩ := inertStar_isMorphism_at i j (h₁.head _ List.mem_cons_self)
  exact fun h => hna ((tensorCut_plainSite_union_iff hMGU hap hf hf' hρ hρ').mp h).1

end Inert

end TranscendentalSyntax.MLL.LocalisedStellar
