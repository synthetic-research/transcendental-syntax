import Experiments.LocalisedStellar.CutDerivationVehicles
import Experiments.LocalisedStellar.IteratedPars
import Experiments.LocalisedStellar.BlockDecomposition

/-!
# The localised stellar model: examples for the interpretations of derivations

Admissibility is not provability: the admissible members of the localised stellar model ((V0)
in #58, C3) exist for nonempty apart placements, and two derivations with different linkings have
different interpretations. Like the rest of the model, these are examples of an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**Admissible members exist for nonempty apart placements**: the generic one, with variable payloads
(`exists_admissible_placed`; `exists_generic_placed`), that of the interface of the iterated par of
its formulas, which lies in the interpretation of the placement (`iterPar_subset_placed`, the
inclusion of the block decomposition that does not use `hMGU`). So every hom-set of the category of
the admissible morphisms (`LocalisedStellar.AdmissibleCategory`) is inhabited
(`exists_admissible_arrow`, at the roots; `exists_admissible_morphism`, at any two apart addresses).
No `hMGU`.

**There need be no derivation.** `[+ℓ(X)]` is an admissible member of `⊢ Xᵢ`
(`oneRay_admissible_atom`), which has no derivation, with cut or without (`no_cutDerivation_atom`):
in a sequent with a derivation there are as many positive leaves as negative ones
(`CutDerivation.sequentBalance_eq_zero`). No `hMGU`.

**When two interpretations differ** (`CutDerivation.interp_same_iff`,
`LocalisedStellar.CutDerivationVehicles`), by example. The cut of two axioms has the interpretation
of the axiom, up to presentation (`cutAxioms_interp_equivalent`): its cut-free form is computed by
two contractions (`cutAxioms_cutFreeForm`). The tensor of two axioms, and the same with its two last
formulas exchanged, have different interpretations, even up to the sites of plain rays
(`tensorOfAxioms_interp_not_same`).

**What it does not say.** Admissibility is not provability, and no completeness is stated. The
interpretations of derivations are some of the admissible members, not all of them: for nonempty
apart placements some admissible member is the interpretation of no derivation, with cut or without,
even up to the sites of plain rays (`generic_not_interp`, `exists_admissible_not_interp`, from the
generic member of `exists_generic_placed`). That admissible members exist for nonempty apart
placements, whether the sequent is provable or not, bounds the closure of the admissible morphisms
(`IsAdmissible.comp`) and the soundness with admissibility (`CutDerivation.interp_sound`):
admissibility is not provability. That the interpretation separates derivations bounds the equality
of interpretations (`CutDerivation.interp_same_iff`): different linkings have different
interpretations. The cut is interpreted by the wired cut, whose cuts freeze what the saturated
classes leave; freezing is the model's operation, not ES2022's. The closest precedent is Girard's
explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace residual colours by
uncoloured duplicates: there for the residues of all correct diagrams, with one duplicate for each
colour, here only for what the saturated classes leave, with the site kept and the sign dropped.
With them Girard states the Church–Rosser property for several cuts and anticipates the
compositionality of cut (§4.2). The model realises that programme locally: it is neither the
explicit-form construction nor ES2022's semantics, and it is not a proof of the result that Eng and
Seiller state and omit (a ∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**Its contract here** (stated in full in `LocalisedStellar.Core`). Items 5–9 [H1–H3]: the interface
of a bracketing, the block decomposition and the generic side (`LocalisedStellar.Interface`,
`LocalisedStellar.IteratedPars`, `LocalisedStellar.Bracketings`), with
`LocalisedStellar.CutDerivationVehicles` for the last example.

**Changes from the research proofs.** The examples of the probe `Probe/CutDerivationExamples.lean`,
of branch `research/c3-v0-formula-associativity`, for the claims above, and the generic member that
is the interpretation of no derivation (`generic_not_interp`, `exists_admissible_not_interp`). The
example of an admissible member with no derivation stated together, and the statement at one
formula, are not here.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Every nonempty apart placement has an admissible member -/

section Inhabited

/-- **The local par is monotone** in its two operands. -/
theorem par_monotone {L₁ L₂ : StableSite → Prop} {A A' B B' : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → A' Φ) (hB : ∀ Φ, B Φ → B' Φ) {Φ : RawConstellation signature}
    (h : par L₁ L₂ A B Φ) : par L₁ L₂ A' B' Φ :=
  ⟨h.1, fun _ hT => h.2 _ ⟨hT.1, fun _ hS => hT.2 _ ⟨hS.1, fun _ ⟨u, v, hu, hv, e⟩ =>
    hS.2 _ ⟨u, v, ⟨hu.1, fun _ hx => hu.2 _ (hA _ hx)⟩, ⟨hv.1, fun _ hx => hv.2 _ (hB _ hx)⟩,
      e⟩⟩⟩⟩

/-- **The iterated par of a bracketing lies in the interpretation of its placement**: one inclusion
of the block decomposition, without `hMGU`. -/
theorem iterPar_subset_placed : ∀ (b : Bracketing), PlacedApart b.placement →
    ∀ {Φ : RawConstellation signature}, b.iterPar Φ → placed b.placement Φ
  | .leaf C w, _, _, h => by
      rw [Bracketing.placed_leaf]
      exact h
  | .node l r, hap, Φ, h => by
      have h' : par (placedSites l.placement) (placedSites r.placement) (placed l.placement)
          (placed r.placement) Φ := by
        rw [← l.sites_eq_placedSites, ← r.sites_eq_placedSites]
        exact par_monotone (fun _ => iterPar_subset_placed l (placedApart_append_left hap))
          (fun _ => iterPar_subset_placed r (placedApart_append_right hap)) h
      exact par_subset_placed_append hap h'

variable {Θ : Placement}

/-- **Every nonempty apart placement has a generic member**: rays of the members' sign at each site,
and no other, all with variable payloads, distinct in each star. No `hMGU`. -/
theorem exists_generic_placed (hne : Θ ≠ []) (hap : PlacedApart Θ) :
    ∃ G, placed Θ G ∧ GenericSide G (placedSites Θ) (placedSign Θ) := by
  obtain ⟨b, rfl⟩ := exists_bracketing hne
  have I := b.interface hap (b.leafSigns_placedSign hap)
  obtain ⟨G, hG⟩ := I.base
  obtain ⟨hm, hg⟩ := I.generic hG
  rw [b.sites_eq_placedSites] at hg
  exact ⟨G, iterPar_subset_placed b hap hm, hg⟩

/-- **A generic member is admissible** at every entry of the placement. -/
theorem admissibleAt_of_generic (hap : PlacedApart Θ) {G : RawConstellation signature}
    (hg : GenericSide G (placedSites Θ) (placedSign Θ)) {c : Formula × SequentVertex}
    (hc : c ∈ Θ) : AdmissibleAt c.1 c.2 G := by
  refine admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_
  rw [← placedSign_eq_leafSign hap hc hℓ]
  constructor
  · rintro ⟨k, p, t, h⟩
    obtain ⟨ℓ', v, e⟩ := hg.var h
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    rfl
  · rintro rfl
    obtain ⟨k, p, v, h⟩ := hg.cover ℓ ⟨c, hc, hℓ⟩
    exact ⟨k, p, _, h⟩

/-- **Every nonempty apart placement has an admissible member**, the generic one. No `hMGU`. -/
theorem exists_admissible_placed (hne : Θ ≠ []) (hap : PlacedApart Θ) :
    ∃ Φ, placed Θ Φ ∧ ∀ c ∈ Θ, AdmissibleAt c.1 c.2 Φ := by
  obtain ⟨G, hm, hg⟩ := exists_generic_placed hne hap
  exact ⟨G, hm, fun c hc => admissibleAt_of_generic hap hg hc⟩

/-- **Every hom-set of the admissible morphisms is inhabited**, at any two apart addresses. -/
theorem exists_admissible_morphism (A B : Formula) {a b : SequentVertex}
    (hap : PlacedApart [(A.dual, a), (B, b)]) : ∃ f, IsAdmissible A B a b f := by
  obtain ⟨f, hm, ha⟩ := exists_admissible_placed (List.cons_ne_nil _ _) hap
  exact ⟨f, ⟨hap, hm⟩, ha _ List.mem_cons_self, ha _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **Every hom-set of the category of admissible morphisms is inhabited**: the arrows `A → B` are
the admissible morphisms with `A^⊥` at the root `0` and `B` at the root `1`. -/
theorem exists_admissible_arrow (A B : Formula) :
    ∃ f, IsAdmissible A B (0, []) (1, []) f :=
  exists_admissible_morphism A B
    (placedApart_pair (apart_of_index (by decide)))

end Inhabited

/-! ## A generic member is not the interpretation of a derivation -/

section Generic

variable {Θ : Placement} {G : RawConstellation signature} {S : StableSite → Prop}
  {σ : StableSite → Bool}

/-- **A generic side at nonempty sites is not a vehicle**: each star of a vehicle has two rays with
one variable, and the variables of each star of a generic side are distinct. -/
theorem generic_not_vehicle (hg : GenericSide G S σ) (hne : ∃ ℓ, S ℓ) (L : Links) :
    ¬ G.PresentationEquivalent (oneLinkingVehicle L) := by
  rintro ⟨e⟩
  obtain ⟨ℓ, hℓ⟩ := hne
  obtain ⟨k, p, v, h⟩ := hg.cover ℓ hℓ
  let o : G.Occurrence := ⟨k, RawConstellation.isSome_of_rayRef h⟩
  have m := e.star o
  generalize e.occurrence.forward o = o' at m
  obtain ⟨j, hj⟩ := o'
  have hj' : j < L.length := by
    rw [oneLinkingVehicle_apply] at hj
    rcases Nat.lt_or_ge j L.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hs' : (oneLinkingVehicle L).starAt ⟨j, hj⟩ = oneLinkStar L[j].1 L[j].2 := by
    simp [RawConstellation.starAt, oneLinkingVehicle_apply, hj']
  rw [hs'] at m
  -- at each position of the vehicle's star, the ray of `G` has the variable sent to `0`
  have key : ∀ q : Fin 2, ∃ (i : Fin (G.starAt o).1) (ℓ₀ : StableSite) (x : Nat),
      m.rays.forward i = q ∧ G.rayRef k i.val = some (siteRay (σ ℓ₀) ℓ₀ (.var x)) ∧
        m.permutation.forward x = 0 := by
    intro q
    have hr : G.rayRef k (m.rays.backward q).val = some ((G.starAt o).2 (m.rays.backward q)) := by
      have hk : G k = some (G.starAt o) := (Option.some_get o.property).symm
      simp [RawConstellation.rayRef, hk, (m.rays.backward q).isLt]
    obtain ⟨ℓ₀, x, hx⟩ := hg.var hr
    refine ⟨m.rays.backward q, ℓ₀, x, m.rays.rightInv q, by rw [hr, hx], ?_⟩
    have hm := m.maps (m.rays.backward q)
    rw [hx, m.rays.rightInv q] at hm
    have hq : ∃ y : SignedSite, (oneLinkStar L[j].1 L[j].2).2 q = siteRay y.1 y.2 X := by
      match q with
      | ⟨0, _⟩ => exact ⟨(true, .address L[j].1), rfl⟩
      | ⟨1, _⟩ => exact ⟨(false, .address L[j].2), rfl⟩
    obtain ⟨y, hy⟩ := hq
    rw [hy] at hm
    have hm' : siteRay (σ ℓ₀) ℓ₀ (.var (m.permutation.forward x)) = siteRay y.1 y.2 X := hm
    obtain ⟨-, -, hv⟩ := siteRay_inj hm'
    exact Term.var.inj hv
  obtain ⟨i₀, ℓ₀, x₀, f₀, r₀, z₀⟩ := key ⟨0, by decide⟩
  obtain ⟨i₁, ℓ₁, x₁, f₁, r₁, z₁⟩ := key ⟨1, by decide⟩
  have hx : x₀ = x₁ := by
    rw [← m.permutation.leftInv x₀, ← m.permutation.leftInv x₁, z₀, z₁]
  subst hx
  have hi : i₀ = i₁ := Fin.ext (hg.distinct r₀ r₁)
  rw [hi, f₁] at f₀
  exact absurd (congrArg Fin.val f₀) (by decide)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A generic member is the interpretation of no derivation**, even up to the sites of plain
rays. -/
theorem generic_not_interp (hne : Θ ≠ []) (hap : PlacedApart Θ)
    (hg : GenericSide G (placedSites Θ) (placedSign Θ)) (d : CutDerivation (Θ.map Prod.fst)) :
    ¬ PlainSiteEquivalent G (d.interp hMGU Θ) := fun h => by
  obtain ⟨d₀, -, -, hv⟩ := d.exists_interp_vehicle hMGU
  have h' := h.trans (PlainSiteEquivalent.of_equivalent (hv Θ rfl hap))
  have hp : ∀ (k p : Nat) (x : Term signature), G.rayRef k p = some x → ¬ PlainTerm x := by
    intro k p x hx
    obtain ⟨ℓ, v, rfl⟩ := hg.var hx
    exact siteRay_not_plain
  rw [plainSiteEquivalent_iff_of_not_plain hp (vehicle_not_plain _)] at h'
  obtain ⟨b, hb⟩ := exists_bracketing hne
  obtain ⟨ℓ, hℓ⟩ := b.sites_nonempty
  rw [b.sites_eq_placedSites, hb] at hℓ
  exact generic_not_vehicle hg ⟨ℓ, hℓ⟩ _ h'

/-- **For nonempty apart placements there is an admissible member that is the interpretation of no
derivation**, whether the sequent is provable or not, even up to the sites of plain rays. -/
theorem exists_admissible_not_interp (hne : Θ ≠ []) (hap : PlacedApart Θ) :
    ∃ Φ, placed Θ Φ ∧ (∀ c ∈ Θ, AdmissibleAt c.1 c.2 Φ) ∧
      ∀ d : CutDerivation (Θ.map Prod.fst), ¬ PlainSiteEquivalent Φ (d.interp hMGU Θ) := by
  obtain ⟨G, hm, hg⟩ := exists_generic_placed hne hap
  exact ⟨G, hm, fun c hc => admissibleAt_of_generic hap hg hc, generic_not_interp hMGU hne hap hg⟩

end Generic

/-! ## An admissible member of an unprovable sequent -/

section Atom

/-- The number of positive leaves of a formula, minus the number of negative ones. -/
def leafBalance : Formula → Int
  | .atom _ => 1
  | .negAtom _ => -1
  | .tensor a b => leafBalance a + leafBalance b
  | .par a b => leafBalance a + leafBalance b

theorem leafBalance_dual : ∀ A : Formula, leafBalance A.dual = -leafBalance A
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      show leafBalance a.dual + leafBalance b.dual = -(leafBalance a + leafBalance b)
      rw [leafBalance_dual a, leafBalance_dual b]
      omega
  | .par a b => by
      show leafBalance a.dual + leafBalance b.dual = -(leafBalance a + leafBalance b)
      rw [leafBalance_dual a, leafBalance_dual b]
      omega

/-- The same, of a sequent. -/
def sequentBalance : List Formula → Int
  | [] => 0
  | A :: Γ => leafBalance A + sequentBalance Γ

theorem sequentBalance_append : ∀ Γ Δ : List Formula,
    sequentBalance (Γ ++ Δ) = sequentBalance Γ + sequentBalance Δ
  | [], Δ => by
      show sequentBalance Δ = 0 + sequentBalance Δ
      omega
  | A :: Γ, Δ => by
      show leafBalance A + sequentBalance (Γ ++ Δ) =
        leafBalance A + sequentBalance Γ + sequentBalance Δ
      rw [sequentBalance_append Γ Δ]
      omega

/-- **A sequent with a derivation, with cut, is balanced**: as many positive leaves as negative
ones. No `hMGU`. -/
theorem CutDerivation.sequentBalance_eq_zero : ∀ {Γ : List Formula}, CutDerivation Γ →
    sequentBalance Γ = 0
  | _, .ax _ => rfl
  | _, .par (A := A) (B := B) (Γ := Γ) d => by
      have h := sequentBalance_eq_zero d
      have h' : leafBalance A + (leafBalance B + sequentBalance Γ) = 0 := h
      show leafBalance A + leafBalance B + sequentBalance Γ = 0
      omega
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e => by
      have h : leafBalance A + sequentBalance Γ = 0 := sequentBalance_eq_zero d
      have h' : leafBalance B + sequentBalance Δ = 0 := sequentBalance_eq_zero e
      show leafBalance A + leafBalance B + sequentBalance (Γ ++ Δ) = 0
      rw [sequentBalance_append]
      omega
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d => by
      have h := sequentBalance_eq_zero d
      rw [sequentBalance_append] at h ⊢
      have h' : sequentBalance Γ + (leafBalance A + (leafBalance B + sequentBalance Δ)) = 0 := h
      show sequentBalance Γ + (leafBalance B + (leafBalance A + sequentBalance Δ)) = 0
      omega
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d e => by
      have h : leafBalance A + sequentBalance Γ = 0 := sequentBalance_eq_zero d
      have h' : leafBalance A.dual + sequentBalance Δ = 0 := sequentBalance_eq_zero e
      rw [leafBalance_dual] at h'
      rw [sequentBalance_append]
      omega

/-- **An atom has no derivation**, with cut or not. -/
theorem no_cutDerivation_atom (i : Nat) (d : CutDerivation [.atom i]) : False := by
  have h : (1 : Int) + 0 = 0 := d.sequentBalance_eq_zero
  omega

/-- **`[+ℓ(X)]` is an admissible member of `⊢ Xᵢ`.** -/
theorem oneRay_admissible_atom (i : Nat) (w : SequentVertex) :
    placed [(.atom i, w)] (oneRay true (.address w) X) ∧
      AdmissibleAt (.atom i) w (oneRay true (.address w) X) := by
  refine ⟨by rw [placed_singleton]; exact generators_mem _ (.inl rfl),
    admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_⟩
  have hℓ' : ℓ = .address w := hℓ
  subst hℓ'
  have hs : leafSign (.atom i) w (.address w) = true := rfl
  rw [hs]
  constructor
  · rintro ⟨k, p, t, h⟩
    exact (siteRay_inj (oneRay_rayRef h).2.2).1
  · rintro rfl
    exact ⟨0, 0, X, rfl⟩

end Atom

/-! ## Two derivations with one interpretation, and two with different ones -/

section Equality

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The axiom, exchanged**: `⊢ Xᵢ^⊥, Xᵢ`. -/
def axiomExch (i : Nat) : CutDerivation [.negAtom i, .atom i] :=
  .exch [] (.ax i)

/-- **The cut of two axioms**, on `Xᵢ`, concluding `⊢ Xᵢ^⊥, Xᵢ`. -/
def cutAxioms (i : Nat) : CutDerivation [.negAtom i, .atom i] :=
  .cut (A := .atom i) (Γ := [.negAtom i]) (Δ := [.atom i]) (.ax i) (axiomExch i)

/-- **The axiom, exchanged, is a cut-free form of the cut of two axioms**: the two links and the cut
wire contract to the link of the conclusion. -/
theorem cutAxioms_cutFreeForm (i : Nat) :
    (cutAxioms i).CutFreeForm (.exch [] (.ax i)) := by
  refine ⟨.ax i, .exch [] (.ax i), [((0, []), (1, []))], rfl, ⟨.ax i, rfl, rfl⟩, ?_,
    LinkEquiv.swap (1, []) (0, [])⟩
  show PairReduces [((true, .address (2, [])), (true, .address (0, []))),
    ((false, .address (2, [])), (false, .address (3, []))),
    ((true, .address (1, [])), (true, .address (3, [])))]
    [((true, .address (0, [])), (true, .address (1, [])))]
  refine .step (.contract (w := (true, .address (0, []))) (x := (true, .address (2, [])))
    (z := (false, .address (3, []))) (.refl _) (.inr rfl) (.inl rfl)) ?_
  exact .step (.contract (w := (true, .address (0, []))) (x := (false, .address (3, [])))
    (z := (true, .address (1, []))) (.refl _) (.inl rfl) (.inr rfl)) (.refl _)

/-- **The cut of two axioms has the interpretation of the axiom**, at every apart placement and up
to presentation. -/
theorem cutAxioms_interp_equivalent (i : Nat) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = [.negAtom i, .atom i]) (hap : PlacedApart Θ) :
    ((cutAxioms i).interp hMGU Θ).PresentationEquivalent ((axiomExch i).interp hMGU Θ) :=
  ((cutAxioms i).interp_equivalent_iff hMGU (axiomExch i) (cutAxioms_cutFreeForm i)
    (d₀' := .exch [] (.ax i)) ⟨.ax i, rfl, rfl⟩ hΘ hap).mpr (.refl _)

/-- **The tensor of two axioms**: `⊢ Xᵢ ⊗ Xᵢ, Xᵢ^⊥, Xᵢ^⊥`. -/
def tensorOfAxioms (i : Nat) :
    CutDerivation [.tensor (.atom i) (.atom i), .negAtom i, .negAtom i] :=
  .tensor (Γ := [.negAtom i]) (Δ := [.negAtom i]) (.ax i) (.ax i)

/-- **The same, with its two last formulas exchanged.** -/
def tensorOfAxiomsExch (i : Nat) :
    CutDerivation [.tensor (.atom i) (.atom i), .negAtom i, .negAtom i] :=
  .exch [.tensor (.atom i) (.atom i)] (tensorOfAxioms i)

/-- **The two have different interpretations**, at every apart placement, even up to the sites of
plain rays: their linkings differ. -/
theorem tensorOfAxioms_interp_not_same (i : Nat) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = [.tensor (.atom i) (.atom i), .negAtom i, .negAtom i])
    (hap : PlacedApart Θ) :
    ¬ PlainSiteEquivalent ((tensorOfAxioms i).interp hMGU Θ)
      ((tensorOfAxiomsExch i).interp hMGU Θ) := fun h => by
  have e := ((tensorOfAxioms i).interp_same_iff hMGU (tensorOfAxiomsExch i)
    (d₀ := .tensor (Γ := [.negAtom i]) (Δ := [.negAtom i]) (.ax i) (.ax i))
    (d₀' := .exch [.tensor (.atom i) (.atom i)]
      (.tensor (Γ := [.negAtom i]) (Δ := [.negAtom i]) (.ax i) (.ax i)))
    ⟨.ax i, .ax i, rfl, rfl, rfl⟩ ⟨_, ⟨.ax i, .ax i, rfl, rfl, rfl⟩, rfl⟩ hΘ hap).mp h
  have hmem : (((0, [.left]), (1, [])) : SequentVertex × SequentVertex) ∈
      ([((0, [.left]), (2, [])), ((0, [.right]), (1, []))] : Links) :=
    e.mem_iff.mp List.mem_cons_self
  exact absurd hmem (by decide)

end Equality

end TranscendentalSyntax.MLL.LocalisedStellar
