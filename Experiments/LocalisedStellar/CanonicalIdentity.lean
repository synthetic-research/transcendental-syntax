import Experiments.LocalisedStellar.SemicategoryLaws

/-!
# The localised stellar model: the canonical identity

The canonical identity of a formula, in the localised stellar model ((V0) in #58, C3): the
polarised vehicle of the η-expanded axiom, at any two apart addresses. It is a member of `⊢ C, C^⊥`,
it moves with a relocation, and it presents the wiring of the cut. Like the rest of the model, this
is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays
the established reconstruction in the main library.

**What it defines and proves.**
- *The canonical identity* (`wires`, `etaWires`). With `C` at `v` and `C^⊥` at `v'`, one wire for
  each leaf, from the leaf of `Xᵢ` to that of `Xᵢ^⊥` (`wires`): the axiom links of the η-expanded
  derivation of `⊢ C, C^⊥` (`links_etaExpansion`). `etaWires C v v'` is their polarised vehicle,
  one star `[+u(X), −u'(X)]` for each wire, and at the roots it is the derivation's vehicle
  (`oneVehicle_etaExpansion`). The canonical identity of `B`, a morphism `B → B` with `B^⊥` at `b'`
  and `B` at `c`, is `etaWires B.dual b' c`.
- *Membership.* It is a member of `⊢ C, C^⊥` at any two apart addresses (`placed_etaWires`), so the
  canonical identity of `B` is a morphism `B → B` (`canonicalIdentity_isMorphism`).
- *Relocation and duality*, both equalities of constellations. A relocation that moves the two
  subtrees moves the canonical identity (`relocate_etaWires`; for placements, (U3),
  `relocate_identity`). The canonical identity of `A`, with `A^⊥` at `x` and `A` at `y`, is that of
  `A^⊥`, with `A^⊥^⊥` at `y` and `A^⊥` at `x` (`etaWires_dual`, from `wires_dual`).
- *Its other presentations.* The wired cut (`LocalisedStellar.WiredCut`) cuts through
  `wiring B b' c`, the wires of the cut of `B`, which are those of the canonical identity, each in
  one order or the other. So the two present one constellation: the same stars in the same order,
  each up to the order of its two rays.
  ```lean
  theorem canonicalIdentity_equivalent_wiring (B : Formula) (b' c : SequentVertex) :
      (etaWires B.dual b' c).PresentationEquivalent (wiring B b' c)
  ```
  They are not equal: at a leaf `π` of `B` with the literal `Xᵢ` the wiring's star is
  `[−b'·π(X), +c·π(X)]` and the canonical identity's `[+c·π(X), −b'·π(X)]`. Hence the wiring of
  `B^⊥` is that of `B` read from the other end only up to presentation (`wiring_dual_equivalent`),
  where the canonical identity's duality is an equality. The axiom's vehicle in the cut of
  `naive_cut_fails` (`LocalisedStellar.Cut`) is the canonical identity of `Xᵢ^⊥`, by definition
  (`axiomVehicle_eq_etaWires`).

**One canonical identity.** There is one: `etaWires`. The identity theorems here and in
`LocalisedStellar.Admissibility` are stated with it (`canonicalIdentity_isMorphism`,
`relocate_identity`, `etaWires_dual`, `canonicalIdentity_isAdmissible`,
`etaWires_isAdmissibleArrow`). Two earlier results take another presentation of it as the identity.
The failure of the identity law for morphisms (`identity_law_fails_morphism`,
`LocalisedStellar.IdentityFailures`) takes `wiring B b' c`, the wiring inside the wired cut, which
presents the canonical identity of `B` (`canonicalIdentity_equivalent_wiring`); the wired cut
respects presentations (`wiredCut_congr_equivalent`, `LocalisedStellar.CutArrows`), so a composite
with either is the same up to presentation. The failure for a one-formula member
(`frozen_identity_fails`) takes the axiom's vehicle, which is the canonical identity of `Xᵢ^⊥` by
definition (`axiomVehicle_eq_etaWires`).

**The proof** (#58 issuecomment-7130001595, its W0). At the roots the canonical identity is the
vehicle of the η-expanded derivation, a member by the model's soundness (`oneVehicle_mem_sequent`),
and a relocation moves the roots onto any two apart addresses (`exists_movesBelow_pair`,
`MovesPlacement.placed_iff`), with the wires (`wires_relocate`). The wires of the cut are those of
the η-expansion, each in one order or the other (`reoriented_links_etaExpansion`,
`LocalisedStellar.CutWirings`), so the two lists present one constellation (`ofPairs_reoriented`).
For the wiring of the dual, that equivalence is used twice, through `etaWires_dual`.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 2 [H4]: site rays.
- Items 6–8 [H1, H2]: the interpretation of formulas, relocated.
- Item 9: the interpretation of placements, which does not see presentations.
- Item 10: the polarised vehicle of a derivation, and the model's soundness for it, with its
  hypotheses H1–H4.
The other items are used only through soundness. No most general unifiers (`hMGU`) are used.

**Changes from the research proofs.** `wires`, `etaWires` and their lemmas are the probes'. The
probe proves membership by images of placements under a map of their addresses (its `image_placed`,
`image_placedTests` and `imageSites_placedSites`); here `MovesPlacement` does
(`LocalisedStellar.PlacementRelocation`), and the probe's `placed_etaWires_root` is a step of
`placed_etaWires`. `canonicalIdentity_equivalent_wiring` and `wiring_dual_equivalent` have the
probe's statements. The probe proves them leaf by leaf, by the sign of the literal at each route
(its `litNeg`, `wirePairAt`, `cutWirePairs_eq_map` and `ofPairs_map_equivalent`, not ported); here
they come from `reoriented_links_etaExpansion` and `etaWires_dual`. `relocate_identity` takes
`MovesPlacement` for the probe's `Moves`. `axiomVehicle_eq_etaWires` is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The canonical identity is not an identity for all morphisms
(`identity_law_fails_morphism`, `LocalisedStellar.IdentityFailures`), and no identity law is stated
here: the laws that it satisfies, exactly at the admissible entries, are in
`LocalisedStellar.UnitLaws`. Its coverage and its admissibility are in
`LocalisedStellar.ExternalCoverage` and `LocalisedStellar.Admissibility`. Statements of the research
probes `Probe/CutWiringMembership.lean` (the wires), `Probe/NoIdentity.lean`
(`canonicalIdentity_isMorphism`), `Probe/IdentityAdmissible.lean` (the wiring),
`Probe/PolycategoryArrows.lean` (`wires_dual`, `etaWires_dual` and `relocate_identity`) and
`Probe/MultiplicativeTensor.lean` (`placedApart_pair`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The wires of the η-expansion -/

section Wires

/-- **The wires of `C` at `v` and `C^⊥` at `v'`**: one link for each leaf, from the leaf of `Xᵢ` to
that of `Xᵢ^⊥`: from `v` to `v'` at an atom of `C`, from `v'` to `v` at a negated atom. -/
def wires : Formula → SequentVertex → SequentVertex → Links
  | .atom _, v, v' => [(v, v')]
  | .negAtom _, v, v' => [(v', v)]
  | .tensor a b, v, v' =>
      wires a (child v .left) (child v' .left) ++ wires b (child v .right) (child v' .right)
  | .par a b, v, v' =>
      wires a (child v .left) (child v' .left) ++ wires b (child v .right) (child v' .right)

/-- **They are the axiom links of the η-expanded derivation** of `⊢ C, C^⊥`, with `C` at `v` and
`C^⊥` at `v'`. -/
theorem links_etaExpansion : ∀ (C : Formula) (v v' : SequentVertex),
    (Derivation.etaExpansion C).links [(C, v), (C.dual, v')] = wires C v v'
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor a b, v, v' => by
      show (Derivation.etaExpansion a).links [(a, child v .left), (a.dual, child v' .left)] ++
        (Derivation.etaExpansion b).links [(b, child v .right), (b.dual, child v' .right)] = _
      rw [links_etaExpansion a, links_etaExpansion b]
      rfl
  | .par a b, v, v' => by
      show (Derivation.etaExpansion a).links [(a, child v .left), (a.dual, child v' .left)] ++
        (Derivation.etaExpansion b).links [(b, child v .right), (b.dual, child v' .right)] = _
      rw [links_etaExpansion a, links_etaExpansion b]
      rfl

/-- **The canonical identity's constellation**: the polarised vehicle of the wires of `C` at `v` and
`C^⊥` at `v'`, one star `[+u(X), −u'(X)]` for each wire, the leaf of `Xᵢ` first. The canonical
identity of `B`, with `B^⊥` at `b'` and `B` at `c`, is `etaWires B.dual b' c`. -/
noncomputable def etaWires (C : Formula) (v v' : SequentVertex) : RawConstellation signature :=
  oneLinkingVehicle (wires C v v')

theorem etaWires_eq_ofPairs (C : Formula) (v v' : SequentVertex) :
    etaWires C v v' = ofPairs ((wires C v v').map oneLinkPair) :=
  oneLinkingVehicle_eq_ofPairs _

/-- **At the roots it is the polarised vehicle of the η-expanded derivation.** -/
theorem oneVehicle_etaExpansion (C : Formula) :
    (Derivation.etaExpansion C).oneVehicle = etaWires C (0, []) (1, []) := by
  unfold Derivation.oneVehicle Derivation.linking etaWires
  rw [show rootPlacement [C, C.dual] 0 = [(C, (0, [])), (C.dual, (1, []))] from rfl,
    links_etaExpansion]

/-- **The wires of `C^⊥` are those of `C`, with the two ends exchanged**: the same links, each from
the leaf of `Xᵢ`. -/
theorem wires_dual : ∀ (A : Formula) (x y : SequentVertex), wires A.dual x y = wires A y x
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor C D, x, y => by
      show wires C.dual (child x .left) (child y .left) ++
        wires D.dual (child x .right) (child y .right) = _
      rw [wires_dual C, wires_dual D]
      rfl
  | .par C D, x, y => by
      show wires C.dual (child x .left) (child y .left) ++
        wires D.dual (child x .right) (child y .right) = _
      rw [wires_dual C, wires_dual D]
      rfl

/-- **`id_{x,y} = id_{y,x}`, with the dual colour**: the canonical identity of `A`, with `A^⊥` at
`x` and `A` at `y`, is the canonical identity of `A^⊥`, with `A^⊥^⊥` at `y` and `A^⊥` at `x`. An
equality of constellations. -/
theorem etaWires_dual (A : Formula) (x y : SequentVertex) :
    etaWires A.dual x y = etaWires A.dual.dual y x := by
  rw [Formula.dual_dual, etaWires_eq_ofPairs, etaWires_eq_ofPairs, wires_dual]

end Wires

/-! ## Relocation -/

section Relocate

variable {ρ : SiteRelocation}

/-- **The wires, relocated**, when the two subtrees are moved. -/
theorem wires_relocate : ∀ (C : Formula) {v v' w w' : SequentVertex}, ρ.MovesBelow v w →
    ρ.MovesBelow v' w' →
    (wires C v v').map (fun e => (ρ.map (.address e.1), ρ.map (.address e.2))) =
      (wires C w w').map (fun e => (StableSite.address e.1, StableSite.address e.2))
  | .atom _, _, _, _, _, h, h' => by
      show [(ρ.map _, ρ.map _)] = [(StableSite.address _, StableSite.address _)]
      rw [h.root, h'.root]
  | .negAtom _, _, _, _, _, h, h' => by
      show [(ρ.map _, ρ.map _)] = [(StableSite.address _, StableSite.address _)]
      rw [h.root, h'.root]
  | .tensor a b, _, _, _, _, h, h' => by
      simp only [wires, List.map_append]
      rw [wires_relocate a (h.child .left) (h'.child .left),
        wires_relocate b (h.child .right) (h'.child .right)]
  | .par a b, _, _, _, _, h, h' => by
      simp only [wires, List.map_append]
      rw [wires_relocate a (h.child .left) (h'.child .left),
        wires_relocate b (h.child .right) (h'.child .right)]

/-- **The canonical identity, relocated**, when the two subtrees are moved: an equality of
constellations. -/
theorem relocate_etaWires (C : Formula) {v v' w w' : SequentVertex} (h : ρ.MovesBelow v w)
    (h' : ρ.MovesBelow v' w') : ρ.relocate (etaWires C v v') = etaWires C w w' := by
  rw [etaWires_eq_ofPairs, etaWires_eq_ofPairs, relocate_ofPairs, List.map_map]
  have hw := congrArg (List.map fun s : StableSite × StableSite => ((true, s.1), (false, s.2)))
    (wires_relocate C h h')
  rw [List.map_map, List.map_map] at hw
  exact congrArg ofPairs hw

/-- **(U3)**: a relocation that moves the two ends moves the canonical identity, on the nose. -/
theorem relocate_identity {A : Formula} {x y x₁ y₁ : SequentVertex} {ρ : SiteRelocation}
    (h : MovesPlacement ρ [(A.dual, x), (A, y)] [(A.dual, x₁), (A, y₁)]) :
    ρ.relocate (etaWires A.dual x y) = etaWires A.dual x₁ y₁ := by
  cases h with
  | cons _ hx t =>
    cases t with
    | cons _ hy _ => exact relocate_etaWires A.dual hx hy

end Relocate

/-! ## Membership -/

section Membership

/-- **Two formulas at apart addresses are an apart placement.** -/
theorem placedApart_pair {s t : SequentVertex} {X Y : Formula} (h : Apart (Below s) (Below t)) :
    PlacedApart [(X, s), (Y, t)] :=
  List.pairwise_cons.mpr ⟨fun d hd => by
    rw [List.mem_singleton.mp hd]
    exact h, List.pairwise_singleton _ _⟩

/-- **The canonical identity is a member of `⊢ C, C^⊥`** at any two apart addresses: at the roots
it is the vehicle of the η-expanded derivation, a member by soundness, and a relocation moves the
roots to the two addresses. -/
theorem placed_etaWires (C : Formula) {v v' : SequentVertex} (hap : Apart (Below v) (Below v')) :
    placed [(C, v), (C.dual, v')] (etaWires C v v') := by
  have hroot : placed [(C, (0, [])), (C.dual, (1, []))] (etaWires C (0, []) (1, [])) := by
    rw [← oneVehicle_etaExpansion]
    exact oneVehicle_mem_sequent _ (Derivation.etaExpansion_mixFree C)
  obtain ⟨ρ, h, h'⟩ := exists_movesBelow_pair hap
  have hm := (MovesPlacement.cons C h (.cons C.dual h' .nil)).placed_iff.mpr hroot
  rwa [relocate_etaWires C h h'] at hm

/-- **The canonical identity of `B` is a morphism `B → B`** at any two apart addresses. -/
theorem canonicalIdentity_isMorphism (B : Formula) {b' c : SequentVertex}
    (hap : Apart (Below b') (Below c)) : IsMorphism B B b' c (etaWires B.dual b' c) where
  apart := placedApart_pair hap
  mem := by
    have h := placed_etaWires B.dual hap
    rwa [Formula.dual_dual] at h

end Membership

/-! ## Its other presentations: the wiring, and the axiom's vehicle -/

section Wiring

/-- **The canonical identity of `B` presents the wiring of `B`**, at the same addresses: the same
stars in the same order, each up to the order of its two rays. -/
theorem canonicalIdentity_equivalent_wiring (B : Formula) (b' c : SequentVertex) :
    (etaWires B.dual b' c).PresentationEquivalent (wiring B b' c) := by
  have h := ofPairs_reoriented (reoriented_links_etaExpansion B.dual b' c)
  rw [links_etaExpansion, ← etaWires_eq_ofPairs, Formula.dual_dual] at h
  exact h

/-- **The wiring of the dual** is the wiring, read from the other end, up to presentation. -/
theorem wiring_dual_equivalent (A : Formula) (w w' : SequentVertex) :
    (wiring A.dual w' w).PresentationEquivalent (wiring A w w') := by
  obtain ⟨e₁⟩ := canonicalIdentity_equivalent_wiring A.dual w' w
  obtain ⟨e₂⟩ := canonicalIdentity_equivalent_wiring A w w'
  rw [← etaWires_dual] at e₁
  exact ⟨e₁.symm.trans e₂⟩

/-- **The axiom's vehicle in the cut of `naive_cut_fails` is the canonical identity of `Xᵢ^⊥`**,
with `Xᵢ` at `(2, [])` and `Xᵢ^⊥` at `(0, [])`: an equality of constellations, by definition. -/
theorem axiomVehicle_eq_etaWires (i : Nat) :
    oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      etaWires (.atom i) (2, []) (0, []) :=
  rfl

end Wiring

end TranscendentalSyntax.MLL.LocalisedStellar
