import TranscendentalSyntax.DerivationConnectedness
import TranscendentalSyntax.LocatedOneClassConnectives

/-!
# Soundness for MIX-free derivations in a one-class located semantics

The next step of #58's C3 programme after #345 (candidate (b) of the MLL-laws study): a located MLL
semantics `⟦⊢ Γ⟧¹` for #342's relative one-class orthogonality `O¹_L` (`OneAt`), which is not a
pole (#334), and soundness for MIX-free derivations in it. It is an analogue of ES2022 Thm 6.12's
soundness for MLL (rendered page 56), counting classes, up to presentation: not the printed
Def 6.13 (`⟪⊢ Γ⟫¹ = Tests(⊢ Γ)^{⊥¹}`, with no basis and no connectives), nor the printed Thms 6.12
or 6.14. Each item is a reconstruction (#58's evidence label 6), on the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, at the stable sites (`stableLocations`,
`selectStable`), in #292's linear base (`linearBase`). It has no cut, no units and no flip. The
located semantics `⟦⊢ Γ⟧` (#302, #321) is unchanged and stays MLL+MIX.

**The interpretation** (`OneClassBasis`, `OneClassBasis.interp`, `OneClassBasis.placed`,
`OneClassBasis.sequent`), parallel to #302's `LocatedBasis.interp` and #321's placements:
- a one-class basis gives a one-class behaviour `Ω i w` at each address site; #302's adapter is not
  asked;
- `⟦Xᵢ⟧¹_w = Ω i w`, `⟦Xᵢ^⊥⟧¹_w` its `O¹`-negation, and #345's `tensorOneAt` and `parOneAt` of the
  premises at `w·l`, `w·r`, at the leaf sites (`formulaSites`);
- a placement `Θ` (formulas at pairwise apart addresses, #321) is interpreted as the `n`-ary par:
  the `O¹`-negation, at its sites, of the pre-tensor of its formulas' tests
  (`OneClassBasis.placedTests`). With nonempty tests on the tail this is the right-nested `parOneAt`
  (`OneClassBasis.placed_cons`, `OneClassBasis.placed_singleton`), as `⟦⊢ Γ⟧` is #299's par;
- `⟦⊢ Γ⟧¹` is `Γ` at its roots.

**The vehicle is polarised** (`oneLinkStar`, `Derivation.oneVehicle`): one star
`[+s_u(X), −s_v(X)]` for each axiom link, positive at the leaf of `Xᵢ` and negative at the leaf of
`Xᵢ^⊥`. #321's vehicle has `[+s_u(X), +s_v(X)]`, and that cannot work here, by hand: with
`⟦Xᵢ^⊥⟧¹ = ¬⟦Xᵢ⟧¹`, a nonempty test at `u` must meet the link's `+s_u(X)` through exactly one
`−s_u(X)` and no `+s_u(X)` (one class, at most one partner), and likewise a nonempty member of
`⟦Xᵢ⟧¹_v`. If every address is both an `Xᵢ` end and an `Xᵢ^⊥` end, nonempty members and nonempty
tests of `⟦Xᵢ⟧¹_w` then have no link between them, so one of the two sets is `{∅}`, and neither
choice passes the link. Under `O_L` this is harmless, since MIX-closure accepts unlinked unions.

**Soundness** (`OneClassBasis.links_mem`, `OneClassBasis.vehicle_mem`): over a one-class basis
that realises the axioms at every pair of distinct addresses (`OneClassBasis.AxiomRealised`,
stronger than #321's root condition with an adapter), the polarised vehicle of every MIX-free
derivation (#329's `Derivation.MixFree`) whose active formulas satisfy (N)
(`Derivation.ActiveProper`: `⟦A⟧¹` and `¬⟦A⟧¹` nonempty at every address for the premises' active
formulas of each ⅋ and ⊗ rule) lies in `⟦⊢ Γ⟧¹`. By induction on the derivation, as #321:
- **ax**: the hypothesis, at the two placed addresses;
- **⅋**: rebracketing, an equality of interpretations (`OneClassBasis.placed_par`): by #345's
  duality the tests of `A ⅋ B` are `¬⟦A⟧¹ ⊗ ¬⟦B⟧¹`, whose closure #345's pole-free between lemma
  removes, with #342's `biorthogonalIn_extend_oneAt`;
- **⊗** (`OneClassBasis.placed_tensor`): a test is `t ⊎ g₁ ⊎ g₂`; `V₁ ⊎ g₁` meets the tests of
  `⟦A⟧¹`, `V₂ ⊎ g₂` those of `⟦B⟧¹`, and `t` every `a ⊎ b`. Crossing a behaviour's sites twice
  (`oneAt_cross`, the one-class companion of #305's `linear_cross`) joins them. It rests on a located
  form of #342's elimination that keeps the test's own sites (`eliminatesToOneWithin_of_universeAt`)
  and on #345's sub-union closure (`oneAt_down`) with (N), in place of `O_L`'s empty test. #305's
  four-operand law is not used;
- **exchange**: the interpretation of a placement does not depend on its order
  (`OneClassBasis.placed_perm`), as #321's `placed_perm`; no relocation is needed;
- **MIX** is excluded, and fails: `OneClassBasis.not_placed_append`, the placement form of #345's
  `pretensor_not_parOneAt`.

**Not claimed.**
- Soundness for #321's own vehicle `Derivation.vehicle`: see above.
- (N) for compound formulas from (N) on atoms: `⟦A ⊗ B⟧¹` holds the pre-tensor, but nonemptiness of
  `⟦A ⅋ B⟧¹` is not derived, and it fails in general (#354's
  `LocatedOneClassPropernessExamples.unitBasis_par_not_proper`). Here it is asked of the active
  formulas; #354's `LocatedOneClassProperness` removes the hypothesis
  (`OneClassBasis.vehicle_mem'`). Over a basis with atomic tests (`OneClassBasis.AtomicTests`),
  `atomBasis` among them, every formula is proper: `LocatedOneClassCompleteness`'s
  `OneClassBasis.proper_of_atomicTests`.
- The completeness half is not proved in this module: #337's switching tests have `−s_w(X)` at
  every leaf, while a test of `⟦Xᵢ^⊥⟧¹` is a member of `⟦Xᵢ⟧¹`, so they are not tests of `⟦⊢ Γ⟧¹`
  as they stand.
  `LocatedOneClassTests` flips them at the negative leaves (`polarisedTest`, `StrictOneP`), and
  `LocatedOneClassCompleteness` proves `⟦⊢ Γ⟧¹ ⊆ StrictOneP Γ` and completeness for linkings
  joining dual atoms, under `OneClassBasis.AtomicTests`. Equality with `StrictOneP` fails at a lone
  atom.
- Cut, the units, the polarity flip, ES2022 Lemma 5.2, Def 6.13 and Thms 6.12 and 6.14 as printed,
  the reading on sets of entries, and thesis Def 37.28 with roots.
- Invariance of `oneVehicle` under #323's `LinkEquiv`: reversing a pair changes `[+s_u, −s_v]` into
  `[+s_v, −s_u]`. The proof uses the typed orientation of `d.links` (positive atom first), so
  `LinkEquiv`-based results do not transfer to `oneVehicle` by analogy. `LocatedOneClassOrientation`
  is the bridge: an orientation fixed by the atomic labels (`orient`), invariant under `LinkEquiv`
  for typed linkings, a signed-linking equivalence (`SignedLinkEquiv`) that the polarised vehicle
  determines, and the transfer of #333's and #348's results through them; #347's composition is
  not transferred.
- Discrimination of atoms by the calibration's basis: `atomBasis` ignores the atom index, so
  `⟦Xᵢ⟧¹_w = ⟦Xⱼ⟧¹_w` there. It witnesses soundness and MIX rejection, not label fidelity or ES2022
  Def 6.1's disjointness of distinct indices.
- The impossibility for #321's two-positive-ray vehicle (above) is argued by hand, not proved in
  Lean; the soundness theorem does not depend on it.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-- Split a hypothesis `h`, a union of site sets, and close the goal from each part. -/
local syntax "sites_aux" : tactic

set_option hygiene false in
local macro_rules
  | `(tactic| sites_aux) =>
    `(tactic| first | (simp only [sitesUnion, h, true_or, or_true]; done) |
      (rcases h with h | h <;> sites_aux))

/-- Close a goal `∀ ℓ, L ℓ → L' ℓ` between unions of site sets by propositional logic. -/
local syntax "sites" : tactic

set_option hygiene false in
local macro_rules
  | `(tactic| sites) =>
    `(tactic| (intro ℓ h; (try simp only [formulaSites] at h); (try simp only [sitesUnion] at h); sites_aux))

/-! ## Rearranging a one-class pair -/

section Rearranging

variable {L L' : StableSite → Prop} {X Y X' Y' : RawConstellation signature}

/-- **`O¹_L` sees the union only, up to presentation.** -/
theorem oneAt_of_equiv (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y'))
    (h : OneAt L X Y) : OneAt L X' Y' :=
  ⟨linearAt_of_presentationEquiv e h.1, RawConstellation.SingleClass.of_presentationEquiv e h.2⟩

/-- **`O¹_L` at another set of sites at which the union is located.** -/
theorem oneAt_relocate (h : OneAt L X Y)
    (hl : stableLocations.LocatedAt L' selectStable (X.disjointUnion Y)) : OneAt L' X Y :=
  ⟨⟨h.1.1, hl⟩, h.2⟩

/-- **`O¹_L` grows with `L`.** -/
theorem oneAt_mono (hL : ∀ ℓ, L ℓ → L' ℓ) (h : OneAt L X Y) : OneAt L' X Y :=
  oneAt_relocate h (Locations.LocatedAt.mono hL h.1.2)

end Rearranging

/-- `a ⊎ (b ⊎ c)` presents `b ⊎ (a ⊎ c)`. -/
noncomputable def unionLeftComm (a b c : RawConstellation signature) :
    (a.disjointUnion (b.disjointUnion c)).PresentationEquiv (b.disjointUnion (a.disjointUnion c)) :=
  (RawConstellation.disjointUnion_assoc a b c).symm.trans
    (((RawConstellation.disjointUnion_comm a b).disjointUnion
      (RawConstellation.PresentationEquiv.refl c)).trans
      (RawConstellation.disjointUnion_assoc b a c))

/-- `a ⊎ (b ⊎ c)` presents `(a ⊎ c) ⊎ b`. -/
noncomputable def unionMoveOut (a b c : RawConstellation signature) :
    (a.disjointUnion (b.disjointUnion c)).PresentationEquiv ((a.disjointUnion c).disjointUnion b) :=
  ((RawConstellation.PresentationEquiv.refl a).disjointUnion
    (RawConstellation.disjointUnion_comm b c)).trans
    (RawConstellation.disjointUnion_assoc a c b).symm

/-! ## Eliminating foreign sites for `O¹`, keeping the test's own sites -/

section OneEliminationWithin

variable {M L L' : StableSite → Prop}

/-- **Erasing the rays outside `M` keeps a test located at `L'`**: a selected ray left is a ray of
the test. -/
theorem locatedAt_eraseForeign_of {τ : RawConstellation signature}
    (hτ : stableLocations.LocatedAt L' selectStable τ) :
    stableLocations.LocatedAt L' selectStable (τ.mapRays (eraseForeign M)) := by
  intro i r hr
  have h := r.rayRef_eq
  rw [RawConstellation.rayRef_mapRays] at h
  cases hv : τ.rayRef i r.index.val with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    have ev : eraseForeign M v = r.value := Option.some.inj h
    rcases eraseForeign_cases (M := M) v with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · rw [← ev, h₁] at hr ⊢
      obtain ⟨r₀, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
      exact hτ r₀ hr
    · rw [← ev, h₁] at hr
      exact absurd hr (not_selected_var 0)

/-- **The located one-class elimination**, for a test `τ` at `L` located at `L'` too: a member of
`𝒰_M`, located at `L'` as well, that every member of `𝒰_M` meets under `O¹_M` as it meets `τ`
under `O¹_L`. -/
def EliminatesToOneWithin (M L L' : StableSite → Prop) (τ : RawConstellation signature) : Prop :=
  ∃ σ', stableLocations.UniverseAt selectStable linearBase M σ' ∧
    stableLocations.LocatedAt L' selectStable σ' ∧
    ∀ Φ, stableLocations.UniverseAt selectStable linearBase M Φ →
      (OneAt L Φ τ ↔ OneAt M Φ σ')

/-- **One step**, #342's `eliminateOne_step` with the location at `L'` carried along: merging a
link and erasing rays add no ray at a new site. -/
private theorem eliminateOneWithin_step (hML : ∀ ℓ, M ℓ → L ℓ) (τ : RawConstellation signature)
    (N : Nat) (hN : τ.SupportBelow N)
    (hτ : stableLocations.UniverseAt selectStable linearBase L τ)
    (hτ' : stableLocations.LocatedAt L' selectStable τ)
    (ih : ∀ τ', τ'.SupportBelow N → τ'.occCount N < τ.occCount N →
      stableLocations.UniverseAt selectStable linearBase L τ' →
      stableLocations.LocatedAt L' selectStable τ' → EliminatesToOneWithin M L L' τ') :
    EliminatesToOneWithin M L L' τ := by
  have hl : stableLocations.LocatedAt L selectStable τ := hτ.2
  have hone := (RawConstellation.atMostOnePartner_iff_refs (R := τ) (S := selectStable)).mp
    hτ.1.2.1
  by_cases hF : ∃ (a b : Nat × Nat) (v w : Term signature) (ℓ : StableSite),
      τ.rayRef a.1 a.2 = some v ∧ τ.rayRef b.1 b.2 = some w ∧ Dual selectStable v w ∧
      ¬ M ℓ ∧ stableLocations.At ℓ v
  · obtain ⟨⟨i₁, p⟩, ⟨i₂, q⟩, v, w, ℓ, hv, hw, hd, hℓ, hat⟩ := hF
    have onlyL : ∀ (c : Nat × Nat) (w' : Term signature), τ.rayRef c.1 c.2 = some w' →
        Dual selectStable v w' → c = (i₂, q) :=
      fun c w' hc hd' => (hone (i₁, p) (i₂, q) c v w w' hv hw hc hd hd').symm
    have onlyR : ∀ (c : Nat × Nat) (v' : Term signature), τ.rayRef c.1 c.2 = some v' →
        Dual selectStable w v' → c = (i₁, p) :=
      fun c v' hc hd' => (hone (i₂, q) (i₁, p) c w v v' hw hv hc hd.symm hd').symm
    have hne : i₁ ≠ i₂ := by
      intro e
      subst e
      obtain ⟨d, hd₁, hd₂⟩ := DependencyDart.exists_of_linked (S := selectStable) hv hw hd
      exact Locations.LinearAt.dependencyAcyclic hτ d d (.single d)
        (show d.headRef.1 = d.tailRef.1 by rw [hd₁, hd₂])
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hv)
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hw)
    have H : MergeSetup selectStable (.var 0) τ i₁ i₂ p q s₁ s₂ v w :=
      ⟨hs₁, hs₂, hne, hv, hw, hd, not_selected_var 0, onlyL, onlyR⟩
    obtain ⟨σ', hσ', hσL', hiff⟩ := ih _ (H.supportBelow hN)
      (RawConstellation.occCount_replaceTwo_lt hN (by rw [hs₁]; rfl) (by rw [hs₂]; rfl))
      ⟨(H.linearConstellations_iff hl).mp hτ.1, H.locatedAt hl⟩ (H.locatedAt hτ')
    exact ⟨σ', hσ', hσL', fun Φ hΦ => (H.oneAt_iff hML hl hΦ.2 hℓ hat).trans (hiff Φ hΦ)⟩
  · have hfτ : ∀ (a : Nat × Nat) (v : Term signature), τ.rayRef a.1 a.2 = some v →
        eraseForeign M v = v ∨ (¬ HasSelectedColour selectStable (eraseForeign M v) ∧
          ∀ (b : Nat × Nat) (w : Term signature), τ.rayRef b.1 b.2 = some w →
            ¬ Dual selectStable v w) := by
      intro a v hv
      rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
      · exact .inl h.1
      · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
        exact hF ⟨a, b, v, w, ℓ, hv, hw, hd, hℓ, hat⟩
    have hray : ∀ a : Nat × Nat, (τ.mapRays (eraseForeign M)).rayRef a.1 a.2 =
        (τ.rayRef a.1 a.2).map (eraseForeign M) := fun a =>
      RawConstellation.rayRef_mapRays _ _ _ _
    have hocc : ∀ i, (τ i).isSome = ((τ.mapRays (eraseForeign M)) i).isSome := fun i => by
      simp [RawConstellation.mapRays]
    have hlocM : stableLocations.LocatedAt M selectStable (τ.mapRays (eraseForeign M)) :=
      locatedAt_eraseForeign hl
    have hσ : linearBase (τ.mapRays (eraseForeign M)) :=
      (linearConstellations_iff_of_linked hl hlocM hocc (linkedRefs_iff_of_erase hray hfτ)).mp hτ.1
    exact ⟨τ.mapRays (eraseForeign M), ⟨hσ, hlocM⟩, locatedAt_eraseForeign_of hτ',
      fun Φ hΦ => oneAt_eraseForeign_iff hML hl hΦ.2 hF⟩

/-- **Every test at `L` located at `L'` eliminates to one at `M ⊆ L` located at `L'`.** -/
theorem eliminatesToOneWithin (hML : ∀ ℓ, M ℓ → L ℓ) :
    ∀ (n : Nat) (τ : RawConstellation signature) (N : Nat), τ.SupportBelow N → τ.occCount N ≤ n →
      stableLocations.UniverseAt selectStable linearBase L τ →
      stableLocations.LocatedAt L' selectStable τ → EliminatesToOneWithin M L L' τ := by
  intro n
  induction n with
  | zero =>
      intro τ N hN hc hτ hτ'
      exact eliminateOneWithin_step hML τ N hN hτ hτ' fun _ _ hlt _ _ => absurd hlt (by omega)
  | succ n ih =>
      intro τ N hN hc hτ hτ'
      exact eliminateOneWithin_step hML τ N hN hτ hτ' fun τ' hN' hlt h₁ h₂ =>
        ih τ' N hN' (by omega) h₁ h₂

/-- **Located one-class elimination**: for `M ⊆ L`, a member `τ` of `𝒰_L` located at `L'` has a
member `σ` of `𝒰_M` located at `L'` that every member of `𝒰_M` meets under `O¹_M` as it meets
`τ` under `O¹_L`. The one-class companion of #305's `eliminatesWithin_of_universeAt`. -/
theorem eliminatesToOneWithin_of_universeAt (hML : ∀ ℓ, M ℓ → L ℓ)
    {τ : RawConstellation signature} (hτ : stableLocations.UniverseAt selectStable linearBase L τ)
    (hτ' : stableLocations.LocatedAt L' selectStable τ) : EliminatesToOneWithin M L L' τ := by
  obtain ⟨N, hN⟩ := hτ.1.1
  exact eliminatesToOneWithin hML _ τ N hN (Nat.le_refl _) hτ hτ'

end OneEliminationWithin

/-! ## Crossing a behaviour's sites, for `O¹` -/

section Crossing

variable {P Q R : StableSite → Prop} {B : PreBehaviour signature} {X w : RawConstellation signature}

/-- **Two constellations meeting at the sites of a pre-behaviour, for `O¹`**: `X`, at `P ∪ Q`, is
`O¹`-related to every test of `B` (at `Q`); `w`, at `Q ∪ R`, to every member of `B`; and `P`, `R`
are apart. Then `X` and `w` are `O¹`-related at `P ∪ Q ∪ R`. The located elimination turns `w`
into a test `σ` of `B` at `Q` that `X` meets as it meets `w`. The one-class companion of #305's
`linear_cross`. -/
theorem oneAt_cross (hPR : Apart P R)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase Q Φ)
    (hX : stableLocations.UniverseAt selectStable linearBase (sitesUnion P Q) X)
    (hXB : ∀ y, negOneAt Q B y → OneAt (sitesUnion P Q) X y)
    (hw : stableLocations.UniverseAt selectStable linearBase (sitesUnion Q R) w)
    (hwB : ∀ b, B b → OneAt (sitesUnion Q R) b w) :
    OneAt (sitesUnion (sitesUnion P Q) R) X w := by
  obtain ⟨σ, hσ, hσL, hiff⟩ := eliminatesToOneWithin_of_universeAt
    (M := sitesUnion P Q) (L := sitesUnion (sitesUnion P Q) R) (L' := sitesUnion Q R)
    (fun _ => Or.inl) (Locations.UniverseAt.mono (by sites) hw) hw.2
  have hσQ : stableLocations.LocatedAt Q selectStable σ := fun r hr => by
    obtain ⟨ℓ, h₁, a₁⟩ := hσ.2 r hr
    obtain ⟨ℓ', h₂, a₂⟩ := hσL r hr
    obtain rfl := at_unique hr a₁ a₂
    rcases h₁ with hP | hQ
    · rcases h₂ with hQ | hR
      · exact ⟨ℓ, hQ, a₁⟩
      · exact absurd hR (hPR ℓ hP)
    · exact ⟨ℓ, hQ, a₁⟩
  have hσB : negOneAt Q B σ :=
    ⟨⟨hσ.1, hσQ⟩, fun b hb => oneAt_relocate
      ((hiff b (Locations.UniverseAt.mono (fun _ => Or.inr) (hB b hb))).mp
        (oneAt_mono (by sites) (hwB b hb)))
      (Locations.LocatedAt.disjointUnion (hB b hb).2 hσQ)⟩
  exact (hiff X hX).mpr (hXB σ hσB)

end Crossing

/-! ## Closures through foreign sites -/

/-- **A constellation at `L` related to every generator at `M ⊆ L` is related to the whole
closure**: if `X ∈ 𝒰_L` is `O¹_L`-related to every member of `G ⊆ 𝒰_M`, it is `O¹_L`-related to
every member of `G`'s `O¹_M`-closure. #342's elimination turns `X` into a test of `G` at `M`. -/
theorem oneAt_biorthogonal_of_generators {M L : StableSite → Prop} (hML : ∀ ℓ, M ℓ → L ℓ)
    {G : PreBehaviour signature}
    (hG : ∀ g, G g → stableLocations.UniverseAt selectStable linearBase M g)
    {X : RawConstellation signature} (hX : stableLocations.UniverseAt selectStable linearBase L X)
    (h : ∀ g, G g → OneAt L g X) :
    ∀ y, negOneAt M (negOneAt M G) y → OneAt L y X := by
  obtain ⟨σ, hσ, -, hiff⟩ := sitesEliminable_oneAt hML hX
  have hσG : negOneAt M G σ := ⟨hσ, fun g hg => (hiff g (hG g hg)).mp (h g hg)⟩
  exact fun y hy => (hiff y hy.1).mpr (oneAt_symm (hy.2 σ hσG))

/-! ## A one-class located basis, and formulas -/

/-- **A located basis for `O¹`**: for each atom index `i` and sequent address `w`, a one-class
behaviour at `w`'s address site. #302's `LocatedBasis` with `O¹_L` in place of `O_L`; #302's
adapter (relocation) is not asked, and the axioms are asked at every pair of addresses instead
(`OneClassBasis.AxiomRealised`). -/
structure OneClassBasis where
  /-- `Ω i w`: the behaviour of the atom `Xᵢ` at the sequent address `w`. -/
  behaviour : Nat → SequentVertex → PreBehaviour signature
  /-- It is a one-class behaviour at `w`'s address site. -/
  isBehaviour : ∀ i w, IsOneBehaviourAt (addressSite w) (behaviour i w)

/-- **The leaf sites of a formula at an address**: the address sites of its atom leaves. -/
def formulaSites : Formula → SequentVertex → StableSite → Prop
  | .atom _, w => addressSite w
  | .negAtom _, w => addressSite w
  | .tensor a b, w => sitesUnion (formulaSites a (child w .left)) (formulaSites b (child w .right))
  | .par a b, w => sitesUnion (formulaSites a (child w .left)) (formulaSites b (child w .right))

/-- **They are below the address.** -/
theorem formulaSites_below : ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite},
    formulaSites C w ℓ → Below w ℓ
  | .atom _, w, _, h => h ▸ below_self w
  | .negAtom _, w, _, h => h ▸ below_self w
  | .tensor a b, _, _, h => h.elim (fun h => below_of_child (formulaSites_below a _ h))
      (fun h => below_of_child (formulaSites_below b _ h))
  | .par a b, _, _, h => h.elim (fun h => below_of_child (formulaSites_below a _ h))
      (fun h => below_of_child (formulaSites_below b _ h))

/-- **The premises of a connective have apart sites.** -/
theorem formulaSites_apart (a b : Formula) (w : SequentVertex) :
    Apart (formulaSites a (child w .left)) (formulaSites b (child w .right)) :=
  fun ℓ h₁ h₂ => apart_children w ℓ (formulaSites_below a _ h₁) (formulaSites_below b _ h₂)

namespace OneClassBasis

variable (Ω : OneClassBasis)

/-- **The one-class interpretation `⟦C⟧¹` at the address `w`**, #302's `LocatedBasis.interp` with
#345's one-class connectives: `Ω i w` for `Xᵢ`, its `O¹`-negation for `Xᵢ^⊥`, and `tensorOneAt`,
`parOneAt` of the premises at `w·l` and `w·r`. -/
def interp : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => Ω.behaviour i w
  | .negAtom i, w => negOneAt (addressSite w) (Ω.behaviour i w)
  | .tensor a b, w => tensorOneAt (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (interp a (child w .left)) (interp b (child w .right))
  | .par a b, w => parOneAt (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (interp a (child w .left)) (interp b (child w .right))

/-- **`⟦C⟧¹` is a one-class behaviour at its leaf sites.** -/
theorem isOneBehaviourAt_interp : ∀ (C : Formula) (w : SequentVertex),
    IsOneBehaviourAt (formulaSites C w) (Ω.interp C w)
  | .atom i, w => Ω.isBehaviour i w
  | .negAtom i, w => isOneBehaviourAt_negOneAt (Ω.isBehaviour i w).subset
  | .tensor _ _, _ => isOneBehaviourAt_tensorOneAt
  | .par _ _, _ => isOneBehaviourAt_parOneAt

theorem interp_subset (C : Formula) (w : SequentVertex) :
    ∀ Φ, Ω.interp C w Φ → stableLocations.UniverseAt selectStable linearBase (formulaSites C w) Φ :=
  (Ω.isOneBehaviourAt_interp C w).subset

/-- **The tests of `⟦C⟧¹`**: its `O¹`-negation at its leaf sites. -/
abbrev tests (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  negOneAt (formulaSites C w) (Ω.interp C w)

/-- **(N) for a formula**: at every address, `⟦C⟧¹` and its negation are nonempty. -/
def Proper (C : Formula) : Prop :=
  ∀ w, (∃ a, Ω.interp C w a) ∧ ∃ a', Ω.tests C w a'

end OneClassBasis

/-! ## Placements -/

/-- **The sites of a placement**: the leaf sites of its formulas at their addresses. -/
def placedSites (Θ : Placement) (ℓ : StableSite) : Prop := ∃ c ∈ Θ, formulaSites c.1 c.2 ℓ

theorem placedSites_cons (C : Formula) (w : SequentVertex) (Θ : Placement) :
    placedSites ((C, w) :: Θ) = sitesUnion (formulaSites C w) (placedSites Θ) :=
  funext fun _ => propext ⟨fun ⟨c, hc, h⟩ => (List.mem_cons.mp hc).elim
      (fun e => by subst e; exact .inl h) (fun hc => .inr ⟨c, hc, h⟩),
    fun h => h.elim (fun h => ⟨(C, w), List.mem_cons_self, h⟩)
      (fun ⟨c, hc, h⟩ => ⟨c, List.mem_cons_of_mem _ hc, h⟩)⟩

theorem placedSites_mono {Θ Θ' : Placement} (hs : ∀ c ∈ Θ, c ∈ Θ') :
    ∀ ℓ, placedSites Θ ℓ → placedSites Θ' ℓ :=
  fun _ ⟨c, hc, h⟩ => ⟨c, hs c hc, h⟩

/-- **Placements at pairwise apart addresses have apart sites.** -/
theorem placedSites_apart {Θ Θ' : Placement}
    (h : ∀ c ∈ Θ, ∀ d ∈ Θ', Apart (Below c.2) (Below d.2)) :
    Apart (placedSites Θ) (placedSites Θ') := fun ℓ ⟨c, hc, h₁⟩ ⟨d, hd, h₂⟩ =>
  h c hc d hd ℓ (formulaSites_below _ _ h₁) (formulaSites_below _ _ h₂)

theorem formulaSites_apart_placed {C : Formula} {w : SequentVertex} {Θ : Placement}
    (h : ∀ d ∈ Θ, Apart (Below w) (Below d.2)) : Apart (formulaSites C w) (placedSites Θ) :=
  fun ℓ h₁ ⟨d, hd, h₂⟩ => h d hd ℓ (formulaSites_below _ _ h₁) (formulaSites_below _ _ h₂)

namespace OneClassBasis

variable (Ω : OneClassBasis)

/-- **The tests of a placement**: the pre-tensor of the tests of its formulas, ending with `∅`. -/
def placedTests : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (Ω.tests C w).pretensor (placedTests Θ)

/-- **The one-class interpretation of a placement**: the `n`-ary par of its formulas, the
`O¹`-negation of the pre-tensor of their tests, at the placement's sites. It is the right-nested
`parOneAt` (`placed_cons`, `placed_singleton`) when the tests are nonempty. -/
def placed (Θ : Placement) : PreBehaviour signature :=
  negOneAt (placedSites Θ) (Ω.placedTests Θ)

/-- **The one-class interpretation `⟦⊢ Γ⟧¹` of a sequent**: its formulas at their roots
`(k, ε)`. -/
def sequent (Γ : List Formula) : PreBehaviour signature :=
  Ω.placed (rootPlacement Γ 0)

variable {Ω}

/-- **The tests of a placement lie in `𝒰` at its sites.** -/
theorem placedTests_subset : ∀ {Θ : Placement}, PlacedApart Θ →
    ∀ t, Ω.placedTests Θ t → stableLocations.UniverseAt selectStable linearBase (placedSites Θ) t
  | [], _, _, rfl => (Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
      _).hasEmptyTest.1
  | (C, w) :: Θ, h, _, ht => by
      rw [placedSites_cons]
      exact Locations.pretensor_universeAt baseUniverse_linearBase
        (formulaSites_apart_placed h.head) (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h.1)
        (placedTests_subset h.tail) _ ht

/-- **Nonempty tests of its formulas give a nonempty test of the placement.** -/
theorem placedTests_nonempty : ∀ {Θ : Placement}, (∀ c ∈ Θ, ∃ a, Ω.tests c.1 c.2 a) →
    ∃ t, Ω.placedTests Θ t
  | [], _ => ⟨_, rfl⟩
  | (C, w) :: Θ, h => by
      obtain ⟨a, ha⟩ := h (C, w) List.mem_cons_self
      obtain ⟨t, ht⟩ := placedTests_nonempty (Θ := Θ) fun c hc => h c (List.mem_cons_of_mem _ hc)
      exact ⟨_, a, t, ha, ht, rfl⟩

/-- **The tests of `Θ ++ Θ'` are unions of tests of `Θ` and of `Θ'`**, up to presentation. -/
theorem placedTests_append : ∀ {Θ Θ' : Placement} {t : RawConstellation signature},
    Ω.placedTests (Θ ++ Θ') t → ∃ t₁ t₂, Ω.placedTests Θ t₁ ∧ Ω.placedTests Θ' t₂ ∧
      Nonempty (t.PresentationEquiv (t₁.disjointUnion t₂))
  | [], _, _, ht => ⟨_, _, rfl, ht, ⟨(RawConstellation.disjointUnion_empty_left _).symm⟩⟩
  | (C, w) :: Θ, Θ', _, ⟨a, t, ha, ht, rfl⟩ => by
      obtain ⟨t₁, t₂, h₁, h₂, ⟨e⟩⟩ := placedTests_append ht
      exact ⟨_, t₂, ⟨a, t₁, ha, h₁, rfl⟩, h₂, ⟨((RawConstellation.PresentationEquiv.refl a).disjointUnion
        e).trans (RawConstellation.disjointUnion_assoc a t₁ t₂).symm⟩⟩

/-- **Conversely, a test of `Θ` and one of `Θ'` make a test of `Θ ++ Θ'`**, up to presentation. -/
theorem placedTests_append_of : ∀ {Θ Θ' : Placement} {t₁ t₂ : RawConstellation signature},
    Ω.placedTests Θ t₁ → Ω.placedTests Θ' t₂ → ∃ t, Ω.placedTests (Θ ++ Θ') t ∧
      Nonempty (t.PresentationEquiv (t₁.disjointUnion t₂))
  | [], _, _, _, rfl, h₂ => ⟨_, h₂, ⟨(RawConstellation.disjointUnion_empty_left _).symm⟩⟩
  | (C, w) :: Θ, Θ', _, t₂, ⟨a, t, ha, ht, rfl⟩, h₂ => by
      obtain ⟨t', h', ⟨e⟩⟩ := placedTests_append_of ht h₂
      exact ⟨_, ⟨a, t', ha, h', rfl⟩, ⟨((RawConstellation.PresentationEquiv.refl a).disjointUnion
        e).trans (RawConstellation.disjointUnion_assoc a t t₂).symm⟩⟩

/-- **A permutation of a placement permutes its tests**, up to presentation. -/
theorem placedTests_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') :
    ∀ {t : RawConstellation signature}, Ω.placedTests Θ t →
      ∃ t', Ω.placedTests Θ' t' ∧ Nonempty (t.PresentationEquiv t') := by
  induction p with
  | nil => exact fun ht => ⟨_, ht, ⟨.refl _⟩⟩
  | cons x _ ih =>
      obtain ⟨C, w⟩ := x
      rintro _ ⟨a, t, ha, ht, rfl⟩
      obtain ⟨t', ht', ⟨e⟩⟩ := ih ht
      exact ⟨_, ⟨a, t', ha, ht', rfl⟩, ⟨(RawConstellation.PresentationEquiv.refl a).disjointUnion e⟩⟩
  | swap x y l =>
      obtain ⟨C, w⟩ := x
      obtain ⟨D, v⟩ := y
      rintro _ ⟨b, _, hb, ⟨a, t, ha, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, _, ha, ⟨b, t, hb, ht, rfl⟩, rfl⟩, ⟨unionLeftComm b a t⟩⟩
  | trans _ _ ih₁ ih₂ =>
      intro t ht
      obtain ⟨t₁, h₁, ⟨e₁⟩⟩ := ih₁ ht
      obtain ⟨t₂, h₂, ⟨e₂⟩⟩ := ih₂ h₁
      exact ⟨t₂, h₂, ⟨e₁.trans e₂⟩⟩

/-- **The `O¹`-negation does not see tests up to presentation**: if every test of `A` presents a
test of `B`, then `B`'s negation lies in `A`'s. -/
theorem negOneAt_of_equiv {L : StableSite → Prop} {A B : PreBehaviour signature}
    (h : ∀ t, A t → ∃ t', B t' ∧ Nonempty (t.PresentationEquiv t')) :
    ∀ V, negOneAt L B V → negOneAt L A V := fun V hV => ⟨hV.1, fun t ht => by
  obtain ⟨t', ht', ⟨e⟩⟩ := h t ht
  exact oneAt_of_equiv ((e.disjointUnion (.refl V)).symm) (hV.2 t' ht')⟩

/-- **The interpretation of a placement does not depend on its order.** -/
theorem placed_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') : Ω.placed Θ = Ω.placed Θ' := by
  have hs : placedSites Θ = placedSites Θ' :=
    funext fun ℓ => propext ⟨placedSites_mono (fun _ h => p.mem_iff.mp h) ℓ,
      placedSites_mono (fun _ h => p.mem_iff.mpr h) ℓ⟩
  unfold placed
  rw [hs]
  funext V
  exact propext ⟨negOneAt_of_equiv (A := Ω.placedTests Θ') (fun _ ht => placedTests_perm p.symm ht) V,
    negOneAt_of_equiv (A := Ω.placedTests Θ) (fun _ ht => placedTests_perm p ht) V⟩

/-- **Membership of a placement's interpretation does not see presentations.** -/
theorem placed_of_equiv {Θ : Placement} {V V' : RawConstellation signature}
    (e : V.PresentationEquiv V') (h : Ω.placed Θ V) : Ω.placed Θ V' :=
  ⟨linearAt_of_presentationEquiv e h.1, fun t ht =>
    oneAt_of_equiv ((RawConstellation.PresentationEquiv.refl t).disjointUnion e) (h.2 t ht)⟩

end OneClassBasis

/-! ## The interpretation of a placement is the right-nested par -/

theorem placedSites_append (Θ₁ Θ₂ : Placement) :
    placedSites (Θ₁ ++ Θ₂) = sitesUnion (placedSites Θ₁) (placedSites Θ₂) :=
  funext fun _ => propext ⟨fun ⟨c, hc, h⟩ => (List.mem_append.mp hc).elim
      (fun hc => .inl ⟨c, hc, h⟩) (fun hc => .inr ⟨c, hc, h⟩),
    fun h => h.elim (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩)
      (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_right _ hc, h⟩)⟩

namespace OneClassBasis

variable {Ω : OneClassBasis}

/-- **One formula is its interpretation**: `⟦C⟧¹` placed alone at `w` is `⟦C⟧¹` at `w`. -/
theorem placed_singleton (C : Formula) (w : SequentVertex) :
    Ω.placed [(C, w)] = Ω.interp C w := by
  have hs : placedSites [(C, w)] = formulaSites C w :=
    funext fun _ => propext ⟨fun ⟨c, hc, h⟩ => by
        rw [List.mem_singleton.mp hc] at h
        exact h,
      fun h => ⟨(C, w), List.mem_singleton_self _, h⟩⟩
  unfold placed
  rw [hs]
  have e : negOneAt (formulaSites C w) (Ω.placedTests [(C, w)]) =
      negOneAt (formulaSites C w) (Ω.tests C w) := by
    funext V
    refine propext ⟨negOneAt_of_equiv (A := Ω.tests C w) (fun t ht => ⟨_, ⟨t, _, ht, rfl, rfl⟩,
        ⟨(RawConstellation.disjointUnion_empty_right t).symm⟩⟩) V,
      negOneAt_of_equiv (B := Ω.tests C w) ?_ V⟩
    rintro _ ⟨t, _, ht, rfl, rfl⟩
    exact ⟨t, ht, ⟨RawConstellation.disjointUnion_empty_right t⟩⟩
  rw [e]
  exact negOneAt_negOneAt (Ω.isOneBehaviourAt_interp C w)

/-- **Sequents as ⅋**: with nonempty tests on the tail, `⟦(C, w) :: Θ⟧¹` is the one-class par
(#345's `parOneAt`) of `⟦C⟧¹` at `w` and `⟦Θ⟧¹`. The inner closure is removed by #345's pole-free
between lemma, with #342's foreign-site elimination (`biorthogonalIn_extend_oneAt`). So a sequent's
interpretation is the right-nested `parOneAt` of its conclusions, ending with `placed_singleton`,
as #302's `⟦⊢ Γ⟧` is the right-nested par of #299. -/
theorem placed_cons {C : Formula} {w : SequentVertex} {Θ : Placement}
    (h : PlacedApart ((C, w) :: Θ)) (ht : ∃ t, Ω.placedTests Θ t) :
    Ω.placed ((C, w) :: Θ) =
      parOneAt (formulaSites C w) (placedSites Θ) (Ω.interp C w) (Ω.placed Θ) := by
  have hT := placedTests_subset (Ω := Ω) h.tail
  have hap := formulaSites_apart_placed (C := C) h.head
  have hsub : ∀ ℓ, placedSites Θ ℓ → sitesUnion (formulaSites C w) (placedSites Θ) ℓ :=
    fun _ => Or.inr
  rw [parOneAt_eq]
  unfold placed
  rw [placedSites_cons]
  show _ = PreBehaviour.orthogonalIn _ _ (PreBehaviour.orthogonalIn _ _ (PreBehaviour.orthogonalIn
    _ _ ((Ω.tests C w).pretensor (negOneAt (placedSites Θ) (negOneAt (placedSites Θ)
      (Ω.placedTests Θ))))))
  rw [PreBehaviour.triorthogonalIn (fun _ _ => oneAt_symm)
    (Locations.pretensor_universeAt baseUniverse_linearBase hap (fun _ => Or.inl) hsub
      (fun _ h => h.1) (fun _ h => h.1))]
  exact (PreBehaviour.orthogonalIn_pretensor_between_of_nonempty (fun _ _ => oneAt_symm)
    (unionInvariant_oneAt _) (oneAt_down _)
    (fun t h => Locations.UniverseAt.mono hsub (hT t h)) ht
    (PreBehaviour.subset_biorthogonalIn (fun _ _ => oneAt_symm) hT)
    (fun _ h => biorthogonalIn_extend_oneAt hsub hT h)).symm

/-- **The ⅋ rule, as an equality**: placing `A` and `B` at `w·l` and `w·r` is placing `A ⅋ B`
at `w`, when the tests of `A` and `B` are nonempty. By #345's duality `negOneAt_parOneAt`, the
tests of `A ⅋ B` are the tensor of those of `A` and `B`, whose closure the between lemma
removes, and the pre-tensors agree up to presentation. -/
theorem placed_par {A B : Formula} {w : SequentVertex} {Θ : Placement} (hA : ∃ a, Ω.tests A (child w .left) a)
    (hB : ∃ b, Ω.tests B (child w .right) b) :
    Ω.placed ((A, child w .left) :: (B, child w .right) :: Θ) =
      Ω.placed ((Formula.par A B, w) :: Θ) := by
  have hs : placedSites ((A, child w .left) :: (B, child w .right) :: Θ) =
      placedSites ((Formula.par A B, w) :: Θ) := by
    rw [placedSites_cons, placedSites_cons, placedSites_cons]
    exact sitesUnion_assoc _ _ _
  have hAB := formulaSites_apart A B w
  have h₁ : ∀ ℓ, formulaSites A (child w .left) ℓ → placedSites ((Formula.par A B, w) :: Θ) ℓ :=
    fun _ h => ⟨_, List.mem_cons_self, Or.inl h⟩
  have h₂ : ∀ ℓ, formulaSites B (child w .right) ℓ → placedSites ((Formula.par A B, w) :: Θ) ℓ :=
    fun _ h => ⟨_, List.mem_cons_self, Or.inr h⟩
  have eT : Ω.tests (Formula.par A B) w = tensorOneAt (formulaSites A (child w .left))
      (formulaSites B (child w .right)) (Ω.tests A (child w .left)) (Ω.tests B (child w .right)) :=
    negOneAt_parOneAt
  unfold placed
  rw [hs]
  show negOneAt _ ((Ω.tests A _).pretensor ((Ω.tests B _).pretensor (Ω.placedTests Θ))) =
    negOneAt _ ((Ω.tests (Formula.par A B) w).pretensor (Ω.placedTests Θ))
  rw [eT]
  unfold negOneAt
  rw [PreBehaviour.orthogonalIn_pretensor_assoc (presentationInvariant_oneAt _)]
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact (PreBehaviour.orthogonalIn_between_pretensor_of_nonempty (fun _ _ => oneAt_symm)
    (presentationInvariant_oneAt _) (unionInvariant_oneAt _) (oneAt_down _)
    (Locations.pretensor_universeAt baseUniverse_linearBase hAB h₁ h₂ (fun _ h => h.1)
      (fun _ h => h.1))
    ⟨_, a, b, ha, hb, rfl⟩ (pretensor_subset_tensorOneAt hAB (fun _ h => h.1) (fun _ h => h.1))
    (tensorOneAt_subset_closure h₁ h₂ hAB (fun _ h => h.1) (fun _ h => h.1))).symm

/-! ## The ⊗ rule -/

/-- **The ⊗ rule**: if `V₁ ∈ ⟦A, Θ₁⟧¹` and `V₂ ∈ ⟦B, Θ₂⟧¹`, with `A` at `w·l` and `B` at `w·r`,
then `V₁ ⊎ V₂ ∈ ⟦A ⊗ B, Θ₁, Θ₂⟧¹`, when every test of the conclusion gives (N) for `A` at `w·l`
and `B` at `w·r` (`hN`). A test is `t ⊎ g₁ ⊎ g₂`, with `t` a
test of `A ⊗ B` and `gᵢ` a test of `Θᵢ`. `X = V₁ ⊎ g₁` meets every test of `⟦A⟧¹` and
`Y = V₂ ⊎ g₂` every test of `⟦B⟧¹`, while `t` meets every `a ⊎ b`. Crossing `⟦B⟧¹`'s sites
(`oneAt_cross`) gives `Y` with `a ⊎ t` for every `a ∈ ⟦A⟧¹`, and crossing `⟦A⟧¹`'s gives `X` with
`t ⊎ Y`. This replaces #321's route through #305's four-operand law, which uses `O_L`'s empty
test. -/
theorem placed_tensor_of_tested {A B : Formula} {w : SequentVertex} {Θ₁ Θ₂ : Placement}
    (h : PlacedApart ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)))
    (hN : ∀ t g, Ω.tests (Formula.tensor A B) w t → Ω.placedTests (Θ₁ ++ Θ₂) g →
      (∃ a, Ω.interp A (child w .left) a) ∧ (∃ a', Ω.tests A (child w .left) a') ∧
        (∃ b, Ω.interp B (child w .right) b) ∧ ∃ b', Ω.tests B (child w .right) b')
    {V₁ V₂ : RawConstellation signature} (hV₁ : Ω.placed ((A, child w .left) :: Θ₁) V₁)
    (hV₂ : Ω.placed ((B, child w .right) :: Θ₂) V₂) :
    Ω.placed ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) (V₁.disjointUnion V₂) := by
  have hc := List.pairwise_cons.mp h
  have h12 := List.pairwise_append.mp hc.2
  have hP₁₂ : Apart (placedSites Θ₁) (placedSites Θ₂) := placedSites_apart h12.2.2
  have hAB := formulaSites_apart A B w
  have hAP : ∀ {Θ : Placement}, (∀ d ∈ Θ, d ∈ Θ₁ ++ Θ₂) → ∀ (b : Branch) (D : Formula),
      Apart (formulaSites D (child w b)) (placedSites Θ) := fun hs _ _ ℓ x ⟨d, hd, y⟩ =>
    hc.1 d (hs d hd) ℓ (below_of_child (formulaSites_below _ _ x)) (formulaSites_below _ _ y)
  have hAP₁ := hAP (Θ := Θ₁) (fun _ => List.mem_append_left _)
  have hAP₂ := hAP (Θ := Θ₂) (fun _ => List.mem_append_right _)
  unfold placed at hV₁ hV₂ ⊢
  rw [placedSites_cons] at hV₁ hV₂
  rw [placedSites_cons, placedSites_append]
  show negOneAt (sitesUnion (sitesUnion (formulaSites A (child w .left))
    (formulaSites B (child w .right))) (sitesUnion (placedSites Θ₁) (placedSites Θ₂))) _ _
  refine ⟨Locations.UniverseAt.mono (by sites)
    (Locations.UniverseAt.disjointUnion baseUniverse_linearBase
      (fun ℓ x y => x.elim (fun a => y.elim (hAB ℓ a) (hAP₂ .left A ℓ a))
        (fun p => y.elim (fun b => hAP₁ .right B ℓ b p) (hP₁₂ ℓ p))) hV₁.1 hV₂.1), ?_⟩
  rintro _ ⟨t, g, ht, hg, rfl⟩
  obtain ⟨hA₁, hA₂, hB₁, hB₂⟩ := hN t g ht hg
  obtain ⟨g₁, g₂, hg₁, hg₂, ⟨e⟩⟩ := placedTests_append hg
  have hg₁U := placedTests_subset h12.1 g₁ hg₁
  have hg₂U := placedTests_subset h12.2.1 g₂ hg₂
  -- `t` meets every `a ⊎ b`
  have hab : ∀ a, Ω.interp A (child w .left) a → ∀ b, Ω.interp B (child w .right) b →
      OneAt (sitesUnion (formulaSites A (child w .left)) (formulaSites B (child w .right)))
        (a.disjointUnion b) t := fun a ha b hb =>
    ht.2 _ (pretensor_subset_tensorOneAt hAB (Ω.interp_subset A _) (Ω.interp_subset B _) _
      ⟨a, b, ha, hb, rfl⟩)
  -- `X = V₁ ⊎ g₁` meets every test of `⟦A⟧¹`, and lies in `𝒰`
  have hX : ∀ a', Ω.tests A (child w .left) a' →
      OneAt (sitesUnion (formulaSites A (child w .left)) (placedSites Θ₁))
        (V₁.disjointUnion g₁) a' := fun a' ha' =>
    oneAt_of_equiv (unionMoveOut V₁ a' g₁) (oneAt_symm (hV₁.2 _ ⟨a', g₁, ha', hg₁, rfl⟩))
  have hXU : stableLocations.UniverseAt selectStable linearBase
      (sitesUnion (formulaSites A (child w .left)) (placedSites Θ₁)) (V₁.disjointUnion g₁) := by
    obtain ⟨a', ha'⟩ := hA₂
    exact oneAt_down _ V₁ g₁ a' (oneAt_of_equiv ((RawConstellation.PresentationEquiv.refl V₁).disjointUnion
      (RawConstellation.disjointUnion_comm a' g₁)) (oneAt_symm (hV₁.2 _ ⟨a', g₁, ha', hg₁, rfl⟩)))
  have hY : ∀ b', Ω.tests B (child w .right) b' →
      OneAt (sitesUnion (formulaSites B (child w .right)) (placedSites Θ₂))
        (V₂.disjointUnion g₂) b' := fun b' hb' =>
    oneAt_of_equiv (unionMoveOut V₂ b' g₂) (oneAt_symm (hV₂.2 _ ⟨b', g₂, hb', hg₂, rfl⟩))
  have hYU : stableLocations.UniverseAt selectStable linearBase
      (sitesUnion (formulaSites B (child w .right)) (placedSites Θ₂)) (V₂.disjointUnion g₂) := by
    obtain ⟨b', hb'⟩ := hB₂
    exact oneAt_down _ V₂ g₂ b' (oneAt_of_equiv ((RawConstellation.PresentationEquiv.refl V₂).disjointUnion
      (RawConstellation.disjointUnion_comm b' g₂)) (oneAt_symm (hV₂.2 _ ⟨b', g₂, hb', hg₂, rfl⟩)))
  -- crossing `⟦B⟧¹`'s sites
  have step₁ : ∀ a, Ω.interp A (child w .left) a →
      OneAt (sitesUnion (sitesUnion (placedSites Θ₂) (formulaSites B (child w .right)))
        (formulaSites A (child w .left))) (V₂.disjointUnion g₂) (a.disjointUnion t) := by
    intro a ha
    obtain ⟨b₀, hb₀⟩ := hB₁
    refine oneAt_cross (P := placedSites Θ₂) (Q := formulaSites B (child w .right))
      (R := formulaSites A (child w .left)) (B := Ω.interp B (child w .right))
      (fun ℓ p a => hAP₂ .left A ℓ a p) (Ω.interp_subset B _)
      (Locations.UniverseAt.mono (by sites) hYU) (fun y hy => oneAt_mono (by sites) (hY y hy))
      (Locations.UniverseAt.mono (by sites) (oneAt_down _ a t b₀ (oneAt_of_equiv
        ((RawConstellation.disjointUnion_assoc a b₀ t).trans
          ((RawConstellation.PresentationEquiv.refl a).disjointUnion
            (RawConstellation.disjointUnion_comm b₀ t))) (hab a ha b₀ hb₀))))
      (fun b hb => oneAt_mono (by sites) (oneAt_of_equiv
        (((RawConstellation.disjointUnion_comm a b).disjointUnion
          (RawConstellation.PresentationEquiv.refl t)).trans
          (RawConstellation.disjointUnion_assoc b a t)) (hab a ha b hb)))
  -- crossing `⟦A⟧¹`'s sites
  obtain ⟨a₀, ha₀⟩ := hA₁
  have hw : stableLocations.UniverseAt selectStable linearBase
      (sitesUnion (formulaSites A (child w .left))
        (sitesUnion (formulaSites B (child w .right)) (placedSites Θ₂)))
      (t.disjointUnion (V₂.disjointUnion g₂)) := by
    have u := oneAt_down _ t (V₂.disjointUnion g₂) a₀ (oneAt_of_equiv
      ((((RawConstellation.PresentationEquiv.refl _).disjointUnion
        (RawConstellation.disjointUnion_comm a₀ t)).trans
        (RawConstellation.disjointUnion_assoc _ t a₀).symm).trans
        (((RawConstellation.disjointUnion_comm _ t).disjointUnion
          (RawConstellation.PresentationEquiv.refl a₀)).trans
          (RawConstellation.disjointUnion_assoc t _ a₀))) (step₁ a₀ ha₀))
    exact ⟨u.1, Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.mono (h := ht.1.2) (by sites))
      (Locations.LocatedAt.mono (h := hYU.2) (by sites))⟩
  have r := oneAt_cross (P := placedSites Θ₁) (Q := formulaSites A (child w .left))
    (R := sitesUnion (formulaSites B (child w .right)) (placedSites Θ₂))
    (B := Ω.interp A (child w .left))
    (fun ℓ p q => q.elim (fun b => hAP₁ .right B ℓ b p) (hP₁₂ ℓ p)) (Ω.interp_subset A _)
    (Locations.UniverseAt.mono (by sites) hXU) (fun y hy => oneAt_mono (by sites) (hX y hy)) hw
    (fun a ha => oneAt_mono (by sites) (oneAt_of_equiv
      ((RawConstellation.disjointUnion_comm _ _).trans
        (RawConstellation.disjointUnion_assoc a t _)) (step₁ a ha)))
  refine oneAt_symm (oneAt_mono (by sites) (oneAt_of_equiv ?_ r))
  exact (((RawConstellation.PresentationEquiv.refl _).disjointUnion
    (RawConstellation.disjointUnion_comm t _)).trans
    (RawConstellation.disjointUnion_assoc _ _ t).symm).trans
    (((unionInterchange V₁ g₁ V₂ g₂).disjointUnion (RawConstellation.PresentationEquiv.refl t)).trans
      ((RawConstellation.disjointUnion_assoc _ _ t).trans
        ((RawConstellation.PresentationEquiv.refl _).disjointUnion
          ((RawConstellation.disjointUnion_comm _ t).trans
            ((RawConstellation.PresentationEquiv.refl t).disjointUnion e.symm)))))

/-- **The ⊗ rule**, under (N) for `A` and `B`: `placed_tensor_of_tested` with the four
nonemptiness facts taken from `Ω.Proper A` and `Ω.Proper B`. -/
theorem placed_tensor {A B : Formula} {w : SequentVertex} {Θ₁ Θ₂ : Placement}
    (h : PlacedApart ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂))) (hA : Ω.Proper A) (hB : Ω.Proper B)
    {V₁ V₂ : RawConstellation signature} (hV₁ : Ω.placed ((A, child w .left) :: Θ₁) V₁)
    (hV₂ : Ω.placed ((B, child w .right) :: Θ₂) V₂) :
    Ω.placed ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) (V₁.disjointUnion V₂) :=
  placed_tensor_of_tested h (fun _ _ _ _ => ⟨(hA _).1, (hA _).2, (hB _).1, (hB _).2⟩) hV₁ hV₂

/-! ## MIX is rejected -/

/-- **The MIX rule fails for placements**: for `V₁ ∈ ⟦Θ₁⟧¹` and `V₂ ∈ ⟦Θ₂⟧¹` at apart sites,
each with a test, `V₁ ⊎ V₂ ∉ ⟦Θ₁, Θ₂⟧¹`. Against the union of a test of each, the two sides have
one class each and no link across, so two classes (`not_singleClass_of_noLinkAcross`). The
placement form of #345's `pretensor_not_parOneAt`. -/
theorem not_placed_append {Θ₁ Θ₂ : Placement} (h : PlacedApart (Θ₁ ++ Θ₂))
    {V₁ V₂ : RawConstellation signature} (h₁ : Ω.placed Θ₁ V₁) (h₂ : Ω.placed Θ₂ V₂)
    (ht₁ : ∃ t, Ω.placedTests Θ₁ t) (ht₂ : ∃ t, Ω.placedTests Θ₂ t) :
    ¬ Ω.placed (Θ₁ ++ Θ₂) (V₁.disjointUnion V₂) := fun hV => by
  obtain ⟨t₁, ht₁⟩ := ht₁
  obtain ⟨t₂, ht₂⟩ := ht₂
  obtain ⟨t, ht, ⟨e⟩⟩ := placedTests_append_of (Ω := Ω) ht₁ ht₂
  have o₁ := oneAt_symm (h₁.2 t₁ ht₁)
  have o₂ := oneAt_symm (h₂.2 t₂ ht₂)
  exact not_singleClass_of_noLinkAcross
    (Locations.LocatedAt.noLinkAcross (placedSites_apart (List.pairwise_append.mp h).2.2)
      o₁.1.2 o₂.1.2) o₁.2 o₂.2
    (RawConstellation.SingleClass.of_presentationEquiv
      (((RawConstellation.PresentationEquiv.refl _).disjointUnion e).trans
        (unionInterchange V₁ V₂ t₁ t₂)) (oneAt_symm (hV.2 t ht)).2)

end OneClassBasis

/-! ## The polarised vehicle of a derivation -/

/-- **The polarised link star at `u` and `v`**: `[+s_u(X), −s_v(X)]`, positive at the leaf of
`Xᵢ` and negative at the leaf of `Xᵢ^⊥`. #315's `linkStar` has `+s_v(X)` at both ends. -/
def oneLinkStar (u v : SequentVertex) : RawStar signature :=
  binaryStar (stableRay true (.address u)) (stableRay false (.address v))

/-- **The polarised vehicle of a linking**: one polarised link star for each link. -/
def oneLinkingVehicle (L : List (SequentVertex × SequentVertex)) : RawConstellation signature :=
  RawConstellation.ofList (L.map fun e => oneLinkStar e.1 e.2)

/-- **The polarised vehicle of `L ++ L'` presents the union of the two.** -/
noncomputable def oneLinkingVehicle_append (L L' : List (SequentVertex × SequentVertex)) :
    (oneLinkingVehicle (L ++ L')).PresentationEquiv
      ((oneLinkingVehicle L).disjointUnion (oneLinkingVehicle L')) := by
  unfold oneLinkingVehicle
  rw [List.map_append]
  exact RawConstellation.ofListAppend _ _

/-- **The polarised vehicle of a derivation**: that of its linking (#321's `Derivation.linking`,
whose links have the leaf of `Xᵢ` first: `links_first_atom` and `Derivation.orient_linking` in
`LocatedOneClassOrientation`). -/
def Derivation.oneVehicle {Γ : List Formula} (d : Derivation Γ) : RawConstellation signature :=
  oneLinkingVehicle d.linking

namespace OneClassBasis

variable (Ω : OneClassBasis)

/-- **The axioms are realised at every pair of addresses**: for every atom index `i` and distinct
addresses `u`, `v`, the polarised link star lies in `⟦Xᵢ⟧¹_u ⅋ ⟦Xᵢ^⊥⟧¹_v`. Stronger than #321's
root condition with #302's adapter, which is not asked here. -/
def AxiomRealised : Prop :=
  ∀ i u v, u ≠ v → Ω.placed [(.atom i, u), (.negAtom i, v)] (oneLinkingVehicle [(u, v)])

end OneClassBasis

/-- **(N) on the active formulas of a derivation**: the premises' active formulas of every ⅋ and
⊗ rule are proper (`OneClassBasis.Proper`). -/
def Derivation.ActiveProper (Ω : OneClassBasis) : {Γ : List Formula} → Derivation Γ → Prop
  | _, .ax _ => True
  | _, .par (A := A) (B := B) d => Ω.Proper A ∧ Ω.Proper B ∧ d.ActiveProper Ω
  | _, .tensor (A := A) (B := B) d e => Ω.Proper A ∧ Ω.Proper B ∧ d.ActiveProper Ω ∧
      e.ActiveProper Ω
  | _, .mix d e => d.ActiveProper Ω ∧ e.ActiveProper Ω
  | _, .exch _ d => d.ActiveProper Ω

namespace OneClassBasis

variable (Ω : OneClassBasis)

/-- **Soundness at every placement, without MIX**: over a one-class basis realising the axioms,
the polarised vehicle of the links of a MIX-free derivation with proper active formulas, at any
placement `Θ` of its conclusions at pairwise apart addresses, lies in `⟦Θ⟧¹`. By induction on the
derivation, as #321's `LocatedBasis.links_mem`. -/
theorem links_mem (hax : Ω.AxiomRealised) :
    ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree → d.ActiveProper Ω →
      ∀ (Θ : Placement), Θ.map Prod.fst = Γ → PlacedApart Θ →
        Ω.placed Θ (oneLinkingVehicle (d.links Θ))
  | _, .ax i, _, _, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | [(a, u), (b, v)], hΘ, h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have hne : u ≠ v := fun e => by
          subst e
          exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self _ (below_self u) (below_self u)
        exact hax i u v hne
  | _, .par (A := A) (B := B) d, hm, hN, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have ih := links_mem hax d hm hN.2.2 ((A, child w .left) :: (B, child w .right) :: Θ)
          (by simp [hΘ]) h.children
        rw [placed_par ((hN.1 _).2) ((hN.2.1 _).2)] at ih
        exact ih
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, hm, hN, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _)
        have ih₁ := links_mem hax d₁ hm.1 hN.2.2.1 _
          (by simp only [List.map_cons, map_fst_take hΘ]) h₁
        have ih₂ := links_mem hax d₂ hm.2 hN.2.2.2 _
          (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
        have h' : PlacedApart ((Formula.tensor A B, w) :: (Θ.take Γ.length ++ Θ.drop Γ.length)) := by
          rw [List.take_append_drop]
          exact h
        have hmem := placed_tensor h' hN.1 hN.2.1 ih₁ ih₂
        rw [List.take_append_drop] at hmem
        exact placed_of_equiv (oneLinkingVehicle_append _ _).symm hmem
  | _, .mix _ _, hm, _, _, _, _ => hm.elim
  | _, .exch Γ d, hm, hN, Θ, hΘ, h => by
      have p := swapAt_perm Γ.length Θ
      have ih := links_mem hax d hm hN _ (by rw [map_swapAt, hΘ, swapAt_append]) (h.perm p)
      rw [placed_perm p] at ih
      exact ih

/-- **Soundness for MIX-free derivations, one class**: over a one-class basis that realises the
axioms at every pair of addresses, the polarised vehicle of every MIX-free derivation of `⊢ Γ`
whose active formulas are proper lies in `⟦⊢ Γ⟧¹`. -/
theorem vehicle_mem (hax : Ω.AxiomRealised) {Γ : List Formula} (d : Derivation Γ)
    (hm : d.MixFree) (hN : d.ActiveProper Ω) : Ω.sequent Γ d.oneVehicle :=
  Ω.links_mem hax d hm hN _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)

end OneClassBasis

end TranscendentalSyntax.MLL
