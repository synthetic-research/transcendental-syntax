import Experiments.LocalisedStellar.Atoms
import Experiments.LocalisedStellar.Soundness
import TranscendentalSyntax.PolarisedCutComposite
import TranscendentalSyntax.PolarisedCutExecution
import TranscendentalSyntax.WireFusion

/-!
# The localised stellar model: cut for proof vehicles, its boundary, and the axiom–cut step

What the localised stellar model ((V0) in #58, C3) establishes about cut beside execution, and
where it stops. The execution theorems are the main library's `PolarisedCutExecution` (#370): the
polarised cut of two MIX-free derivations (`cut_execution`), or of two MLL proof nets
(`cut_execution_nets`), executes to the polarised vehicle of a MIX-free derivation of `⊢ Γ, Δ`.
This module proves that this execution lies in the model's interpretation of `⊢ Γ, Δ`, by
soundness (`cut_mem_sequent`, `cut_mem_sequent_nets`); that the cut rule does not extend to
arbitrary members of the interpretation (`naive_cut_fails`); and that the axiom–cut step is two
wire fusions in the sense of #362's `WireFusion`. The negative result is part of the model's
theorem package: cut holds for the vehicles of valid derivations and proof nets, not as an
unrestricted semantic rule. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**Its contract here** (the items and hypotheses of `LocalisedStellar.Core`'s header).
- Items 1, 4 and 5 [H3]: one-class counting on the library's ray-injective execution, in `𝒰ᵒ`.
  `cut_mem_sequent`, `cut_mem_sequent_nets` and `naive_cut_fails` execute under the library's
  standing `hMGU`; `naive_cut_fails` reads the execution through the universe at the sequent's
  sites; the fusions keep the correct saturated classes of any
  constellation one to one, for the site colours.
- Item 2 [H4]: site rays, linked by sign, site and unification of the payloads
  (`dual_siteRay_iff`). A negative ray `−ℓ(X)` is linked to every `+ℓ(s)` with `s` plain
  (`dual_siteRay_negX_pos`, `dual_siteRay_pos_negX`), and the link's equation is `X = s`
  (`link_eq_siteRay`).
- Items 6–8 [H1, H2]: `∅` is a test of the basis (`empty_test`), and the tests of `Xᵢ^⊥` are the
  members of `¬¬Ωᵒ_i`, so `∅` is a member of `⟦⊢ Xᵢ^⊥⟧ᵒ` at any address
  (`empty_placed_negAtom`).
- Item 9: the n-ary interpretation of placements and of sequents (`placed`, `sequent`), which
  does not see the presentation (`sequent_of_equiv`).
- Item 10: the polarised vehicles of derivations (`oneLinkingVehicle`), among them the axiom's
  vehicle `wire u v`, a member of its sequent at any two distinct addresses (`wire_placed`, from
  `typed_realised`). With them, the main library's polarised cut wiring `K^pol` (`oneCutWiring`),
  which for `Xᵢ^⊥` is one wire, from `A`'s leaf to `A^⊥`'s (`oneCutWiring_negAtom`); and the
  model's cut-free soundness for them (`oneVehicle_mem_sequent`), with its hypotheses H1–H4.
- Item 3 is not used: the statements are for the site colours.

**The cut rule for proof vehicles** (`cut_mem_sequent`, `cut_mem_sequent_nets`). For MIX-free
derivations `d'` of `⊢ A, Γ` and `d` of `⊢ A^⊥, Δ` at the cut placements (`cutLeft`,
`cutRight`), with `P` and `Q` the polarised vehicles of their links and `K^pol_A` the polarised cut
wiring, `Ex(P ⊎ K^pol_A ⊎ Q)` lies in `⟦⊢ Γ, Δ⟧ᵒ`, at the root placement of `⊢ Γ, Δ`; and so does
the polarised cut of two MLL proof nets, through their canonically oriented linkings moved to the
cut placements (`orient`, `moveLeft`, `moveRight`). These are corollaries. `cut_execution` (or
`cut_execution_nets`) presents the execution as the polarised vehicle of a MIX-free derivation
`d₀` of `⊢ Γ, Δ`; cut-free soundness puts that vehicle in `⟦⊢ Γ, Δ⟧ᵒ`
(`oneVehicle_mem_sequent`); and membership does not see the presentation (`sequent_of_equiv`).
They are about one cut between the vehicles of two proofs, not about members of the
interpretation, for which the rule fails (below).

**The boundary: the unrestricted cut rule fails** (`naive_cut_fails`). Cut `⊢ Xᵢ^⊥` against the
axiom `⊢ Xᵢ, Xᵢ^⊥` on `A = Xᵢ^⊥`, with `Γ` empty and `Δ = Xᵢ^⊥`, at the cut placements of
`cut_execution` (`cutLeft`, `cutRight`), with its polarised cut wiring `K^pol` (`oneCutWiring`).
- The left premise is `∅`, a member of `⟦⊢ Xᵢ^⊥⟧ᵒ` at any address (`empty_placed_negAtom`): every
  test of `Xᵢ^⊥` is a member of `¬¬Ωᵒ_i`, and `∅` is a test of the basis. It is not a derivation's
  vehicle: `⊢ Xᵢ^⊥` is not derivable.
- The right premise is the axiom's own polarised vehicle, a member at its placement
  (`wire_placed`).
- The wire of `K^pol` has no partner at `A`'s leaf, so it survives, joined to the axiom:
  `Ex(∅ ⊎ K^pol ⊎ W)` presents `[+(1, ε)(X), −(0, ε)(X)]` (#347's `twoStar_execution`), whose ray
  at the consumed site `(1, ε)` lies outside the universe of `⟦⊢ Xᵢ^⊥⟧ᵒ`.

This is `LocatedCut`'s mechanism, a ray without partner surviving the execution, here with `∅` a
member of `⟦⊢ Xᵢ^⊥⟧ᵒ` though not of every behaviour. So the model's cut is for the vehicles of
valid derivations and proof nets, not for arbitrary members.

**The axiom–cut step as two wire fusions.** The configuration is `R = ((P ⊎ K) ⊎ W) ⊎ T`
(`axiomCut u k m W T`):
- `P = wire u k = [+u(X), −k(X)]`, the left premise's axiom, with `A = Xᵢ^⊥` at `k`;
- `K = wire k m = [+k(X), −m(X)]`, the polarised cut wiring of `Xᵢ^⊥`;
- `W`, any right premise whose star `jw` carries `+m(t)` at the position `pw`, `t` plain;
- `T`, any rest: the tests, and any other stars.

In `R`, `P` is the star `0`, `K` the star `4` and `W`'s star `jw` the star `4 jw + 2`
(`rayRef_axiomCut_axiom`, `rayRef_axiomCut_cutWire`, `rayRef_axiomCut_right`). Each fusion is a
`RawConstellation.WireFusion`, a wire fused into its partner along their link: the wire goes, and
its other ray, with the link's solution for `X`, takes the partner's place. Each is built by
`RawConstellation.fuseWireAt`, through `RawConstellation.WireFusion.of_fuseWireAt`, which leaves
these obligations.
- *Fusion 1* (`axiomCut_fusion_cutWire_right`): the cut wire `K` (`x = −m(X)`, `y = +k(X)`) into
  `W`'s ray `z = +m(t)`, which becomes `+k(t)`. Discharged: the wire's shape, `X` its only variable
  and occurring in `x` (`hasVar_zero_siteRay_X`, `eq_zero_of_hasVar_siteRay_X`); the partner and
  its link (the configuration, `dual_siteRay_negX_pos`); the plain equation `X = t`
  (`link_eq_siteRay`); and the identification, from at most one partner in `R`: the only ray dual
  to `+k(X)` is the axiom's `−k(X)`, which is dual to `+k(t)`.
- *Fusion 2* (`axiomCut_fusion_axiom_fused`), in the constellation `R₁` that fusion 1 leaves: the
  axiom `P` (`x = −k(X)`, `y = +u(X)`) into the fused ray `+k(t)`, which becomes `+u(t)`.
  Discharged, in `R₁`: the wire's rays (`WireFusion.ref_eq`), the partner
  (`WireFusion.partner_ref`), at most one partner (`WireFusion.atMostOnePartner_fused`), and the
  identification, brought back to `R` by `WireFusion.ref_unfuse`: the fused ray `+k(t)` has the
  sign of `+u(X)`, so it is not dual to it, and every other ray is `R`'s, where
  `AxiomIdentification` applies.
- *The classes* (`axiomCut_singleClass_iff`): through the two fusions' class bijections, `R` has
  exactly one class, or finitely many, exactly when the twice-fused constellation has. That
  constellation has no star at `P`'s or at `K`'s place, and `+u(t)` in place of `W`'s `+m(t)`
  (`rayRef_axiomCut_fused`): the right premise moved from the cut's leaf `m` to the axiom's other
  leaf `u`, beside `T`. That is the axiom–cut reduction, at the level of classes.
- *The other order* (`axiomCut_fusion_cutWire_axiom`, `axiomCut_fusion_axiom_right`): `K` into the
  axiom first, with the partner `−k(X)` and `t = X`, so that its identification holds trivially;
  it leaves the axiom `[+u(X), −m(X)]`, which then fuses into `W`'s `+m(t)` under
  `AxiomIdentification` again. The two orders reach one constellation (`axiomCut_orders_agree`).

**What stays assumed**, beyond the configuration (`W`'s ray `+m(t)`, with `t` plain), as
hypotheses of the statements:
- at most one partner in the union `R` (`RawConstellation.AtMostOnePartner`), from which each
  fusion's own condition of at most one partner follows;
- `AxiomIdentification R u t`, the identification of the fusion that moves the right premise's
  ray: every ray of `R` dual to the axiom's free end `+u(X)` is dual to `+u(t)`. It holds
  trivially when the payload `t` is `X` (`axiomIdentification_X`), as for the vehicles of
  derivations; for an arbitrary right premise it is a condition on payloads.

**Changes from the research proofs.** The statements are those of the research probes, under the
names here.
- *Of proof.* `empty_placed_negAtom` uses the model's `empty_test` where the probe uses the first
  conjunct of its `negAtom_empty_member`, which states the same membership; `negAtom_empty_member`
  and its `HasSignedRayAt` are not promoted. The statement is unchanged.
- Elsewhere the proofs call the library's and the model's names for the probes' lemmas
  (`not_dual_colouredBy_same_sign`, `oneCutWiring_negAtom`, `typed_realised`, and, in the cut
  corollaries, `oneVehicle_mem_sequent` for `sequent_osequent` and `sequent_of_equiv` for
  `osequent_of_equiv`).
- `hasVar_zero_siteRay_X` states with implicit arguments what `LocalisedStellar.SourceUniverse`'s
  `hasVar_siteRay_X` states with explicit ones. It is ported as the probe states it, and this
  module does not import `SourceUniverse`.

**Not here.** The cut rule for arbitrary members under further conditions, such as consumption at
the interface and an identification at each cut wire: open, and not claimed. With the rays left at
the sites of the cut formula frozen, the cut of arbitrary members is a member of the conclusion:
`LocalisedStellar.FrozenCut` (`cut_closure`), where the two occurrences of the cut formula have one
address, and `LocalisedStellar.WiredCut` (`wired_cut_closure`), through the polarised wiring. Nor
several cuts (two cuts of arbitrary members, frozen, are in `LocalisedStellar.TwoCuts`), or cut
elimination for proof structures with cuts.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`, under its
hypotheses H1–H4: counting classes, on the library's ray-injective execution, #292's linear base
and stable sites, for the site colours. One cut, given by its premises, not a proof structure with
cuts. Not ES2022 as printed: not Def 4.17's `Φ^ax_S ⊎ Φ^cut_S` or its `±c` content, and not
Thm 4.19, 6.7 or 6.12; no equivalence with ES2022's semantics is claimed. The fusions are
`WireFusion`'s, made in the constellation itself, which no source states.

From the research probes `Probe/V0Cut.lean` (its semantic cut corollary `cut_osequent`, its cut
of arbitrary members and its axiom–cut fusions), `Probe/V0CutProofNets.lean` (`cut_osequent_nets`)
and `Probe/V0WireIdentity.lean` (`fusedRay_ray`, `link_eq_ray`) of branch
`research/c3-v0-completeness`, unchanged, under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The boundary: the cut rule fails for arbitrary members -/

section Naive

/-- **`∅` lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`**, at any address: every test of `Xᵢ^⊥` is a member of `¬¬Ωᵒ_i`, and
`∅` is a test of the basis (`empty_test`). Not a derivation's vehicle: `⊢ Xᵢ^⊥` is not
derivable. -/
theorem empty_placed_negAtom (i : Nat) (w : SequentVertex) :
    placed [(.negAtom i, w)] (emptyConstellation signature) := by
  refine ⟨empty_universe _, ?_⟩
  rintro _ ⟨b, _, hb, rfl, rfl⟩
  have h := hb.2 _ (empty_test (i := i) (ℓ := .address w))
  refine Orthogonal.of_equiv (X := emptyConstellation signature) (Y := b) ?_ ?_ h.symm.symm
  · exact (RawConstellation.disjointUnion_comm _ _).trans
      ((RawConstellation.disjointUnion_empty_right b).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _))
  · exact fun ℓ hℓ => ⟨_, List.mem_cons_self, hℓ⟩

/-- **The axiom's vehicle lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ` at any two distinct addresses**: `typed_realised`,
which is this membership. -/
theorem wire_placed (i : Nat) {u v : SequentVertex} (huv : u ≠ v) :
    placed [(.atom i, u), (.negAtom i, v)] (wire u v) :=
  typed_realised huv i

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The cut rule for arbitrary members fails as stated, with a nonempty context.** Cut `⊢ Xᵢ^⊥`
(`A = Xᵢ^⊥`, `Γ` empty) against the axiom `⊢ Xᵢ, Xᵢ^⊥` (`A^⊥ = Xᵢ`, `Δ = Xᵢ^⊥`), placed as in
`cut_execution`. The left member is `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` (`empty_placed_negAtom`); the right one is the
axiom's vehicle, the derivation's own (`wire_placed`). The wire of `K^pol` has no partner at `A`'s
leaf, so it survives, joined to the axiom: `Ex(∅ ⊎ K^pol ⊎ W) ≃ [+(1, ε)(X), −(0, ε)(X)]` (#347's
`twoStar_execution`), whose ray at the consumed site `(1, ε)` is outside `⟦⊢ Xᵢ^⊥⟧ᵒ`'s universe.
This is `LocatedCut`'s mechanism (a ray without partner survives the execution) in the model,
where `∅` is a member of `⟦Xᵢ^⊥⟧` but not of every behaviour. -/
theorem naive_cut_fails (i : Nat) :
    placed (cutLeft [] [.negAtom i] (.negAtom i)) (emptyConstellation signature) ∧
      placed (cutRight [] [.negAtom i] (.negAtom i))
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))) ∧
      ¬ sequent [.negAtom i] (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable) := by
  refine ⟨empty_placed_negAtom i _, wire_placed i (by simp), fun h => ?_⟩
  let w : SignedSite := (true, .address (1, []))
  let x : SignedSite := (false, .address (2, []))
  let z : SignedSite := (false, .address (0, []))
  have hK : oneCutWiring (.negAtom i) 1 2 = ofPairs [(w, x)] :=
    oneCutWiring_negAtom i 1 2 (by decide)
  have hW : oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      ofPairs [(siteOpposite x, z)] := by
    rw [oneLinkingVehicle_eq_ofPairs]
    rfl
  rw [hK, hW] at h
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(w, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar w x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(w, x)] _).symm
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := twoStar_execution (w := w) (x := x) (z := z) (by decide) (by decide) hMGU
  have hU := h.1.of_equiv (fun _ h => h) (a.trans b)
  have hr : (ofPairs [(w, z)]).rayRef 0 0 = some (signedRay w) := by
    rw [rayRef_ofPairs]
    rfl
  rcases hU.2 0 0 _ hr with ⟨c, ℓ, t, hℓ, -, he⟩ | hp
  · obtain ⟨-, rfl, -⟩ := siteRay_inj (b := true) (t := X) he
    obtain ⟨c', hc', hs⟩ := hℓ
    simp only [rootPlacement, List.mem_singleton] at hc'
    subst hc'
    exact absurd (StableSite.address.inj hs) (by simp)
  · exact siteRay_not_plain hp

end Naive

/-! ## Site rays with the payload `X` as wires

The obligations of `RawConstellation.WireFusion` for a wire of two site rays with the payload `X`
fused into a site ray `±ℓ(t)`: the wire's only variable is `X`, which occurs in it; `−ℓ(X)` is
linked to `+ℓ(t)`; the link's equation is `X = t`; and the fused ray `y[X := t]` of `y = ±ℓ(X)` is
`±ℓ(t)`. -/

section Wires

/-- **`y[X := t]` for `y = ±ℓ(X)` is `±ℓ(t)`.** -/
theorem wireFusedRay_siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) :
    wireFusedRay (siteRay b ℓ X) t = siteRay b ℓ t := rfl

/-- **The link of `±ℓ(X)` with `∓ℓ(t)` is `X = t`.** -/
theorem link_eq_siteRay (b b' : Bool) (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    Term.underlying (siteRay b' ℓ t) =
      Term.subst (fun _ => t) (Term.underlying (siteRay b ℓ X)) := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) =
    Term.app (.plain ℓ.colour) (fun _ => t)
  rw [PlainTerm.underlying_eq ht]

/-- **`−ℓ(X)` is linked to every `+ℓ(s)` with `s` plain.** -/
theorem dual_siteRay_negX_pos {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s) :
    Dual selectStable (siteRay false ℓ X) (siteRay true ℓ s) :=
  (dual_siteRay_iff plainTerm_X hs).mpr ⟨rfl, rfl, unifiable_X s⟩

/-- **Every `+ℓ(s)` with `s` plain is linked to `−ℓ(X)`.** -/
theorem dual_siteRay_pos_negX {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s) :
    Dual selectStable (siteRay true ℓ s) (siteRay false ℓ X) :=
  (dual_siteRay_negX_pos hs).symm

/-- **`±ℓ(X)` has the variable `X`.** -/
theorem hasVar_zero_siteRay_X {b : Bool} {ℓ : StableSite} : (siteRay b ℓ X).HasVar 0 :=
  ⟨⟨0, arity_site ℓ⟩, rfl⟩

/-- **`X` is the only variable of `±ℓ(X)`.** -/
theorem eq_zero_of_hasVar_siteRay_X {b : Bool} {ℓ : StableSite} :
    ∀ v, (siteRay b ℓ X).HasVar v → v = 0 :=
  fun _ ⟨_, h⟩ => h.symm

end Wires

/-! ## The axiom–cut step as two wire fusions

The configuration: the left premise's axiom `P = [+u(X), −k(X)]` (its leaf `k` of `A = Xᵢ^⊥`), the
cut wire `K = [+k(X), −m(X)]` (`K^pol` for `Xᵢ^⊥`, `oneCutWiring_negAtom`), a right premise `W`
whose star `jw` carries `+m(t)` at `pw`, and the rest `T` (the tests, and any other stars):
`R = ((P ⊎ K) ⊎ W) ⊎ T`. In `R`, `P` is at `0`, `K` at `4`, `W`'s star `jw` at `4 jw + 2`.
- **Fusion 1**: the wire `K` (`x = −m(X)`, `y = +k(X)`) into `W`'s ray `z = +m(t)`, with
  `y' = +k(t)`. Its identification is discharged by at most one partner: the only ray dual to
  `+k(X)` is the axiom's `−k(X)`, which is dual to `+k(t)`.
- **Fusion 2**, in the fused constellation `R₁`: the wire `P` (`x = −k(X)`, `y = +u(X)`) into
  the fused ray `+k(t)`, with `y' = +u(t)`. Its fields come from `R₁` itself: the wire's rays by
  `ref_eq`, the partner by `partner_ref`, at most one partner by `atMostOnePartner_fused`, and the
  identification from `R`'s by `ref_unfuse` (the fused ray `+k(t)` is at another site).

The one hypothesis on the whole union is at most one partner. The identification of fusion 2 is a
hypothesis on `R` (`AxiomIdentification`): every ray dual to `+u(X)` is dual to `+u(t)`. It holds
when `t = X` (derivation vehicles, `axiomIdentification_X`); for arbitrary members it is a
condition on payloads. -/

section AxiomCut

variable {u k m : SequentVertex} {W T : RawConstellation signature} {jw pw : Nat}
  {t : Term signature}

/-- **The axiom–cut configuration** `((P ⊎ K) ⊎ W) ⊎ T`, with `P = wire u k` and `K = wire k m`. -/
abbrev axiomCut (u k m : SequentVertex) (W T : RawConstellation signature) :
    RawConstellation signature :=
  (compose (wire u k) (wire k m) W).disjointUnion T

/-- **The identification of the second fusion**, stated in `R`: every ray dual to the axiom's
free end `+u(X)` is dual to `+u(t)`. -/
def AxiomIdentification (R : RawConstellation signature) (u : SequentVertex) (t : Term signature) :
    Prop :=
  ∀ (a : Nat × Nat) (v : Term signature), R.rayRef a.1 a.2 = some v →
    Dual selectStable (siteRay true (.address u) X) v →
      Dual selectStable (siteRay true (.address u) t) v

/-- With `t = X`, the identification holds trivially. -/
theorem axiomIdentification_X (R : RawConstellation signature) (u : SequentVertex) :
    AxiomIdentification R u X :=
  fun _ _ _ h => h

/-- **The axiom `P` is the star `0` of the configuration.** -/
theorem rayRef_axiomCut_axiom (q : Nat) :
    (axiomCut u k m W T).rayRef 0 q = (wire u k).rayRef 0 q := by
  simp only [RawConstellation.rayRef_disjointUnion, compose]
  rfl

/-- **The cut wire `K` is the star `4`.** -/
theorem rayRef_axiomCut_cutWire (q : Nat) :
    (axiomCut u k m W T).rayRef 4 q = (wire k m).rayRef 0 q := by
  simp only [RawConstellation.rayRef_disjointUnion, compose]
  rfl

/-- **The star `j` of the right premise `W` is the star `4 j + 2`.** -/
theorem rayRef_axiomCut_right (j q : Nat) :
    (axiomCut u k m W T).rayRef (4 * j + 2) q = W.rayRef j q := by
  simp only [RawConstellation.rayRef_disjointUnion, compose]
  have h₁ : (4 * j + 2) % 2 = 0 := by omega
  have h₂ : (4 * j + 2) / 2 % 2 = 1 := by omega
  have h₃ : (4 * j + 2) / 2 / 2 = j := by omega
  simp only [h₁, h₂, h₃, ↓reduceIte, Nat.one_ne_zero]

/-- **Fusion 1, the cut wire into the right premise**, every hypothesis discharged: the wire's
shape, the partner `+m(t)` and the plain equation `X = t` from the configuration, at most one
partner from `R`, and the identification from at most one partner (the only ray dual to
`+k(X)` is the axiom's `−k(X)`). -/
theorem axiomCut_fusion_cutWire_right
    (hW : W.rayRef jw pw = some (siteRay true (.address m) t)) (ht : PlainTerm t)
    (hone : (axiomCut u k m W T).AtMostOnePartner selectStable) :
    (axiomCut u k m W T).WireFusion
      ((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw
        (wireFusedRay (siteRay true (.address k) X) t))
      selectStable 4 1 0 (4 * jw + 2) pw 0 (siteRay false (.address m) X)
      (siteRay true (.address k) X) (siteRay true (.address m) t) t := by
  have yref : (axiomCut u k m W T).rayRef 4 0 = some (siteRay true (.address k) X) := by
    rw [rayRef_axiomCut_cutWire]; rfl
  have aref : (axiomCut u k m W T).rayRef 0 1 = some (siteRay false (.address k) X) := by
    rw [rayRef_axiomCut_axiom]; rfl
  refine RawConstellation.WireFusion.of_fuseWireAt (by omega) (by decide) rfl
    (by rw [rayRef_axiomCut_cutWire]; rfl) yref (by rw [rayRef_axiomCut_right]; exact hW)
    (dual_siteRay_negX_pos ht) hone hasVar_zero_siteRay_X eq_zero_of_hasVar_siteRay_X
    eq_zero_of_hasVar_siteRay_X ht (link_eq_siteRay false true _ ht) ?_
  intro j s hs
  -- the only partner of `+k(X)` is the axiom's `−k(X)` at `(0, 1)`
  have hd₀ : Dual selectStable (siteRay true (.address k) X) (siteRay false (.address k) X) :=
    dual_siteRay_pos_negX plainTerm_X
  have e := (RawConstellation.atMostOnePartner_iff_refs.mp hone) (4, 0) (0, 1) (j, s.index.val)
    _ _ _ yref aref s.rayRef_eq hd₀ hs
  obtain ⟨hj, hq⟩ := Prod.mk.inj e
  have h' := s.rayRef_eq
  rw [← hq] at h'
  subst hj
  have hv : s.value = siteRay false (.address k) X := Option.some.inj (h'.symm.trans aref)
  rw [hv, wireFusedRay_siteRay]
  exact dual_siteRay_pos_negX ht

/-- **Fusion 2, the axiom into the fused star**, in the constellation that fusion 1 leaves. Its
fields are read in `R₁`: the axiom's rays (`ref_eq`), the partner `+k(t)` (`partner_ref`), at most
one partner (`atMostOnePartner_fused`), and the identification, from `AxiomIdentification` in `R`
through `ref_unfuse`. -/
theorem axiomCut_fusion_axiom_fused
    (hW : W.rayRef jw pw = some (siteRay true (.address m) t)) (ht : PlainTerm t)
    (hone : (axiomCut u k m W T).AtMostOnePartner selectStable)
    (hid : AxiomIdentification (axiomCut u k m W T) u t) :
    ((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw
        (wireFusedRay (siteRay true (.address k) X) t)).WireFusion
      (((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw
        (wireFusedRay (siteRay true (.address k) X) t)).fuseWireAt 0 (4 * jw + 2) pw
          (wireFusedRay (siteRay true (.address u) X) t))
      selectStable 0 1 0 (4 * jw + 2) pw 0 (siteRay false (.address k) X)
      (siteRay true (.address u) X) (siteRay true (.address k) t) t := by
  have h₁ := axiomCut_fusion_cutWire_right hW ht hone
  have keep : ∀ q, ((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw
      (wireFusedRay (siteRay true (.address k) X) t)).rayRef 0 q =
        (axiomCut u k m W T).rayRef 0 q :=
    fun q => h₁.ref_eq (by decide) (fun hc => by omega)
  refine RawConstellation.WireFusion.of_fuseWireAt (by omega) (by decide) ?_
    (by rw [keep, rayRef_axiomCut_axiom]; rfl) (by rw [keep, rayRef_axiomCut_axiom]; rfl)
    h₁.partner_ref (dual_siteRay_negX_pos ht) h₁.atMostOnePartner_fused hasVar_zero_siteRay_X
    eq_zero_of_hasVar_siteRay_X eq_zero_of_hasVar_siteRay_X ht
    (link_eq_siteRay false true _ ht) ?_
  · unfold RawConstellation.fuseWireAt
    rw [ite_eq_right (by decide), ite_eq_right (by omega)]
    rfl
  · intro j s hs
    have hv := h₁.ref_unfuse s.rayRef_eq
    by_cases hm : j = 4 * jw + 2 ∧ s.index.val = pw
    · -- the fused ray `+k(t)` is not dual to `+u(X)`: same sign
      obtain ⟨rfl, hq⟩ := hm
      have h' := s.rayRef_eq
      rw [hq] at h'
      have hval := h₁.fused_value h'
      rw [hval, wireFusedRay_siteRay] at hs
      exact absurd hs (not_dual_colouredBy_same_sign plainTerm_X ht)
    · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm, unfuseValue_of_kept hm] at hv
      rw [wireFusedRay_siteRay]
      exact hid (j, s.index.val) _ hv hs

/-- **The axiom–cut step keeps the classes, one to one**: two `WireFusion.classBijection`s, the
second in the constellation the first leaves. So `R` has exactly one class (finitely many, none)
exactly when the twice-fused constellation has. -/
theorem axiomCut_singleClass_iff
    (hW : W.rayRef jw pw = some (siteRay true (.address m) t)) (ht : PlainTerm t)
    (hone : (axiomCut u k m W T).AtMostOnePartner selectStable)
    (hid : AxiomIdentification (axiomCut u k m W T) u t) :
    ((axiomCut u k m W T).SingleClass selectStable ↔
      (((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (siteRay true (.address k) t)).fuseWireAt
        0 (4 * jw + 2) pw (siteRay true (.address u) t)).SingleClass selectStable) ∧
    ((axiomCut u k m W T).FiniteClasses selectStable ↔
      (((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (siteRay true (.address k) t)).fuseWireAt
        0 (4 * jw + 2) pw (siteRay true (.address u) t)).FiniteClasses selectStable) :=
  ⟨(axiomCut_fusion_cutWire_right hW ht hone).singleClass_iff.trans
      (axiomCut_fusion_axiom_fused hW ht hone hid).singleClass_iff,
    (axiomCut_fusion_cutWire_right hW ht hone).finiteClasses_iff.trans
      (axiomCut_fusion_axiom_fused hW ht hone hid).finiteClasses_iff⟩

/-- **What is left**: no star at the axiom's or the wire's place, and `W`'s ray `+m(t)` replaced by
`+u(t)`: the right premise moved from the cut's leaf `m` to the axiom's other leaf `u`, beside `T`.
That is the axiom–cut reduction. -/
theorem rayRef_axiomCut_fused (hW : W.rayRef jw pw = some (siteRay true (.address m) t))
    (j q : Nat) :
    (((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (siteRay true (.address k) t)).fuseWireAt 0
        (4 * jw + 2) pw (siteRay true (.address u) t)).rayRef j q =
      if j = 0 ∨ j = 4 then none
      else if j = 4 * jw + 2 ∧ q = pw then some (siteRay true (.address u) t)
      else (axiomCut u k m W T).rayRef j q := by
  have hz : (axiomCut u k m W T).rayRef (4 * jw + 2) pw = some (siteRay true (.address m) t) := by
    rw [rayRef_axiomCut_right]; exact hW
  rw [RawConstellation.rayRef_fuseWireAt _ _ _ (by omega)]
  by_cases h0 : j = 0
  · simp [h0]
  rw [ite_eq_right h0]
  by_cases hk : j = 4 * jw + 2 ∧ q = pw
  · obtain ⟨rfl, rfl⟩ := hk
    rw [ite_eq_left ⟨rfl, rfl⟩, RawConstellation.rayRef_fuseWireAt _ _ _ (by omega),
      ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, hz,
      ite_eq_right (show ¬ (4 * jw + 2 = 0 ∨ 4 * jw + 2 = 4) by omega), ite_eq_left ⟨rfl, rfl⟩]
    rfl
  · rw [ite_eq_right hk, RawConstellation.rayRef_fuseWireAt _ _ _ (by omega)]
    by_cases h4 : j = 4
    · simp [h4]
    · rw [ite_eq_right h4, ite_eq_right hk]
      simp [h0, h4, hk]

/-- **The other order**: the cut wire `K` into the axiom first (its partner `−k(X)`, with
`t = X`, so the identification holds trivially), which leaves the axiom `[+u(X), −m(X)]`. -/
theorem axiomCut_fusion_cutWire_axiom (hone : (axiomCut u k m W T).AtMostOnePartner selectStable) :
    (axiomCut u k m W T).WireFusion
      ((axiomCut u k m W T).fuseWireAt 4 0 1 (wireFusedRay (siteRay false (.address m) X) X))
      selectStable 4 0 1 0 1 0 (siteRay true (.address k) X) (siteRay false (.address m) X)
      (siteRay false (.address k) X) X := by
  refine RawConstellation.WireFusion.of_fuseWireAt (by decide) (by decide) rfl
    (by rw [rayRef_axiomCut_cutWire]; rfl) (by rw [rayRef_axiomCut_cutWire]; rfl)
    (by rw [rayRef_axiomCut_axiom]; rfl) (dual_siteRay_pos_negX plainTerm_X) hone
    hasVar_zero_siteRay_X eq_zero_of_hasVar_siteRay_X eq_zero_of_hasVar_siteRay_X plainTerm_X
    (link_eq_siteRay true false _ plainTerm_X) ?_
  intro j s hs
  rw [wireFusedRay_siteRay]
  exact hs

/-- **Then the axiom that results, into the right premise**: the wire `[+u(X), −m(X)]` into `W`'s
ray `+m(t)`, in the constellation the first fusion leaves. Its identification is
`AxiomIdentification` again; the fused ray `−m(X)` is dual to `+u(X)` only if `u` and `m` are one
site, and then it is dual to `+u(t)` too. -/
theorem axiomCut_fusion_axiom_right
    (hW : W.rayRef jw pw = some (siteRay true (.address m) t)) (ht : PlainTerm t)
    (hone : (axiomCut u k m W T).AtMostOnePartner selectStable)
    (hid : AxiomIdentification (axiomCut u k m W T) u t) :
    ((axiomCut u k m W T).fuseWireAt 4 0 1
        (wireFusedRay (siteRay false (.address m) X) X)).WireFusion
      (((axiomCut u k m W T).fuseWireAt 4 0 1
        (wireFusedRay (siteRay false (.address m) X) X)).fuseWireAt
          0 (4 * jw + 2) pw (wireFusedRay (siteRay true (.address u) X) t))
      selectStable 0 1 0 (4 * jw + 2) pw 0 (siteRay false (.address m) X)
      (siteRay true (.address u) X) (siteRay true (.address m) t) t := by
  have h₁ := axiomCut_fusion_cutWire_axiom (u := u) (k := k) (m := m) (W := W) (T := T) hone
  refine RawConstellation.WireFusion.of_fuseWireAt (by omega) (by decide) ?_ h₁.partner_ref ?_ ?_
    (dual_siteRay_negX_pos ht) h₁.atMostOnePartner_fused hasVar_zero_siteRay_X
    eq_zero_of_hasVar_siteRay_X eq_zero_of_hasVar_siteRay_X ht
    (link_eq_siteRay false true _ ht) ?_
  · rw [h₁.partner_shape]
    rfl
  · rw [h₁.partner_other 0 (by decide), rayRef_axiomCut_axiom]
    rfl
  · rw [h₁.ref_eq (by omega) (fun hc => by omega), rayRef_axiomCut_right]
    exact hW
  · intro j s hs
    have hv := h₁.ref_unfuse s.rayRef_eq
    by_cases hm : j = 0 ∧ s.index.val = 1
    · obtain ⟨rfl, hq⟩ := hm
      have h' := s.rayRef_eq
      rw [hq] at h'
      have hval := h₁.fused_value h'
      rw [hval, wireFusedRay_siteRay] at hs ⊢
      obtain ⟨-, hum, -⟩ := (dual_siteRay_iff plainTerm_X plainTerm_X).mp hs
      rw [wireFusedRay_siteRay, hum]
      exact dual_siteRay_pos_negX ht
    · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm, unfuseValue_of_kept hm] at hv
      rw [wireFusedRay_siteRay]
      exact hid (j, s.index.val) _ hv hs

/-- **The two orders reach one constellation**: the cut wire into the axiom then the axiom into
`W`, or the cut wire into `W` then the axiom into the result. -/
theorem axiomCut_orders_agree :
    ((axiomCut u k m W T).fuseWireAt 4 0 1 (siteRay false (.address m) X)).fuseWireAt 0
        (4 * jw + 2) pw (siteRay true (.address u) t) =
      ((axiomCut u k m W T).fuseWireAt 4 (4 * jw + 2) pw (siteRay true (.address k) t)).fuseWireAt 0
        (4 * jw + 2) pw (siteRay true (.address u) t) := by
  funext j
  unfold RawConstellation.fuseWireAt
  by_cases h0 : j = 0
  · simp [h0]
  by_cases hw : j = 4 * jw + 2
  · subst hw
    have h4 : ¬ (4 * jw + 2 = 4) := by omega
    simp only [h0, h4, ↓reduceIte, Option.map_map]
    congr 1
    funext s
    simp only [Function.comp]
    congr 1
    funext q
    split <;> rfl
  · by_cases h4 : j = 4
    · have h2 : ¬ (4 * jw = 2) := by omega
      simp [h4, h2]
    · simp [h0, hw, h4]

end AxiomCut

/-! ## The cut rule for proof vehicles

The semantic corollaries of the main library's `PolarisedCutExecution`, by the model's cut-free
soundness for the MIX-free derivation that the execution theorems give. -/

section ProofVehicles

open ProofLikeStructure

variable {Γ Δ : List Formula} {A : Formula}
variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The polarised cut of two MIX-free derivations lies in `⟦⊢ Γ, Δ⟧ᵒ`.** With `d'`, `d`, `P`,
`Q` and `K^pol_A` as in `cut_execution`, `Ex(P ⊎ K^pol_A ⊎ Q)` lies in `sequent (Γ ++ Δ)`, at the
root placement of `⊢ Γ, Δ`: cut-free soundness (`oneVehicle_mem_sequent`) for the MIX-free
derivation that `cut_execution` gives, moved along the presentation (`sequent_of_equiv`). -/
theorem cut_mem_sequent (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    sequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) := by
  obtain ⟨d₀, hm₀, ⟨e⟩⟩ := cut_execution hMGU d' hm' d hm
  exact sequent_of_equiv (oneVehicle_mem_sequent d₀ hm₀) e.symm

/-- **The polarised cut of two MLL proof nets lies in `⟦⊢ Γ, Δ⟧ᵒ`.** With `L₁`, `L₂`, `P`, `Q`
and `K^pol_A` as in `cut_execution_nets`, `Ex(P ⊎ K^pol_A ⊎ Q)` lies in `sequent (Γ ++ Δ)`, at
the root placement of `⊢ Γ, Δ`: cut-free soundness (`oneVehicle_mem_sequent`) for the MIX-free
derivation that `cut_execution_nets` gives, moved along the presentation (`sequent_of_equiv`). -/
theorem cut_mem_sequent_nets {L₁ L₂ : Links}
    (hL₁ : IsLinking (A :: Γ) L₁) (hd₁ : JoinsDual (A :: Γ) L₁)
    (hc₁ : (structureOf (A :: Γ) L₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) L₂) (hd₂ : JoinsDual (A.dual :: Δ) L₂)
    (hc₂ : (structureOf (A.dual :: Δ) L₂).CorrectMLL = true) :
    sequent (Γ ++ Δ) (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) L₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) L₂))))
      selectStable) := by
  obtain ⟨d₀, hm₀, ⟨e⟩⟩ := cut_execution_nets hMGU hL₁ hd₁ hc₁ hL₂ hd₂ hc₂
  exact sequent_of_equiv (oneVehicle_mem_sequent d₀ hm₀) e.symm

end ProofVehicles

end TranscendentalSyntax.MLL.LocalisedStellar
