import Experiments.CaseTyped.ArrowQuotientUniversalProofs
import Experiments.CaseTyped.Naturals.Instances
import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Naturals.Presentations
import Experiments.CaseTyped.Naturals.SplitLemma
import Experiments.CaseTyped.Naturals.Targets

/-!
# R_c⁺ with N: a product fixture at N, `n ↦ (n, s n)`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates #555's products
(`CaseTyped.ArrowQuotientUniversal`) at N on a nontrivial pairing, as the review of #555 asks
(6176968952, item 5: "Add a nontrivial product fixture at N (e.g. n ↦ (n,s n) …), with the actual
execution relation, both projections and independence under alternative representatives"). Nothing
imports it.

**What it proves.**
- *The successor* `succ = [+i(x), −o(s(x))]` (`Naturals.Fixtures.succArrow`) is a case-defined arrow
  `N → N`, relating every number `n` to `s n` and nothing else
  (`arrowQuotientDistributive_succArrow`).
- *The fixture* (`arrowQuotientDistributive_fixtureSuccPair`): the pairing `⟨1, succ⟩ : N → N × N`
  of the identity star and the successor, `n ↦ (n, s n)`.
  - With `HMGU`, a pairing execution exists.
  - *Its actual execution relation*: every pairing execution is a case-defined arrow
    `N → N × N` relating each number `n` to `pair(n, s n)` and nothing else.
  - *Both projections, through actual cuts*: every execution of its cut against `π₁` is `≃_c` to the
    identity star and relates `n` to `n`; every execution of its cut against `π₂` is `≃_c` to
    `succ` and relates `n` to `s n`.
  - *Independence under alternative representatives*: for every representative `f'` of the identity
    class and `g'` of the successor's, every pairing execution of `f'` and `g'` is `≃_c` to it, so
    it has its class; and the chosen pairing of the two classes is its class.
- *A concrete alternative representative*: IK's split identity `η_N = [0 ↦ 0 | s(x) ↦ s(x)]`
  (`arrowQuotientDistributive_etaNat`), written out as two cells, is a case-defined arrow `N → N`
  `≃_c` to the identity star (`arrowQuotientDistributive_etaNat_equivC`), and every pairing
  execution of `η_N` and `succ` is `≃_c` to every one of the identity and `succ`, with the relation
  `n ↦ pair(n, s n)` (`arrowQuotientDistributive_fixtureEtaSuccPair`).

**Source contract.** The review of #555 (6176968952), item 5, quoted above; #555's description: "the
product identity on 1 × 1 is a weak regression". IK's report, l. 337: "[z, s]∘u executes to
[0 ↦ 0 | s(x) ↦ s(x)] = η_N ≃_c id", for `η_N`. Read-only in the Gate 0 notes
(reports/IK-final-report.md). `Fixtures.succArrow` is `CaseTyped.Naturals.Targets`' calibration
arrow.

**What is not claimed.** That these fixtures exhaust the product statements; the optional fixture
`(n, zero/successor discriminator)`; anything beyond the statements calibrated.

**Choices made here.**
- *The module is in the naturals scope*: the brief's base name `CaseTyped.ArrowQuotientDistributive
  Calibration` could not import N's signature, the base importing no extension.
- *The alternative representative is IK's `η_N`*, written out as a split of two cells
  (`Naturals.cellSplit`), the second with the generic point's context.

**Choice.** `Classical.choice` enters through IC6, D1-b, the pairing's lemmas and the mention of
executions; `arrowQuotientDistributive_etaNat` uses none.

**Ledger** (plan §4). Scope: naturals. Calibration: `arrowQuotientDistributive_etaNat` (G3.PM,
data); `arrowQuotientDistributive_succArrow` and `arrowQuotientDistributive_etaNat_equivC` (G3.PM,
given S0.* and S3.N); `arrowQuotientDistributive_fixtureSuccPair` and
`arrowQuotientDistributive_fixtureEtaSuccPair` (G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and
S3.N).

**Imports.** `CaseTyped.ArrowQuotientUniversalProofs`, for #555's products (`pairing_caseArrow`,
`pairing_beta`, `pairing_congr`, `pairings_at`, `pair_ofRep`, `rel_total`, `isValue_of_rel`,
`caseArrow_projArrow`), and through it the owner (`arrowQuotientLemmaA_at`,
`arrowQuotientSeparation_at`, `arrowQuotientIdentity_at`, `arrowQuotientRel_idArrow`), the one-star
arrows (`caseArrow_twoRayStar_at`, `arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`) and the
generic point; `CaseTyped.Naturals.Instances`, for `natOracle` and `SortCode.nat`;
`CaseTyped.Naturals.InternalCompletenessAt`, for `isValue_natValue`;
`CaseTyped.Naturals.Presentations`, for `cellSplit`, `caseArrow_cellSplit` and
`arrowRel_cellSplit_iff`; `CaseTyped.Naturals.SplitLemma`, for
`unifiable_numeral_succIter_var_iff`, and through it N's constructors (`isValue_nat_iff`,
`instanceSet_numeral_iff`, `instanceSet_succIter_var_iff`, `inTWith_succTerm`,
`isValue_zeroTerm`); `CaseTyped.Naturals.Targets`, for `Fixtures.succArrow`. Not the module of
`distributiveNat`, whose declarations it does not use. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The successor -/

/-- **The successor is a case-defined arrow `N → N`, relating `n` to `s n`** (calibration; ledger
G3.PM, given S0.* and S3.N): a one-star arrow (`caseArrow_twoRayStar_at`) whose guard is the
generic point and whose output `s(x)` has its one variable; its relation by `arrowRel_twoRayStar`
and `arrowRel_twoRayStar_inv`. An equality of relations. -/
theorem arrowQuotientDistributive_succArrow :
    CaseArrow (arrowQuotientTyping sortNat sortNat) 0 1 Fixtures.succArrow ∧
      ∀ x y, arrowQuotientRel sortNat sortNat Fixtures.succArrow x y ↔
        IsValue natSignature sortNat x ∧ y = succTerm x := by
  have hinh : SortInhabited natSignature sortNat := ⟨_, isValue_natValue sortNat⟩
  have hX := inT_genericPoint hinh
  refine ⟨caseArrow_twoRayStar_at isValue_natValue rfl rfl hX (inTWith_succTerm hX)
    (fun _ hx => by obtain ⟨_, hx⟩ := hx; exact hx)
    fun v hv => (instanceSet_genericPoint_iff hinh v).mpr hv, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · have hv := (ArrowQuotientUniversal.isValue_of_rel h).1
    obtain ⟨σ, rfl, rfl⟩ := arrowRel_twoRayStar_inv h
    exact ⟨hv, rfl⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff hinh x).mpr hx
    exact arrowRel_twoRayStar (κ := arrowQuotientTyping sortNat sortNat) (a := 0) (b := 1) rfl rfl
      hX (inTWith_succTerm hX) hσ

/-! ## The fixture `n ↦ (n, s n)` -/

/-- **The pairing `⟨1, succ⟩ : N → N × N`, `n ↦ (n, s n)`: its execution relation, both
projections through actual cuts, and independence under alternative representatives**
(calibration; ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and S3.N; the review of #555,
6176968952, item 5), at N's sort oracle, code and values:
1. *existence*: with `HMGU`, the identity star and `succ` have a pairing execution (#555's
   `pairings_at`);
2. *its actual execution relation*: every pairing execution `P` is a case-defined arrow
   `N → N × N` relating each number `n` to `pair(n, s n)`, and nothing else (#555's
   `pairing_caseArrow`);
3. *both projections, through actual cuts*: every execution of the wired cut of `P` against `π₁`
   is `≃_c` to the identity star and relates `n` to `n`, and every one against `π₂` is `≃_c` to
   `succ` and relates `n` to `s n` (#555's `pairing_beta`, Lemma A);
4. *independence under alternative representatives*: for case-defined `f' ≃_c 1` and
   `g' ≃_c succ`, every pairing execution of `f'` and `g'` is `≃_c` to `P` (#555's
   `pairing_congr`), and at every proof of the statements that the chosen pairing reads, the
   chosen pairing of their classes is the class of `P` (#555's `pair_ofRep`).

`HMGU` is a hypothesis of clause 1 only. -/
theorem arrowQuotientDistributive_fixtureSuccPair :
    (HMGU → ∃ P, PairingExecution 0 Fixtures.idArrow Fixtures.succArrow P) ∧
    ∀ P, PairingExecution 0 Fixtures.idArrow Fixtures.succArrow P →
      CaseArrow (arrowQuotientTyping sortNat (.prod sortNat sortNat)) 0 1 P ∧
      (∀ x y, arrowQuotientRel sortNat (.prod sortNat sortNat) P x y ↔
        IsValue natSignature sortNat x ∧ y = pairTerm x (succTerm x)) ∧
      (∀ E, CompositeExecution 1 P (projArrow false) E →
        EquivC (arrowLocation (arrowQuotientTyping sortNat sortNat) 0 1) E Fixtures.idArrow ∧
          ∀ x y, arrowQuotientRel sortNat sortNat E x y ↔ IsValue natSignature sortNat x ∧ y = x) ∧
      (∀ E, CompositeExecution 1 P (projArrow true) E →
        EquivC (arrowLocation (arrowQuotientTyping sortNat sortNat) 0 1) E Fixtures.succArrow ∧
          ∀ x y, arrowQuotientRel sortNat sortNat E x y ↔
            IsValue natSignature sortNat x ∧ y = succTerm x) ∧
      ∀ (f' g' : ArrowQuotientRep sortNat sortNat),
        EquivC (arrowLocation (arrowQuotientTyping sortNat sortNat) 0 1) f'.1 Fixtures.idArrow →
        EquivC (arrowLocation (arrowQuotientTyping sortNat sortNat) 0 1) g'.1 Fixtures.succArrow →
        (∀ P', PairingExecution 0 f'.1 g'.1 P' →
          EquivC (arrowLocation (arrowQuotientTyping sortNat (.prod sortNat sortNat)) 0 1) P' P) ∧
        ∀ (hpc : ArrowQuotientUniversal.PairingClassesAt natSignature)
          (hpk : ArrowQuotientUniversal.PairingClosureAt natSignature)
          (hPc : CaseArrow (arrowQuotientTyping sortNat (.prod sortNat sortNat)) 0 1 P),
          ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientHom.ofRep f')
            (ArrowQuotientHom.ofRep g') = ArrowQuotientHom.ofRep ⟨P, hPc⟩ := by
  have hd := isValue_natValue
  have hid := arrowQuotientIdentity_at hd sortNat
  obtain ⟨hsc, hsrel⟩ := arrowQuotientDistributive_succArrow
  refine ⟨fun hMGU => ArrowQuotientUniversal.pairings_at hMGU natOracle SortCode.nat hd sortNat
    sortNat sortNat ⟨_, hid⟩ ⟨_, hsc⟩, fun P hP => ?_⟩
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat hd
  obtain ⟨hPc, hPrel⟩ :=
    ArrowQuotientUniversal.pairing_caseArrow natOracle SortCode.nat hd hid hsc hP
  have hβ := ArrowQuotientUniversal.pairing_beta natOracle SortCode.nat hd hA hid hsc hP
  have hrel : ∀ x y, arrowQuotientRel sortNat (.prod sortNat sortNat) P x y ↔
      IsValue natSignature sortNat x ∧ y = pairTerm x (succTerm x) := fun x y => by
    rw [hPrel]
    constructor
    · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
      obtain ⟨rfl, hx⟩ := (arrowQuotientRel_idArrow sortNat x e₁).mp h₁
      obtain ⟨-, rfl⟩ := (hsrel x e₂).mp h₂
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, succTerm x, rfl, (arrowQuotientRel_idArrow sortNat x x).mpr ⟨rfl, hx⟩,
        (hsrel x _).mpr ⟨hx, rfl⟩⟩
  refine ⟨hPc, hrel, fun E hE => ?_, fun E hE => ?_, fun f' g' hf' hg' => ⟨fun P' hP' => ?_, ?_⟩⟩
  · have he := hβ.1 E hE
    obtain ⟨hEc, -⟩ := hA sortNat (.prod sortNat sortNat) sortNat ⟨P, hPc⟩
      ⟨_, ArrowQuotientUniversal.caseArrow_projArrow hd false sortNat sortNat⟩ E hE
    refine ⟨he, fun x y => (((arrowQuotientSeparation_at natOracle sortNat sortNat ⟨E, hEc⟩
      ⟨_, hid⟩).mp he) x y).trans ?_⟩
    rw [arrowQuotientRel_idArrow]
    exact ⟨fun ⟨h, hx⟩ => ⟨hx, h.symm⟩, fun ⟨hx, h⟩ => ⟨h.symm, hx⟩⟩
  · have he := hβ.2 E hE
    obtain ⟨hEc, -⟩ := hA sortNat (.prod sortNat sortNat) sortNat ⟨P, hPc⟩
      ⟨_, ArrowQuotientUniversal.caseArrow_projArrow hd true sortNat sortNat⟩ E hE
    exact ⟨he, fun x y => (((arrowQuotientSeparation_at natOracle sortNat sortNat ⟨E, hEc⟩
      ⟨_, hsc⟩).mp he) x y).trans (hsrel x y)⟩
  · exact ArrowQuotientUniversal.pairing_congr natOracle SortCode.nat hd f'.2 hid g'.2 hsc hf' hg'
      hP' hP
  · intro hpc hpk _
    have e₁ : ArrowQuotientHom.ofRep f' = ArrowQuotientHom.ofRep ⟨Fixtures.idArrow, hid⟩ :=
      Quotient.sound hf'
    have e₂ : ArrowQuotientHom.ofRep g' = ArrowQuotientHom.ofRep ⟨Fixtures.succArrow, hsc⟩ :=
      Quotient.sound hg'
    rw [e₁, e₂]
    exact ArrowQuotientUniversal.pair_ofRep hpc hpk natOracle SortCode.nat hd ⟨_, hid⟩ ⟨_, hsc⟩ hP

/-! ## A concrete alternative representative: IK's `η_N` -/

/-- **IK's split identity `η_N = [0 ↦ 0 | s(x) ↦ s(x)]`** (calibration; ledger G3.PM, data; IK
report l. 337): the split (`cellSplit`) of two cells, `0` with no variable and `s(x)` with the
generic point's context `x : N`, each guard its own output. No choice. -/
def arrowQuotientDistributive_etaNat : RawConstellation signature :=
  cellSplit [((fun _ => none : SortCtx natSignature), zeroTerm, zeroTerm),
    (genericCtx sortNat, succTerm X, succTerm X)]

/-- **`η_N` is a case-defined arrow `N → N`, `≃_c` to the identity star** (calibration; ledger
G3.PM, given S0.* and S3.N; IK report l. 337, "η_N ≃_c id"): its cells are typed, their guards `0`
and `s(x)` do not unify (`unifiable_numeral_succIter_var_iff`) and cover every number
(`isValue_nat_iff`), and each output is its guard, so it is case-defined (`caseArrow_cellSplit`)
with a relation inside the diagonal (`arrowRel_cellSplit_iff`), total by IC6; D1-b gives `≃_c`. -/
theorem arrowQuotientDistributive_etaNat_equivC :
    CaseArrow (arrowQuotientTyping sortNat sortNat) 0 1 arrowQuotientDistributive_etaNat ∧
      EquivC (arrowLocation (arrowQuotientTyping sortNat sortNat) 0 1)
        arrowQuotientDistributive_etaNat Fixtures.idArrow := by
  have hd := isValue_natValue
  have hinh : SortInhabited natSignature sortNat := ⟨_, isValue_zeroTerm⟩
  have hcells : ∀ c ∈ [((fun _ => none : SortCtx natSignature), zeroTerm, zeroTerm),
      (genericCtx sortNat, succTerm X, succTerm X)],
      InT natSignature c.1 sortNat c.2.1 ∧ InT natSignature c.1 sortNat c.2.2 ∧
        ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨InTWith.mono (fun _ _ h => h.elim) isValue_zeroTerm,
        InTWith.mono (fun _ _ h => h.elim) isValue_zeroTerm, fun _ hx => hx⟩
    · rcases List.mem_singleton.mp hc with rfl
      exact ⟨inTWith_succTerm (inT_genericPoint hinh), inTWith_succTerm (inT_genericPoint hinh),
        fun _ hx => hx⟩
  have hdis : DisjointFamily natSignature
      ([((fun _ => none : SortCtx natSignature), zeroTerm, zeroTerm),
        (genericCtx sortNat, succTerm X, succTerm X)].map fun c => (c.1, c.2.1)) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) .nil)
    intro g hg hu
    rcases List.mem_singleton.mp hg with rfl
    exact absurd ((unifiable_numeral_succIter_var_iff (n := 0) (k := 1) (y := 0)).mp hu)
      (by decide)
  have hex : ExhaustiveFamily natSignature sortNat
      ([((fun _ => none : SortCtx natSignature), zeroTerm, zeroTerm),
        (genericCtx sortNat, succTerm X, succTerm X)].map fun c => (c.1, c.2.1)) := by
    intro v hv
    obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hv
    cases n with
    | zero => exact ⟨_, List.mem_cons_self ..,
        (instanceSet_numeral_iff (Γ := fun _ => none) (n := 0)).mpr rfl⟩
    | succ m =>
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          (instanceSet_succIter_var_iff (n := 1) (y := 0) rfl).mpr ⟨m, by rw [Nat.add_comm]⟩⟩
  have hc : CaseArrow (arrowQuotientTyping sortNat sortNat) 0 1 arrowQuotientDistributive_etaNat :=
    caseArrow_cellSplit hd rfl rfl hcells hdis hex
  have hdiag : ∀ x y, arrowQuotientRel sortNat sortNat arrowQuotientDistributive_etaNat x y →
      y = x := fun x y h => by
    obtain ⟨c, hc', σ, -, rfl, rfl⟩ := (arrowRel_cellSplit_iff hd rfl rfl hcells).mp h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rfl
    · rcases List.mem_singleton.mp hc' with rfl
      rfl
  refine ⟨hc, (arrowQuotientSeparation_at natOracle sortNat sortNat ⟨_, hc⟩
    ⟨_, arrowQuotientIdentity_at hd sortNat⟩).mpr fun x y => ?_⟩
  rw [arrowQuotientRel_idArrow]
  constructor
  · intro h
    exact ⟨(hdiag x y h).symm, (ArrowQuotientUniversal.isValue_of_rel h).1⟩
  · rintro ⟨rfl, hx⟩
    obtain ⟨y, hy⟩ := ArrowQuotientUniversal.rel_total hd hc.1.toRcShaped hc.2 x hx
    obtain rfl := hdiag x y hy
    exact hy

/-- **The pairing of `η_N` and `succ` is the pairing of the identity and `succ`** (calibration;
ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and S3.N; the review of #555, 6176968952,
item 5, "independence under alternative representatives"): with `HMGU`, `η_N` and `succ` have a
pairing execution; and every pairing execution of `η_N` and `succ` is `≃_c` to every one of the
identity star and `succ`, and relates `n` to `pair(n, s n)`: the fixture's clause 4 at a written-out
representative with two stars (`arrowQuotientDistributive_etaNat_equivC`). -/
theorem arrowQuotientDistributive_fixtureEtaSuccPair :
    (HMGU → ∃ P', PairingExecution 0 arrowQuotientDistributive_etaNat Fixtures.succArrow P') ∧
    ∀ P P', PairingExecution 0 Fixtures.idArrow Fixtures.succArrow P →
      PairingExecution 0 arrowQuotientDistributive_etaNat Fixtures.succArrow P' →
        EquivC (arrowLocation (arrowQuotientTyping sortNat (.prod sortNat sortNat)) 0 1) P' P ∧
          ∀ x y, arrowQuotientRel sortNat (.prod sortNat sortNat) P' x y ↔
            IsValue natSignature sortNat x ∧ y = pairTerm x (succTerm x) := by
  have hd := isValue_natValue
  obtain ⟨hηc, hη⟩ := arrowQuotientDistributive_etaNat_equivC
  obtain ⟨hsc, -⟩ := arrowQuotientDistributive_succArrow
  refine ⟨fun hMGU => ArrowQuotientUniversal.pairings_at hMGU natOracle SortCode.nat hd sortNat
    sortNat sortNat ⟨_, hηc⟩ ⟨_, hsc⟩, fun P P' hP hP' => ?_⟩
  have h := (arrowQuotientDistributive_fixtureSuccPair.2 P hP).2.2.2.2 ⟨_, hηc⟩ ⟨_, hsc⟩ hη
    (fun _ _ => Iff.rfl)
  have hPP := h.1 P' hP'
  obtain ⟨hP'c, -⟩ := ArrowQuotientUniversal.pairing_caseArrow natOracle SortCode.nat hd hηc hsc hP'
  refine ⟨hPP, fun x y => ?_⟩
  have hPc := (arrowQuotientDistributive_fixtureSuccPair.2 P hP).1
  exact ((arrowQuotientSeparation_at natOracle sortNat (.prod sortNat sortNat) ⟨P', hP'c⟩
    ⟨P, hPc⟩).mp hPP x y).trans ((arrowQuotientDistributive_fixtureSuccPair.2 P hP).2.1 x y)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
