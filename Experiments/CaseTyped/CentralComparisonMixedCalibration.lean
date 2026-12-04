import Experiments.CaseTyped.CentralComparisonTwist

/-!
# R_c⁺: H8-12e's mixed cocycle, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the last fixture of the statement-first
specification `CaseTyped.CentralComparison` (the review of #556, review 6177271465, item 6),
H8-12e's mixed cocycle, by `CentralComparison.fixtureMixed_holds`, as stated there: through #563's
equivalence, #567's normalisation and the twist of `CaseTyped.CentralComparisonTwist`. No module
imports it. The tests are computed by the kernel (`decide +kernel`), with no `native_decide`.

**What it proves.** At the tables `mixed`, checked, with `StrictLaws` and the coordinates
`c(1, 1)`, `b_s(1)` and `t_(s,s)(0)` (computed):
- *the decoded total category* has one point and four arrows `(u, h)`, each fixed by its index
  `2u + h` (`CentralComparisonTwist.eq_of_mixedIndex`): `0` the identity, `1` the vertical arrow
  `V_1`, `2` the lift `ℓ_s`, `3` the arrow `(s, 1)`;
- *512 compositors with normal units* (`mixed_compositors`): `0` at the seven pairs with an
  identity and free at the other nine, those of the binary tuples of length nine, each once;
- *8 factorisation-normal forms* (`mem_mixedNormalForms`): by #563's equivalence, the decodings
  of the eight codes below `2`, all admitted, their laws computed on #540's generated forms;
- *16 cocycles, two over each form* (`mixed_normalUnits`, `mixed_twoOver`): a cochain that
  vanishes at the vertical arrows and the lifts is fixed by its value at `(s, 1)`
  (`eq_mixedCochain`), so by the twist the normal-unit pseudofunctors are the twists of the eight
  forms by `mixedCochain 0` and `mixedCochain 1`, and those over `F` the two twists of `F`;
- *the two normalisations apart* (`mixed_apart`): a twist by `mixedCochain 1` is normal-unit, not
  factorisation-normal and not its normalisation, and decoding after encoding its normalisation
  gives the normalisation (#567's `centralComparison_normalisation_holds`).

**Source contract.**
- H8-12 (#58 record 7341647813), §e, l. 23: "∫A=B(C2×C2). β is normalized 2-cocycle c on
  G=C2×C2 … For F2 coefficients define cochain b(g,x)=c((0,x),(g,0)); c_N=c+δb"; l. 31:
  "enumerated all 512 normal-unit 2-cochain candidates on C2² (nine bits), 16 cocycles;
  normalization yields eight triples, each with two original tables, two distinct coboundaries".
- H8-13 (#58 record 7341828593), l. 53: "Replayed H8-12 mixed fixture: 512 normalized-unit cocycle
  candidates, 16 valid, 8 factorization-normal forms"; porter H8G's report on #567
  (h8g-report-left.md, l. 6): "two `β` over each form, since `B` is free only at the arrow
  `(s, 1)`"; the review of #556, item 6: "Use H8-13's C2 and C3 splitting obstruction and mixed
  cocycle".
- As stated: #563's `mixed`, `fixtureMixed` and `centralComparison_equivalence_holds`; #567's
  `centralComparison_normalisation_holds`, `normalise_normalUnit` and
  `normalise_factorisationNormal`; #544's `validateStrict_iff`; #556's `check_of_validate`,
  `codeOf` with its record lemmas, and `admitted_value_iff`; #540's `Tables.forms_zeroAt_iff`;
  #535's `tuplesBelow`, `mem_tuplesBelow_cons`, `length_tuplesBelow` and `nodup_tuplesBelow`.

**The numbers, and their standing.** All [Lean]: H8-12e's 512, 16, 8 and two over each (l. 31),
counts of compositors and of pseudofunctor data, objects, not classes up to icons or cohomology.

**What is not claimed.** Nothing beyond the fixture: that the eight forms are `a xy + m gy + t gh`
(H8-12e) is not stated by it and not proved, and no cohomology is computed; no comparison of
mapping bicategories, nothing for an arbitrary `W`, no classification up to icons or cohomology;
no stellar execution; nothing about dependent or higher types, identity types or univalence; no
item of C3, B1.5 or H8 is closed.

**Choices made here.**
- *Arrows by their index* `2u + h`, the point being unique, with no case analysis on structures.
- *The compositors as binary tuples of length nine*, #535's `tuplesBelow` at the bounds `2`: at
  the arrows of indices `i, j ≥ 1`, the digit `3(i − 1) + (j − 1)`.
- *The cocycles are not enumerated*: the sixteen are the twists of the eight forms, and the kernel
  decides the laws of the eight codes only. Admission is read through #556's
  `CentralBundles.admitted_value_iff`, the clause of `centralBundles_classes` without choice.

**Duplication.** #567's calibration may not be imported, so two of its lemmas are redone:
`mem_tuplesBelow_replicate` is #567's `CentralComparisonGate.mem_vectors` for #535's
`tuplesBelow`, and `mem_mixedNormalForms` with `nodup_mixedNormalForms` do the work of #567's
`CentralComparisonGate.counts_of_codes` at one table.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Calibration, proved: `fixtureMixed_holds`, with the fixture's
row, which is now proved (G1.rel, given S0.* and L.encoding), and its lemmas (L.encoding).
Calibration, target, as fixture data: `Compositor`, `mixedIndex`, `mixedArrow`,
`compositorOfBits`, `compositorDigits`, `mixedCode`, `mixedNormalForms` and `mixedCochain`
(L.encoding).

**Imports.** `CaseTyped.CentralComparisonTwist`, and through it #567's
`CaseTyped.CentralComparisonGate`, #563's proofs and #535's to #556's modules. No calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralComparisonTwist

open CentralLaws CentralTables CentralBundles CentralTwoCategories CentralComparison
  CentralComparisonGate

/-! ## 1. Tuples below one bound -/

/-- **The tuples of a length below one bound** (calibration; ledger L.encoding): the members of
#535's `tuplesBelow` at the bounds `b, …, b` are the lists of that length with entries below `b`;
at `b = 2`, the binary tuples. -/
theorem mem_tuplesBelow_replicate (b : Nat) : ∀ (n : Nat) (u : List Nat),
    u ∈ tuplesBelow (List.replicate n b) ↔ u.length = n ∧ ∀ x ∈ u, x < b
  | 0, u => by
    show u ∈ [[]] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton.mp h]
      exact ⟨rfl, fun _ hx => nomatch hx⟩
    · rintro ⟨hl, -⟩
      exact List.mem_singleton.mpr (List.eq_nil_of_length_eq_zero hl)
  | n + 1, u => by
    rw [List.replicate_succ, mem_tuplesBelow_cons]
    constructor
    · rintro ⟨k, u', hk, hu', rfl⟩
      obtain ⟨hl, hb⟩ := (mem_tuplesBelow_replicate b n u').mp hu'
      refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk
      · exact hb x hx'
    · rintro ⟨hl, hb⟩
      cases u with
      | nil => exact absurd hl (by rw [List.length_nil]; exact Nat.noConfusion)
      | cons x u' =>
        exact ⟨x, u', hb x List.mem_cons_self, (mem_tuplesBelow_replicate b n u').mpr
          ⟨Nat.succ.inj hl, fun y hy => hb y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

/-! ## 2. The decoded mixed tables -/

section Mixed

variable {C : Checked}

/-- **The sizes and identities of the mixed tables** (calibration; ledger L.encoding; H8-12e,
l. 23: "Γ=V=BC2, E constant BC2"): one object, one point, two 1-cells, two arrows, the modulus
`2`, three coordinates, and the identities numbered `0`. Computed. -/
theorem mixed_facts (hC : C.tables = mixed) :
    objects C.tables = 1 ∧ C.tables.points = 1 ∧ C.tables.cells1 = 2 ∧ C.tables.arrows = 2 ∧
      C.tables.modulus = 2 ∧ C.tables.coordinates.length = 3 ∧ C.tables.ident1 0 = 0 ∧
        C.tables.ident 0 = 0 := by
  rw [hC]
  exact ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, rfl⟩

/-- **Two numbers below `1` are equal** (calibration; ledger L.encoding). -/
theorem fin_eq_of_one {n : Nat} (hn : n = 1) (x y : Fin n) : x = y :=
  Fin.ext (by have := x.isLt; have := y.isLt; omega)

/-- **The compositors of decoded tables, as functions** (calibration; ledger L.encoding): a value
in `Z/m` at each composable pair of total arrows, the type of the fixture's compositors. -/
abbrev Compositor (C : Checked) : Type :=
  (g f : TotalArrow (decodeBase C) (decodeAction C)) → g.point = (decodeAction C).tgt f.arrow →
    Fin C.tables.modulus

/-- **The index of a total arrow** (calibration; ledger L.encoding; H8-12e, l. 23: "Write (g,x)
base/fibre"): `2u + h` for the arrow `(u, h)` of decoded tables. -/
def mixedIndex (f : TotalArrow (decodeBase C) (decodeAction C)) : Nat :=
  2 * Fin.val f.cell + Fin.val f.arrow

/-- **The total arrow of an index at the mixed tables** (calibration; ledger L.encoding): from
the one point, the 1-cell `⌊i/2⌋` and the arrow `i mod 2`, for `i` read modulo `4`. -/
def mixedArrow (hC : C.tables = mixed) (i : Nat) : TotalArrow (decodeBase C) (decodeAction C) :=
  have h := mixed_facts hC
  ⟨⟨0, by omega⟩, ⟨i % 4 / 2, by omega⟩, ⟨i % 2, by omega⟩, fin_eq_of_one h.1 _ _,
    fin_eq_of_one h.2.1 _ _⟩

/-- **The index of the arrow of an index** (calibration; ledger L.encoding). -/
theorem mixedIndex_arrow (hC : C.tables = mixed) (i : Nat) :
    mixedIndex (mixedArrow hC i) = i % 4 := by
  show 2 * (i % 4 / 2) + i % 2 = i % 4
  omega

/-- **An index is below `4`** (calibration; ledger L.encoding). -/
theorem mixedIndex_lt (hC : C.tables = mixed) (f : TotalArrow (decodeBase C) (decodeAction C)) :
    mixedIndex f < 4 := by
  have h := mixed_facts hC
  have := Fin.isLt f.cell
  have := Fin.isLt f.arrow
  show 2 * Fin.val f.cell + Fin.val f.arrow < 4
  omega

/-- **A total arrow of the mixed tables is determined by its index** (calibration; ledger
L.encoding): its point is the only one, and `2u + h` gives `u` and `h`, both below `2`. -/
theorem eq_of_mixedIndex (hC : C.tables = mixed) {f g : TotalArrow (decodeBase C) (decodeAction C)}
    (e : mixedIndex f = mixedIndex g) : f = g := by
  have h := mixed_facts hC
  have := Fin.isLt f.point
  have := Fin.isLt g.point
  have := Fin.isLt f.arrow
  have := Fin.isLt g.arrow
  have e' : 2 * Fin.val f.cell + Fin.val f.arrow = 2 * Fin.val g.cell + Fin.val g.arrow := e
  exact TotalArrow.ext (Fin.ext (by omega)) (Fin.ext (by omega)) (Fin.ext (by omega))

/-- **Any two total arrows of the mixed tables are composable** (calibration; ledger
L.encoding): there is one point. -/
theorem mixed_composable (hC : C.tables = mixed)
    (g f : TotalArrow (decodeBase C) (decodeAction C)) : g.point = (decodeAction C).tgt f.arrow :=
  fin_eq_of_one (mixed_facts hC).2.1 _ _

/-- **The identity has index `0`** (calibration; ledger L.encoding): its 1-cell and its arrow are
the identities, numbered `0`. -/
theorem mixedIndex_identity (hC : C.tables = mixed) (hG : (decodeBase C).IsStrict)
    (hA : (decodeAction C).IsStrict) (a : (decodeAction C).Point) :
    mixedIndex (TotalArrow.identity hG hA a) = 0 := by
  have h := mixed_facts hC
  have h₁ : Fin.val ((decodeAction C).over a) = 0 := by
    have := Fin.isLt ((decodeAction C).over a)
    omega
  have h₂ : Fin.val a = 0 := by
    have := Fin.isLt a
    omega
  show 2 * C.tables.ident1 (Fin.val ((decodeAction C).over a)) + C.tables.ident (Fin.val a) = 0
  rw [h₁, h₂, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

/-- **A vertical arrow has the index of its arrow** (calibration; ledger L.encoding). -/
theorem mixedIndex_vertical (hC : C.tables = mixed) (hG : (decodeBase C).IsStrict)
    (hA : (decodeAction C).IsStrict) (h : (decodeAction C).Arrow) :
    mixedIndex (TotalArrow.vertical hG hA h) = Fin.val h := by
  have hf := mixed_facts hC
  have h₁ : Fin.val ((decodeAction C).over ((decodeAction C).src h)) = 0 := by
    have := Fin.isLt ((decodeAction C).over ((decodeAction C).src h))
    omega
  show 2 * C.tables.ident1 (Fin.val ((decodeAction C).over ((decodeAction C).src h))) +
    Fin.val h = Fin.val h
  rw [h₁, hf.2.2.2.2.2.2.1]
  omega

/-- **A lift has twice the index of its 1-cell** (calibration; ledger L.encoding). -/
theorem mixedIndex_lift (hC : C.tables = mixed) (hA : (decodeAction C).IsStrict)
    (u : (decodeBase C).Cell1) (a : (decodeAction C).Point)
    (ha : (decodeAction C).over a = (decodeBase C).src1 u) :
    mixedIndex (TotalArrow.lift hA u a ha) = 2 * Fin.val u := by
  have hf := mixed_facts hC
  have h₁ : Fin.val ((decodeAction C).actPoint u a) = 0 := by
    have := Fin.isLt ((decodeAction C).actPoint u a)
    omega
  show 2 * Fin.val u + C.tables.ident (Fin.val ((decodeAction C).actPoint u a)) = 2 * Fin.val u
  rw [h₁, hf.2.2.2.2.2.2.2]
  omega

/-! ## 3. The 512 compositors with normal units -/

/-- **A compositor of the mixed tables from nine binary digits** (calibration; ledger L.encoding;
H8-12e, l. 31: "all 512 normal-unit 2-cochain candidates on C2² (nine bits)"): `0` at a pair with
an identity, and otherwise the digit at `3(i − 1) + (j − 1)`, for the indices `i` and `j` of the
two arrows, read in `Z/m`. -/
def compositorOfBits (hm : 0 < C.tables.modulus) (v : List Nat) : Compositor C := fun g f _ =>
  if mixedIndex g = 0 ∨ mixedIndex f = 0 then ⟨0, hm⟩
  else ⟨v.getD (3 * (mixedIndex g - 1) + (mixedIndex f - 1)) 0 % C.tables.modulus,
    Nat.mod_lt _ hm⟩

/-- **The nine digits of a compositor of the mixed tables** (calibration; ledger L.encoding): its
values at the pairs of arrows that are not identities, in the order of `compositorOfBits`. -/
def compositorDigits (hC : C.tables = mixed) (κ : Compositor C) : List Nat :=
  (List.range 9).map fun k =>
    Fin.val (κ (mixedArrow hC (k / 3 + 1)) (mixedArrow hC (k % 3 + 1)) (mixed_composable hC _ _))

/-- **A compositor from digits is `0` at a pair with an identity** (calibration; ledger
L.encoding). -/
theorem val_compositorOfBits_zero (hm : 0 < C.tables.modulus) (v : List Nat)
    {g f : TotalArrow (decodeBase C) (decodeAction C)} (h : g.point = (decodeAction C).tgt f.arrow)
    (hz : mixedIndex g = 0 ∨ mixedIndex f = 0) : Fin.val (compositorOfBits hm v g f h) = 0 := by
  unfold compositorOfBits
  rw [ite_eq_left hz]

/-- **A compositor from digits reads its digit at a pair with no identity** (calibration; ledger
L.encoding). -/
theorem val_compositorOfBits (hm : 0 < C.tables.modulus) (v : List Nat)
    {g f : TotalArrow (decodeBase C) (decodeAction C)} (h : g.point = (decodeAction C).tgt f.arrow)
    (hz : ¬(mixedIndex g = 0 ∨ mixedIndex f = 0)) :
    Fin.val (compositorOfBits hm v g f h) =
      v.getD (3 * (mixedIndex g - 1) + (mixedIndex f - 1)) 0 % C.tables.modulus := by
  unfold compositorOfBits
  rw [ite_eq_right hz]

/-- **A compositor at equal arrows** (calibration; ledger L.encoding): the proof of composability
is irrelevant, as for #563's `PseudofunctorData.compositor_congr`. -/
theorem compositor_eq (κ : Compositor C) {g g' f f' : TotalArrow (decodeBase C) (decodeAction C)}
    (hg : g = g') (hf : f = f') (h : g.point = (decodeAction C).tgt f.arrow)
    (h' : g'.point = (decodeAction C).tgt f'.arrow) : κ g f h = κ g' f' h' := by
  subst hg
  subst hf
  rfl

/-- **The digits of a compositor are a binary tuple of length nine** (calibration; ledger
L.encoding): its values are below the modulus `2`. -/
theorem compositorDigits_mem (hC : C.tables = mixed) (κ : Compositor C) :
    compositorDigits hC κ ∈ tuplesBelow (List.replicate 9 2) := by
  have h := mixed_facts hC
  refine (mem_tuplesBelow_replicate 2 9 _).mpr
    ⟨by rw [compositorDigits, List.length_map, List.length_range], fun x hx => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  have := Fin.isLt (κ (mixedArrow hC (k / 3 + 1)) (mixedArrow hC (k % 3 + 1))
    (mixed_composable hC _ _))
  show Fin.val (κ (mixedArrow hC (k / 3 + 1)) (mixedArrow hC (k % 3 + 1)) _) < 2
  omega

/-- **A compositor with normal units is the compositor of its digits** (calibration; ledger
L.encoding): at a pair with an identity both are `0`, by the normal units; at the others the
digit is the compositor's value at the arrows of the two indices, which are the pair. -/
theorem compositorOfBits_digits (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrict) (hA : (decodeAction C).IsStrict) (κ : Compositor C)
    (hl : ∀ f h, (κ (TotalArrow.identity hG hA ((decodeAction C).tgt f.arrow)) f h).val = 0)
    (hr : ∀ f h, (κ f (TotalArrow.identity hG hA f.point) h).val = 0) :
    compositorOfBits hm (compositorDigits hC κ) = κ := by
  funext g f h
  apply Fin.ext
  by_cases hz : mixedIndex g = 0 ∨ mixedIndex f = 0
  · rw [val_compositorOfBits_zero hm _ h hz]
    rcases hz with hg | hf
    · have e : g = TotalArrow.identity hG hA ((decodeAction C).tgt f.arrow) :=
        eq_of_mixedIndex hC (hg.trans (mixedIndex_identity hC hG hA _).symm)
      subst e
      exact (hl f h).symm
    · have e : f = TotalArrow.identity hG hA g.point :=
        eq_of_mixedIndex hC (hf.trans (mixedIndex_identity hC hG hA _).symm)
      subst e
      exact (hr g h).symm
  · have hg := mixedIndex_lt hC g
    have hf := mixedIndex_lt hC f
    have hk : 3 * (mixedIndex g - 1) + (mixedIndex f - 1) < 9 := by omega
    rw [val_compositorOfBits hm _ h hz, compositorDigits, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hk]
    show Fin.val (κ (mixedArrow hC ((3 * (mixedIndex g - 1) + (mixedIndex f - 1)) / 3 + 1))
      (mixedArrow hC ((3 * (mixedIndex g - 1) + (mixedIndex f - 1)) % 3 + 1)) _) %
        C.tables.modulus = _
    rw [Nat.mod_eq_of_lt (Fin.isLt _)]
    exact congrArg Fin.val (compositor_eq κ (eq_of_mixedIndex hC (by rw [mixedIndex_arrow]; omega))
      (eq_of_mixedIndex hC (by rw [mixedIndex_arrow]; omega)) _ _)

/-- **Distinct tuples give distinct compositors** (calibration; ledger L.encoding): the digit at
`k < 9` is the value at the arrows of the indices `⌊k/3⌋ + 1` and `(k mod 3) + 1`. -/
theorem compositorOfBits_inj (hC : C.tables = mixed) (hm : 0 < C.tables.modulus) {v w : List Nat}
    (hv : v ∈ tuplesBelow (List.replicate 9 2)) (hw : w ∈ tuplesBelow (List.replicate 9 2))
    (e : compositorOfBits hm v = compositorOfBits hm w) : v = w := by
  obtain ⟨hlv, hbv⟩ := (mem_tuplesBelow_replicate 2 9 v).mp hv
  obtain ⟨hlw, hbw⟩ := (mem_tuplesBelow_replicate 2 9 w).mp hw
  have hmod := (mixed_facts hC).2.2.2.2.1
  apply List.ext_getElem (hlv.trans hlw.symm)
  intro k h₁ h₂
  have i₁ : mixedIndex (mixedArrow hC (k / 3 + 1)) = k / 3 + 1 := by
    rw [mixedIndex_arrow]
    omega
  have i₂ : mixedIndex (mixedArrow hC (k % 3 + 1)) = k % 3 + 1 := by
    rw [mixedIndex_arrow]
    omega
  have hz : ¬(mixedIndex (mixedArrow hC (k / 3 + 1)) = 0 ∨
      mixedIndex (mixedArrow hC (k % 3 + 1)) = 0) := by omega
  have e' := congrArg Fin.val (congrFun (congrFun (congrFun e (mixedArrow hC (k / 3 + 1)))
    (mixedArrow hC (k % 3 + 1))) (mixed_composable hC _ _))
  rw [val_compositorOfBits hm v _ hz, val_compositorOfBits hm w _ hz, i₁, i₂,
    show 3 * (k / 3 + 1 - 1) + (k % 3 + 1 - 1) = k by omega, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.getD_some, Option.getD_some, hmod, Nat.mod_eq_of_lt (hbv _ (List.getElem_mem h₁)),
    Nat.mod_eq_of_lt (hbw _ (List.getElem_mem h₂))] at e'
  exact e'

/-- **The 512 compositors with normal units** (calibration; ledger L.encoding; H8-12e, l. 31:
"enumerated all 512 normal-unit 2-cochain candidates on C2² (nine bits)"): at the mixed tables,
the compositors with normal units are the compositors of the binary tuples of length nine, each
once. The fixture's first clause, as it states it. -/
theorem mixed_compositors (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict) :
    ∃ L : List ((g f : (decodedTotal C hG hA).Cell1) →
        (decodedTotal C hG hA).src1 g = (decodedTotal C hG hA).tgt1 f → Fin C.tables.modulus),
      L.Nodup ∧ L.length = 512 ∧
      ∀ κ, ((∀ f h, (κ ((decodedTotal C hG hA).id1 ((decodedTotal C hG hA).tgt1 f)) f h).val = 0) ∧
          ∀ f h, (κ f ((decodedTotal C hG hA).id1 ((decodedTotal C hG hA).src1 f)) h).val = 0) ↔
        κ ∈ L := by
  refine ⟨(tuplesBelow (List.replicate 9 2)).map (compositorOfBits hm), ?_, ?_, fun κ => ⟨?_, ?_⟩⟩
  · exact List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp (nodup_tuplesBelow _)).imp_of_mem
        fun hv hw hne he => hne (compositorOfBits_inj hC hm hv hw he)))
  · exact (List.length_map _).trans ((length_tuplesBelow _).trans rfl)
  · rintro ⟨hl, hr⟩
    exact List.mem_map.mpr ⟨compositorDigits hC κ, compositorDigits_mem hC κ,
      compositorOfBits_digits hC hm hG.toIsStrict hA κ hl hr⟩
  · intro hκ
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hκ
    exact ⟨fun _ h => val_compositorOfBits_zero hm v h
        (Or.inl (mixedIndex_identity hC hG.toIsStrict hA _)),
      fun _ h => val_compositorOfBits_zero hm v h
        (Or.inr (mixedIndex_identity hC hG.toIsStrict hA _))⟩

/-! ## 4. The eight factorisation-normal forms, through the equivalence -/

/-- **The code of three digits** (calibration; ledger L.encoding): the digits at the coordinates
of the tables, `c(1, 1)`, `b_s(1)` and `t_(s,s)(0)` at the mixed tables. -/
def mixedCode (C : Checked) (v : List Nat) : Code C.tables := codeOf C.tables fun i => v.getD i 0

/-- **The record of the code of three digits** (calibration; ledger L.encoding): the digits, and
`0` beyond them. -/
theorem toRecord_mixedCode (hC : C.tables = mixed) {v : List Nat} (hv : v.length = 3) :
    (mixedCode C v).toRecord = fun i => v.getD i 0 := by
  have h := mixed_facts hC
  funext i
  by_cases hi : i < C.tables.coordinates.length
  · exact toRecord_codeOf_of_lt _ hi
  · rw [Code.toRecord_of_le _ (Nat.le_of_not_lt hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none_iff.mpr (by omega)]
    rfl

/-- **The eight records satisfy the seven laws** (calibration; ledger L.encoding; H8-12e,
l. 31): every generated form of the mixed tables is `0` in `Z/2` at the record of every binary
tuple of length three. Computed by the kernel. -/
theorem mixed_forms : ∀ v ∈ tuplesBelow (List.replicate 3 2), ∀ f ∈ mixed.forms,
    EqMod 2 (f.eval fun i => v.getD i 0) 0 := by
  decide +kernel

/-- **The codes of three digits satisfy the seven laws** (calibration; ledger L.encoding): by
`mixed_forms` and #540's `Tables.forms_zeroAt_iff`. -/
theorem laws_mixedCode (hC : C.tables = mixed) {v : List Nat}
    (hv : v ∈ tuplesBelow (List.replicate 3 2)) : C.tables.Laws (mixedCode C v).toRecord := by
  rw [toRecord_mixedCode hC ((mem_tuplesBelow_replicate 2 3 v).mp hv).1, hC]
  exact (mixed.forms_zeroAt_iff _).mp (mixed_forms v hv)

/-- **The codes of three digits are in range** (calibration; ledger L.encoding): the digits are
below the modulus `2`. -/
theorem isRecord_mixedCode (hC : C.tables = mixed) {v : List Nat}
    (hv : v ∈ tuplesBelow (List.replicate 3 2)) : C.tables.IsRecord (mixedCode C v).toRecord := by
  obtain ⟨hl, hb⟩ := (mem_tuplesBelow_replicate 2 3 v).mp hv
  have h := mixed_facts hC
  intro i hi
  rw [toRecord_mixedCode hC hl, h.2.2.2.2.1]
  show v.getD i 0 < 2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hb _ (List.getElem_mem _)

/-- **The factorisation-normal forms of the mixed tables** (calibration; ledger L.encoding;
H8-12e, l. 31: "normalization yields eight triples"): the decodings of the codes of the binary
tuples of length three. -/
def mixedNormalForms (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) (hm : 0 < C.tables.modulus) :
    List (PseudofunctorData (decodedTotal C hG hA) C.tables.modulus) :=
  (tuplesBelow (List.replicate 3 2)).map fun v => decode C hG hA hm (mixedCode C v)

/-- **The forms are the normal-unit, factorisation-normal pseudofunctors** (calibration; ledger
L.encoding): by #563's `centralComparison_equivalence`, a decoding of a code with the seven laws
is normal-unit and factorisation-normal; and such a pseudofunctor is the decoding of its encoding,
an admitted code, in range, so the code of its three values. -/
theorem mem_mixedNormalForms (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict)
    (β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus) :
    β ∈ mixedNormalForms C hG hA hm ↔ β.NormalUnit ∧ β.FactorisationNormal := by
  obtain ⟨hNU, hFN, -, -, hDE⟩ := centralComparison_equivalence_holds C hm hG hA
  have h := mixed_facts hC
  constructor
  · intro hβ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hβ
    exact ⟨(hNU _).mp (laws_mixedCode hC hv), hFN _⟩
  · rintro ⟨hN, hF⟩
    obtain ⟨hadm, hdec⟩ := hDE β hN hF
    obtain ⟨hrec, -⟩ := (admitted_value_iff C.tables _).mp hadm
    have e : mixedCode C ((List.range 3).map (encode C hG hA β).toRecord) = encode C hG hA β := by
      funext j
      have hj : Fin.val j < 3 := by
        have := j.isLt
        omega
      show ((List.range 3).map (encode C hG hA β).toRecord).getD (Fin.val j) 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      exact Code.toRecord_of_lt _ j.isLt
    refine List.mem_map.mpr ⟨(List.range 3).map (encode C hG hA β).toRecord,
      (mem_tuplesBelow_replicate 2 3 _).mpr
        ⟨by rw [List.length_map, List.length_range], fun x hx => ?_⟩, by rw [e, hdec]⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := hrec i (by have := List.mem_range.mp hi; omega)
    omega

/-- **The forms are listed once each** (calibration; ledger L.encoding): encoding after decoding
is the identity on codes in range (#563's `centralComparison_equivalence`), and the codes of
distinct tuples differ at a coordinate. -/
theorem nodup_mixedNormalForms (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict) :
    (mixedNormalForms C hG hA hm).Nodup := by
  obtain ⟨-, -, -, hED, -⟩ := centralComparison_equivalence_holds C hm hG hA
  refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
    ((List.nodup_iff_pairwise_ne.mp (nodup_tuplesBelow _)).imp_of_mem
      fun hv hw hne he => hne ?_))
  obtain ⟨hlv, -⟩ := (mem_tuplesBelow_replicate 2 3 _).mp hv
  obtain ⟨hlw, -⟩ := (mem_tuplesBelow_replicate 2 3 _).mp hw
  have e := congrArg (fun c => Code.toRecord (encode C hG hA c)) he
  rw [hED _ (isRecord_mixedCode hC hv), hED _ (isRecord_mixedCode hC hw),
    toRecord_mixedCode hC hlv, toRecord_mixedCode hC hlw] at e
  apply List.ext_getElem (hlv.trans hlw.symm)
  intro k h₁ h₂
  have := congrFun e k
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some, Option.getD_some] at this
  exact this

/-- **There are eight forms** (calibration; ledger L.encoding): `2³`. -/
theorem length_mixedNormalForms (C : Checked) (hG : (decodeBase C).IsStrictTwoGroupoid)
    (hA : (decodeAction C).IsStrict) (hm : 0 < C.tables.modulus) :
    (mixedNormalForms C hG hA hm).length = 8 := by
  rw [mixedNormalForms, List.length_map, length_tuplesBelow]
  rfl

/-! ## 5. The cochains that vanish, and the sixteen cocycles -/

/-- **The modulus of the mixed tables is above `1`** (calibration; ledger L.encoding). -/
theorem mixed_one_lt (hC : C.tables = mixed) : 1 < C.tables.modulus := by
  have h := mixed_facts hC
  omega

/-- **The cochain of a value at `(s, 1)`** (calibration; ledger L.encoding; H8-12e, l. 23:
"define cochain b(g,x)=c((0,x),(g,0))"; porter H8G's report: "`B` is free only at the arrow
`(s, 1)`"): the value at the arrow of index `3`, and `0` at the other three. -/
def mixedCochain (hm : 0 < C.tables.modulus) (x : Fin C.tables.modulus)
    (f : TotalArrow (decodeBase C) (decodeAction C)) : Fin C.tables.modulus :=
  if mixedIndex f = 3 then x else ⟨0, hm⟩

/-- **The cochain of a value vanishes** (calibration; ledger L.encoding): the vertical arrows
have index `0` or `1`, and the lifts `0` or `2`. -/
theorem vanishes_mixedCochain (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrict) (hA : (decodeAction C).IsStrict) (x : Fin C.tables.modulus) :
    Vanishes hG hA (mixedCochain hm x) := by
  have h := mixed_facts hC
  refine ⟨fun k => ?_, fun u a ha => ?_⟩
  · have h₃ : mixedIndex (TotalArrow.vertical hG hA k) ≠ 3 := by
      rw [mixedIndex_vertical hC hG hA k]
      have := Fin.isLt k
      omega
    unfold mixedCochain
    rw [ite_eq_right h₃]
  · have h₃ : mixedIndex (TotalArrow.lift hA u a ha) ≠ 3 := by
      rw [mixedIndex_lift hC hA u a ha]
      omega
    unfold mixedCochain
    rw [ite_eq_right h₃]

/-- **A cochain that vanishes is the cochain of its value at `(s, 1)`** (calibration; ledger
L.encoding; porter H8G's report: "`B` is free only at the arrow `(s, 1)`"): an arrow of index `0`
or `1` is vertical and one of index `2` a lift. -/
theorem eq_mixedCochain (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrict) (hA : (decodeAction C).IsStrict)
    {B : TotalArrow (decodeBase C) (decodeAction C) → Fin C.tables.modulus}
    (hB : Vanishes hG hA B) : B = mixedCochain hm (B (mixedArrow hC 3)) := by
  have h := mixed_facts hC
  funext f
  unfold mixedCochain
  by_cases h₃ : mixedIndex f = 3
  · rw [ite_eq_left h₃]
    exact congrArg B (eq_of_mixedIndex hC (h₃.trans (mixedIndex_arrow hC 3).symm))
  · rw [ite_eq_right h₃]
    have := Fin.isLt f.cell
    have := Fin.isLt f.arrow
    have hi : 2 * Fin.val f.cell + Fin.val f.arrow ≠ 3 := h₃
    refine Fin.ext ?_
    by_cases hc : Fin.val f.cell = 0
    · rw [eq_of_mixedIndex hC (f := f) (g := TotalArrow.vertical hG hA f.arrow) (by
        rw [mixedIndex_vertical hC hG hA]
        show 2 * Fin.val f.cell + Fin.val f.arrow = _
        omega)]
      exact hB.1 _
    · rw [eq_of_mixedIndex hC (f := f) (g := TotalArrow.lift hA f.cell f.point f.over_point) (by
        rw [mixedIndex_lift hC hA]
        show 2 * Fin.val f.cell + Fin.val f.arrow = _
        omega)]
      exact hB.2 _ _ _

/-- **The two cochains differ** (calibration; ledger L.encoding): at `(s, 1)`, `0` and `1`. -/
theorem mixedCochain_ne (hC : C.tables = mixed) (hm : 0 < C.tables.modulus) :
    mixedCochain hm ⟨0, hm⟩ ≠ mixedCochain hm ⟨1, mixed_one_lt hC⟩ := fun e => by
  have h₃ : mixedIndex (mixedArrow hC 3) = 3 := mixedIndex_arrow hC 3
  have e' := congrArg Fin.val (congrFun e (mixedArrow hC 3))
  unfold mixedCochain at e'
  rw [ite_eq_left h₃, ite_eq_left h₃] at e'
  exact Nat.zero_ne_one e'

/-- **A value in `Z/2` is `0` or `1`** (calibration; ledger L.encoding). -/
theorem mixed_cases (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (x : Fin C.tables.modulus) : x = ⟨0, hm⟩ ∨ x = ⟨1, mixed_one_lt hC⟩ := by
  have h := mixed_facts hC
  have := x.isLt
  rcases (by omega : Fin.val x = 0 ∨ Fin.val x = 1) with e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Fin.ext e)

/-- **The sixteen normal-unit pseudofunctors** (calibration; ledger L.encoding; H8-12e, l. 31:
"16 cocycles"): at the mixed tables, the twists of the eight forms by the cochains of `0` and
of `1`, each once (`CaseTyped.CentralComparisonTwist`: the normal-unit pseudofunctors over a form
are its twists by the cochains that vanish, which are these two). The fixture's second clause. -/
theorem mixed_normalUnits (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict) :
    ∃ L : List (PseudofunctorData (decodedTotal C hG hA) C.tables.modulus),
      L.Nodup ∧ L.length = 16 ∧ ∀ β, β.NormalUnit ↔ β ∈ L := by
  have hFN : ∀ F ∈ mixedNormalForms C hG hA hm, F.FactorisationNormal :=
    fun F hF => ((mem_mixedNormalForms hC hm hG hA F).mp hF).2
  have hV := vanishes_mixedCochain hC hm hG.toIsStrict hA
  have hinj : ∀ x, ((mixedNormalForms C hG hA hm).map fun F => twist F (mixedCochain hm x)).Nodup :=
    fun x => List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr
      ((List.nodup_iff_pairwise_ne.mp (nodup_mixedNormalForms hC hm hG hA)).imp_of_mem
        fun hF hF' hne he => hne (twist_inj (hFN _ hF) (hFN _ hF') (hV x) (hV x) he).1))
  refine ⟨(mixedNormalForms C hG hA hm).map (fun F => twist F (mixedCochain hm ⟨0, hm⟩)) ++
      (mixedNormalForms C hG hA hm).map (fun F => twist F (mixedCochain hm ⟨1, mixed_one_lt hC⟩)),
    List.nodup_append.mpr ⟨hinj _, hinj _, fun a ha b hb e => ?_⟩, ?_, fun β => ⟨fun hβ => ?_,
      fun hβ => ?_⟩⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp ha
    obtain ⟨F', hF', rfl⟩ := List.mem_map.mp hb
    exact mixedCochain_ne hC hm (twist_inj (hFN _ hF) (hFN _ hF') (hV _) (hV _) e).2
  · rw [List.length_append, List.length_map, List.length_map, length_mixedNormalForms]
  · have hmem := (mem_mixedNormalForms hC hm hG hA (normalise β)).mpr
      ⟨normalise_normalUnit β hβ, normalise_factorisationNormal β hβ⟩
    have e := twist_normalise β
    rw [eq_mixedCochain hC hm hG.toIsStrict hA (vanishes_correction β hβ)] at e
    rcases mixed_cases hC hm (correction β (mixedArrow hC 3)) with hx | hx
    · rw [hx] at e
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, hmem, e⟩))
    · rw [hx] at e
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, hmem, e⟩))
  · rcases List.mem_append.mp hβ with h | h
    · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
      exact twist_normalUnit (total_isStrict hG.toIsStrict hA) F _
        ((mem_mixedNormalForms hC hm hG hA F).mp hF).1 (hV _).id1
    · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp h
      exact twist_normalUnit (total_isStrict hG.toIsStrict hA) F _
        ((mem_mixedNormalForms hC hm hG hA F).mp hF).1 (hV _).id1

/-- **Two normal-unit pseudofunctors over each form** (calibration; ledger L.encoding; H8-12e,
l. 31: "each with two original tables, two distinct coboundaries"): the twists of a
factorisation-normal `F` by the cochains of `0` and `1`, which differ; and every normal-unit `β`
with `N β = F` is a twist of `F` by a cochain that vanishes (`normalise_eq_iff`), one of the
two. The fixture's fourth clause. -/
theorem mixed_twoOver (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict)
    (F : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus) (hN : F.NormalUnit)
    (hF : F.FactorisationNormal) :
    ∃ β₁ β₂, β₁ ≠ β₂ ∧ β₁.NormalUnit ∧ β₂.NormalUnit ∧ normalise β₁ = F ∧
      normalise β₂ = F ∧ ∀ β, β.NormalUnit → normalise β = F → β = β₁ ∨ β = β₂ := by
  have hV := vanishes_mixedCochain hC hm hG.toIsStrict hA
  refine ⟨twist F (mixedCochain hm ⟨0, hm⟩), twist F (mixedCochain hm ⟨1, mixed_one_lt hC⟩),
    fun e => mixedCochain_ne hC hm (twist_inj hF hF (hV _) (hV _) e).2,
    twist_normalUnit (total_isStrict hG.toIsStrict hA) F _ hN (hV _).id1,
    twist_normalUnit (total_isStrict hG.toIsStrict hA) F _ hN (hV _).id1,
    normalise_twist F _ hF (hV _), normalise_twist F _ hF (hV _), fun β hβ e => ?_⟩
  obtain ⟨B, hB, rfl⟩ := (normalise_eq_iff hF hβ).mp e
  rw [eq_mixedCochain hC hm hG.toIsStrict hA hB]
  rcases mixed_cases hC hm (B (mixedArrow hC 3)) with hx | hx
  · rw [hx]
    exact Or.inl rfl
  · rw [hx]
    exact Or.inr rfl

/-- **The two normalisations apart** (calibration; ledger L.encoding; the review of #556,
item 6: "keep normalization of units distinct from normalization of canonical vertical-after-lift
factorization"): the twist of the zero code's decoding by the cochain of `1` is normal-unit and
not factorisation-normal, its correcting cochain being `1` at `(s, 1)`; its normalisation is the
decoding, and not itself; and decoding after encoding the normalisation gives the normalisation
(#567's `centralComparison_normalisation_holds`). The fixture's last clause. -/
theorem mixed_apart (hC : C.tables = mixed) (hm : 0 < C.tables.modulus)
    (hG : (decodeBase C).IsStrictTwoGroupoid) (hA : (decodeAction C).IsStrict) :
    ∃ β : PseudofunctorData (decodedTotal C hG hA) C.tables.modulus,
      β.NormalUnit ∧ ¬β.FactorisationNormal ∧ normalise β ≠ β ∧
        decode C hG hA hm (encode C hG hA (normalise β)) = normalise β := by
  have hV := vanishes_mixedCochain hC hm hG.toIsStrict hA
  obtain ⟨hN₀, hF₀⟩ := (mem_mixedNormalForms hC hm hG hA _).mp (List.mem_map.mpr
    ⟨[0, 0, 0], (mem_tuplesBelow_replicate 2 3 _).mpr ⟨rfl, by decide⟩, rfl⟩)
  have hN := twist_normalUnit (total_isStrict hG.toIsStrict hA) _
    (mixedCochain hm ⟨1, mixed_one_lt hC⟩) hN₀ (hV _).id1
  have hnF : ¬(twist (decode C hG hA hm (mixedCode C [0, 0, 0]))
      (mixedCochain hm ⟨1, mixed_one_lt hC⟩)).FactorisationNormal := fun hF => by
    have h₀ : (correction (twist (decode C hG hA hm (mixedCode C [0, 0, 0]))
        (mixedCochain hm ⟨1, mixed_one_lt hC⟩)) (mixedArrow hC 3)).val = 0 := hF _
    have h₃ : mixedIndex (mixedArrow hC 3) = 3 := mixedIndex_arrow hC 3
    rw [correction_twist _ _ hF₀ (hV _)] at h₀
    unfold mixedCochain at h₀
    rw [ite_eq_left h₃] at h₀
    exact Nat.one_ne_zero h₀
  refine ⟨_, hN, hnF, fun e => hnF ?_, centralComparison_normalisation_holds.2 C hm hG hA _ hN⟩
  rw [← e, normalise_twist _ _ hF₀ (hV _)]
  exact hF₀

end Mixed

end CentralComparisonTwist

namespace CentralComparison

open CentralLaws CentralTables CentralBundles CentralComparisonTwist

/-- **H8-12e's mixed cocycle, proved** (calibration; ledger G1.rel, given S0.* and L.encoding;
#58 record 7341647813, H8-12e, l. 31: "enumerated all 512 normal-unit 2-cochain candidates on C2²
(nine bits), 16 cocycles; normalization yields eight triples, each with two original tables"):
`CentralComparison.fixtureMixed`. The kernel computes the validations and the three coordinates;
at the mixed tables, the 512 compositors with normal units are the binary tuples of length nine
(`CentralComparisonTwist.mixed_compositors`); the eight factorisation-normal forms are the
decodings of the eight codes (`mem_mixedNormalForms`, through #563's equivalence); the sixteen
normal-unit pseudofunctors, two over each form, are their twists (`mixed_normalUnits`,
`mixed_twoOver`); and one of them is normal-unit and not its normalisation (`mixed_apart`).
Counts of pseudofunctor data, objects. No axiom of choice. -/
theorem fixtureMixed_holds : fixtureMixed :=
  ⟨by rw [check_of_validate (by decide +kernel : validate mixed = true)]; rfl,
    (validateStrict_iff _).mp (by decide +kernel), by decide +kernel,
    fun _ hC hm hG hA => ⟨mixed_compositors hC hm hG hA, mixed_normalUnits hC hm hG hA,
      ⟨mixedNormalForms _ hG hA hm, nodup_mixedNormalForms hC hm hG hA,
        length_mixedNormalForms _ hG hA hm, fun β => (mem_mixedNormalForms hC hm hG hA β).symm⟩,
      fun F hN hF => mixed_twoOver hC hm hG hA F hN hF, mixed_apart hC hm hG hA⟩⟩

end CentralComparison

end TranscendentalSyntax.MLL.CaseTyped
