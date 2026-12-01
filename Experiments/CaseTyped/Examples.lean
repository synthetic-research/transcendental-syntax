import Experiments.CaseTyped.Targets
import Experiments.CaseTyped.TreeComponents

/-!
# R_c⁺: fixtures proved with the foundations

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the plan's `Examples` (issuecomment-7284732686,
§5: fixtures, as needed, in waves 1–4): it proves fixtures stated in `CaseTyped.Targets`, about its
definitions, unchanged, with the foundations of wave 1. It imports `Targets`; no foundation module
does.

**What it proves.**
- `Fixtures.fixtureBlankPair_holds`: `[] ⊎ []` fails every test, at every location (VET record
  7238094827 §2; plan §1.2 (c)). Its two blank stars have no ray, so no partner: each is an isolated
  star of the skeleton (F3), and the diagram of each alone is correct and saturated
  (`LinkDiagram.single_correct`, `LinkDiagram.single_saturated`). A star that is no alternative
  keeps its identity in the trace shadow, so one shadow class cannot hold both, and there are at
  least two.

**Source contract.** VET record 7238094827 §2: "Take e = [] ⊎ [], two blank stars … Both sides
contain the two blank stars, so both always fail"; the plan's §1.2 (c): "A star that is not an
alternative keeps its identity. So two blank stars give two classes (`('X', i)`)".

**What is not claimed.** The other fixtures. VH's t7 (c2), whose verdict F3 reduces to
`pSh_of_tree` (its skeleton is a tree; only `−y(l)` of each alternative has a partner, so
`BundleRaysApart` and `BundleRaysReached` hold), and whose first clause, `~E`, is not F3's, is
proved in `CaseTyped.ErasureCalibration` (`Fixtures.fixtureT7c2_holds`), with its partner table,
H3_c and typing.

**Ledger** (plan §4). Scope: base. Calibration: `Fixtures.fixtureBlankPair_holds` (S0.psh; VET
7238094827), and the fixture `Fixtures.fixtureBlankPair`, now proved. Support: the lemmas on blank
stars, `rayRef_of_blank`, `not_indexedRay_of_blank` (S0.interface) and `not_altIn_of_blank`
(S0.H3c). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Targets`, for the fixture; `CaseTyped.TreeComponents`, for the one-star
diagram and its correctness and saturation.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Blank stars -/

/-- **A blank star has no ray** (support; ledger S0.interface). -/
theorem rayRef_of_blank {Φ : RawConstellation signature} {k p : Nat} (h : Φ k = some blankStar) :
    Φ.rayRef k p = none := by
  unfold RawConstellation.rayRef
  rw [h]
  rfl

/-- **No ray of a constellation sits at a blank star** (support; ledger S0.interface). -/
theorem not_indexedRay_of_blank {Φ : RawConstellation signature} {k : Nat}
    (h : Φ k = some blankStar) (r : IndexedRay Φ k) : False := by
  have hr := r.rayRef_eq
  rw [rayRef_of_blank h] at hr
  cases hr

/-- **A blank star of `M ⊎ T` is no alternative** (support; ledger S0.H3c): it holds no `+` ray. -/
theorem not_altIn_of_blank {S : SortSignature} {L : Location S} {M T : RawConstellation signature}
    {k : Nat} (h : pairUnion M T k = some blankStar) (d : StableSite) : ¬ AltIn L M T k d := by
  have hnone : ∀ p, (pairUnion M T).rayRef k p = none := fun _ => rayRef_of_blank h
  rintro (⟨h0, -, ⟨p, t, hp⟩, -⟩ | ⟨h1, -, ⟨p, t, hp⟩, -⟩)
  · have := hnone p
    rw [rayRef_pairUnion, ite_eq_left h0, hp] at this
    cases this
  · have := hnone p
    rw [rayRef_pairUnion, ite_eq_right (show ¬ k % 2 = 0 by omega), hp] at this
    cases this

/-! ## `[] ⊎ []` (VET record 7238094827 §2) -/

namespace Fixtures

/-- **`[] ⊎ []` fails every test, proved** (calibration; ledger S0.psh; VET record 7238094827 §2;
`fixtureBlankPair`): the diagrams of its two blank stars alone are correct and saturated, and a
shadow isomorphism keeps a star that is no alternative, so they are in two shadow classes. -/
theorem fixtureBlankPair_holds : fixtureBlankPair := by
  rintro S L T ⟨-, rep, -, -, hcov⟩
  have h0 : pairUnion (blanks 2) T 0 = some blankStar := rfl
  have h2 : pairUnion (blanks 2) T 2 = some blankStar := rfl
  have hcs : ∀ k (hk : Occurs (pairUnion (blanks 2) T) k),
      pairUnion (blanks 2) T k = some blankStar →
        (LinkDiagram.single (pairUnion (blanks 2) T) (DualC L) k hk).CorrectSaturated :=
    fun k hk hb => ⟨LinkDiagram.single_correct k hk, LinkDiagram.single_saturated hk fun d =>
      ⟨fun hs => not_indexedRay_of_blank (hs ▸ hb) d.left,
        fun ht => not_indexedRay_of_blank (ht ▸ hb) d.right⟩⟩
  have hlab : ∀ k, pairUnion (blanks 2) T k = some blankStar →
      VertexLabelOf L (blanks 2) T k (.star k) :=
    fun _ hb => .inr ⟨fun ⟨d, hd⟩ => not_altIn_of_blank hb d hd, rfl⟩
  obtain ⟨i₀, ⟨e₀⟩⟩ := hcov _ (hcs 0 (by rw [Occurs, h0]; rfl) h0)
  obtain ⟨i₂, ⟨e₂⟩⟩ := hcov _ (hcs 2 (by rw [Occurs, h2]; rfl) h2)
  have hi : i₂ = i₀ := Fin.ext (by have := i₀.isLt; have := i₂.isLt; omega)
  subst hi
  have a := (e₀.vertexLabel ⟨0, Nat.one_pos⟩ (.star 0)).mp (hlab 0 h0)
  have b := (e₂.vertexLabel ⟨0, Nat.one_pos⟩ (.star 2)).mp (hlab 2 h2)
  have hw : e₂.vertex.forward ⟨0, Nat.one_pos⟩ = e₀.vertex.forward ⟨0, Nat.one_pos⟩ := by
    rw [← e₀.vertex.rightInv (e₂.vertex.forward _)]
    exact congrArg e₀.vertex.forward
      (Fin.ext (Nat.lt_one_iff.mp (e₀.vertex.backward (e₂.vertex.forward ⟨0, Nat.one_pos⟩)).isLt))
  rw [hw] at b
  rcases a with ⟨_, _, ha⟩ | ⟨_, ha⟩
  · cases ha
  · rcases b with ⟨_, _, hb⟩ | ⟨_, hb⟩
    · cases hb
    · have h02 : VertexLabel.star 0 = .star 2 := ha.trans hb.symm
      injection h02 with h
      exact absurd h (by decide)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
