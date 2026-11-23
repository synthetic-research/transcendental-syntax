import Experiments.LocalisedStellar.Cut

/-!
# The localised stellar model: examples of the axiom–cut step

Instances of `LocalisedStellar.Cut` ((V0) in #58, C3) for the cut of two axioms, with no
metatheory of their own. Like the model's other examples, they live in `Experiments` beside the
model (role X): `Calibration` calibrates the published sources, and does not import experimental
modules.

- **The configuration is a cut composite.** Cutting `⊢ Xᵢ^⊥, Xᵢ` (the axiom, exchanged) and
  `⊢ Xᵢ, Xᵢ^⊥` on `A = Xᵢ^⊥`, at the cut placements of `cut_execution`, the polarised cut
  composite `P ⊎ K^pol_A ⊎ Q` is the configuration of the axiom–cut step, whose right premise is
  the axiom `[+(3, ε)(X), −(1, ε)(X)]` (`compose_ax_eq_axiomCut`).
- **The cut of two axioms keeps the classes.** With the right premise the axiom
  `W = [+m(X), −d(X)]`, the cut wire's partner is `+m(X)`, whose payload is `X`, so the
  identification of the second fusion holds trivially (`axiomIdentification_X`): the union
  `((P ⊎ K) ⊎ W) ⊎ T` has exactly one class, or finitely many, exactly when the twice-fused
  constellation has, under at most one partner alone (`axiomCut_ax_singleClass_iff`). At the cut
  placements, with no other star, at most one partner holds as well
  (`axiomCut_ax_atMostOnePartner`), so there no hypothesis is left.
- **It leaves the composite axiom.** After the two fusions, the right premise's star is the axiom
  `[+u(X), −d(X)]`, from the left premise's free end to the right premise's
  (`rayRef_axiomCut_ax_fused`); at the cut placements it is `[+(0, ε)(X), −(1, ε)(X)]`, the
  axiom's vehicle at the root placement of `⊢ Xᵢ, Xᵢ^⊥`. This is the axiom–cut reduction of two
  axioms.

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

variable {u k m d : SequentVertex} {T : RawConstellation signature}

/-- **The configuration is the polarised cut composite of two axioms**: cutting `⊢ Xᵢ^⊥, Xᵢ` (the
axiom, exchanged) and `⊢ Xᵢ, Xᵢ^⊥` on `A = Xᵢ^⊥`, at the cut placements of `cut_execution`, the
composite `P ⊎ K^pol_A ⊎ Q` is the configuration's `(P ⊎ K) ⊎ W`, with the axiom's free end
`u = (0, ε)`, `A`'s leaf `k = (2, ε)`, `A^⊥`'s leaf `m = (3, ε)` and the right axiom's other leaf
`d = (1, ε)`. -/
theorem compose_ax_eq_axiomCut (i : Nat) (T : RawConstellation signature) :
    (compose
      (oneLinkingVehicle ((Derivation.exch [] (Derivation.ax i)).links
        (cutLeft [.atom i] [.negAtom i] (.negAtom i))))
      (oneCutWiring (.negAtom i) 2 3)
      (oneLinkingVehicle ((Derivation.ax i).links
        (cutRight [.atom i] [.negAtom i] (.negAtom i))))).disjointUnion T =
      axiomCut (0, []) (2, []) (3, []) (wire (3, []) (1, [])) T := by
  rw [oneCutWiring_negAtom i 2 3 (by decide)]
  rfl

/-- **The cut of two axioms keeps the classes**: with the axiom `[+m(X), −d(X)]` as the right
premise, the cut wire's partner `+m(X)` has the payload `X`, so the identification holds trivially,
and only at most one partner is assumed. -/
theorem axiomCut_ax_singleClass_iff
    (hone : (axiomCut u k m (wire m d) T).AtMostOnePartner selectStable) :
    ((axiomCut u k m (wire m d) T).SingleClass selectStable ↔
      (((axiomCut u k m (wire m d) T).fuseWireAt 4 2 0 (siteRay true (.address k) X)).fuseWireAt
        0 2 0 (siteRay true (.address u) X)).SingleClass selectStable) ∧
    ((axiomCut u k m (wire m d) T).FiniteClasses selectStable ↔
      (((axiomCut u k m (wire m d) T).fuseWireAt 4 2 0 (siteRay true (.address k) X)).fuseWireAt
        0 2 0 (siteRay true (.address u) X)).FiniteClasses selectStable) :=
  axiomCut_singleClass_iff (jw := 0) (pw := 0) rfl plainTerm_X hone (axiomIdentification_X _ _)

/-- **The cut of two axioms leaves the composite axiom**: after the two fusions, the right premise's
star, at the index `2`, is the axiom `[+u(X), −d(X)]`. -/
theorem rayRef_axiomCut_ax_fused (q : Nat) :
    (((axiomCut u k m (wire m d) T).fuseWireAt 4 2 0 (siteRay true (.address k) X)).fuseWireAt 0 2
        0 (siteRay true (.address u) X)).rayRef 2 q = (wire u d).rayRef 0 q := by
  rw [rayRef_axiomCut_fused (jw := 0) (pw := 0) rfl]
  rcases q with _ | q
  · rfl
  · rw [ite_eq_right (by decide), ite_eq_right (by omega),
      rayRef_axiomCut_right (u := u) (k := k) (m := m) (W := wire m d) (T := T) 0]
    simp only [wire, oneLinkingVehicle_eq_ofPairs, rayRef_ofPairs]
    rcases q with _ | q
    · rfl
    · simp only [show ¬ (q + 1 + 1 < 2) by omega, ↓reduceIte]

/-- **At the cut placements, with no other star, at most one partner holds**: for the cut of
`⊢ Xᵢ^⊥, Xᵢ` and `⊢ Xᵢ, Xᵢ^⊥` on `A = Xᵢ^⊥`, the axiom's free end is `u = (0, ε)`, `A`'s leaf
`k = (2, ε)`, `A^⊥`'s leaf `m = (3, ε)` and the right axiom's other leaf `d = (1, ε)`, and the six
signed sites of the three wires are distinct. So `axiomCut_ax_singleClass_iff` holds there with no
hypothesis left. -/
theorem axiomCut_ax_atMostOnePartner :
    (axiomCut (0, []) (2, []) (3, []) (wire (3, []) (1, []))
      (emptyConstellation signature)).AtMostOnePartner selectStable := by
  let l := [oneLinkPair ((0, []), (2, []))] ++ [oneLinkPair ((2, []), (3, []))] ++
    [oneLinkPair ((3, []), (1, []))]
  have hnd : (pairEnds l).Nodup := by decide
  have e : (ofPairs l).PresentationEquiv
      (axiomCut (0, []) (2, []) (3, []) (wire (3, []) (1, [])) (emptyConstellation signature)) :=
    ((ofPairsAppend _ _).trans ((ofPairsAppend _ _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans
        (RawConstellation.disjointUnion_empty_right _).symm
  exact fun {_ _ _} r s s' hs hs' =>
    RawConstellation.AtMostOnePartner.of_presentationEquiv e (atMostOnePartner_ofPairs hnd) r s s'
      hs hs'

end TranscendentalSyntax.MLL.LocalisedStellarExamples
