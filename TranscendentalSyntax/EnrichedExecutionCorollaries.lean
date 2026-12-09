import TranscendentalSyntax.EnrichedExecutionEmbedding
import TranscendentalSyntax.EnrichedExecutionRigidity

/-!
# Enriched execution: two corollaries of hiding adequacy (Prop `H`, Remark `adequacy-gives`)

Two corollaries of hiding adequacy (Theorem `thm:HA`) in the manuscript, on HAP's representation R2
of `EnrichedExecution`: Proposition `H`, an enriched analogue of ES2022's Lemma 3.17, and the sets
part of Remark `adequacy-gives` (#58 record 7552934197). Each is an instance of HA(1) on sets
(`hidingEntriesAgree`, `EnrichedExecutionRoundTrip`) or of HA(3)'s sufficiency
(`hidingCountsOfRigid`, `EnrichedExecutionRigidity`), and, for Proposition `H`, of Prop `embedding`
(`EnrichedExecutionEmbedding`).

- **Contexts and HA's hypotheses.** A context free of a selection is free of every smaller one
  (`EnrichedObject.Avoids.mono`, `EnrichedObject.Admissible.mono`). An admissible context for `A`
  (`EnrichedObject.Admissible`: objective values, (W1), objective templates, and no colour of `A`)
  is the context's side of HA's hypotheses, so with objective values, (W1) and objective templates
  for the object, and selections `A ⊆ B` closed under `op`, it gives them
  (`hidingHypotheses_of_admissible`). The embeddings of objective constellations give them too, when
  no ray of the context's constellation has a colour of the hidden selection
  (`EnrichedObject.hidingHypotheses_embed`): every embedding meets (W1) and has no template
  (`embed_wellLabelled`, `embed_supportObjective`), and the context avoids the hidden selection by
  that condition (`embed_avoids`). Beyond that condition, objectivity is all that `ι` needs.
- **Against an embedding.** `≃_E` and `≃_#` against `ι(Ψ)` are the same against the library's plain
  `Ex_B(Ψ)`: the same set of entries (`EnrichedObject.entries_eq_of_entriesAgree_embed`, by
  `embedEntries`), and for each entry a bijection with the library's classes over `Ψ` whose
  execution is that entry (`EnrichedObject.classesWithEntry_of_countsAgree_embed`, by
  `embedClasses` and `IndexBijection.subtypeIff`).
- **Proposition `H`.** For objective `Φ` and `Φ′`, selections `A` and `B` closed under `op`, and no
  ray of `Φ′` with a colour in `B`, `Ex_{A∪B}(Hide_B(ι(Φ)) ⊎ ι(Φ′))` has the set of entries of the
  library's plain `Ex_{A∪B}(Φ ⊎ Φ′)` (`EnrichedObject.entries_hide_embed_union`); under
  `Rig_pub(B, A ∪ B)`, its classes with each entry are in bijection with the library's classes over
  `Φ ⊎ Φ′` with that entry (`EnrichedObject.classesWithEntry_hide_embed_union`). Both are HA with
  `X = ι(Φ)`, hidden selection `B`, final selection `A ∪ B` and `W = ι(Φ′)`, followed by
  `ι(Φ) ⊎ ι(Φ′) = ι(Φ ⊎ Φ′)` (`embed_disjointUnion`) and Prop `embedding`.
- **Remark `adequacy-gives`, sets.** For every `W` admissible for `A ∪ D`, all colours being
  selected, `Ex(Hide_D(Hide_A(X)) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(Hide_{A∪D}(X) ⊎ W)`
  (`EnrichedObject.hide_hide_entriesAgree`), by HA(1) three times, `Hide_A(X)` meeting the object's
  hypotheses by `hidingHypotheses_hide`; so `Hide_D ∘ Hide_A` and `Hide_{A∪D}` are `≡_E` for
  `A ∪ D` (`EnrichedObject.hide_hide_contextEquivE`). And `≡_E` is a congruence for hiding: if
  `X ≡_E Y` for `P`, then `Hide_C(X) ≡_E Hide_C(Y)` for `P ∪ C`, for every selection `C` closed
  under `op` (`EnrichedObject.ContextEquivE.hide`), in particular for one colour
  (`EnrichedObject.ContextEquivE.hide_colour`).
- **Lemmas about the library's notions**, for their owners: `EnrichedObject.Avoids.mono`,
  `EnrichedObject.Admissible.mono` and `hidingHypotheses_of_admissible` (`EnrichedExecution`), and
  `EnrichedObject.entries_eq_of_entriesAgree_embed` and
  `EnrichedObject.classesWithEntry_of_countsAgree_embed` (`EnrichedExecutionEmbedding`).

**Source contract.** Proposition `H`'s "Then `Ex_{A∪B}(Hide_B(ι(Φ)) ⊎ ι(Φ′)) ≃_E Ex_{A∪B}(Φ ⊎ Φ′)`,
with no hypothesis on `Φ` beyond objectivity (in particular, no semantic separation or
normalisation for `B`)" is `entries_hide_embed_union`, and its "`≃_#` holds under
`Rig_pub(B, A ∪ B)`" is `classesWithEntry_hide_embed_union`, both by the route of its status
comment, "an instance of Theorem `thm:HA`, with `X = ι(Φ)`, hidden selection `B`, final selection
`A ∪ B` and `W = ι(Φ′)`, and of Proposition `prop:embedding`". Remark `adequacy-gives`'s
"Three applications of Theorem `thm:HA` give `Ex(Hide_D(Hide_A(X)) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E
Ex(Hide_{A∪D}(X) ⊎ W)` for every `W` free of `A ∪ D`" is `hide_hide_entriesAgree`; its "so
`Hide_D ∘ Hide_A` and `Hide_{A∪D}` are `≡_E`" is `hide_hide_contextEquivE`; and its "as in the proof
of Theorem `thm:algebra`(ii), `≡_E` is a congruence for hiding" is `ContextEquivE.hide` and
`ContextEquivE.hide_colour`, by that proof's chain "`Ex(Hide_c(X) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(Y ⊎ W)
≃_E Ex(Hide_c(Y) ⊎ W)`, by Theorem `thm:HA`, the hypothesis and Theorem `thm:HA` again", for
Theorem `thm:algebra`(ii)'s "If `X ≡_E Y` for `P`, then `Hide_c(X) ≡_E Hide_c(Y)` for `P ∪ {c}`".
The Remark's setting is Theorem `thm:algebra`'s: enriched objects, and selections closed under
`op`.

**Hypotheses.** What the statements add to the manuscript's, and their domains:
- The objects (`X`, and `Y` in the congruence) have objective values, (W1) and objective templates
  (`X.values.Objective`, `X.WellLabelled`, `X.SupportObjective`). The paper's enriched objects have
  them by Def `enriched`, as their values, labels and templates are rays, hence objective (Def
  `def:rays`), and their labelled rays meet (W1); `EnrichedObject` does not carry them, and HA's
  hypotheses ask for them. So they restrict `EnrichedObject` to the paper's enriched objects. HA's
  proofs read the first two; objective templates only fill `HidingHypotheses.supportObjective`.
- The contexts of the Remark are admissible for the hidden colours (`EnrichedObject.Admissible`):
  the paper's "enriched object free of `A ∪ D`", and exactly the context's side of HA's hypotheses.
  So the chain is stated for every such `W`, and `ContextEquivE` itself is concluded: it quantifies
  over admissible contexts, which have objective values, (W1) and objective templates, so HA
  applies to every context it quantifies over. No new equivalence is defined.
- `≡_E` in the Remark is for the private colours `A ∪ D`: HA needs the contexts free of the hidden
  colours.
- The colour `c` of the congruence is the selection of `c` with both polarities, `fun _ f => f = c`,
  as `EnrichedExample.privateC` reads a private colour. It is closed under `op`, as HA asks of a
  hidden selection; `{+c}` alone is not. The congruence is stated for every selection `C` closed
  under `op`, and `P` is any selection.
- Proposition `H`: `Φ` and `Φ′` are raw constellations, as in every execution statement of the
  library, and "no ray of `Φ′` has a colour in `B`" is `RawConstellation.NoSelectedRay`, read
  anywhere in a ray, which on objective rays is the colour at the head. The manuscript's
  disjointness of `A` and `B` is dropped: HA does not use it. `OpClosed A` gives `A ∪ B` closed
  under `op`, a field of HA's hypotheses (`opClosed_right`) that its proofs do not read. Nor does
  the Remark assume `A ∩ D = ∅`, which Theorem `thm:algebra`(iii) assumes for coherence.
- Every statement about execution takes the library's unification hypothesis `hMGU`, which the
  bridge proves for every signature.
- The readings are `EnrichedExecution`'s: `≃_E` is the same set of entries, `≃_#` a bijection
  between the classes with each entry, and `Rig_pub` reads colours on labels, which for `ι(Φ)` are
  the rays of `Φ`.

**Not claimed.** The Remark's counts and `≡_N`, with `≡_N`'s congruence (the second half of Theorem
`thm:algebra`(ii)); Proposition `coherence`, to which the Remark's last sentence compares it;
Proposition `H`'s counts for trees or finitely many classes of `Cl_B(ι(Φ))`, which
`hidingCountsOfTrees` and `hidingCountsOfFinite` would give in the same way; that
`Rig_pub(B, A ∪ B)` is needed for Proposition `H`'s counts; and Proposition `H`'s counterexample
without its hypothesis on `Φ′`.

**Choices.** Where the brief was silent:
- Proposition `H`'s right side is the library's plain execution of `Φ ⊎ Φ′`, not `ι(Φ ⊎ Φ′)`: on
  sets an equality of sets of entries, in the form in which
  `rayInjectiveExecutionEntries_expansion_disjointUnion` states ES2022's Lemma 3.17 for plain
  execution, in the fragment and under H1′ and H2 for `B` on `Φ`, which Proposition `H` does not
  assume (the manuscript: Lemma 3.17 fails as printed for plain execution); on counts a
  bijection, for each entry, with the library's classes over `Φ ⊎ Φ′` whose execution is that
  entry, the plain `U_e` of `StagedExecutionCounts`' `UnionClassesWithEntry`.
- The Remark's chain is the conjunction of its two `≃_E`, each against `Ex(X ⊎ W)`.
- The congruence takes `X ≡_E Y` as `ContextEquivE`, and is stated for every `C` closed under
  `op`; the paper's one colour is `ContextEquivE.hide_colour`.

**`Classical.choice`.** Every declaration that mentions hiding, classes, entries or the library's
execution depends on it, through `EnrichedClass` (the library's `SourceDiagram.correct2022`),
`EnrichedObject.hide`'s chosen presentations and the proofs of HA:
`EnrichedObject.entries_eq_of_entriesAgree_embed`,
`EnrichedObject.classesWithEntry_of_countsAgree_embed`, `EnrichedObject.entries_hide_embed_union`,
`EnrichedObject.classesWithEntry_hide_embed_union`, `EnrichedObject.hide_hide_entriesAgree`,
`EnrichedObject.hide_hide_contextEquivE`, `EnrichedObject.ContextEquivE.hide` and
`EnrichedObject.ContextEquivE.hide_colour`. The others do not: `EnrichedObject.Avoids.mono`,
`EnrichedObject.Admissible.mono`, `hidingHypotheses_of_admissible` and
`EnrichedObject.hidingHypotheses_embed`. No proof here calls a choice principle itself.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the statements are the manuscript's
Proposition `H` and Remark `adequacy-gives`, and the results are original (#58 record 7552934197).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Contexts and HA's hypotheses -/

namespace EnrichedObject

/-- **An object in which no colour of `Q` occurs has no colour of a smaller selection `P`**
(`HasSelectedColour.mono`). -/
theorem Avoids.mono {W : EnrichedObject σ} {P Q : Bool → Nat → Prop}
    (hPQ : ∀ p f, P p f → Q p f) (hW : W.Avoids Q) : W.Avoids P :=
  ⟨fun r => ⟨fun h => (hW.1 r).1 (HasSelectedColour.mono hPQ h),
      fun h => (hW.1 r).2 (HasSelectedColour.mono hPQ h)⟩,
    fun t ht h => hW.2 t ht (HasSelectedColour.mono hPQ h)⟩

/-- **An admissible context for `Q` is admissible for a smaller selection `P`.** -/
theorem Admissible.mono {W : EnrichedObject σ} {P Q : Bool → Nat → Prop}
    (hPQ : ∀ p f, P p f → Q p f) (hW : W.Admissible Q) : W.Admissible P :=
  ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.mono hPQ⟩

end EnrichedObject

/-- **HA's hypotheses from an admissible context**: an admissible context for `A`
(`EnrichedObject.Admissible`: objective values, (W1), objective templates, and no colour of `A`)
is the context's side of `HidingHypotheses`, so with objective values, (W1) and objective templates
for the object, and selections `A ⊆ B` closed under `op`, HA applies. -/
theorem hidingHypotheses_of_admissible {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hsup : X.SupportObjective)
    (hW : W.Admissible A) (hA : OpClosed A) (hB : OpClosed B) (hAB : ∀ p f, A p f → B p f) :
    HidingHypotheses X W A B :=
  ⟨hobj, hwl, hsup, hW.1, hW.2.1, hW.2.2.1, hA, hB, hAB, hW.2.2.2⟩

namespace EnrichedObject

/-- **The embeddings of objective constellations meet HA's hypotheses**, when no ray of the
context's constellation has a colour of the hidden selection: each ray labels itself
(`embed_wellLabelled`), there is no template (`embed_supportObjective`), and the context avoids the
hidden selection (`embed_avoids`). -/
theorem hidingHypotheses_embed {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}
    (hΦ : Φ.Objective) (hΦ' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hAB : ∀ p f, A p f → B p f) (h' : Φ'.NoSelectedRay A) :
    HidingHypotheses (embed Φ) (embed Φ') A B :=
  ⟨hΦ, embed_wellLabelled Φ, embed_supportObjective Φ, hΦ', embed_wellLabelled Φ',
    embed_supportObjective Φ', hA, hB, hAB, embed_avoids h'⟩

/-! ## Against an embedding -/

/-- **`≃_E` against `ι(Ψ)` is `≃_E` against the library's `Ex_B(Ψ)`**: `ι(Ψ)` has the entries
of the library's execution of `Ψ` (`embedEntries`). -/
theorem entries_eq_of_entriesAgree_embed
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Y : EnrichedObject σ} {Ψ : RawConstellation σ} {B : Bool → Nat → Prop}
    (h : Y.EntriesAgree (embed Ψ) B) : Y.Entries B = rayInjectiveExecutionEntries hMGU Ψ B :=
  funext fun s => propext ((h s).trans (embedEntries hMGU Ψ B s).1)

/-- **`≃_#` against `ι(Ψ)` is `≃_#` against the library's `Ex_B(Ψ)`**: for each entry, the
classes with that entry are in bijection with the library's classes over `Ψ` whose execution is
that entry, as the classes of `ι(Ψ)` are the library's, with the same entries (`embedClasses`),
restricted to each entry (`IndexBijection.subtypeIff`). -/
theorem classesWithEntry_of_countsAgree_embed
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Y : EnrichedObject σ} {Ψ : RawConstellation σ} {B : Bool → Nat → Prop}
    (h : Y.CountsAgree (embed Ψ) B) (s : UnorderedAlphaStar σ) :
    Nonempty (IndexBijection {κ : EnrichedClass Y B // κ.HasEntry s}
      {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) B //
        rayInjectiveExecution hMGU d = s}) := by
  obtain ⟨F, hF⟩ := embedClasses Ψ B
  obtain ⟨b⟩ := h s
  exact ⟨b.trans (F.subtypeIff _ _ fun κ => (hF κ).2.2 hMGU s)⟩

/-! ## Proposition `H` -/

/-- **Proposition `H`, sets**: for objective `Φ` and `Φ′`, selections `A` and `B` closed under
`op`, and no ray of `Φ′` with a colour in `B`, `Ex_{A∪B}(Hide_B(ι(Φ)) ⊎ ι(Φ′))` has the entries of
the library's plain `Ex_{A∪B}(Φ ⊎ Φ′)`. HA(1) (`hidingEntriesAgree`) with `X = ι(Φ)`, hidden
selection `B`, final selection `A ∪ B` and `W = ι(Φ′)` (`hidingHypotheses_embed`), then
`ι(Φ) ⊎ ι(Φ′) = ι(Φ ⊎ Φ′)` (`embed_disjointUnion`) and Prop `embedding`
(`entries_eq_of_entriesAgree_embed`). `A` and `B` need not be disjoint. -/
theorem entries_hide_embed_union
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}
    (hΦ : Φ.Objective) (hΦ' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (h' : Φ'.NoSelectedRay B) :
    (((embed Φ).hide hMGU B).union (embed Φ')).Entries (fun p f => A p f ∨ B p f) =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f) := by
  have hyp : HidingHypotheses (embed Φ) (embed Φ') B (fun p f => A p f ∨ B p f) :=
    hidingHypotheses_embed hΦ hΦ' hB (fun p f h => h.imp (hA p f) (hB p f))
      (fun _ _ => Or.inr) h'
  have h := hidingEntriesAgree hMGU hyp
  rw [← embed_disjointUnion Φ Φ'] at h
  exact entries_eq_of_entriesAgree_embed hMGU h

/-- **Proposition `H`, counts**: under `Rig_pub(B, A ∪ B)` as well, for each entry, the classes of
`Ex_{A∪B}(Hide_B(ι(Φ)) ⊎ ι(Φ′))` with that entry are in bijection with the library's classes over
`Φ ⊎ Φ′` whose execution is that entry. HA(3)'s sufficiency (`hidingCountsOfRigid`) with the same
instance, then `embed_disjointUnion` and Prop `embedding`
(`classesWithEntry_of_countsAgree_embed`). -/
theorem classesWithEntry_hide_embed_union
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}
    (hΦ : Φ.Objective) (hΦ' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (h' : Φ'.NoSelectedRay B) (hRig : (embed Φ).RigPub B fun p f => A p f ∨ B p f) :
    ∀ s : UnorderedAlphaStar σ, Nonempty (IndexBijection
      {κ : EnrichedClass (((embed Φ).hide hMGU B).union (embed Φ')) (fun p f => A p f ∨ B p f) //
        κ.HasEntry s}
      {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ.disjointUnion Φ'))
          (fun p f => A p f ∨ B p f) // rayInjectiveExecution hMGU d = s}) := by
  have hyp : HidingHypotheses (embed Φ) (embed Φ') B (fun p f => A p f ∨ B p f) :=
    hidingHypotheses_embed hΦ hΦ' hB (fun p f h => h.imp (hA p f) (hB p f))
      (fun _ _ => Or.inr) h'
  have h := hidingCountsOfRigid hMGU hyp hRig
  rw [← embed_disjointUnion Φ Φ'] at h
  exact classesWithEntry_of_countsAgree_embed hMGU h

/-! ## Remark `adequacy-gives`, sets -/

/-- **Hiding `A` then `D`, and hiding `A ∪ D`, against every context free of `A ∪ D`**:
`Ex(Hide_D(Hide_A(X)) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(Hide_{A∪D}(X) ⊎ W)`, all colours being selected,
for every `W` admissible for `A ∪ D`, the context's side of HA's hypotheses. Three applications of
HA(1) (`hidingEntriesAgree`): to `Hide_A(X)` hiding `D`, as hiding keeps the object's hypotheses
(`hidingHypotheses_hide`), to `X` hiding `A`, and to `X` hiding `A ∪ D`. `A` and `D` need not be
disjoint. -/
theorem hide_hide_entriesAgree
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A D : Bool → Nat → Prop}
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hsup : X.SupportObjective)
    (hA : OpClosed A) (hD : OpClosed D) (hW : W.Admissible fun p f => A p f ∨ D p f) :
    (((X.hide hMGU A).hide hMGU D).union W).EntriesAgree (X.union W) (fun _ _ => True) ∧
      (X.union W).EntriesAgree ((X.hide hMGU fun p f => A p f ∨ D p f).union W)
        (fun _ _ => True) := by
  have hall : OpClosed fun _ _ => True := fun _ _ _ => trivial
  have h₁ := hidingEntriesAgree hMGU (X.hidingHypotheses_hide hMGU (A' := A)
    (hidingHypotheses_of_admissible hobj hwl hsup (hW.mono fun _ _ => Or.inr) hD hall
      fun _ _ _ => trivial))
  have h₂ := hidingEntriesAgree hMGU (hidingHypotheses_of_admissible hobj hwl hsup
    (hW.mono fun _ _ => Or.inl) hA hall fun _ _ _ => trivial)
  have h₃ := hidingEntriesAgree hMGU (hidingHypotheses_of_admissible hobj hwl hsup hW
    (fun p f h => h.imp (hA p f) (hD p f)) hall fun _ _ _ => trivial)
  exact ⟨fun s => (h₁ s).trans (h₂ s), fun s => (h₃ s).symm⟩

/-- **`Hide_D ∘ Hide_A` and `Hide_{A∪D}` are `≡_E`** for the private colours `A ∪ D`: the chain of
`hide_hide_entriesAgree` against every admissible context. -/
theorem hide_hide_contextEquivE
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X : EnrichedObject σ} {A D : Bool → Nat → Prop}
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hsup : X.SupportObjective)
    (hA : OpClosed A) (hD : OpClosed D) :
    ((X.hide hMGU A).hide hMGU D).ContextEquivE (X.hide hMGU fun p f => A p f ∨ D p f)
      (fun p f => A p f ∨ D p f) := fun _ hW =>
  let h := hide_hide_entriesAgree hMGU hobj hwl hsup hA hD hW
  fun s => (h.1 s).trans (h.2 s)

/-- **`≡_E` is a congruence for hiding** (the proof of Theorem `thm:algebra`(ii)): if `X ≡_E Y`
for `P`, then `Hide_C(X) ≡_E Hide_C(Y)` for `P ∪ C`, for every selection `C` closed under `op`.
Against `W` admissible for `P ∪ C`,
`Ex(Hide_C(X) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(Y ⊎ W) ≃_E Ex(Hide_C(Y) ⊎ W)`, by HA(1)
(`hidingEntriesAgree`), the hypothesis, as `W` is admissible for `P`, and HA(1) again. -/
theorem ContextEquivE.hide
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X Y : EnrichedObject σ} {P C : Bool → Nat → Prop}
    (hX : X.values.Objective) (hXwl : X.WellLabelled) (hXsup : X.SupportObjective)
    (hY : Y.values.Objective) (hYwl : Y.WellLabelled) (hYsup : Y.SupportObjective)
    (hC : OpClosed C) (h : X.ContextEquivE Y P) :
    (X.hide hMGU C).ContextEquivE (Y.hide hMGU C) fun p f => P p f ∨ C p f := by
  intro W hW
  have hall : OpClosed fun _ _ => True := fun _ _ _ => trivial
  have hWC : W.Admissible C := hW.mono fun _ _ => Or.inr
  have hXW := hidingEntriesAgree hMGU
    (hidingHypotheses_of_admissible hX hXwl hXsup hWC hC hall fun _ _ _ => trivial)
  have hYW := hidingEntriesAgree hMGU
    (hidingHypotheses_of_admissible hY hYwl hYsup hWC hC hall fun _ _ _ => trivial)
  exact fun s => (hXW s).trans ((h W (hW.mono fun _ _ => Or.inl) s).trans (hYW s).symm)

/-- **The congruence for one colour** `c`, the paper's `Hide_c = Hide_{{c}}`: the selection of `c`
with both polarities, which is closed under `op` (`ContextEquivE.hide`). -/
theorem ContextEquivE.hide_colour
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X Y : EnrichedObject σ} {P : Bool → Nat → Prop}
    (hX : X.values.Objective) (hXwl : X.WellLabelled) (hXsup : X.SupportObjective)
    (hY : Y.values.Objective) (hYwl : Y.WellLabelled) (hYsup : Y.SupportObjective)
    (c : Nat) (h : X.ContextEquivE Y P) :
    (X.hide hMGU fun _ f => f = c).ContextEquivE (Y.hide hMGU fun _ f => f = c)
      fun p f => P p f ∨ f = c :=
  h.hide hMGU hX hXwl hXsup hY hYwl hYsup fun _ _ hf => hf

end EnrichedObject

end TranscendentalSyntax.SourceStellar
