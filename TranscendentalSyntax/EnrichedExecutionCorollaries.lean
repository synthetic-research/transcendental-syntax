import TranscendentalSyntax.EnrichedExecutionEmbedding
import TranscendentalSyntax.EnrichedExecutionRigidity

/-!
# Enriched execution: two corollaries of hiding adequacy (Prop `H`, Remark `adequacy-gives`)

The paper's Proposition `H` and the sets part of its Remark `adequacy-gives` (#58 record
7552934197), as instances of hiding adequacy (Theorem `thm:HA`) on HAP's representation R2 of
`EnrichedExecution`: HA(1) on sets (`hidingEntriesAgree`), HA(3)'s sufficiency
(`hidingCountsOfRigid`) and Prop `embedding` (`EnrichedExecutionEmbedding`).

Work in progress: the full docstring comes with the library files.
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
