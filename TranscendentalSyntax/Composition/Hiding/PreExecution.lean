import TranscendentalSyntax.Composition.Hiding.Adequacy
import TranscendentalSyntax.Composition.Hiding.Embedding

/-!
# Hiding adequacy with a programme as the context

Read with the context as a second programme, hiding adequacy compares a partial execution with
the execution of the union. For programmes `Φ'` and `Φ` and symbols `A` and `B`, when no literal
of `Φ'` has a symbol in `B`, the enriched execution of `ι(Φ') ⊎ Hide_B(ι(Φ))` on `A ∪ B` and the
execution of `Φ' ⊎ Φ` on `A ∪ B`, with structural maximality, have the same resolvents
(`EnrichedObject.hide_embed_resolventsAgree`). It is the instance of hiding adequacy on sets
(`EnrichedObject.hiding_resolventsAgree`) with `X = ι(Φ)`, `W = ι(Φ')`, `B` hidden and `A ∪ B`
executed, followed by the embedding of the union (`EnrichedObject.embedClass`,
`EnrichedObject.resolvent_embedClass`). No hypothesis on `Φ` is needed, and `A` and `B` need not
be disjoint.

Source: the paper's Proposition `prop:H`, on sets; its appendix on Lean declarations numbers it
F50. The paper writes `Hide_B(ι(Φ)) ⊎ ι(Φ')` and `Φ ⊎ Φ'`; the context comes first here, as in
`EnrichedObject.ContextEquivE`. Its programmes are objective constellations; every clause is
objective here, since signs occur only at the head of a literal. Not proved here: the counts,
which the paper states under the rigidity condition `Rig_pub(B, A ∪ B)`.
-/

namespace TranscendentalSyntax

universe u v

namespace EnrichedObject

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u}

omit [DecidableEq Symbol] in
/-- A programme with no literal on the symbols `B` gives an object that avoids `B`. -/
theorem avoids_embed {Φ : κ → Clause Symbol} {B : Symbol → Prop}
    (h : ∀ k a, Item.literal a ∈ Φ k → ¬ B a.symbol) : (embed Φ).Avoids B := fun a ha => by
  obtain ⟨k, hk⟩ := obligation_embed.mp ha
  exact h k a hk

/-- **Proposition `prop:H`, on sets.** When no literal of `Φ'` has a symbol in `B`, every class
of `ι(Φ') ⊎ Hide_B(ι(Φ))` on `A ∪ B` has the resolvent of a class of `Φ' ⊎ Φ` on `A ∪ B` with
structural maximality, up to permutation and renaming, and conversely. -/
theorem hide_embed_resolventsAgree (Φ' : κ → Clause Symbol) (Φ : ι → Clause Symbol)
    (A B : Symbol → Prop) (h : ∀ k a, Item.literal a ∈ Φ' k → ¬ B a.symbol) :
    (∀ c : EnrichedExecution ((embed Φ').union ((embed Φ).hide B)) (fun s => A s ∨ B s),
      ∃ d : Execution (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal,
        Clause.Variant (EnrichedExecution.resolvent _ _ c)
          (Execution.resolvent (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal d)) ∧
    (∀ d : Execution (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal,
      ∃ c : EnrichedExecution ((embed Φ').union ((embed Φ).hide B)) (fun s => A s ∨ B s),
        Clause.Variant (EnrichedExecution.resolvent _ _ c)
          (Execution.resolvent (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal d)) := by
  have hHA := hiding_resolventsAgree (X := embed Φ) (W := embed Φ') (A := B)
    (B := fun s => A s ∨ B s) (fun _ hs => Or.inr hs) (avoids_embed h)
  have hX : (embed Φ').union (embed Φ) = embed (Sum.elim Φ' Φ) := (embed_union Φ' Φ).symm
  refine ⟨fun c => ?_, fun d => ?_⟩
  · obtain ⟨c', hc'⟩ := hHA.1 c
    exact ⟨embedClass hX _ c', hc'.trans (resolvent_embedClass hX c')⟩
  · obtain ⟨c, hc⟩ := hHA.2 (embedClassInv hX _ d)
    refine ⟨c, hc.trans ?_⟩
    have := resolvent_embedClass hX (embedClassInv hX _ d)
    rwa [embedClass_embedClassInv hX d] at this

end EnrichedObject

end TranscendentalSyntax
