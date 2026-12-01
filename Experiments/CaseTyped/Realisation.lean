import Experiments.CaseTyped.ArrowRelations

/-!
# R_c⁺: the realisation of the nonempty partial maps `V_A ⇀ Real⁺(B)` (D1-c, its second half)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is D1-c's second half, as the review of #488 sets
it (§3, "P2 / next-target correction").

**What it proves.**
- *The relation of a non-empty candidate is nonempty* (`exists_arrowRel_of_rcShaped`; the review of
  #488, §3: "Choose its typing context and the assignment of genValue at every assigned sort; its
  two payloads produce an ArrowRel pair. Therefore its relation is nonempty"): so the empty partial
  map is the relation of no non-empty R_c-shaped candidate.

**Ledger** (plan §4). Scope: base. Generated here: `exists_arrowRel_of_rcShaped` (G1.rel, given
S0.*). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowRelations`, for the relation's ground instances
(`exists_starGround_of_closedSorted`, `arrowRel_of_starGround`); through it
`CaseTyped.ArrowPlacement` (`arrowShape_of_rcShaped`) and `CaseTyped.CoPoints` (`genValue`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The relation of a non-empty candidate is nonempty -/

section Nonempty

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **A non-empty R_c-shaped candidate has a nonempty relation** (generated; ledger G1.rel, given
S0.*; the review of #488, §3, "P2 / next-target correction": "RcShaped at arrowPlacement forces an
occurring star (#487). Choose its typing context and the assignment of genValue at every assigned
sort; its two payloads produce an ArrowRel pair. Therefore its relation is nonempty"): a star of
`f` and the sort context that types it, with `genValue` at every sorted variable, extended to a
sorted ground instance (`exists_starGround_of_closedSorted`), send the star's input and output
payloads to a pair of `R_f` (`arrowRel_of_starGround`). So the empty partial map is the relation of
no candidate of this domain. -/
theorem exists_arrowRel_of_rcShaped (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hf₀ : ∃ k, (f k).isSome) :
    ∃ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y := by
  obtain ⟨k, hk⟩ := hf₀
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓ⟩ := hf.typed k s hs
  have hsh := arrowShape_of_rcShaped ha hb hf
  obtain ⟨p, π, hp⟩ := hsh.input k hk
  obtain ⟨q, t, hq⟩ := hsh.output k hk
  have hσ : ClosedSorted genSignature Γ fun x => match Γ x with
      | some τ => genValue τ
      | none => .var x := fun x τ hx => by
    show IsValue genSignature τ (match Γ x with | some τ => genValue τ | none => .var x)
    rw [hx]
    exact isValue_genValue τ
  obtain ⟨ζ, hζ, -⟩ := exists_starGround_of_closedSorted hΓ hσ
  exact ⟨_, _, arrowRel_of_starGround hs hζ hp hq⟩

end Nonempty

end TranscendentalSyntax.MLL.CaseTyped
