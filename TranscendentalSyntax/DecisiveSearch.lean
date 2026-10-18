import TranscendentalSyntax.UnificationStableStatus

/-!
# Study 21 — Constructive least-witness search

A decidable predicate with a proved finite witness can be searched
without assuming that the witness is supplied as runtime data.
The termination certificate is erased; runtime checks are executable.
-/

namespace TranscendentalSyntax
namespace DecisiveSearch

private def step (p : Nat → Prop) (next current : Nat) : Prop :=
  next = current + 1 ∧ ∀ k ≤ current, ¬ p k

private theorem step_wf {p : Nat → Prop}
    (hp : ∃ n, p n) : WellFounded (step p) := by
  obtain ⟨bound, hbound⟩ := hp
  refine ⟨?_⟩
  have accessible (fuel : Nat) :
      ∀ n, bound ≤ n + fuel → Acc (step p) n := by
    induction fuel with
    | zero =>
        intro n hn
        apply Acc.intro n
        intro m hm
        obtain ⟨_, hfalse⟩ := hm
        exact False.elim (hfalse bound hn hbound)
    | succ fuel ih =>
        intro n hn
        apply Acc.intro n
        intro m hm
        obtain ⟨heq, _⟩ := hm
        subst m
        apply ih (n + 1)
        omega
  intro n
  exact accessible bound n (by omega)

/-- A total witness search for decidable predicates on the naturals. -/
noncomputable def find (p : Nat → Prop) [DecidablePred p]
    (hp : ∃ n, p n) : {n : Nat // p n} :=
  @WellFounded.fix Nat
    (fun n => (∀ k < n, ¬ p k) → {m : Nat // p m})
    (step p) (step_wf hp)
    (fun n recur history =>
      if hn : p n then ⟨n, hn⟩
      else
        have absent : ∀ k ≤ n, ¬ p k := by
          intro k hk
          rcases Nat.lt_or_eq_of_le hk with hlt | heq
          · exact history k hlt
          · subst k
            exact hn
        recur (n + 1) ⟨rfl, absent⟩
          (fun k hk => absent k (by omega)))
    0 (fun k hk => False.elim (Nat.not_lt_zero k hk))

end DecisiveSearch
end TranscendentalSyntax
