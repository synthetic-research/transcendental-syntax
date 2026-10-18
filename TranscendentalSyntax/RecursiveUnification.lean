import TranscendentalSyntax.TotalUnification

/-!
# Study 21 — Direct well-founded finite unifier

Unlike a search for a sufficient fuel threshold, this solver follows the
verified lexicographic reduction relation directly. Its recursive
calls each carry the previously proved decrease and finite variable-
bound invariant. No external fuel parameter is required.

A separate computable input-bound extractor will remove the remaining
proof/index parameter from the public entry point.
-/

namespace TranscendentalSyntax
namespace RecursiveUnification

universe u
variable {Symbol : Type u} [DecidableEq Symbol]

open FiniteUnification UnificationDecision ExecutableUnifier
open UnificationProgress UnificationTermination TotalUnification
open UnificationObstructions

/-- Structural recursive unification with proof-carrying outcomes. -/
def decideBounded (N : Nat) (eqs : List (Equation Symbol))
    (hbound : Within N eqs) : Result eqs := by
  cases eqs with
  | nil =>
      exact .solved Term.var Derivation.empty
  | cons e rest =>
      rcases e with ⟨lhs,rhs⟩
      by_cases heq : lhs = rhs
      · subst rhs
        have ht : Within N rest :=
          within_tail N lhs rest hbound
        cases result : decideBounded N rest ht with
        | solved μ cert =>
            exact .solved μ (Derivation.reflexive lhs cert)
        | impossible ref =>
            exact .impossible (unsat_reflexive lhs rest ref)
      · cases lhs with
        | var x =>
            by_cases habs : absentB x rhs = true
            · have hx : x < N :=
                hbound x (seen_pivot x rhs rest)
              have hchild : Within N
                  (transform (Term.single x rhs) rest) :=
                within_eliminate N x rhs rest hbound
              cases result : decideBounded N
                  (transform (Term.single x rhs) rest) hchild with
              | solved μ cert =>
                  exact .solved (compose (Term.single x rhs) μ)
                    (Derivation.eliminate x rhs
                      ((absentB_iff x rhs).mp habs) cert)
              | impossible ref =>
                  exact .impossible (unsat_eliminate x rhs rest ref)
            · have hnot : ¬ Term.Absent x rhs := by
                intro h
                exact habs ((absentB_iff x rhs).mpr h)
              have hocc : Occurs x rhs :=
                (occurs_iff_not_absent x rhs).mpr hnot
              have hne : rhs ≠ Term.var x := by
                intro he
                exact heq he.symm
              exact .impossible (unsat_occurs x rhs rest hocc hne)
        | atom a =>
            cases rhs with
            | var x =>
                have hchild : Within N
                    ((Term.var x,Term.atom a)::rest) :=
                  within_flip N x (Term.atom a) rest hbound
                cases result : decideBounded N
                    ((Term.var x,Term.atom a)::rest) hchild with
                | solved μ cert =>
                    exact .solved μ (Derivation.orient (Term.atom a) x cert)
                | impossible ref =>
                    exact .impossible (unsat_flip (Term.atom a) x rest ref)
            | atom b =>
                have hab : a ≠ b := by
                  intro he
                  apply heq
                  cases he
                  rfl
                exact .impossible (unsat_atom_clash a b rest hab)
            | pair b c =>
                exact .impossible (unsat_atom_pair a b c rest)
        | pair a b =>
            cases rhs with
            | var x =>
                have hchild : Within N
                    ((Term.var x,Term.pair a b)::rest) :=
                  within_flip N x (Term.pair a b) rest hbound
                cases result : decideBounded N
                    ((Term.var x,Term.pair a b)::rest) hchild with
                | solved μ cert =>
                    exact .solved μ (Derivation.orient (Term.pair a b) x cert)
                | impossible ref =>
                    exact .impossible (unsat_flip (Term.pair a b) x rest ref)
            | atom c =>
                exact .impossible (unsat_pair_atom a b c rest)
            | pair c d =>
                have hchild : Within N ((a,c)::(b,d)::rest) :=
                  within_pair N a b c d rest hbound
                cases result : decideBounded N
                    ((a,c)::(b,d)::rest) hchild with
                | solved μ cert =>
                    exact .solved μ (Derivation.pair a b c d cert)
                | impossible ref =>
                    exact .impossible (unsat_pair a b c d rest ref)
termination_by progress N eqs
decreasing_by
  all_goals
    try subst eqs
    try subst e
    try subst lhs
    try subst rhs
    first
    | exact reflexive_smaller N _ _
    | exact eliminate_smaller N _ _ _ ((absentB_iff _ _).mp habs) hx
    | exact orient_atom_smaller N _ _ _
    | exact orient_pair_smaller N _ _ _ _
    | exact pair_smaller N _ _ _ _ _
    | assumption

end RecursiveUnification
end TranscendentalSyntax
