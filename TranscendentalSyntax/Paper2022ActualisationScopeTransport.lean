import TranscendentalSyntax.Paper2022PrincipalResidual

/-!
# Track A2 — scope-sensitive actualisation

An actual 2022 Phi+phi source star carries local Nat names. The newly
fused star already contains the selected unifier's reified old variable
names; unchanged old templates do not. A free-port equivalence alone
therefore does not transport actualised values.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Heterogeneous substitution: move terms from a new diagram's
occurrence-variable type back into the old diagram's type. -/
def ScopedTerm.changeScopes {σ : Signature} {ι κ : Type}
    (τ : ι → Nat → ScopedTerm σ κ) :
    ScopedTerm σ ι → ScopedTerm σ κ
  | .var v x => τ v x
  | .app head args => .app head (fun i => changeScopes τ (args i))

/-- A commutative square for substitutions follows from its variable
instances. This is not a theorem of MGU existence or diagram fusion. -/
theorem ScopedTerm.changeScopes_subst_naturality
    {σ : Signature} {ι κ : Type}
    (τ : ι → Nat → ScopedTerm σ κ)
    (ν : ι → Nat → ScopedTerm σ ι)
    (r : κ → Nat → ScopedTerm σ κ)
    (h : ∀ v x, ScopedTerm.changeScopes τ (ν v x) =
      ScopedTerm.subst r (τ v x))
    (t : ScopedTerm σ ι) :
    ScopedTerm.changeScopes τ (ScopedTerm.subst ν t) =
      ScopedTerm.subst r (ScopedTerm.changeScopes τ t) := by
  induction t with
  | var v x => exact h v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes τ (ScopedTerm.subst ν (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst r (ScopedTerm.changeScopes τ (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Total inverse for the source's collision-free code for Fin n
when there is at least one original vertex. -/
def ScopedTerm.decodeFiniteCode {σ : Signature}
    (n : Nat) (hn : 0 < n) (k : Nat) : ScopedTerm σ (Fin n) :=
  .var ⟨k % n, Nat.mod_lt k hn⟩ (k / n)

/-- Distinct old occurrence scopes do not collapse when Nat-reified. -/
theorem ScopedTerm.decodeFiniteCode_encoded
    {σ : Signature} (n : Nat) (hn : 0 < n)
    (v : Fin n) (x : Nat) :
    (ScopedTerm.decodeFiniteCode n hn
      ((ScopeCode.forFin n).encode v x) : ScopedTerm σ (Fin n)) =
      .var v x := by
  have hcode :
      (ScopeCode.forFin n).encode
        ⟨((ScopeCode.forFin n).encode v x) % n,
          Nat.mod_lt _ hn⟩
        (((ScopeCode.forFin n).encode v x) / n) =
      (ScopeCode.forFin n).encode v x := by
    change n * ((n * x + v.val) / n) + (n * x + v.val) % n =
      n * x + v.val
    simpa only [Nat.add_comm] using (Nat.mod_add_div (n * x + v.val) n)
  obtain ⟨hv, hx⟩ := (ScopeCode.forFin n).injective hcode
  unfold ScopedTerm.decodeFiniteCode
  change ScopedTerm.var
    ⟨((ScopeCode.forFin n).encode v x) % n, Nat.mod_lt _ hn⟩
    (((ScopeCode.forFin n).encode v x) / n) = .var v x
  rw [hv, hx]

/-- A fully coloured source reification is lossless after restoring
the old occurrence scope. -/
theorem ScopedTerm.changeScopes_from_reified
    {σ : Signature} {ι : Type}
    (n : Nat) (hn : 0 < n) (w : ι)
    (t : ScopedTerm σ (Fin n)) :
    ScopedTerm.changeScopes
      (fun (_ : ι) k => ScopedTerm.decodeFiniteCode n hn k)
      (ScopedTerm.fromTerm w (t.toSource (ScopeCode.forFin n))) = t := by
  induction t with
  | var v x =>
      exact ScopedTerm.decodeFiniteCode_encoded n hn v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes
          (fun (_ : ι) k => ScopedTerm.decodeFiniteCode n hn k)
          (ScopedTerm.fromTerm w ((args i).toSource (ScopeCode.forFin n)))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The end-to-end old/new actualisation equality under two *separate*
substantive conditions: actual ray-value transport, and coherence of
the chosen global principal substitutions. These are obligations;
neither is inferred from the port bijection. -/
theorem DiagramOver.actualisation_changeScopes_of_naturality
    {σ : Signature} {Ψ Ω : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (Δ : DiagramOver Ω A)
    (ports : IndexIso
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q})
    (u : δ.PrincipalProblemSolution)
    (ν : Δ.PrincipalProblemSolution)
    (τ : Fin Δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hraw : ∀ p, ScopedTerm.changeScopes τ
      (Δ.freeRayTerm (ports.forward p)) = δ.freeRayTerm p)
    (hnatural : ∀ v x, ScopedTerm.changeScopes τ (ν.substitution v x) =
      ScopedTerm.subst u.substitution (τ v x))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.changeScopes τ (ν.actualisation (ports.forward p)) =
      u.actualisation p := by
  change ScopedTerm.changeScopes τ
      (ScopedTerm.subst ν.substitution (Δ.freeRayTerm (ports.forward p))) =
    ScopedTerm.subst u.substitution (δ.freeRayTerm p)
  rw [ScopedTerm.changeScopes_subst_naturality τ
    ν.substitution u.substitution hnatural, hraw p]

end TranscendentalSyntax.SourceStellar
