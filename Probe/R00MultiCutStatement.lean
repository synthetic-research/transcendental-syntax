import Probe.R00OneStarStatement
import Probe.R00LemmaS

/-!
# Research probe (#58, C3): the statement of the multi-link composite

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

The one-star composite (`OneStarCutStatement`) for a cut at a `⅋` of negative literals `A`, one
link per leaf, through one wire per leaf. `X = ⊎ₛ [xs s]` and `Y = ⊎_q [ys q]`, with the stars of
`Y` indexed by the leaves of `A`: the star `ys q` holds the cut ray `+w'·π_q(x)` of the leaf `q`,
at position `d q`, and the star `xs (a q)` of `X` holds its cut ray `−w·π_q(u_q)`, at position
`c q`. Each star of `X` holds at most one cut ray (`a` is injective, `b` its inverse), and no
other ray of either side has a colour of the interface. Then the wired cut presents
`⊎ₛ [fusedRays s]`: a star of `X` that holds no cut ray is kept, and the one that holds the cut ray
of the leaf `q` is fused with `ys q`, its rays without the cut ray, then those of `ys q` without
theirs under `cutSubst (u q) N`. Stated here as a proposition (`MultiCutStatement`) before its
proof.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-- **One star per index**: the constellation `[f 0] ⊎ … ⊎ [f (n − 1)]`. -/
def starsOf {n : Nat} (f : Fin n → List (Term signature)) : RawConstellation signature :=
  RawConstellation.ofList ((List.finRange n).map fun i => listStar (f i))

/-- **The fused stars of a multi-link cut**: a star of `X` with no cut ray is kept; the one with
the cut ray of the leaf `q` is fused with `ys q`. -/
def fusedRays {m n : Nat} (xs : Fin m → List (Term signature)) (ys : Fin n → List (Term signature))
    (b : Fin m → Option (Fin n)) (c d : Fin n → Nat) (u : Fin n → Term signature) (N : Nat) :
    Fin m → List (Term signature) :=
  fun s => match b s with
    | some q => (xs s).eraseIdx (c q) ++ ((ys q).eraseIdx (d q)).map (Term.subst (cutSubst (u q) N))
    | none => xs s

/-- **The multi-link composite** (statement): the wired cut at a `⅋` of negative literals, one link
per leaf, of two constellations whose stars hold at most one cut ray each, is the constellation of
the fused stars. -/
def MultiCutStatement (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    Prop :=
  ∀ {A : Formula} (_hA : IsNegPar A) {w w' : SequentVertex} {Γ Δ : Placement} {m : Nat}
    (_hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (xs : Fin m → List (Term signature)) (ys : Fin A.leafRoutes.length → List (Term signature))
    (_hX : placed ((A, w) :: Γ) (starsOf xs)) (_hY : placed ((A.dual, w') :: Δ) (starsOf ys))
    (a : Fin A.leafRoutes.length → Fin m) (b : Fin m → Option (Fin A.leafRoutes.length))
    (_hab : ∀ s q, b s = some q ↔ a q = s)
    (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
    (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
    (_hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q))
    (_hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
    (_hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p])
    (_hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p])
    {N : Nat} (_hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N),
    (wiredCut hMGU A w w' (starsOf xs) (starsOf ys)).PresentationEquivalent
      (starsOf (fusedRays xs ys b c d u N))

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
