import Experiments.LocalisedStellar.BlockFusion

/-!
# Research probe (#58, C3): the statement of the one-star composite

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

The wired cut at a negative literal of two one-star constellations with one link between them is
one star: the first star's rays without its cut ray, then the second star's rays without its cut
ray under the substitution that sends `x` to the payload `u` of the first cut ray and renames the
other variables apart. Stated here as a proposition (`OneStarCutStatement`), before its proof
(`Probe/R00OneStarCut.lean`), so that its uses (`Probe/R00Composites.lean`) can be written against
it.

- `X = [rs₁]`, a member of `⊢ Xⱼ^⊥, Γ` with `Xⱼ^⊥` at `w`, its ray at position `c₁` the cut ray
  `−w(u)`;
- `Y = [rs₂]`, a member of `⊢ Xⱼ, Δ` with `Xⱼ` at `w'`, its ray at position `c₂` the cut ray
  `+w'(x)`;
- no other ray of either star has a colour of the interface;
- the variables of `rs₁` are below `N`;
- then `wiredCut A w w' X Y` presents `[rs₁ ∖ c₁ ++ (rs₂ ∖ c₂)[σ]]`, with `σ x = u` and
  `σ y = y + N` for `y ≠ x`.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-- **The substitution of the second star**: `x ↦ u`, and every other variable `y ↦ y + N`, apart
from the variables of the first star. -/
def cutSubst (u : Term signature) (N : Nat) : Nat → Term signature :=
  fun y => if y = 0 then u else .var (y + N)

/-- **The one-star composite** (statement): the wired cut at a negative literal of two one-star
members with one link is the star of their free rays, the second's under `cutSubst`. -/
def OneStarCutStatement (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    Prop :=
  ∀ {j : Nat} {w w' : SequentVertex} {Γ Δ : Placement}
    (_hap : PlacedApart ((.negAtom j, w) :: (.negAtom j, w') :: (Γ ++ Δ)))
    {rs₁ rs₂ : List (Term signature)} {c₁ c₂ : Nat} (hc₁ : c₁ < rs₁.length)
    (hc₂ : c₂ < rs₂.length)
    (_hX : placed ((.negAtom j, w) :: Γ) (RawConstellation.ofList [listStar rs₁]))
    (_hY : placed (((Formula.negAtom j).dual, w') :: Δ) (RawConstellation.ofList [listStar rs₂]))
    {u : Term signature} (_hu₁ : rs₁[c₁] = siteRay false (.address w) u)
    (_hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (_hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (_hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
    {N : Nat} (_hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N),
    (wiredCut hMGU (.negAtom j) w w' (RawConstellation.ofList [listStar rs₁])
        (RawConstellation.ofList [listStar rs₂])).PresentationEquivalent
      (RawConstellation.ofList
        [listStar (rs₁.eraseIdx c₁ ++ (rs₂.eraseIdx c₂).map (Term.subst (cutSubst u N)))])

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
