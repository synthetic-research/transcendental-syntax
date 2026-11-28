import Probe.R00Bridge

/-!
# Research probe (#58, C3): the explicit representative of `famK3F`, statements

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

Statements only, written before any proof. Each `…Statement` is a `Prop`, and none is proved here.
The only proofs are `rfl`, in examples that evaluate the definitions on closed data. The subject is
the item that `Probe/R00GeneralK3.lean` leaves open: `famK3F (φ, t)` is the class of the one
constellation `⊎ₛ [+0(π_s)(x), −1(π′_k)(t_k) : φ(k) = s]`, whose stars hold several output leaves,
beyond the multi-link composite's hypotheses.

Notation as in `Probe/R00Decomposition.lean`: `[…]` is the star `listStar […]`, `±r(π)(p)` the site
ray `siteRay _ (.address (r, π)) p`, and `π_s`, `π′_k` are the leaf routes of `parList (i :: l)`
and `parList (j :: l′)`.

1. **The multi-link composite, several cut rays per star** (`GenMultiCutStatement`). The setting of
   `MultiCutStatement` (`Probe/R00MultiCutStatement.lean`), with `a`, the star of `X` that holds the
   cut ray of each leaf, no longer injective. The star `s` holds the cut rays of all the leaves `q`
   with `a q = s` (`genHeldLeaves`). Its fused star (`genFusedRays`) is its rays off its cut
   positions (`genKeptRays`, a filter on the positions), then, for each held leaf `q` in increasing
   order, the rays of `ys q` off `d q` under `cutSubst (u q) (N + q·K)`, with `K` bounding the
   variables of every `ys q`. The attached stars are renamed apart from `X` and from each other.
   `MultiCutStatement` is the case of an injective `a`, up to a variant of each fused star.
2. **The explicit representative** (`explicitRays`, `ExplicitRepStatement`). For
   `f : FamHom (i :: l) (j :: l′)`, the star of the input leaf `s` is `+0(π_s)(x)`, then
   `−1(π′_k)(t_k)` for each output `k` with `φ k = s`, in increasing `k`. An input that no output
   uses keeps the discard `[+0(π_s)(x)]`. The statement: this constellation is an admissible arrow
   over `(parList (i :: l))^⊥, parList (j :: l′)` at the roots, and its class is `(famK3F f).1`.
   For one output, `explicitRays f` is `dc_rays` (`ExplicitRaysOneOutputStatement`, and the
   examples for `decompF` on one input and for `famProj` on `[i]` and on `[e, e′]`). There the
   statement agrees with `decompF_eq_cls_of` and `famProj_eq_cls_of`.
3. **The corollary** (`ExplicitRepCMorStatement`): that class is a comonoid morphism
   `famObj (i :: l) → famObj (j :: l′)`.

The labels: [Lean research] for every declaration here. Every `…Statement` is stated, not proved.
Every "proof route" in a docstring is [to do], and every "[hand]" remark is unchecked in Lean.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## 1. The multi-link composite, several cut rays per star -/

section GenMultiCut

/-- **The leaves whose cut rays the star `s` of `X` holds**: the `q` with `a q = s`, in increasing
order. -/
def genHeldLeaves {m n : Nat} (a : Fin n → Fin m) (s : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun q => decide (a q = s)

/-- **The rays of the star `s` of `X` off its cut positions**, in order. They are those at the
positions `p` with `p ≠ c q` for every leaf `q` that `s` holds, the predicate of
`GenMultiCutStatement`'s `_hfreeX`. The encoding is a filter on the positions (`List.zipIdx`): it
needs no further data, and no hypothesis on `c` beyond the statement's. When `s` holds no leaf, it
is `xs s`; when `s` holds one leaf `q`, it is `(xs s).eraseIdx (c q)` [hand]. -/
def genKeptRays {m n : Nat} (xs : Fin m → List (Term signature)) (a : Fin n → Fin m)
    (c : Fin n → Nat) (s : Fin m) : List (Term signature) :=
  ((xs s).zipIdx.filter fun e => decide (∀ q, a q = s → e.2 ≠ c q)).map Prod.fst

/-- **The fused stars of a multi-link cut, several cut rays per star.** The star `s` of `X` keeps
its rays off its cut positions (`genKeptRays`). They are followed, for each leaf `q` that `s` holds
(`genHeldLeaves`, in increasing `q`), by the rays of `ys q` off `d q` under
`cutSubst (u q) (N + q·K)`. A star that holds no cut ray is kept.

The offsets. Take the variables of `X` below `N` and those of every `ys q` below `K`. Then
`cutSubst (u q) (N + q·K)` sends `x` to `u q`, and the other variables of `ys q` into
`[N + q·K + 1, N + (q + 1)·K)`. So the attached stars are apart from `X` and from each other.

`fusedRays` is the case of an injective `a`, with its inverse `b`, up to a renaming. There the
star `s` with `b s = some q` is `(xs s).eraseIdx (c q)` followed by `(ys q).eraseIdx (d q)` under
`cutSubst (u q) N`, where this has `cutSubst (u q) (N + q·K)`. The two stars are variants, by the
permutation of the variables that exchanges `y + N` and `y + N + q·K` for `0 < y < K` [hand]. -/
def genFusedRays {m n : Nat} (xs : Fin m → List (Term signature))
    (ys : Fin n → List (Term signature)) (a : Fin n → Fin m) (c d : Fin n → Nat)
    (u : Fin n → Term signature) (N K : Nat) : Fin m → List (Term signature) :=
  fun s => genKeptRays xs a c s ++ (genHeldLeaves a s).flatMap fun q =>
    ((ys q).eraseIdx (d q)).map (Term.subst (cutSubst (u q) (N + q.val * K)))

/-! The definitions on closed data, by `rfl`. One star `[p, c₀, c₁]` of `X` holds both leaves of
`Y`, at the positions `1` and `2`, and each star `[v q, y q]` of `Y` has its cut ray first. The
fused star is `p`, then `y 0` and `y 1`, each under its own offset. -/

example (p c₀ c₁ : Term signature) (v y u : Fin 2 → Term signature) (N K : Nat) :
    genFusedRays (fun _ : Fin 1 => [p, c₀, c₁]) (fun q => [v q, y q]) (fun _ => 0)
        (fun q => q.val + 1) (fun _ => 0) u N K 0 =
      [p, Term.subst (cutSubst (u 0) (N + 0 * K)) (y 0),
        Term.subst (cutSubst (u 1) (N + 1 * K)) (y 1)] := rfl

/-- **The multi-link composite, several cut rays per star** (statement). The wired cut at a `⅋` of
negative literals, one link per leaf, of `X = ⊎ₛ [xs s]` and `Y = ⊎_q [ys q]` presents
`⊎ₛ [genFusedRays s]`. The hypotheses are those of `MultiCutStatement`, with two changes.
- `b` and its `_hab` are gone: `a` need not be injective. The star `xs s` holds the cut rays
  `−w·π_q(u_q)` of all the leaves `q` with `a q = s`, at the positions `c q`. Two such positions
  are distinct, since the two rays are at distinct sites (`Formula.leafRoutes_nodup`) [hand], so no
  hypothesis asks for it. `_hfreeX` already had the form for several cut rays per star.
- `K` bounds the variables of every star of `Y` (`_hK`), for the offsets of `genFusedRays`.

**`MultiCutStatement` is the special case** of an injective `a`, `b` its inverse. Its conclusion
follows from this one, with `K` any bound of the variables of the finitely many rays of `Y`, by a
variant of each fused star (see `genFusedRays`), which `PresentationEquivalent` allows [hand].

Proof route [to do]: that of `wiredCut_multi` (`Probe/R00MultiCut.lean`), with larger classes. The
class of the star `s` of `X` is `s` with the wire and the star of `Y` of every leaf that `s` holds,
a tree. The family that is the identity on `X`, `u q` on the wire of `q` and
`cutSubst (u q) (N + q·K)` on `ys q` solves its links. Its free ports are the rays of `xs s` off the
cut positions and those of each held `ys q` off `d q`. -/
def GenMultiCutStatement : Prop :=
  ∀ {A : Formula} (_hA : IsNegPar A) {w w' : SequentVertex} {Γ Δ : Placement} {m : Nat}
    (_hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (xs : Fin m → List (Term signature)) (ys : Fin A.leafRoutes.length → List (Term signature))
    (_hX : placed ((A, w) :: Γ) (starsOf xs)) (_hY : placed ((A.dual, w') :: Δ) (starsOf ys))
    (a : Fin A.leafRoutes.length → Fin m)
    (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
    (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
    (_hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q))
    (_hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
    (_hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p])
    (_hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p])
    {N : Nat} (_hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    {K : Nat} (_hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K),
    (wiredCut hMGU A w w' (starsOf xs) (starsOf ys)).PresentationEquivalent
      (starsOf (genFusedRays xs ys a c d u N K))

end GenMultiCut

/-! ## 2. The explicit representative of `famK3F f` -/

section Explicit

/-- **The explicit representative of `famK3F f`, star by star.** For `f : FamHom (i :: l) (j :: l′)`
and the input leaf `s`, the star is `+0(π_s)(x)`, followed by `−1(π′_k)(t_k)` for each output `k`
with `φ k = s`, in increasing `k`. An input that no output uses keeps the discard `[+0(π_s)(x)]`.

The indices. The stars are indexed by the leaves of `parList (i :: l)`, as in `dc_rays`, while `f`
is indexed by `Fin (i :: l).length` and `Fin (j :: l′).length`. The lengths agree, but not by
definition: `dc_leafRoutes_length`, which `leafAtoms_spec` also gives, from its first and third
parts. So `φ k = s` compares the values, and `π′_k` reads the leaf routes of `parList (j :: l′)` at
`k` through `Fin.cast`. -/
def explicitRays {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}
    (f : FamHom (i :: l) (j :: l')) (s : Fin (parList (i :: l)).leafRoutes.length) :
    List (Term signature) :=
  siteRay true (.address (0, (parList (i :: l)).leafRoutes[s])) X ::
    ((List.finRange (j :: l').length).filter fun k => decide ((f.φ k).val = s.val)).map fun k =>
      siteRay false
        (.address (1, (parList (j :: l')).leafRoutes[Fin.cast (dc_leafRoutes_length j l').symm k]))
        (f.t k)

/-- **For one output, `explicitRays` is `dc_rays`** (statement). For `f : i :: l → [j]`, the star of
the input leaf `s` is `[+0(π_s)(x), −1([])(t 0)]` if `s = φ 0`, and `[+0(π_s)(x)]` otherwise, the
one leaf route of `parList [j] = X_j^⊥` being `[]`. This is `Q_{φ 0, t 0}` of
`Probe/R00Decomposition.lean`, the representative of `decompF (φ 0, t 0)` in `decompF_eq_cls_of`.
For `φ 0 = k` and `t 0 = x` it is `P_k`, the representative of `famProj k` in
`famProj_eq_cls_of`. The examples below check the closed cases by `rfl`.

Proof route [to do]: `List.finRange 1` is `[0]`; split on `(f.φ 0).val = s.val`. -/
def ExplicitRaysOneOutputStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (j : Nat) (f : FamHom (i :: l) [j])
    (s : Fin (parList (i :: l)).leafRoutes.length),
    explicitRays f s =
      dc_rays (parList (i :: l)) 0 1 (f.φ ⟨0, Nat.zero_lt_one⟩).val (f.t ⟨0, Nat.zero_lt_one⟩) s

/-! The agreement with `dc_rays` for one output, on closed homs, by `rfl`.
- `decompF` on one input: `famIndexDotX i e`, the term `(indexTerm i)·x` from `[e]` to `[i]`.
- `famProj` on `[i]`: the identity, whose representative is `h_x` (`dc_rays_singleton`).
- `famProj` on `[e, e′]`: the projections `FamHom.fst [e] [e′]` and `FamHom.snd [e] [e′]` of
  `Fam_×(M)`, at both input leaves. `famK3F` sends them to `famProj 0` and `famProj 1` [hand].
- Several outputs, for contrast: the diagonal `⟨1, 1⟩ : [i] → [i, i]` is one star that holds both
  output leaves, `[+0([])(x), −1([l])(x), −1([r])(x)]`. -/

example (i e : Nat) :
    explicitRays (famIndexDotX i e) ⟨0, Nat.zero_lt_one⟩ =
      dc_rays (parList [e]) 0 1 0 (dot (indexTerm i) X) ⟨0, Nat.zero_lt_one⟩ := rfl

example (i : Nat) :
    explicitRays (FamHom.id [i]) ⟨0, Nat.zero_lt_one⟩ =
      dc_rays (parList [i]) 0 1 0 X ⟨0, Nat.zero_lt_one⟩ := rfl

example (e e' : Nat) :
    explicitRays (FamHom.fst [e] [e']) ⟨0, Nat.zero_lt_succ _⟩ =
      dc_rays (parList [e, e']) 0 1 0 X ⟨0, Nat.zero_lt_succ _⟩ := rfl

example (e e' : Nat) :
    explicitRays (FamHom.fst [e] [e']) ⟨1, Nat.lt_succ_self 1⟩ =
      dc_rays (parList [e, e']) 0 1 0 X ⟨1, Nat.lt_succ_self 1⟩ := rfl

example (e e' : Nat) :
    explicitRays (FamHom.snd [e] [e']) ⟨0, Nat.zero_lt_succ _⟩ =
      dc_rays (parList [e, e']) 0 1 1 X ⟨0, Nat.zero_lt_succ _⟩ := rfl

example (e e' : Nat) :
    explicitRays (FamHom.snd [e] [e']) ⟨1, Nat.lt_succ_self 1⟩ =
      dc_rays (parList [e, e']) 0 1 1 X ⟨1, Nat.lt_succ_self 1⟩ := rfl

example (i : Nat) :
    explicitRays (FamHom.pair (FamHom.id [i]) (FamHom.id [i])) ⟨0, Nat.zero_lt_one⟩ =
      [siteRay true (.address (0, [])) X, siteRay false (.address (1, [.left])) X,
        siteRay false (.address (1, [.right])) X] := rfl

/-- **The explicit representative of `famK3F f`** (statement). For every hom
`f : i :: l → j :: l′` of `Fam_×(M)`, `⊎ₛ [explicitRays f s]` is an admissible arrow over
`(parList (i :: l))^⊥, parList (j :: l′)` at the roots `0, 1`, and its class is `famK3F f`.

The form, and why it is the right one.
- *The ray order* does not matter. Classes are taken up to `~ps`, which matches the rays of each
  star by a bijection (`plainSiteEquivalent_iff`). The input ray first, then the outputs in
  increasing `k`, is a choice, that of `dc_rays`.
- *The root placement* is the one in the type of `(famK3F f).1`, unfolded. `(admStar hMGU).Hom Γ`
  is the type of the classes over `rootPlacement Γ 0`, `(admStar hMGU).dual` is `Formula.dual`, and
  `(famObj hMGU δs).carrier` is `parList δs`, all by definition, as in `famProj_eq_cls_of` and
  `decompF_eq_cls_of`. The input `(parList (i :: l))^⊥` has the leaf routes of `parList (i :: l)`
  (`Formula.leafRoutes_dual`), so `π_s` is its leaf `s`.
- *An input that no output uses* keeps the discard `[+0(π_s)(x)]`, as `dc_rays` does off the output
  leaf, and as `ε` does at every leaf (`dc_discardRays`). Without it, the input leaf `π_s` would
  hold no ray.
- *One output*: `explicitRays f` is `dc_rays` (`ExplicitRaysOneOutputStatement`), and `famK3F f`
  is `decompF (φ 0, t 0)`, by `famK3F_eq_iff` and `famProj_nil` [hand]. So this case is
  `decompF_eq_cls_of` with `wiredCut_multi`. The projection `famProj k` is `famK3F` of
  `k ↦ (k, x) : i :: l → [(i :: l)ₖ]` [hand], and its case is `famProj_eq_cls_of`.

Proof route [to do]. Write `R = ⊎ₛ [explicitRays f s]`. Its admissibility is the step that
`Probe/R00GeneralK3.lean` leaves open. Given it, the class of `R` is a comonoid morphism, by
`GenMultiCutStatement` (see `ExplicitRepCMorStatement`). Its projections are computed by
`GenMultiCutStatement` too, at the output `parList (j :: l′)`, with `P_k` for `π_k`. The star `s` of
`R` holds the cut leaves of all the outputs `k′` with `φ k′ = s`, so `a` is not injective as soon as
two outputs share an input. The fused star of `s` is `dc_rays (parList (i :: l)) 0 1 (φ k) (t k)`
at `s`, the representative of `decompF (φ k, t k)` [hand]. Then `famK3F_eq_iff` concludes. -/
def ExplicitRepStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
    ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: l')] 0)
        (starsOf (explicitRays f)),
      (famK3F hMGU i l j l' f).1 = (isAdmissibleArrow_closed hMGU).laws.cls h

end Explicit

/-! ## 3. The corollary: a comonoid morphism -/

/-- **The class of the explicit representative is a comonoid morphism** (statement). The class of
`⊎ₛ [explicitRays f s]`, as an arrow `famObj (i :: l) → famObj (j :: l′)`, satisfies (M1) and
(M2). The admissibility proof is existential, as in `ExplicitRepStatement`. It is that statement's
corollary: `famK3F f` is a comonoid morphism, and its class is this one.

Proof route [to do]: from `ExplicitRepStatement`, transport `(famK3F f).2` along its equation.
Directly, on representatives, by `GenMultiCutStatement` [hand]. Write `R = ⊎ₛ [explicitRays f s]`
and `N = parList (i :: l)`. `ε ∘ R` keeps the input ray of each star of `R`, so it is `ε_N`. Both
`δ ∘ R` and `R ∘₂ (R ∘₁ δ_N)` are `⊎ₛ [+0(π_s)(x), −1(π′_k)(t_k), −2(π′_k)(t_k) : φ k = s]` over
`N^⊥, parList (j :: l′), parList (j :: l′)` at the roots, up to the order of the rays. -/
def ExplicitRepCMorStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
    ∃ h : IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: l')] 0)
        (starsOf (explicitRays f)),
      IsCMor (famObj hMGU (i :: l)) (famObj hMGU (j :: l'))
        ((isAdmissibleArrow_closed hMGU).laws.cls h)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
