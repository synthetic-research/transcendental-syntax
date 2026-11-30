import Experiments.LocalisedStellar.GeneralMultiCut

/-!
# The localised stellar model: E8's multi-link composite as a case of E10's

In the localised stellar model ((V0) in #58, C3), in its regime R00: E10's multi-link composite
with several cut rays per star (`LocalisedStellar.GeneralMultiCut`) for an injective `a`, which is
E8's (`LocalisedStellar.MultiCut`). The fused stars of the two are related directly, by a renaming
of each star, independently of both cut computations, and E8's composite is derived from E10's
with a finite bound on the variables of `Y`. Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with its tools
in the module namespace `MultiCutSpecialisation`. Throughout, `a : Fin n → Fin m` and
`b : Fin m → Option (Fin n)` are inverse (`hab : ∀ s q, b s = some q ↔ a q = s`), as in E8.
- **E8's composite from E10's** (`wiredCut_multi_of_genMulti hMGU`): exactly the statement of E8's
  `wiredCut_multi`, with its binders and names, proved from E10's `wiredCut_genMulti`. A bound `K`
  on the variables of the stars of `Y` exists, since they are finitely many rays
  (`exists_familyVarBound`). With it, `wiredCut_genMulti` presents the wired cut by
  `⊎ₛ [genFusedRays … N K s]`, an equivalent presentation of `⊎ₛ [fusedRays … N s]`
  (`presentationEquivalent_genFusedRays`), and the two equivalences compose. No hypothesis is
  added.
- **The held leaves and the kept rays** (`genHeldLeaves_eq_toList`, `genKeptRays_of_none`,
  `genKeptRays_of_some`). The star `s` holds the leaves `(b s).toList`. It keeps all its rays when
  `b s = none`, and those off `c q` when `b s = some q`: the remark of `genKeptRays`' docstring.
  So E10's fused star of `s` is `xs s` when `b s = none` (`genFusedRays_of_none`). When
  `b s = some q` it is `(xs s).eraseIdx (c q)`, then `(ys q).eraseIdx (d q)` under
  `cutSubst (u q) (N + q·K)` (`genFusedRays_of_some`). E8's is `xs s`, or E7's `oneStarRays`, with
  `cutSubst (u q) N` (`fusedRays_of_none`, `fusedRays_of_some`).
- **The renaming** (`genFusedRays_eq_map_rename`, `listStar_genFusedRays`, `variant_genFusedRays`,
  `starsOf_genFusedRays`, `presentationEquivalent_genFusedRays`). Let the variables of the rays of
  `X` and of the payloads be below `N`, and those of the stars of `Y` below `K`. On a star `s` with
  `b s = some q`, the permutation that exchanges `y + N` and `y + N + q·K` for `0 < y < K` and fixes
  every other variable (`leafRenaming N K q`) sends E8's fused star to E10's. On a star with
  `b s = none` the two are equal. So `starsOf (genFusedRays … N K)` is `starsOf (fusedRays … N)`
  renamed star by star (`starsOf_genFusedRays`), an equivalent presentation by the library's
  `RawConstellation.PresentationEquiv.rename`. Star by star, the two fused stars of `s` are
  variants (`variant_genFusedRays`). The payloads' variables are below `N` when the cut rays of `X`
  are `siteRay false (ℓ q) (u q)` and the variables of `X` are below `N` (`payload_varBound`).
- **A bound** (`exists_familyVarBound`): the variables of the rays of a finite family of lists are
  bounded.
- **Building blocks for the wrappers of E8's variant and freezing lemmas** (`variant_oneStarRays`,
  `not_selected_fusedRays`, `freeze_starsOf`), after a remark on what each wrapper would need from
  E10's counterpart.
- **A regression on concrete data** (`MultiCutSpecialisation.Regression`), checked by kernel
  reduction (`rfl` and `decide`): two leaves, `q = 0` and `q = 1`, three stars of `X`, one of them
  holding no leaf, `N = 2` and `K = 3`, and a free variable `y ≠ 0` of `Y` at each leaf, `2` at the
  leaf `1`. E8's and E10's fused stars are given as explicit lists. At the leaf `1` they differ,
  `y + N` against `y + N + q·K`; at the leaf `0` they are equal; at the star with no leaf both
  are its rays (`fused_leafOne`, `fused_leafZero`, `fused_unattached`). The renaming of the star
  that holds the leaf `1` exchanges `3, 4` with `6, 7`, and those of the other two stars are the
  identity (`starRenaming_values`). E10's fused stars are E8's renamed, by computation
  (`rename_leafOne`) and by `genFusedRays_eq_map_rename` with its hypotheses discharged on the
  data (`inverse`, `varBound_xs`, `varBound_ys`, `varBound_payloads`; `rename_stars`,
  `fused_presentationEquivalent`). A last regression, an `example` that adds no declaration,
  compares the two composites through one wired cut, by `wiredCut_multi` and `wiredCut_genMulti`:
  a regression, not the bridge.

**The proof of the renaming** uses only the definitions of the two composites' statements
(`fusedRays`, `genFusedRays`, `genHeldLeaves`, `genKeptRays`, `starsOf`, and E7's `cutSubst` and
`oneStarRays`), E8's tools on `starsOf` (`MultiCut.starsOf_apply`; `MultiCut.rayRef_starsOf` for
`freeze_starsOf`), the library's facts on renaming and substitution (`renameRawConstellation`,
`RawConstellation.PresentationEquiv.rename`, `RawStar.VariantMap.rename`, `Term.rename_id`,
`Term.rename_eq_self`, `SourceDualDescent.rename_subst`, `Term.subst_congr_hasVar`), and Lean core's
lemmas on lists. It uses no lemma of `MultiCutData` or `GenMultiCutData`, and neither cut
computation. `wiredCut_genMulti` is used in `wiredCut_multi_of_genMulti`, and `wiredCut_multi`
in no declaration: only the final transitivity regression, an `example`, uses both theorems. So
E8's composite is a corollary of E10's: the equivalence of the two fused constellations by
transitivity through one `wiredCut`, which would use both theorems, is not used for it. Nor is the
observation at `K = 0`: `K` is a bound on the variables of `Y`. A remark, not proved here: when
`A` has a leaf, the cut ray of `Y` holds the variable `X`, so every such bound is positive, and
`0` is none.

**What some names mean, exactly.**
- `blockSwap N K M` sends `z` with `N < z < N + K` to `z + M`, otherwise `z` with
  `N + M < z < N + M + K` to `z − M`, and fixes every other variable. It is the exchange of the
  two blocks only when they are apart or equal, `M = 0 ∨ K ≤ M`, as `q·K` is
  (`mul_eq_zero_or_le`).
- `leafRenaming N K q` is `blockSwap N K (q·K)`, as a `VariablePermutation` that is its own
  inverse. It is the identity for `q = 0` and for `K ≤ 1` (`blockSwap_zero`, `blockSwap_of_le_one`).
- `starRenaming b N K s` is `leafRenaming N K q` when `b s = some q`, and the identity when
  `b s = none`. `renamingAt ρ` is `ρ` at the indices below `n` and the identity past them, the
  family that `renameRawConstellation` takes.
- `exists_familyVarBound` gives some bound, not the least.
- `Regression.xs`, `ys`, `a`, `b`, `c`, `d` and `u` are the regression's data, defined by cases on
  the value of the index, the last case being the last index.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument of `wiredCut_multi_of_genMulti`, the one theorem here with a wired
cut, and it is never discharged; no other declaration takes it. Beyond it, and the lists, indices
and terms that each statement names, the theorems assume exactly:
- `wiredCut_multi_of_genMulti`: the hypotheses of `wiredCut_multi`, as E8's header lists them, and
  no other;
- `genHeldLeaves_eq_toList`: `hab`; `genKeptRays_of_none` and `genFusedRays_of_none`: `hab` and
  `b s = none`; `genKeptRays_of_some` and `genFusedRays_of_some`: `hab` and `b s = some q`;
  `fusedRays_of_none` and `fusedRays_of_some`: `b s = none` and `b s = some q`;
- `genFusedRays_eq_map_rename`, `listStar_genFusedRays`, `variant_genFusedRays`,
  `starsOf_genFusedRays`, `presentationEquivalent_genFusedRays` and `variant_oneStarRays`: `hab`,
  and the bounds `hN` on the variables of the rays of `X`, `hK` on those of the stars of `Y`, and
  `huN` on those of the payloads;
- `payload_varBound`: the cut positions `hc`, the cut rays `hu`, `siteRay false (ℓ q) (u q)`, and
  `hN`;
- `not_selected_fusedRays`: `hab`, plain payloads (`hplain`), and no colour of `S` in E10's fused
  star (`h`); `freeze_starsOf`: no colour of `L₁` in the lists (`h`);
- `blockSwap_of_le`: `z ≤ N`; `blockSwap_block`: `0 < y < K`; `blockSwap_of_le_one`: `K ≤ 1`;
  `blockSwap_blockSwap`: `M = 0 ∨ K ≤ M`; the regression's theorems, about fixed data, nothing;
  the others nothing. The regression's `example` assumes the hypotheses of `wiredCut_multi` and
  of `wiredCut_genMulti` together.

**Source contract** (agent PP's package, §5, as for E8 and E10). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` wherever the wired cut occurs, never discharged. The equality is up to presentation, on
representatives, for the cut at a negative `⅋`-product through one wire per leaf, of two
constellations whose stars hold at most one cut ray each, with the hypotheses exactly as
`wiredCut_multi` states them. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
without qualification.

**What is not claimed.**
- The wrappers of the consolidation: E8's `wiredCut_multi` and the lemmas of `MultiCutData` keep
  their own proofs, and no existing module changes. `wiredCut_multi_of_genMulti` states
  `wiredCut_multi` again, proved from E10's. The remark before the building blocks says what each
  wrapper would need; no wrapper is proved here.
- That `fusedRays … s` or `genFusedRays … s` is the star of a class outside the composites'
  hypotheses, or that the order of the fused rays is canonical. The renaming keeps the order of
  the rays.
- That the renaming is the only one, or that the bound of `exists_familyVarBound` is the least.
- Anything for a non-injective `a` beyond E10's own theorem, or for a second side that is not one
  star for each leaf.
- Anything about classes, or about other regimes.
- Anything beyond its data from the regression: it checks one instance.

**The public surface.** All 49 declarations are public: one in the model's namespace,
`wiredCut_multi_of_genMulti`, 30 tools in `MultiCutSpecialisation`, and the regression's 18 in
`MultiCutSpecialisation.Regression`:
- the injective case: `genHeldLeaves_eq_toList`, `map_fst_filter_zipIdx`, `genKeptRays_of_none`,
  `genKeptRays_of_some`, `genFusedRays_of_none`, `genFusedRays_of_some`, `fusedRays_of_none` and
  `fusedRays_of_some`;
- the exchange: `blockSwap`, `blockSwap_of_le`, `blockSwap_block`, `blockSwap_zero`,
  `blockSwap_of_le_one`, `blockSwap_blockSwap`, `mul_eq_zero_or_le`, `leafRenaming`,
  `starRenaming` and `renamingAt`;
- the renaming: `renameRawStar_listStar`, `starsOf_map_rename`, `payload_varBound`,
  `genFusedRays_eq_map_rename`, `listStar_genFusedRays`, `variant_genFusedRays`,
  `starsOf_genFusedRays` and `presentationEquivalent_genFusedRays`;
- the bound: `exists_familyVarBound`;
- the building blocks: `variant_oneStarRays`, `not_selected_fusedRays` and `freeze_starsOf`;
- the regression: the data `Regression.xs`, `ys`, `a`, `b`, `c`, `d` and `u`, and
  `Regression.fused_leafOne`, `fused_leafZero`, `fused_unattached`, `starRenaming_values`,
  `rename_leafOne`, `inverse`, `varBound_xs`, `varBound_ys`, `varBound_payloads`,
  `rename_stars` and `fused_presentationEquivalent`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`; the kernel
checks the regression's `rfl` and `decide`, with no `native_decide`. All three for
`wiredCut_multi_of_genMulti`, as for `wiredCut_multi`, and for `genHeldLeaves_eq_toList`,
`map_fst_filter_zipIdx`, `genKeptRays_of_some`, `genFusedRays_of_none`, `genFusedRays_of_some`,
`blockSwap_block`, `blockSwap_blockSwap`, `leafRenaming`, `starRenaming`,
`genFusedRays_eq_map_rename`, `listStar_genFusedRays`, `variant_genFusedRays`,
`starsOf_genFusedRays`, `presentationEquivalent_genFusedRays`, `variant_oneStarRays`,
`not_selected_fusedRays`, `freeze_starsOf`, and the regression's `starRenaming_values`,
`rename_leafOne`, `rename_stars` and `fused_presentationEquivalent`; `propext` and `Quot.sound`
for `genKeptRays_of_none`, `blockSwap_of_le`, `blockSwap_of_le_one`, `renameRawStar_listStar`,
`starsOf_map_rename`, `payload_varBound`, `exists_familyVarBound`, and the regression's `xs`, `ys`,
`fused_leafOne`, `fused_leafZero`, `fused_unattached`, `varBound_xs`, `varBound_ys` and
`varBound_payloads`; `propext` alone for `fusedRays_of_none`, `fusedRays_of_some`, and the
regression's `a`, `b` and `inverse`; none for `blockSwap`, `blockSwap_zero`, `mul_eq_zero_or_le`,
`renamingAt`, and the regression's `c`, `d` and `u`.

**Sources.** #468 (the C3 consolidation after E10 and E12), section 1, item 2: the specialisation
of `genFusedRays` to `fusedRays` for an injective `a`. The review of #466 asks for it
(issuecomment-7260771042, "Architecture", item 2): a direct representative and renaming bridge,
independent of both cut computations, then E8's `wiredCut_multi` from `wiredCut_genMulti` with a
valid finite bound `K` on the variables of `Y`. It rules out the equivalence by transitivity
through one `wiredCut`, circular as a replacement of E8's proof, and the observation at `K = 0`.
The plan of this step is C1 of issuecomment-7272529235, and the review of that plan
(issuecomment-7272779396, C1) asks for the regression on concrete data, with `q > 0`, `K > 1`, a
free variable of `Y` other than `X`, a star that holds no leaf and `q = 0`, and for the
transitivity comparison as a regression only. The module is new, not ported from a research
probe. For an injective `a`, and under the bounds, it proves the remarks of E10's
docstrings of `genKeptRays` and `genFusedRays`, which E10 marks as not proved there.

**Imports.** `LocalisedStellar.GeneralMultiCut` (E10) only, which owns `genHeldLeaves`,
`genKeptRays`, `genFusedRays` and `wiredCut_genMulti`, minimised by the build and CheckImports. In
its closure are E8's `LocalisedStellar.MultiCut` (`starsOf`, `fusedRays`, `MultiCut.starsOf_apply`,
`MultiCut.rayRef_starsOf`), E7's `LocalisedStellar.OneStarCut` (`cutSubst`, `oneStarRays`,
`oneStar_plainTerm_cutSubst`), the model's `LocalisedStellar.Freezing` (`freeze`,
`freezeRay_of_not_selected`), and the main library's `ConstellationIdentity` (`renameRawStar`,
`renameRawConstellation`, `RawStar.VariantMap.rename`, `RawConstellation.PresentationEquiv.rename`),
`RayDuality` (`SourceDualDescent.rename_subst`, `HasSelectedColour.subst`), `ExecutionOneVariable`
(`Term.rename_eq_self`), `TermVariables` (`Term.subst_congr_hasVar`), `ExecutedColours`
(`HasSelectedColour.of_subst_plain`), `SequentTestCorrespondence`
(`RawConstellation.mapRays_eq_self`), `PartialExecutionFragment` (`Term.varList`,
`Term.mem_varList`) and `NamedSwitchingGraphs` (`le_sum_of_mem_nat`). E7's
`UnaryComposites.exists_varBound` bounds the variables of one list. It is not used: importing
`LocalisedStellar.UnaryComposites` (K3 on the literals) would add 93 modules to the closure of this
module. The bound for a family is proved here from the main library's `Term.varList` instead.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## An injective `a`: the held leaves, the kept rays and the fused stars -/

section Injective

variable {m n : Nat} {a : Fin n → Fin m} {b : Fin m → Option (Fin n)}

/-- **The held leaves of an injective `a`**: for `a` and `b` inverse (`b s = some q ↔ a q = s`),
the star `s` holds the one leaf `q` when `b s = some q`, and none when `b s = none`. -/
theorem MultiCutSpecialisation.genHeldLeaves_eq_toList (hab : ∀ s q, b s = some q ↔ a q = s)
    (s : Fin m) : genHeldLeaves a s = (b s).toList := by
  unfold genHeldLeaves
  cases hs : b s with
  | none =>
      rw [Option.toList_none]
      exact List.filter_eq_nil_iff.mpr fun q _ h => by
        have h' := (hab s q).mpr (of_decide_eq_true h)
        rw [hs] at h'
        cases h'
  | some q =>
      rw [Option.toList_some, List.filter_congr (q := fun q' => decide (q' = q)) fun q' _ =>
        decide_eq_decide.mpr ⟨fun h => Option.some.inj (((hab s q').mpr h).symm.trans hs),
          fun h => (hab s q').mp (by rw [h]; exact hs)⟩,
        List.filter_eq, (List.nodup_finRange n).count, ite_eq_left (List.mem_finRange q),
        List.replicate_one]

/-- **Dropping the entry at the position `i + k` of `l.zipIdx i`**, and forgetting the positions,
gives `l.eraseIdx k`. It holds for every `k`; past the end of `l` both sides are `l`. -/
theorem MultiCutSpecialisation.map_fst_filter_zipIdx {α : Type _} :
    ∀ (l : List α) (i k : Nat),
      ((l.zipIdx i).filter fun e => decide (e.2 ≠ i + k)).map Prod.fst = l.eraseIdx k
  | [], _, _ => rfl
  | x :: l, i, 0 => by
      rw [List.zipIdx_cons, List.filter_cons_of_neg (by simp), List.eraseIdx_cons_zero,
        List.filter_eq_self.mpr fun e he => ?_]
      · exact List.zipIdx_map_fst (i + 1) l
      · have h := (List.mem_zipIdx (x := e.1) (i := e.2) he).1
        exact decide_eq_true (by omega)
  | x :: l, i, k + 1 => by
      rw [List.zipIdx_cons, List.filter_cons_of_pos (by simp), List.map_cons,
        List.eraseIdx_cons_succ, show i + (k + 1) = i + 1 + k by omega]
      exact congrArg (x :: ·) (MultiCutSpecialisation.map_fst_filter_zipIdx l (i + 1) k)

variable {xs : Fin m → List (Term signature)} {c : Fin n → Nat}

/-- **The kept rays of a star that holds no leaf** (`b s = none`, `a` and `b` inverse) are all its
rays: the first case of `genKeptRays`' remark. -/
theorem MultiCutSpecialisation.genKeptRays_of_none (hab : ∀ s q, b s = some q ↔ a q = s)
    {s : Fin m} (hs : b s = none) : genKeptRays xs a c s = xs s := by
  unfold genKeptRays
  rw [List.filter_eq_self.mpr fun e _ => decide_eq_true fun q hq => by
    have h := (hab s q).mpr hq
    rw [hs] at h
    cases h]
  exact List.zipIdx_map_fst 0 (xs s)

/-- **The kept rays of a star that holds the leaf `q`** (`b s = some q`, `a` and `b` inverse) are
its rays without the one at `c q`: the second case of `genKeptRays`' remark. -/
theorem MultiCutSpecialisation.genKeptRays_of_some (hab : ∀ s q, b s = some q ↔ a q = s)
    {s : Fin m} {q : Fin n} (hs : b s = some q) :
    genKeptRays xs a c s = (xs s).eraseIdx (c q) := by
  unfold genKeptRays
  rw [List.filter_congr (q := fun e => decide (e.2 ≠ 0 + c q)) fun e _ =>
    decide_eq_decide.mpr ⟨fun h => by rw [Nat.zero_add]; exact h q ((hab s q).mp hs),
      fun h q' hq' => by
        obtain rfl : q' = q := Option.some.inj (((hab s q').mpr hq').symm.trans hs)
        rw [Nat.zero_add] at h
        exact h⟩]
  exact MultiCutSpecialisation.map_fst_filter_zipIdx (xs s) 0 (c q)

variable {ys : Fin n → List (Term signature)} {d : Fin n → Nat} {u : Fin n → Term signature}

/-- **E10's fused star of a star that holds no leaf** (`b s = none`, `a` and `b` inverse) is the
star, for every `N` and `K`. -/
theorem MultiCutSpecialisation.genFusedRays_of_none (hab : ∀ s q, b s = some q ↔ a q = s)
    {s : Fin m} (hs : b s = none) (N K : Nat) : genFusedRays xs ys a c d u N K s = xs s := by
  simp only [genFusedRays, MultiCutSpecialisation.genKeptRays_of_none hab hs,
    MultiCutSpecialisation.genHeldLeaves_eq_toList hab s, hs, Option.toList_none,
    List.flatMap_nil, List.append_nil]

/-- **E10's fused star of a star that holds the leaf `q`** (`b s = some q`, `a` and `b` inverse):
its rays without the one at `c q`, then those of `ys q` without the one at `d q`, under
`cutSubst (u q) (N + q·K)`. -/
theorem MultiCutSpecialisation.genFusedRays_of_some (hab : ∀ s q, b s = some q ↔ a q = s)
    {s : Fin m} {q : Fin n} (hs : b s = some q) (N K : Nat) :
    genFusedRays xs ys a c d u N K s =
      (xs s).eraseIdx (c q) ++
        ((ys q).eraseIdx (d q)).map (Term.subst (cutSubst (u q) (N + q.val * K))) := by
  simp only [genFusedRays, MultiCutSpecialisation.genKeptRays_of_some hab hs,
    MultiCutSpecialisation.genHeldLeaves_eq_toList hab s, hs, Option.toList_some,
    List.flatMap_singleton]

/-- **E8's fused star of a star that holds no leaf** (`b s = none`) is the star. -/
theorem MultiCutSpecialisation.fusedRays_of_none {s : Fin m} (hs : b s = none) (N : Nat) :
    fusedRays xs ys b c d u N s = xs s := by
  simp only [fusedRays, hs]

/-- **E8's fused star of a star that holds the leaf `q`** (`b s = some q`) is E7's one-star
composite of `xs s` and `ys q`, with `cutSubst (u q) N`. -/
theorem MultiCutSpecialisation.fusedRays_of_some {s : Fin m} {q : Fin n} (hs : b s = some q)
    (N : Nat) : fusedRays xs ys b c d u N s = oneStarRays (xs s) (ys q) (c q) (d q) (u q) N := by
  simp only [fusedRays, hs, oneStarRays]

end Injective

/-! ## The exchange of two blocks of variables -/

section Exchange

/-- **The exchange of two blocks of variables.** It sends `z` with `N < z < N + K` to `z + M`, and
otherwise `z` with `N + M < z < N + M + K` to `z − M`; it fixes every other variable. When the two
blocks are apart or equal (`M = 0 ∨ K ≤ M`), it exchanges `y + N` and `y + N + M` for `0 < y < K`,
and it is an involution (`blockSwap_blockSwap`). -/
def MultiCutSpecialisation.blockSwap (N K M z : Nat) : Nat :=
  if N < z ∧ z < N + K then z + M else if N + M < z ∧ z < N + M + K then z - M else z

/-- **The variables up to `N` are fixed**, so those of the rays of `X` and of the payloads, which
are below `N`. -/
theorem MultiCutSpecialisation.blockSwap_of_le {N z : Nat} (hz : z ≤ N) (K M : Nat) :
    MultiCutSpecialisation.blockSwap N K M z = z := by
  unfold MultiCutSpecialisation.blockSwap
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The variable `y + N` goes to `y + N + M`**, for `0 < y < K`. -/
theorem MultiCutSpecialisation.blockSwap_block {K y : Nat} (hy : 0 < y) (hyK : y < K) (N M : Nat) :
    MultiCutSpecialisation.blockSwap N K M (y + N) = y + (N + M) := by
  unfold MultiCutSpecialisation.blockSwap
  rw [ite_eq_left (by omega)]
  omega

/-- **With no shift it is the identity.** -/
theorem MultiCutSpecialisation.blockSwap_zero (N K z : Nat) :
    MultiCutSpecialisation.blockSwap N K 0 z = z := by
  unfold MultiCutSpecialisation.blockSwap
  by_cases h : N < z ∧ z < N + K
  · rw [ite_eq_left h, Nat.add_zero]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **For `K ≤ 1` it is the identity**: the blocks have no variable. -/
theorem MultiCutSpecialisation.blockSwap_of_le_one {N K : Nat} (hK : K ≤ 1) (M z : Nat) :
    MultiCutSpecialisation.blockSwap N K M z = z := by
  unfold MultiCutSpecialisation.blockSwap
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **It is an involution** when the blocks are apart or equal. -/
theorem MultiCutSpecialisation.blockSwap_blockSwap {N K M : Nat} (hM : M = 0 ∨ K ≤ M) (z : Nat) :
    MultiCutSpecialisation.blockSwap N K M (MultiCutSpecialisation.blockSwap N K M z) = z := by
  rcases hM with rfl | hM
  · rw [MultiCutSpecialisation.blockSwap_zero, MultiCutSpecialisation.blockSwap_zero]
  · by_cases h₁ : N < z ∧ z < N + K
    · have e : MultiCutSpecialisation.blockSwap N K M z = z + M := by
        unfold MultiCutSpecialisation.blockSwap
        rw [ite_eq_left h₁]
      rw [e]
      unfold MultiCutSpecialisation.blockSwap
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · by_cases h₂ : N + M < z ∧ z < N + M + K
      · have e : MultiCutSpecialisation.blockSwap N K M z = z - M := by
          unfold MultiCutSpecialisation.blockSwap
          rw [ite_eq_right h₁, ite_eq_left h₂]
        rw [e]
        unfold MultiCutSpecialisation.blockSwap
        rw [ite_eq_left (by omega)]
        omega
      · have e : MultiCutSpecialisation.blockSwap N K M z = z := by
          unfold MultiCutSpecialisation.blockSwap
          rw [ite_eq_right h₁, ite_eq_right h₂]
        rw [e, e]

/-- **The blocks of the leaf `q` and of the leaf `0` are apart or equal**: the shift `q·K` is `0`
or at least `K`. -/
theorem MultiCutSpecialisation.mul_eq_zero_or_le (q K : Nat) : q * K = 0 ∨ K ≤ q * K := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact .inl (Nat.zero_mul K)
  · exact .inr (Nat.le_mul_of_pos_left K hq)

/-- **The renaming of the star that holds the leaf `q`**: `blockSwap N K (q·K)`, its own inverse,
which exchanges `y + N` and `y + N + q·K` for `0 < y < K` and fixes every other variable. It is
the identity for `q = 0` and for `K ≤ 1` (`blockSwap_zero`, `blockSwap_of_le_one`). -/
def MultiCutSpecialisation.leafRenaming (N K q : Nat) : VariablePermutation where
  forward := MultiCutSpecialisation.blockSwap N K (q * K)
  backward := MultiCutSpecialisation.blockSwap N K (q * K)
  leftInv :=
    MultiCutSpecialisation.blockSwap_blockSwap (MultiCutSpecialisation.mul_eq_zero_or_le q K)
  rightInv :=
    MultiCutSpecialisation.blockSwap_blockSwap (MultiCutSpecialisation.mul_eq_zero_or_le q K)

/-- **The renaming of the star `s` of `X`**: that of its leaf `q` if it holds one (`b s = some q`),
the identity if it holds none. -/
def MultiCutSpecialisation.starRenaming {m n : Nat} (b : Fin m → Option (Fin n)) (N K : Nat)
    (s : Fin m) : VariablePermutation :=
  match b s with
  | some q => MultiCutSpecialisation.leafRenaming N K q.val
  | none => VariablePermutation.identity

/-- **A renaming for each index**: `ρ s` at an index `s < n`, the identity past `n`. It is the
family that `renameRawConstellation` takes, for the constellation `starsOf F`. -/
def MultiCutSpecialisation.renamingAt {n : Nat} (ρ : Fin n → VariablePermutation) (i : Nat) :
    VariablePermutation :=
  if h : i < n then ρ ⟨i, h⟩ else VariablePermutation.identity

end Exchange

/-! ## Renaming the stars of `starsOf F` -/

section Lists

/-- **Renaming a star given by a list** is mapping the list. -/
theorem MultiCutSpecialisation.renameRawStar_listStar (ρ : VariablePermutation)
    (l : List (Term signature)) :
    renameRawStar ρ (listStar l) = listStar (l.map (Term.rename ρ.forward)) := by
  have key : ∀ (k : Nat) (hk : l.length = k) (g : Fin k → Term signature),
      (∀ i : Fin l.length, Term.rename ρ.forward l[i] = g ⟨i.val, hk ▸ i.isLt⟩) →
        (⟨l.length, fun i => Term.rename ρ.forward l[i]⟩ : RawStar signature) = ⟨k, g⟩ := by
    intro k hk g hg
    subst hk
    exact congrArg (Sigma.mk _) (funext hg)
  exact key _ (List.length_map _).symm _ fun i => (List.getElem_map _).symm

/-- **Renaming each star of `starsOf F`**, by `ρ s` at the star `s`, is mapping each list. -/
theorem MultiCutSpecialisation.starsOf_map_rename {n : Nat} (F : Fin n → List (Term signature))
    (ρ : Fin n → VariablePermutation) :
    starsOf (fun s => (F s).map (Term.rename (ρ s).forward)) =
      renameRawConstellation (MultiCutSpecialisation.renamingAt ρ) (starsOf F) := by
  funext i
  show _ = (starsOf F i).map (renameRawStar (MultiCutSpecialisation.renamingAt ρ i))
  rw [MultiCut.starsOf_apply, MultiCut.starsOf_apply]
  by_cases h : i < n
  · rw [dite_eq_left h, dite_eq_left h, Option.map_some, MultiCutSpecialisation.renamingAt,
      dite_eq_left h, MultiCutSpecialisation.renameRawStar_listStar]
  · rw [dite_eq_right h, dite_eq_right h, Option.map_none]

end Lists

/-! ## The renaming bridge -/

section Bridge

variable {m n : Nat} {xs : Fin m → List (Term signature)} {ys : Fin n → List (Term signature)}
  {a : Fin n → Fin m} {b : Fin m → Option (Fin n)} {c d : Fin n → Nat} {u : Fin n → Term signature}
  {N K : Nat}

/-- **The variables of the payloads are below `N`**: `u q` is the payload of the cut ray
`siteRay false (ℓ q) (u q)` of `X` at `c q`, whose variables are below `N`. -/
theorem MultiCutSpecialisation.payload_varBound (hc : ∀ q, c q < (xs (a q)).length)
    (ℓ : Fin n → StableSite) (hu : ∀ q, (xs (a q))[c q]'(hc q) = siteRay false (ℓ q) (u q))
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N) :
    ∀ q, ∀ y, (u q).HasVar y → y < N := fun q y hy =>
  hN (a q) _ (List.getElem_mem (hc q)) y (by rw [hu q]; exact ⟨⟨0, arity_site _⟩, hy⟩)

/-- **The renaming, star by star.** Let `a` and `b` be inverse, the variables of the rays of `X`
and of the payloads be below `N`, and those of the stars of `Y` below `K`. Then E10's fused star of
`s` is E8's renamed by `starRenaming b N K s`. A star that holds no leaf is the same in both,
renamed by the identity. For a star that holds the leaf `q`, the renaming fixes the rays of
`xs s` and the payload `u q`, their variables being below `N`. The variable `0` of `ys q` goes to
`u q` under both substitutions; a variable `y` of `ys q` with `0 < y < K` goes under
`cutSubst (u q) N` to `y + N`, which the renaming sends to `y + N + q·K`, its image under
`cutSubst (u q) (N + q·K)`. -/
theorem MultiCutSpecialisation.genFusedRays_eq_map_rename (hab : ∀ s q, b s = some q ↔ a q = s)
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K)
    (huN : ∀ q, ∀ y, (u q).HasVar y → y < N) (s : Fin m) :
    genFusedRays xs ys a c d u N K s =
      (fusedRays xs ys b c d u N s).map
        (Term.rename (MultiCutSpecialisation.starRenaming b N K s).forward) := by
  cases hs : b s with
  | none =>
      rw [MultiCutSpecialisation.genFusedRays_of_none hab hs,
        MultiCutSpecialisation.fusedRays_of_none hs]
      simp only [MultiCutSpecialisation.starRenaming, hs]
      exact ((List.map_congr_left fun r _ => Term.rename_id r).trans (List.map_id' _)).symm
  | some q =>
      rw [MultiCutSpecialisation.genFusedRays_of_some hab hs,
        MultiCutSpecialisation.fusedRays_of_some hs]
      simp only [MultiCutSpecialisation.starRenaming, hs, oneStarRays, List.map_append,
        List.map_map]
      congr 1
      · refine ((List.map_congr_left fun r hr => ?_).trans (List.map_id' _)).symm
        exact Term.rename_eq_self fun z hz => MultiCutSpecialisation.blockSwap_of_le
          (Nat.le_of_lt (hN s r (List.mem_of_mem_eraseIdx hr) z hz)) _ _
      · refine List.map_congr_left fun r hr => ?_
        show Term.subst (cutSubst (u q) (N + q.val * K)) r =
          Term.rename (MultiCutSpecialisation.blockSwap N K (q.val * K))
            (Term.subst (cutSubst (u q) N) r)
        rw [SourceDualDescent.rename_subst]
        refine Term.subst_congr_hasVar _ _ fun z hz => ?_
        have hzK := hK q r (List.mem_of_mem_eraseIdx hr) z hz
        show (if z = 0 then u q else Term.var (z + (N + q.val * K))) =
          Term.rename (MultiCutSpecialisation.blockSwap N K (q.val * K))
            (if z = 0 then u q else Term.var (z + N))
        by_cases hz0 : z = 0
        · rw [ite_eq_left hz0, ite_eq_left hz0]
          exact (Term.rename_eq_self fun y hy => MultiCutSpecialisation.blockSwap_of_le
            (Nat.le_of_lt (huN q y hy)) _ _).symm
        · rw [ite_eq_right hz0, ite_eq_right hz0]
          show Term.var (z + (N + q.val * K)) =
            Term.var (MultiCutSpecialisation.blockSwap N K (q.val * K) (z + N))
          rw [MultiCutSpecialisation.blockSwap_block (Nat.pos_of_ne_zero hz0) hzK]

/-- **The renaming, as stars**: under the hypotheses of `genFusedRays_eq_map_rename`, E10's fused
star of `s` is E8's under `renameRawStar (starRenaming b N K s)`. -/
theorem MultiCutSpecialisation.listStar_genFusedRays (hab : ∀ s q, b s = some q ↔ a q = s)
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K)
    (huN : ∀ q, ∀ y, (u q).HasVar y → y < N) (s : Fin m) :
    listStar (genFusedRays xs ys a c d u N K s) =
      renameRawStar (MultiCutSpecialisation.starRenaming b N K s)
        (listStar (fusedRays xs ys b c d u N s)) := by
  rw [MultiCutSpecialisation.renameRawStar_listStar,
    MultiCutSpecialisation.genFusedRays_eq_map_rename hab hN hK huN s]

/-- **E8's and E10's fused stars of `s` are variants**, under the hypotheses of
`genFusedRays_eq_map_rename`: by the renaming `starRenaming b N K s`, with the rays in the same
order. -/
theorem MultiCutSpecialisation.variant_genFusedRays (hab : ∀ s q, b s = some q ↔ a q = s)
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K)
    (huN : ∀ q, ∀ y, (u q).HasVar y → y < N) (s : Fin m) :
    (listStar (fusedRays xs ys b c d u N s)).Variant
      (listStar (genFusedRays xs ys a c d u N K s)) := by
  rw [MultiCutSpecialisation.listStar_genFusedRays hab hN hK huN s]
  exact (RawStar.VariantMap.rename _ _).variant

/-- **E10's constellation of the fused stars is E8's renamed star by star**, under the hypotheses
of `genFusedRays_eq_map_rename`: by `starRenaming b N K s` at the star `s`. -/
theorem MultiCutSpecialisation.starsOf_genFusedRays (hab : ∀ s q, b s = some q ↔ a q = s)
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K)
    (huN : ∀ q, ∀ y, (u q).HasVar y → y < N) :
    starsOf (genFusedRays xs ys a c d u N K) =
      renameRawConstellation
        (MultiCutSpecialisation.renamingAt (MultiCutSpecialisation.starRenaming b N K))
        (starsOf (fusedRays xs ys b c d u N)) := by
  rw [← MultiCutSpecialisation.starsOf_map_rename]
  exact congrArg starsOf
    (funext (MultiCutSpecialisation.genFusedRays_eq_map_rename hab hN hK huN))

/-- **E8's and E10's constellations of the fused stars are equivalent presentations**, under the
hypotheses of `genFusedRays_eq_map_rename`, by the library's
`RawConstellation.PresentationEquiv.rename`: the specialisation of E10's fused stars to an injective
`a`, from the definitions alone. -/
theorem MultiCutSpecialisation.presentationEquivalent_genFusedRays
    (hab : ∀ s q, b s = some q ↔ a q = s)
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K)
    (huN : ∀ q, ∀ y, (u q).HasVar y → y < N) :
    (starsOf (fusedRays xs ys b c d u N)).PresentationEquivalent
      (starsOf (genFusedRays xs ys a c d u N K)) := by
  rw [MultiCutSpecialisation.starsOf_genFusedRays hab hN hK huN]
  exact ⟨RawConstellation.PresentationEquiv.rename _ _⟩

end Bridge

/-! ## A bound on the variables of a finite family -/

/-- **The variables of a finite family of lists of rays are bounded**: some `K` is above every
variable of every ray of every list. -/
theorem MultiCutSpecialisation.exists_familyVarBound {n : Nat}
    (F : Fin n → List (Term signature)) : ∃ K, ∀ q, ∀ r ∈ F q, ∀ y, r.HasVar y → y < K := by
  refine ⟨((List.finRange n).flatMap fun q => (F q).flatMap Term.varList).sum + 1,
    fun q r hr y hy => ?_⟩
  have hmem : y ∈ (List.finRange n).flatMap fun q => (F q).flatMap Term.varList :=
    List.mem_flatMap.mpr ⟨q, List.mem_finRange q, List.mem_flatMap.mpr ⟨r, hr, Term.mem_varList hy⟩⟩
  have h := le_sum_of_mem_nat hmem
  omega

/-! ## Building blocks for `MultiCutData`'s wrappers

A remark, not proved here: what the wrappers of E8's seven variant and freezing lemmas would need,
in the consolidation of #468, once the data of `MultiCutData` are read as those of
`GenMultiCutData` with `b` and `hab`, so that the two unions are one. Beyond E10's counterpart,
with `huN` from `payload_varBound`:
- `star_variant_some hMGU hN H q h0`: a bound `K` on the variables of `D.ys`
  (`exists_familyVarBound`), then `variant_oneStarRays`, after `GenMultiCutData.star_variant` at
  `D.a q`;
- `star_variant_none hMGU H s hs h0`, which has no bound: bounds on the variables of `D.xs` and of
  `D.ys` (`exists_familyVarBound`) for `GenMultiCutData.star_variant`, then `genFusedRays_of_none`;
- `star_variant hMGU hN H s h0` and `contracted_equivalent hMGU hN H`: a bound `K`, then
  `variant_genFusedRays` and `presentationEquivalent_genFusedRays`, reversed;
- `fused_not_selected N s`, which has no bound: `not_selected_fusedRays`, for any `K`, with
  `D.hplain`;
- `freeze_fused N`: `freeze_starsOf`, from `fused_not_selected`;
- `frozenContraction_equivalent hMGU hN H`: E10's, with a bound `K`, then
  `presentationEquivalent_genFusedRays` reversed; or E8's proof, from the wrapped
  `contracted_equivalent` and `freeze_fused` and the model's `freeze_presentationEquiv`.

Colours and freezing are unchanged by a renaming in the library already (`hasSelectedColour_rename`,
`rename_freezeRay`, `freeze_presentationEquiv`). The lemmas above with no bound go through the
plain substitutions instead (`HasSelectedColour.of_subst_plain`, `HasSelectedColour.subst`), since
the renaming of a star needs the bounds.
-/

section Wrappers

variable {m n : Nat} {xs : Fin m → List (Term signature)} {ys : Fin n → List (Term signature)}
  {a : Fin n → Fin m} {b : Fin m → Option (Fin n)} {c d : Fin n → Nat} {u : Fin n → Term signature}

/-- **E10's fused star of the star `a q` is a variant of E7's one-star composite**, under the
hypotheses of `genFusedRays_eq_map_rename`: the step from E10's `GenMultiCutData.star_variant` at
`a q` to the statement of E8's `MultiCutData.star_variant_some`. -/
theorem MultiCutSpecialisation.variant_oneStarRays {N K : Nat}
    (hab : ∀ s q, b s = some q ↔ a q = s)
    (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K)
    (huN : ∀ q, ∀ y, (u q).HasVar y → y < N) (q : Fin n) :
    (listStar (genFusedRays xs ys a c d u N K (a q))).Variant
      (listStar (oneStarRays (xs (a q)) (ys q) (c q) (d q) (u q) N)) := by
  rw [← MultiCutSpecialisation.fusedRays_of_some ((hab (a q) q).mpr rfl) N]
  exact (MultiCutSpecialisation.variant_genFusedRays hab hN hK huN (a q)).symm

/-- **No colour of `S` in E10's fused star of `s` means none in E8's**, for any `N`, `N'` and `K`,
when `a` and `b` are inverse and the payloads plain. The rays of `xs s` are the same in both. A ray
of `ys q` with a colour of `S` under `cutSubst (u q) N` has one itself, the substitution being
plain, and so has one under `cutSubst (u q) (N' + q·K)`. The step from E10's
`GenMultiCutData.fused_not_selected` to E8's `MultiCutData.fused_not_selected`, which has no bound
on the variables. -/
theorem MultiCutSpecialisation.not_selected_fusedRays {S : Bool → Nat → Prop}
    (hab : ∀ s q, b s = some q ↔ a q = s) (hplain : ∀ q, PlainTerm (u q)) {N N' K : Nat}
    {s : Fin m} (h : ∀ x ∈ genFusedRays xs ys a c d u N' K s, ¬ HasSelectedColour S x) :
    ∀ x ∈ fusedRays xs ys b c d u N s, ¬ HasSelectedColour S x := by
  intro x hx hsel
  cases hs : b s with
  | none =>
      rw [MultiCutSpecialisation.fusedRays_of_none hs] at hx
      rw [MultiCutSpecialisation.genFusedRays_of_none hab hs] at h
      exact h x hx hsel
  | some q =>
      rw [MultiCutSpecialisation.fusedRays_of_some hs] at hx
      rw [MultiCutSpecialisation.genFusedRays_of_some hab hs] at h
      rcases List.mem_append.mp hx with hx | hx
      · exact h x (List.mem_append_left _ hx) hsel
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact h _ (List.mem_append_right _ (List.mem_map_of_mem hr))
          ((HasSelectedColour.of_subst_plain (oneStar_plainTerm_cutSubst (hplain q) N)
            hsel).subst _)

/-- **Freezing keeps `starsOf F` when no ray has a colour of `L₁`**: the step from
`fused_not_selected` to `freeze_fused`, which E8 and E10 each prove for their fused stars. -/
theorem MultiCutSpecialisation.freeze_starsOf {k : Nat} (L₁ : StableSite → Prop)
    (F : Fin k → List (Term signature))
    (h : ∀ s, ∀ x ∈ F s, ¬ HasSelectedColour (siteColours L₁) x) :
    freeze L₁ (starsOf F) = starsOf F := by
  refine RawConstellation.mapRays_eq_self fun r => freezeRay_of_not_selected ?_
  have hr := r.rayRef_eq
  rw [MultiCut.rayRef_starsOf] at hr
  split at hr
  · obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp hr
    rw [← hv]
    exact h _ _ (List.getElem_mem hk)
  · cases hr

end Wrappers

/-! ## E8's multi-link composite from E10's -/

/-- **E8's multi-link composite from E10's**: exactly the statement of E8's `wiredCut_multi`,
proved from E10's `wiredCut_genMulti`. Take a bound `K` on the variables of the stars of `Y`, which
exists since they are finitely many rays (`MultiCutSpecialisation.exists_familyVarBound`): then
`wiredCut_genMulti` presents the wired cut by E10's fused stars with that `K`, and these are
equivalent presentations of E8's (`MultiCutSpecialisation.presentationEquivalent_genFusedRays`),
the payloads' variables being below `N` (`MultiCutSpecialisation.payload_varBound`). No hypothesis
is added, and neither `wiredCut_multi` nor any lemma of `MultiCutData` or `GenMultiCutData` is
used. -/
theorem wiredCut_multi_of_genMulti
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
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
        (starsOf (fusedRays xs ys b c d u N)) := by
  intro A hA w w' Γ Δ m hap xs ys hX hY a b hab c d hc hd u hu hv hfreeX hfreeY N hN
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound ys
  obtain ⟨e₁⟩ := wiredCut_genMulti hMGU hA hap xs ys hX hY a c d hc hd u hu hv hfreeX hfreeY hN hK
  have huN := MultiCutSpecialisation.payload_varBound hc
    (fun q => .address (w.1, w.2 ++ A.leafRoutes[q])) hu hN
  obtain ⟨e₂⟩ : (starsOf (fusedRays xs ys b c d u N)).PresentationEquivalent
      (starsOf (genFusedRays xs ys a c d u N K)) :=
    MultiCutSpecialisation.presentationEquivalent_genFusedRays hab hN hK huN
  exact ⟨e₁.trans e₂.symm⟩

/-! ## A regression on concrete data

The bridge on small concrete stars, checked by kernel reduction (`rfl` and `decide`): two leaves,
`q = 0` and `q = 1`, three stars of `X`, `N = 2` and `K = 3`. The star `0` of `X` holds the leaf
`1`, the star `2` the leaf `0`, and the star `1` none; `a` and `b` are inverse. The star `ys 1`
has the free variable `2`, alone and under a site ray, and `ys 0` the free variable `1`. E8 sends
a variable `y ≠ 0` of `ys q` to `y + N`, and E10 to `y + N + q·K`; both send `X` to the payload
`u q`. So the two fused stars differ at the leaf `1` (`4` against `7`), are equal at the leaf
`0`, and are `xs 1` at the star `1`. E10's fused stars are E8's renamed, by computation and by
`genFusedRays_eq_map_rename` with its hypotheses discharged on the data. A remark: on unary data
(`K = 1`), as in K3's explicit representatives, no variable of `Y` but `X` would be left to
rename.

The last regression, an `example`, compares the two composites through one wired cut instead.
-/

namespace MultiCutSpecialisation.Regression

/-- **The stars of `X`**: the star `0` holds the cut ray of the leaf `1` at the position `1`, the
star `2` that of the leaf `0` at the position `0`, and the star `1` holds none. -/
def xs : Fin 3 → List (Term signature) := fun s =>
  match s.val with
  | 0 => [.var 1, siteRay false (.address (0, [.right])) X]
  | 1 => [.var 0, siteRay true (.position (0, [])) (.var 1)]
  | _ => [siteRay false (.address (0, [.left])) (.var 1), .var 0]

/-- **The stars of `Y`**, one for each leaf `q`, with the cut ray at `d q`: for the leaf `0` the
free variable `1`, and for the leaf `1` the free variable `2`, alone and under a site ray. -/
def ys : Fin 2 → List (Term signature) := fun q =>
  match q.val with
  | 0 => [siteRay true (.address (1, [.left])) X, .var 1, X]
  | _ => [.var 2, siteRay true (.address (1, [.right])) X,
      siteRay true (.position (1, [])) (.var 2), X]

/-- **The star of `X` that holds each leaf**: the star `2` for the leaf `0`, the star `0` for the
leaf `1`. -/
def a : Fin 2 → Fin 3 := fun q =>
  match q.val with
  | 0 => 2
  | _ => 0

/-- **The leaf that each star of `X` holds**, the inverse of `a`: the leaf `1` for the star `0`,
none for the star `1`, the leaf `0` for the star `2`. -/
def b : Fin 3 → Option (Fin 2) := fun s =>
  match s.val with
  | 0 => some 1
  | 1 => none
  | _ => some 0

/-- **The positions of the cut rays in `X`**: `0` for the leaf `0`, `1` for the leaf `1`. -/
def c : Fin 2 → Nat := fun q =>
  match q.val with
  | 0 => 0
  | _ => 1

/-- **The positions of the cut rays in `Y`**: `0` for the leaf `0`, `1` for the leaf `1`. -/
def d : Fin 2 → Nat := fun q =>
  match q.val with
  | 0 => 0
  | _ => 1

/-- **The payloads**: the variable `1` for the leaf `0`, and `X` for the leaf `1`. -/
def u : Fin 2 → Term signature := fun q =>
  match q.val with
  | 0 => .var 1
  | _ => X

/-- **The star that holds the leaf `1`** (`q = 1`): E8 sends the free variable `2` of `ys 1` to
`2 + N = 4`, and E10 to `2 + N + 1·K = 7`, alone and under the site ray; both send `X` to the
payload `X`. -/
theorem fused_leafOne :
    fusedRays xs ys b c d u 2 0 = [.var 1, .var 4, siteRay true (.position (1, [])) (.var 4), X] ∧
      genFusedRays xs ys a c d u 2 3 0 =
        [.var 1, .var 7, siteRay true (.position (1, [])) (.var 7), X] :=
  ⟨rfl, rfl⟩

/-- **The star that holds the leaf `0`** (`q = 0`): both send the free variable `1` of `ys 0` to
`1 + N = 3`, and `X` to the payload, the variable `1`; the two fused stars are equal. -/
theorem fused_leafZero :
    fusedRays xs ys b c d u 2 2 = [.var 0, .var 3, .var 1] ∧
      genFusedRays xs ys a c d u 2 3 2 = [.var 0, .var 3, .var 1] :=
  ⟨rfl, rfl⟩

/-- **The star that holds no leaf** is kept by both. -/
theorem fused_unattached :
    fusedRays xs ys b c d u 2 1 = xs 1 ∧ genFusedRays xs ys a c d u 2 3 1 = xs 1 :=
  ⟨rfl, rfl⟩

/-- **The renamings on the variables `0` to `9`**: at the star that holds the leaf `1`, the
exchange of `3` and `4` with `6` and `7` (`y + N` and `y + N + q·K` for `y = 1, 2`), every other
variable fixed; at the star that holds the leaf `0` and at the one that holds none, the
identity. -/
theorem starRenaming_values :
    (List.range 10).map (starRenaming b 2 3 0).forward = [0, 1, 2, 6, 7, 5, 3, 4, 8, 9] ∧
      (List.range 10).map (starRenaming b 2 3 2).forward = List.range 10 ∧
      (List.range 10).map (starRenaming b 2 3 1).forward = List.range 10 := by
  decide

/-- **E10's fused star of the leaf `1` is E8's renamed**, by computation. -/
theorem rename_leafOne :
    genFusedRays xs ys a c d u 2 3 0 =
      (fusedRays xs ys b c d u 2 0).map (Term.rename (starRenaming b 2 3 0).forward) :=
  rfl

/-- **`a` and `b` are inverse.** -/
theorem inverse : ∀ s q, b s = some q ↔ a q = s := by
  decide

/-- **The variables of the rays of `X` are below `N = 2`.** -/
theorem varBound_xs : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < 2 := by
  have h : ∀ s, ∀ r ∈ xs s, ∀ y ∈ r.varList, y < 2 := by decide
  exact fun s r hr y hy => h s r hr y (Term.mem_varList hy)

/-- **The variables of the stars of `Y` are below `K = 3`.** -/
theorem varBound_ys : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < 3 := by
  have h : ∀ q, ∀ r ∈ ys q, ∀ y ∈ r.varList, y < 3 := by decide
  exact fun q r hr y hy => h q r hr y (Term.mem_varList hy)

/-- **The variables of the payloads are below `N = 2`**, by `payload_varBound`, from the cut rays
of `X` and the bound on its variables. -/
theorem varBound_payloads : ∀ q, ∀ y, (u q).HasVar y → y < 2 := by
  have hc : ∀ q, c q < (xs (a q)).length := by decide
  refine payload_varBound hc (fun q => .address (0, [if q.val = 0 then .left else .right]))
    (fun q => ?_) varBound_xs
  match q with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨k + 2, h⟩ => exact absurd h (by omega)

/-- **E10's fused stars are E8's renamed, at every star**: `genFusedRays_eq_map_rename`, with its
hypotheses discharged on the data. -/
theorem rename_stars (s : Fin 3) :
    genFusedRays xs ys a c d u 2 3 s =
      (fusedRays xs ys b c d u 2 s).map (Term.rename (starRenaming b 2 3 s).forward) :=
  genFusedRays_eq_map_rename inverse varBound_xs varBound_ys varBound_payloads s

/-- **E8's and E10's constellations of fused stars are equivalent presentations**:
`presentationEquivalent_genFusedRays` on the data. -/
theorem fused_presentationEquivalent :
    (starsOf (fusedRays xs ys b c d u 2)).PresentationEquivalent
      (starsOf (genFusedRays xs ys a c d u 2 3)) :=
  presentationEquivalent_genFusedRays inverse varBound_xs varBound_ys varBound_payloads

end MultiCutSpecialisation.Regression

/-- **A regression, not the bridge.** Under the joint hypotheses of `wiredCut_multi` and
`wiredCut_genMulti`, E8's and E10's constellations of fused stars are equivalent presentations, by
symmetry and transitivity through the one wired cut that both theorems present. It uses E8's proof
of `wiredCut_multi`, so it cannot replace it; the bridge is `presentationEquivalent_genFusedRays`,
which uses neither cut computation. An `example`, so it adds no declaration. -/
example (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} (hA : IsNegPar A) {w w' : SequentVertex} {Γ Δ : Placement} {m : Nat}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (xs : Fin m → List (Term signature)) (ys : Fin A.leafRoutes.length → List (Term signature))
    (hX : placed ((A, w) :: Γ) (starsOf xs)) (hY : placed ((A.dual, w') :: Δ) (starsOf ys))
    (a : Fin A.leafRoutes.length → Fin m) (b : Fin m → Option (Fin A.leafRoutes.length))
    (hab : ∀ s q, b s = some q ↔ a q = s)
    (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
    (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
    (hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q))
    (hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
    (hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p])
    (hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p])
    {N K : Nat} (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K) :
    (starsOf (fusedRays xs ys b c d u N)).PresentationEquivalent
      (starsOf (genFusedRays xs ys a c d u N K)) := by
  obtain ⟨e₁⟩ := wiredCut_multi hMGU hA hap xs ys hX hY a b hab c d hc hd u hu hv hfreeX hfreeY hN
  obtain ⟨e₂⟩ := wiredCut_genMulti hMGU hA hap xs ys hX hY a c d hc hd u hu hv hfreeX hfreeY hN hK
  exact ⟨e₁.symm.trans e₂⟩

end TranscendentalSyntax.MLL.LocalisedStellar
