import Experiments.LocalisedStellar.TypedTerms
import Experiments.LocalisedStellar.ReusableComonoids

/-!
# The localised stellar model: K3's unary arrows `h_t`, typed by `M(i, i′)`

In the localised stellar model ((V0) in #58, C3), in its regime R00: K3's unary arrows
`h_t = [+s_u(x), −s_v(t)]` from `Yᵢ` to `Yᵢ′`, for a unary term `t` (`IsUnary`, of
`LocalisedStellar.TypedTerms`), their membership and admissibility (Lemma M in the model), their
classes `F(t)`, and the shape of every admissible arrow between two literals (Lemma S there). Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.
- *Lemma M in the model* (`typedStar_placed_iff`): for addresses `u ≠ v` and a unary `t`, the one
  star `typedStar u v t = [+s_u(x), −s_v(t)]` is a member of `⊢ Xᵢ, Xᵢ′^⊥` (`placed`, with `Xᵢ` at
  `u` and `Xᵢ′^⊥` at `v`) exactly when `t ∈ M(i, i′)`.
  - *If* (`typedStar_placed`), the model's typed axiom generalised from `x` to `t`: every test is
    `a ⊎ (b ⊎ ∅)`, and the gluing theorem (`gluing_universe_singleClass`) makes `a ⊎ (h_t ⊎ b)` one
    class (`orthogonal_typedStar`), since `t` sends the payload of `a`, which unifies with `i·Y`, to
    one that unifies with `i′·Y` (`unifiable_of_inM`), so with the payload of `b`.
  - *Only if* (`inM_of_typedStar_placed`), the model's mistyped axiom generalised: by Lemma M from
    the ground instances (`inM_of_ground`), if `t ∉ M(i, i′)` then `t[i·b/x]` does not unify with
    `i′·Y` for a branch `b`, and `h_t` fails the test `[−s_u(i·b)] ⊎ ([+s_v(i′·Y)] ⊎ ∅)`. If `t`
    unifies with `i′·Y`, the union (`typedUnion`) has both links and they are jointly inconsistent,
    so it has no correct class (`typedPath_not_solvable`, through `solvable_of_class_varsAtZero`).
    Otherwise `[+s_v(i′·Y)]` has no link, so the union is not one class
    (`typedUnion_not_singleClass`).
- *At the roots* (`typedArrow t`, `h_t` at the roots `0` and `1`, over `Yᵢ^⊥, Yᵢ′`): for a unary
  `t`, `h_t` is an admissible arrow of `Yᵢ^⊥, Yᵢ′` exactly when `t ∈ M(i, i′)`
  (`typedArrow_isAdmissibleArrow_iff`), and its class `typedClass hMGU h` is an arrow `Yᵢ → Yᵢ′` of
  `admStar hMGU`: `F(t)`.
- *`F` is faithful* (`typedClass_inj`): equal classes have equal terms. Equal classes are `~ps`, so
  `~E` (`ErasedEquivalent.of_plainSite`); `h_t` and `h_t′` are admissible-shaped, being admissible
  over a nonempty placement (`admissibleShaped_of_isAdmissibleArrow`), so E2's Fact 0
  (`erasedEquivalent_iff_blocks`), on admissible-shaped constellations as it is proved, makes their
  payloads variants by one permutation (`typedArrow_payloads`, with E2's `leafPayload`), which
  fixes `x`, the input payload, and so `t` (`rename_of_isUnary`).
- *Identities* (`typedClass_X`, `typedClass_X_isCMor`): `F(x)` is `1_{Yᵢ}`, the identity of
  `admStar hMGU` at `Xᵢ^⊥`, so a comonoid morphism; `h_x` is the axiom's vehicle `wire u v`
  (`typedStar_X`).
- *Lemma S at the literals* (`literal_arrow_one_star`): an admissible arrow of `Yᵢ^⊥, Yᵢ′` has
  exactly one star, and it holds both leaves. It is E1's `negParArrow_shape` at `N = Xᵢ^⊥` with the
  one output `Xᵢ′^⊥`. This is Lemma S's one-star result only: Lemma S also gives the two site rays
  and makes every other ray plain (`literal_listStar_shape`, in `LocalisedStellar.UnaryComposites`),
  but the two-ray normal form `[+0(X), −1(q′)]` is (M2)'s (`exists_typedArrow_of_presEps`, there).
  Lemma S does not classify payloads, copying or discarding, composition, the equality of arrows,
  or K3's fullness.

**What some names mean, exactly.**
- `VarsAtZero Φ`: every ray of `Φ` has at most the variable `0`; it is the main library's
  `OneVariable` without asking that `0` occur, so ground rays are allowed.
  `solvable_of_class_varsAtZero` is the main library's `LinkPath.solvable_of_class`, with
  `VarsAtZero` for `OneVariable`, and its proof.
- `typedClass hMGU h` is the class of `typedArrow t`, an element of the hom-set
  `(admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
  (literalObj hMGU i').carrier]` of all admissible arrows `Yᵢ → Yᵢ′` up to `~ps`. That it is a
  comonoid morphism (`IsCMor`) is proved here for `x` only (`typedClass_X_isCMor`); for every
  `t ∈ M(i, i′)` it is `LocalisedStellar.UnaryComposites`' `typedClass_isCMor`.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument of `typedClass`, `typedClass_X`, `typedClass_X_isCMor` and
`typedClass_inj`, where classes of `admStar hMGU` occur, and it is never discharged. Beyond it, and
the terms, addresses, indices and constellations that each statement names, the theorems assume
exactly:
- `solvable_of_class_varsAtZero`: `VarsAtZero Φ`, `Φ.AtMostOnePartner B`, that every occurrence of
  `Φ` reaches the path's first star, and a correct saturated ray-injective diagram `D` of
  `quotientOfRaw Φ`;
- `typedStar_universe`: `u ≠ v` and `PlainTerm t`; `orthogonal_typedStar`: `u ≠ v`,
  `InM i i' t`, `tests (.atom i) u a` and `tests (.negAtom i') v b`; `typedStar_placed`: `u ≠ v`
  and `InM i i' t`;
- `linkedRefs_typedUnion`: `u ≠ v`, `PlainTerm g`, `PlainTerm t`, `PlainTerm s` and a link
  `(typedUnion u v g t s).LinkedRefs selectStable a b`; `typedUnion_atMostOnePartner`: `u ≠ v` and
  `g`, `t`, `s` plain; `typedUnion_varsAtZero`: `g`, `t`, `s` with at most the variable `0`;
  `typedUnion_reach`: `g`, `t`, `s` plain and `Unifiable t s`; `typedPath`: the same;
- `typedPath_not_solvable`: `PlainTerm g`, `g` fixed by every substitution, `PlainTerm t`,
  `Unifiable t (dot (indexTerm i') X)` and `¬ Unifiable (substX t g) (dot (indexTerm i') X)`;
- `typedUnion_not_singleClass`: `u ≠ v`, `g`, `t`, `s` plain and `¬ Unifiable t s`;
- `hasVar_of_siteRay`: `(siteRay b ℓ w).HasVar x`;
- `inM_of_typedStar_placed`: `u ≠ v`, `IsUnary t` and the membership; `typedStar_placed_iff`:
  `u ≠ v` and `IsUnary t`;
- `typedArrow_isAdmissibleArrow`, `typedClass` and `typedArrow_payloads`: `InM i i' t`;
  `typedArrow_isAdmissibleArrow_iff`: `IsUnary t`;
- `rename_of_isUnary`: `ρ 0 = 0` and `IsUnary t`; `typedClass_inj`: `InM i i' t`, `InM i i' t'`
  and `typedClass hMGU h = typedClass hMGU h'`;
- `literal_arrow_one_star`: `IsAdmissibleArrow (rootPlacement [(Formula.negAtom i).dual,
  .negAtom i'] 0) Φ`;
- the others: nothing.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states its
contract in full, in the regime R00, the repaired model: intrinsic polarity, the one-class pole,
the localised universe, admissibility, static saturation and the wired cut, under the hypotheses
H1–H4; not ES2022 as printed, nor unrestricted stellar resolution. It works on the library's
ray-injective execution (ES2022 Def 2.27 read through ES2020 Def 18 and thesis §49.16), with
ES2022's correctness, counting correct saturated classes. The contract of K3, agent PP's package
(§5): `hMGU` wherever a composite occurs, never discharged; R00's `C` up to `~ps`; nonempty
families. Lemma M in the model holds for members at any two distinct addresses, and admissibility at
the roots. Admissibility is supplied from outside, as the class of admissible arrows; nothing here
shows that interaction tests alone determine it. R00 is one of the regimes investigated (R00, R10,
R01 and R11; `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the
correct interpretation of stellar resolution, or that these results hold for Eng–Seiller's
calculus without qualification.

**What is not claimed.**
- That `F(t)` is a comonoid morphism for `t ≠ x`, that every comonoid morphism `Yᵢ → Yᵢ′` is some
  `F(t)`, or that `F` preserves composition: each needs a composite of two one-star arrows, and they
  are `LocalisedStellar.UnaryComposites`'.
- That Lemma S gives the two-ray normal form of an arrow, or classifies its payloads (above).
- Fact 0, or D2, beyond admissible-shaped constellations: they are used as proved, for `h_t` and
  `h_t′`, which are admissible.
- K3 for families: for one input in `LocalisedStellar.FamilyProducts` (E8), and for several inputs
  in `LocalisedStellar.FamilyFunctor`, through K3's decomposition in
  `LocalisedStellar.Decomposition` (E9).

**The public surface.** All 32 declarations are public, as the promotion's map and its re-audit
keep them: `VarsAtZero`, `solvable_of_class_varsAtZero`, `typedStar`, `typedStar_X` (kept by the
re-audit: `h_x` is the axiom's vehicle), `typedStar_universe`, `orthogonal_typedStar`,
`typedStar_placed`, `typedUnion`, `typedUnion_rays`, `linkedRefs_typedUnion`,
`typedUnion_atMostOnePartner`, `hasVar_of_siteRay`, `typedUnion_varsAtZero`, `typedUnion_reach`,
`typedPath`, `typedPath_not_solvable`, `typedUnion_supportBelow`, `typedUnion_not_singleClass`,
`inM_of_typedStar_placed`, `typedStar_placed_iff`, `typedArrow`, `rootPlacement_literals`,
`hasSiteRay_typedStar`, `typedArrow_isAdmissibleArrow`, `typedArrow_isAdmissibleArrow_iff`,
`typedClass`, `typedClass_X`, `typedClass_X_isCMor` (kept by the re-audit: a recorded result),
`typedArrow_payloads`, `rename_of_isUnary`, `typedClass_inj` and `literal_arrow_one_star`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`. The headlines
`typedStar_placed_iff`, `typedArrow_isAdmissibleArrow_iff`, `typedClass_X`, `typedClass_X_isCMor`,
`typedClass_inj` and `literal_arrow_one_star` use all three, as on the research branch.

**The records** (#58). Agent K stated Lemma M and K3 by hand (issuecomment-7224838632). Agent L2
proved Lemma M in the model, `F`'s faithfulness and identities, and Lemma S at the literals in Lean,
in its phase 2 (issuecomment-7228641003) [Lean research, branch `research/c3-r00-products`].
Review 32 (issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004, PR E7, its contract in §5), review 33 (issuecomment-7236752909) and PP's
addendum (issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The probe `Probe/R00TypedArrows.lean` of branch
`research/c3-r00-products` at 408998d (blob a44b278, last changed in 6d708bb), with statements and
proofs unchanged but for these.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's. Its references to
  agent L1's namespace `MLL.ProbeR00` are to E2's declarations: `leafPayload` and `leafPayload_eq`
  for `payloadAt` and `payloadAt_eq`, and, for the merged `fact0` and `shapedOfAdmissible`, the
  declarations that state them, `erasedEquivalent_iff_blocks` and
  `admissibleShaped_of_isAdmissibleArrow`, whose placement and constellation are implicit (passed
  by name where the probe passed them). `lemmaS` is E1's `negParArrow_shape`, and
  `holdsSite_isSome` is `holds_isSome` (E1 moved it to `LocalisedStellar.StarPartitions`).
- *Three proof steps* that unfolded `substX` (in `orthogonal_typedStar`, twice, and in
  `typedPath_not_solvable`) unfold `TermCategory.inst` after it, now that `substX` abbreviates
  `inst` (`LocalisedStellar.TypedTerms`).
- The module header is new. Docstrings are made exact, with no change to any statement: the
  hypotheses `u ≠ v` and the others are named where they were implicit, `typedPath_not_solvable`'s
  "ground" is "fixed by every substitution", as its hypothesis says, `literal_arrow_one_star`'s
  separates Lemma S from the two-ray normal form, and "L1's `payloadAt`" is E2's `leafPayload`.
  Lines longer than 100 characters are broken, with no other change.

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports:
- `LocalisedStellar.TypedTerms`, which owns `InM`, `IsUnary`, `substX`, `inM_X`, `inM_of_ground`,
  `groundIndex_facts`, `unifiable_of_inM` and `hasVar_subst`;
- `LocalisedStellar.ReusableComonoids` (E6), which owns `literalObj` and `admStar_idt`; in its
  closure are `LocalisedStellar.AdmissibleCotensor` (`admStar`), `LocalisedStellar.ComonoidCategory`
  (`IsCMor`, `presDelta_idt`, `presEps_idt`), E2's `LocalisedStellar.AdmissibleShape`
  (`erasedEquivalent_iff_blocks`, `admissibleShaped_of_isAdmissibleArrow`, `leafPayload`,
  `leafPayload_eq`), E1's `LocalisedStellar.NegParArrows` (`negParArrow_shape`),
  `LocalisedStellar.StarPartitions` (`holds_isSome`), `LocalisedStellar.ArrowOperad`
  (`isAdmissibleArrow_closed`), `LocalisedStellar.Atoms` (the gluing theorem, `twoRay` and
  `gluing`), `LocalisedStellar.Interpretation` (`placed`, `tests`) and, in the main library,
  `ExecutionLinkPaths` (`LinkPath`).

The probe also imported `LocalisedStellar.Atoms`, which is in `LocalisedStellar.ReusableComonoids`'
closure; its `Probe/R00Objects.lean` is E6's `LocalisedStellar.ReusableComonoids`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Paths of links whose rays have at most the variable `0` -/

section Paths

variable {σ : Signature} {B : Bool → Nat → Prop} {Φ : RawConstellation σ}

/-- **At most the variable `0`** on every ray: the main library's `OneVariable` without asking that
`0` occur. -/
def VarsAtZero (Φ : RawConstellation σ) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), ∀ x, r.value.HasVar x → x = 0

/-- **Every correct saturated class solves every path jointly**, with at most the variable `0` on
every ray (`VarsAtZero`), at most one partner per ray, and the path's first star reached from every
star: the main library's `LinkPath.solvable_of_class`, with `VarsAtZero` for `OneVariable`. Its
proof reads each ray at the variable `0` only, so a ground ray does no harm. -/
theorem solvable_of_class_varsAtZero (P : LinkPath Φ B) (hU : VarsAtZero Φ)
    (hone : Φ.AtMostOnePartner B)
    (hreach : ∀ o : Φ.Occurrence, Φ.LinkReach B o.val (P.star 0))
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) : P.Solvable := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  obtain ⟨w₀, hw₀⟩ :=
    PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩)
  have walk : ∀ n, n ≤ P.len → ∃ ws : Nat → Fin δ.presentation.graph.vertexCount,
      (∀ m, m ≤ n → δ.presentation.map.vertex (ws m) = P.star m) ∧
      ∀ m, m < n →
        Term.subst (fun z => ScopedTerm.forget (θ (ws m) z)) (Term.underlying (P.outVal m)) =
          Term.subst (fun z => ScopedTerm.forget (θ (ws (m + 1)) z))
            (Term.underlying (P.inVal (m + 1))) := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨fun _ => w₀, fun m hm => by obtain rfl : m = 0 := by omega
                                           exact hw₀, fun m hm => absurd hm (by omega)⟩
    | succ n ih =>
        intro hn
        obtain ⟨ws, hv, he⟩ := ih (by omega)
        have hx := P.out_ref n (by omega)
        rw [← hv n (Nat.le_refl _)] at hx
        obtain ⟨w', hw', heq⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx
          (P.in_ref n (by omega)) (P.dual n (by omega))
        refine ⟨fun m => if m ≤ n then ws m else w', fun m hm => ?_, fun m hm => ?_⟩
        · by_cases h : m ≤ n
          · simp only [h, ↓reduceIte]; exact hv m h
          · simp only [h, ↓reduceIte]
            obtain rfl : m = n + 1 := by omega
            exact hw'
        · by_cases h : m + 1 ≤ n
          · simp only [h, show m ≤ n by omega, ↓reduceIte]; exact he m (by omega)
          · simp only [show m ≤ n by omega, show ¬ m + 1 ≤ n by omega, ↓reduceIte]
            rw [show m = n by omega]
            exact heq
  obtain ⟨ws, -, he⟩ := walk P.len (Nat.le_refl _)
  refine ⟨fun m => ScopedTerm.forget (θ (ws m) 0), fun k hk => ?_⟩
  have e := he k hk
  obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef (P.out_ref k hk)
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (P.in_ref k hk)
  have h1 : ∀ x, (Term.underlying r.value).HasVar x → x = 0 := fun x hx =>
    hU r x hx.of_underlying
  have h2 : ∀ x, (Term.underlying s.value).HasVar x → x = 0 := fun x hx =>
    hU s x hx.of_underlying
  rw [hr] at h1
  rw [hs] at h2
  rw [Term.subst_congr_hasVar (fun _ => ScopedTerm.forget (θ (ws k) 0))
      (fun z => ScopedTerm.forget (θ (ws k) z)) (fun z hz => by rw [h1 z hz]),
    Term.subst_congr_hasVar (fun _ => ScopedTerm.forget (θ (ws (k + 1)) 0))
      (fun z => ScopedTerm.forget (θ (ws (k + 1)) z)) (fun z hz => by rw [h2 z hz])]
  exact e

end Paths

/-! ## The typed unary star is a member -/

section Membership

variable {u v : SequentVertex} {i i' : Nat} {t : Term signature}

/-- **`h_t = [+s_u(x), −s_v(t)]`**: the one star of K3's unary map `Yᵢ → Yᵢ′` at `u` and `v`. -/
abbrev typedStar (u v : SequentVertex) (t : Term signature) : RawConstellation signature :=
  twoRay true (.address u) X false (.address v) t

/-- **`h_x` is the axiom's vehicle.** -/
theorem typedStar_X (u v : SequentVertex) : typedStar u v X = wire u v := rfl

/-- **It lies in `𝒰ᵒ` at the placement's sites**, for `u ≠ v` and a plain `t`: it has no link, and
its rays are at `u` and `v`. -/
theorem typedStar_universe (huv : u ≠ v) (ht : PlainTerm t) :
    Universe (placedSites [(.atom i, u), (.negAtom i', v)]) (typedStar u v t) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hN : (typedStar u v t).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
    all_goals
      exact twoRay_not_dual (c₁ := true) (c₂ := false) hne plainTerm_X ht
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (j := i') _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (i := i) _ (.inr rfl), ht, rfl⟩

/-- **The gluing theorem at `h_t`**: for `u ≠ v` and `t ∈ M(i, i′)`, every test `a` of `Xᵢ` at `u`
is orthogonal to `h_t ⊎ b` for every test `b` of `Xᵢ′^⊥` at `v`. -/
theorem orthogonal_typedStar (huv : u ≠ v) (h : InM i i' t) {a b : RawConstellation signature}
    (ha : tests (.atom i) u a) (hb : tests (.negAtom i') v b) :
    Orthogonal (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a
      ((typedStar u v t).disjointUnion b) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have ht := h.isUnary
  obtain ⟨ta, ra, hA, hAu⟩ := test_side ha
  obtain ⟨s, rb, hB, hBne, hBu⟩ := member_side_neg_neg hb
  -- `t` sends a payload unifiable with `i·Y` to one that meets `s`
  have meet : ∀ w, PlainTerm w → Unifiable w (dot (indexTerm i) X) →
      ∃ α β : Nat → Term signature, Term.subst α (substX t w) = Term.subst β s :=
    fun w hw hwu => hBu _ (ht.1.subst_closed _ fun _ => hw) (unifiable_of_inM h hwu)
  have joint : ∃ t' α μ β, Side a (.address u) false t' ra ∧
      Term.subst α t' = Term.subst μ X ∧ Term.subst μ t = Term.subst β s := by
    by_cases hr : (a ra.1).isSome
    · obtain ⟨α, β, e⟩ := meet ta hA.plain (hAu hr).symm
      refine ⟨ta, α, fun _ => Term.subst α ta, β, hA, rfl, ?_⟩
      rw [← e]
      unfold substX TermCategory.inst
      rw [SourceDualDescent.subst_subst]
    · obtain ⟨α, β, e⟩ := meet _ (plainTerm_indexX i) ⟨fun x => .var x, fun x => .var x, rfl⟩
      refine ⟨X, fun _ => Term.subst α (dot (indexTerm i) X),
        fun _ => Term.subst α (dot (indexTerm i) X), β, hA.empty hr, rfl, ?_⟩
      rw [← e]
      unfold substX TermCategory.inst
      rw [SourceDualDescent.subst_subst]
  obtain ⟨t', α, μ, β, hA', hj⟩ := joint
  exact gluing_universe_singleClass (c₁ := true) (c₂ := false) hA' hB hBne hne plainTerm_X
    ht.1 ha.1.1.1.choose_spec hb.1.1.1.choose_spec hj

/-- **`h_t` is a member of `⊢ Xᵢ, Xᵢ′^⊥`**, for `u ≠ v` and `t ∈ M(i, i′)`. -/
theorem typedStar_placed (huv : u ≠ v) (h : InM i i' t) :
    placed [(.atom i, u), (.negAtom i', v)] (typedStar u v t) := by
  refine ⟨typedStar_universe huv h.isUnary.1, ?_⟩
  rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
  exact (orthogonal_typedStar huv h ha hb).of_equiv (axiomEquiv a b (typedStar u v t)).symm
    placedSites_of_sitesUnion

end Membership

/-! ## A mistyped star is rejected -/

section Rejection

variable {u v : SequentVertex} {i i' : Nat} {t : Term signature}

/-- **`[−s_u(g)] ⊎ (h_t ⊎ [+s_v(s)])`**, the gluing of two one-ray sides through `h_t`. -/
abbrev typedUnion (u v : SequentVertex) (g t s : Term signature) : RawConstellation signature :=
  gluing (oneRay false (.address u) g) (typedStar u v t) (oneRay true (.address v) s)

theorem typedUnion_rays (u v : SequentVertex) (g t s : Term signature) :
    (typedUnion u v g t s).rayRef 0 0 = some (siteRay false (.address u) g) ∧
      (typedUnion u v g t s).rayRef 1 0 = some (siteRay true (.address u) X) ∧
      (typedUnion u v g t s).rayRef 1 1 = some (siteRay false (.address v) t) ∧
      (typedUnion u v g t s).rayRef 3 0 = some (siteRay true (.address v) s) :=
  ⟨rayRef_oneRay_union_zero, rfl, rfl, rfl⟩

/-- **The links of the union** are those of a gluing, for `u ≠ v` and plain `g`, `t` and `s`. -/
theorem linkedRefs_typedUnion (huv : u ≠ v) {g s : Term signature} (hg : PlainTerm g)
    (ht : PlainTerm t) (hs : PlainTerm s) (a b : Nat × Nat)
    (h : (typedUnion u v g t s).LinkedRefs selectStable a b) :
    (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨ (a = (3, 0) ∧ b = (1, 1)) ∨
      (a = (1, 1) ∧ b = (3, 0)) :=
  linkedRefs_gluing (c₁ := true) (c₂ := false) (side_oneRay false (.address u) hg)
    (side_oneRay true (.address v) hs) (fun e => huv (StableSite.address.inj e)) plainTerm_X ht
    a b h

theorem typedUnion_atMostOnePartner (huv : u ≠ v) {g s : Term signature} (hg : PlainTerm g)
    (ht : PlainTerm t) (hs : PlainTerm s) :
    (typedUnion u v g t s).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c x y y' ha hb hc hd hd' => by
    have links := linkedRefs_typedUnion huv hg ht hs
    rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases links a c ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
        ⟨h1', h2'⟩ <;>
      rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega

/-- **A site ray has the variables of its payload.** -/
theorem hasVar_of_siteRay {b : Bool} {ℓ : StableSite} {w : Term signature} {x : Nat}
    (h : (siteRay b ℓ w).HasVar x) : w.HasVar x := by
  obtain ⟨_, h⟩ := h
  exact h

/-- **The union's rays have at most the variable `0`**, for payloads that do. -/
theorem typedUnion_varsAtZero {g s : Term signature} (hg : ∀ x, g.HasVar x → x = 0)
    (ht : ∀ x, t.HasVar x → x = 0) (hs : ∀ x, s.HasVar x → x = 0) :
    VarsAtZero (typedUnion u v g t s) := fun r x hx => by
  rcases rayRef_gluing r.rayRef_eq with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨-, -, he⟩ := rayRef_ofList_unaryStar h
    rw [he] at hx
    exact hg x (hasVar_of_siteRay hx)
  · obtain ⟨-, (⟨-, he⟩ | ⟨-, he⟩)⟩ := twoRay_rayRef h <;> rw [he] at hx
    · exact (hasVar_of_siteRay hx).symm
    · exact ht x (hasVar_of_siteRay hx)
  · obtain ⟨-, -, he⟩ := rayRef_ofList_unaryStar h
    rw [he] at hx
    exact hs x (hasVar_of_siteRay hx)

/-- **With both links, every star of the union reaches its first**: for plain `g`, `t` and `s`,
with `t` unifiable with `s`. -/
theorem typedUnion_reach {g s : Term signature} (hg : PlainTerm g) (ht : PlainTerm t)
    (hs : PlainTerm s) (hts : Unifiable t s) (o : (typedUnion u v g t s).Occurrence) :
    (typedUnion u v g t s).LinkReach selectStable o.val 0 := by
  obtain ⟨v00, v10, v11, v30⟩ := typedUnion_rays u v g t s
  have l10 : (typedUnion u v g t s).Linked selectStable 1 0 :=
    RawConstellation.linked_of_rayRef (a := (1, 0)) (b := (0, 0)) v10 v00
      ((dual_siteRay_iff plainTerm_X hg).mpr ⟨rfl, rfl, unifiable_X g⟩)
  have l31 : (typedUnion u v g t s).Linked selectStable 3 1 :=
    RawConstellation.linked_of_rayRef (a := (3, 0)) (b := (1, 1)) v30 v11
      ((dual_siteRay_iff hs ht).mpr ⟨rfl, rfl, hts.symm⟩)
  rcases isSome_gluing o.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := (side_oneRay false (.address u) hg).occ _ h2
    rw [show o.val = 0 by simp only at this; omega]
    exact .refl
  · have := eq_zero_of_ofList_singleton_isSome _ h2
    rw [show o.val = 1 by omega]
    exact .single l10
  · have := (side_oneRay true (.address v) hs).occ _ h2
    rw [show o.val = 3 by simp only at this; omega]
    exact .tail (.single l31) l10

/-- **The path of the union's two links**: `−s_u(g)` to `h_t`'s `+s_u(x)`, and `h_t`'s `−s_v(t)`
to `+s_v(s)`. -/
def typedPath {g s : Term signature} (hg : PlainTerm g) (ht : PlainTerm t) (hs : PlainTerm s)
    (hts : Unifiable t s) : LinkPath (typedUnion u v g t s) selectStable where
  len := 2
  star := fun | 0 => 0 | 1 => 1 | _ => 3
  out := fun | 0 => 0 | _ => 1
  inn := fun _ => 0
  outVal := fun | 0 => siteRay false (.address u) g | _ => siteRay false (.address v) t
  inVal := fun | 1 => siteRay true (.address u) X | _ => siteRay true (.address v) s
  out_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact rayRef_oneRay_union_zero
    · rfl
  in_ref := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rfl
    · rfl
  dual := fun k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (dual_siteRay_iff hg plainTerm_X).mpr ⟨rfl, rfl, (unifiable_X g).symm⟩
    · exact (dual_siteRay_iff ht hs).mpr ⟨rfl, rfl, hts⟩

/-- **The path is jointly inconsistent** when `g` is plain and fixed by every substitution, `t` is
plain and unifies with `i′·Y`, and `t[g/x]` does not unify with `i′·Y`: the first link makes `x`
be `g`. -/
theorem typedPath_not_solvable {g : Term signature} (hg : PlainTerm g)
    (hfix : ∀ θ : Nat → Term signature, Term.subst θ g = g) (ht : PlainTerm t)
    (hts : Unifiable t (dot (indexTerm i') X))
    (hn : ¬ Unifiable (substX t g) (dot (indexTerm i') X)) :
    ¬ (typedPath (u := u) (v := v) hg ht (plainTerm_indexX i') hts).Solvable := by
  rintro ⟨x, h⟩
  have h0 : Term.subst (fun _ => x 0) (Term.underlying (siteRay false (.address u) g)) =
      Term.subst (fun _ => x 1) (Term.underlying (siteRay true (.address u) X)) :=
    h 0 (show 0 < 2 by decide)
  have h1 : Term.subst (fun _ => x 1) (Term.underlying (siteRay false (.address v) t)) =
      Term.subst (fun _ => x 2) (Term.underlying (siteRay true (.address v)
        (dot (indexTerm i') X))) := h 1 (show 1 < 2 by decide)
  rw [subst_underlying_siteRay _ _ _ hg, subst_underlying_siteRay _ _ _ plainTerm_X] at h0
  rw [subst_underlying_siteRay _ _ _ ht,
    subst_underlying_siteRay _ _ _ (plainTerm_indexX i')] at h1
  have e0 := app_plain_const_inj (arity_site _) h0
  have e1 := app_plain_const_inj (arity_site _) h1
  rw [hfix] at e0
  apply hn
  refine ⟨fun y => .var y, fun _ => x 2, ?_⟩
  rw [Term.subst_var]
  have e2 : substX t g = Term.subst (fun _ => x 1) t := by
    unfold substX TermCategory.inst
    rw [show (fun _ : Nat => g) = fun _ => x 1 from funext fun _ => e0]
  rw [e2]
  exact e1

theorem typedUnion_supportBelow (u v : SequentVertex) (g t s : Term signature) :
    ∃ N, (typedUnion u v g t s).SupportBelow N := by
  have h1 : ∀ c ℓ (w : Term signature), (oneRay c ℓ w).SupportBelow 1 := fun _ _ _ n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  have h2 : (typedStar u v t).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  exact ⟨_, (h1 _ _ _).disjointUnion (h2.disjointUnion (h1 _ _ _))⟩

/-- **Without the second link the union is not one class**, for `u ≠ v`, plain `g`, `t` and `s`,
and `t` not unifiable with `s`: `[+s_v(s)]` reaches nothing. -/
theorem typedUnion_not_singleClass (huv : u ≠ v) {g s : Term signature} (hg : PlainTerm g)
    (ht : PlainTerm t) (hs : PlainTerm s) (hts : ¬ Unifiable t s) :
    ¬ (typedUnion u v g t s).SingleClass selectStable := by
  intro hsc
  obtain ⟨v00, v10, v11, v30⟩ := typedUnion_rays u v g t s
  have links := linkedRefs_typedUnion huv hg ht hs
  have hone : (typedUnion u v g t s).AtMostOnePartner selectStable :=
    typedUnion_atMostOnePartner huv hg ht hs
  -- no star is linked to the star of `b`
  have no3 : ∀ j, ¬ (typedUnion u v g t s).Linked selectStable j 3 := by
    rintro j ⟨r, r', hd⟩
    rcases links (j, r.index.val) (3, r'.index.val) ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩ with
      ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
    · simp only [Prod.mk.injEq] at h2; omega
    · simp only [Prod.mk.injEq] at h2; omega
    · simp only [Prod.mk.injEq] at h2; omega
    · rw [value_of_rayRef r h1 v11, value_of_rayRef r' h2 v30] at hd
      exact hts ((dual_siteRay_iff ht hs).mp hd).2.2
  have unreach : ∀ j, (typedUnion u v g t s).LinkReach selectStable 0 j → j ≠ 3 := by
    intro j h
    induction h with
    | refl => decide
    | tail _ hl _ => intro e; subst e; exact no3 _ hl
  -- one substitution per star solves the one link
  have hκ : (typedUnion u v g t s).LinksSolvedBySubstitutions selectStable
      (fun n => if n = 1 then fun _ => g else fun x => .var x) := by
    intro i₁ j₁ s₁ s₂ hd
    have e00 : Term.subst (fun x => .var x) (Term.underlying (siteRay false (.address u) g)) =
        Term.subst (fun _ => g) (Term.underlying (siteRay true (.address u) X)) := by
      rw [subst_underlying_siteRay _ _ _ hg, subst_underlying_siteRay _ _ _ plainTerm_X,
        Term.subst_var]
      rfl
    rcases links (i₁, s₁.index.val) (j₁, s₂.index.val) ⟨_, _, s₁.rayRef_eq, s₂.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [value_of_rayRef s₁ h1 v00, value_of_rayRef s₂ h2 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact e00
    · rw [value_of_rayRef s₁ h1 v10, value_of_rayRef s₂ h2 v00]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact e00.symm
    · rw [value_of_rayRef s₁ h1 v30, value_of_rayRef s₂ h2 v11] at hd
      exact absurd ((dual_siteRay_iff hs ht).mp hd).2.2 fun h => hts h.symm
    · rw [value_of_rayRef s₁ h1 v11, value_of_rayRef s₂ h2 v30] at hd
      exact absurd ((dual_siteRay_iff ht hs).mp hd).2.2 hts
  have hac : DependencyAcyclic (typedUnion u v g t s) selectStable := by
    refine DependencyAcyclic.of_grading hone (fun n => n % 2 + n % 4 / 3) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' hl hl' => ?_) (fun i p q j p' k q' h h' hl hl' => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  obtain ⟨N, hN⟩ := typedUnion_supportBelow u v g t s
  obtain ⟨-, hall⟩ := (hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mp hsc
  have occ0 : ((typedUnion u v g t s) 0).isSome := by
    change (((oneRay false (.address u) g).disjointUnion
      ((typedStar u v t).disjointUnion (oneRay true (.address v) s))) 0).isSome = true
    unfold RawConstellation.disjointUnion; rfl
  have occ3 : ((typedUnion u v g t s) 3).isSome := by
    change (((oneRay false (.address u) g).disjointUnion
      ((typedStar u v t).disjointUnion (oneRay true (.address v) s))) 3).isSome = true
    unfold RawConstellation.disjointUnion; rfl
  exact unreach 3 (hall ⟨0, occ0⟩ ⟨3, occ3⟩) rfl

/-- **Lemma M in the model, the inclusion that membership gives**: for `u ≠ v`, a unary `t` with
`h_t` a member of `⊢ Xᵢ, Xᵢ′^⊥` is in `M(i, i′)`. -/
theorem inM_of_typedStar_placed (huv : u ≠ v) (ht : IsUnary t)
    (h : placed [(.atom i, u), (.negAtom i', v)] (typedStar u v t)) : InM i i' t := by
  refine inM_of_ground ht fun br => Classical.byContradiction fun hn => ?_
  obtain ⟨hgp, hgu, hfix⟩ := groundIndex_facts i br
  have ha : tests (.atom i) u (oneRay false (.address u) (dot (indexTerm i) (branchTerm br))) :=
    oneRay_test hgp hgu
  have hb : tests (.negAtom i') v (oneRay true (.address v) (dot (indexTerm i') X)) :=
    PreBehaviour.subset_biorthogonalIn (fun _ _ => Orthogonal.symm) (fun _ h => h.1) _
      (generators_mem _ (.inr rfl))
  have hT := h.2 _ ⟨_, _, ha, ⟨_, _, hb, rfl, rfl⟩, rfl⟩
  have hsc := RawConstellation.SingleClass.of_presentationEquiv (axiomEquiv _ _ _) hT.2
  have hs0 : ∀ x, (dot (indexTerm i') X : Term signature).HasVar x → x = 0 :=
    (InM.isUnary (.inr ⟨X, isUnary_X, rfl⟩ : InM i' i' (dot (indexTerm i') X))).2
  by_cases hts : Unifiable t (dot (indexTerm i') X)
  · obtain ⟨D, -⟩ := hsc
    have hg0 : ∀ x, (dot (indexTerm i) (branchTerm br) : Term signature).HasVar x → x = 0 :=
      fun x hx => by
        have := congrArg (Term.HasVar x) (hfix fun _ => .var (x + 1))
        rw [← this] at hx
        obtain ⟨_, -, hxv⟩ := hasVar_subst hx
        exact absurd hxv (by simp [Term.HasVar])
    exact typedPath_not_solvable hgp hfix ht.1 hts hn
      (solvable_of_class_varsAtZero _ (typedUnion_varsAtZero hg0 ht.2 hs0)
        (typedUnion_atMostOnePartner huv hgp ht.1 (plainTerm_indexX i'))
        (typedUnion_reach hgp ht.1 (plainTerm_indexX i') hts) D)
  · exact typedUnion_not_singleClass huv hgp ht.1 (plainTerm_indexX i') hts hsc

/-- **Lemma M in the model**: for `u ≠ v` and a unary `t`, `h_t = [+s_u(x), −s_v(t)]` is a member
of `⊢ Xᵢ, Xᵢ′^⊥` at `u` and `v` exactly when `t ∈ M(i, i′)`. -/
theorem typedStar_placed_iff (huv : u ≠ v) (ht : IsUnary t) :
    placed [(.atom i, u), (.negAtom i', v)] (typedStar u v t) ↔ InM i i' t :=
  ⟨inM_of_typedStar_placed huv ht, typedStar_placed huv⟩

end Rejection

/-! ## At the roots: admissible arrows and their classes -/

section Roots

variable {i i' : Nat} {t : Term signature}

/-- **`h_t` at the roots** `0` and `1`, over `Yᵢ^⊥, Yᵢ′`. -/
abbrev typedArrow (t : Term signature) : RawConstellation signature := typedStar (0, []) (1, []) t

theorem rootPlacement_literals (i i' : Nat) :
    rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0 =
      [(.atom i, ((0 : Nat), ([] : List Branch))), (.negAtom i', (1, []))] := rfl

/-- **The site rays of `h_t`**: `+` at `u` and `−` at `v`. -/
theorem hasSiteRay_typedStar {u v : SequentVertex} {b : Bool} {ℓ : StableSite} :
    HasSiteRay (typedStar u v t) b ℓ ↔
      (b = true ∧ ℓ = .address u) ∨ (b = false ∧ ℓ = .address v) := by
  constructor
  · rintro ⟨k, q, w, h⟩
    obtain ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩ := twoRay_rayRef h
    · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e.symm
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e.symm
      exact .inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 0, X, rfl⟩
    · exact ⟨0, 1, t, rfl⟩

/-- **`h_t` is an admissible arrow of `Yᵢ^⊥, Yᵢ′`** at the roots, for `t ∈ M(i, i′)`: at each root
it has the members' ray and none of the tests' sign. -/
theorem typedArrow_isAdmissibleArrow (h : InM i i' t) :
    IsAdmissibleArrow (rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0) (typedArrow t) := by
  have h01 : ((0 : Nat), ([] : List Branch)) ≠ (1, []) := by decide
  refine ⟨⟨rootPlacement_apart _ 0, typedStar_placed h01 h⟩, fun c hc => ?_⟩
  rw [rootPlacement_literals] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨fun π hπ => ?_, fun π hπ hr => ?_⟩
    · obtain rfl : π = [] := List.mem_singleton.mp hπ
      exact ⟨hπ, hasSiteRay_typedStar.mpr (.inl ⟨rfl, rfl⟩)⟩
    · obtain rfl : π = [] := List.mem_singleton.mp hπ
      rcases hasSiteRay_typedStar.mp hr with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 (by simp [isNegativeRoute])
      · exact absurd (StableSite.address.inj h2) (by simp)
  · refine ⟨fun π hπ => ?_, fun π hπ hr => ?_⟩
    · obtain rfl : π = [] := List.mem_singleton.mp hπ
      exact ⟨hπ, hasSiteRay_typedStar.mpr (.inr ⟨rfl, rfl⟩)⟩
    · obtain rfl : π = [] := List.mem_singleton.mp hπ
      rcases hasSiteRay_typedStar.mp hr with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact absurd (StableSite.address.inj h2) (by simp)
      · exact absurd h1 (by simp [isNegativeRoute])

/-- **Lemma M at the roots**: for a unary `t`, `h_t` is an admissible arrow of `Yᵢ^⊥, Yᵢ′` exactly
when `t ∈ M(i, i′)`. -/
theorem typedArrow_isAdmissibleArrow_iff (ht : IsUnary t) :
    IsAdmissibleArrow (rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0) (typedArrow t) ↔
      InM i i' t :=
  ⟨fun h => inM_of_typedStar_placed (by decide) ht h.arrow.mem, typedArrow_isAdmissibleArrow⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`F` on a typed term**: the class of `h_t`, an arrow `Yᵢ → Yᵢ′` of `admStar`. -/
noncomputable def typedClass (h : InM i i' t) :
    (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
      (literalObj hMGU i').carrier] :=
  (isAdmissibleArrow_closed hMGU).laws.cls (typedArrow_isAdmissibleArrow h)

/-- **`h_x` is the identity**: `F(x) = 1_{Yᵢ}`. -/
theorem typedClass_X (i : Nat) : typedClass hMGU (inM_X i) = (admStar hMGU).idt (.negAtom i) := by
  rw [admStar_idt]
  rfl

/-- **So `F(x)` is a comonoid morphism `Yᵢ → Yᵢ`.** -/
theorem typedClass_X_isCMor (i : Nat) :
    IsCMor (literalObj hMGU i) (literalObj hMGU i) (typedClass hMGU (inM_X i)) := by
  rw [typedClass_X]
  exact ⟨presDelta_idt _, presEps_idt _⟩

/-- **The payloads of `h_t` at the roots**, for `t ∈ M(i, i′)`, as E2's `leafPayload` reads them:
`x` at the root `0` and `t` at the root `1`, each held by the one star. -/
theorem typedArrow_payloads (h : InM i i' t) :
    let Θ := rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0
    HoldsSite (typedArrow t) (placedSign Θ) 0 (.address (0, [])) ∧
      HoldsSite (typedArrow t) (placedSign Θ) 0 (.address (1, [])) ∧
      leafPayload (typedArrow t) (placedSign Θ) (.address (0, [])) = X ∧
      leafPayload (typedArrow t) (placedSign Θ) (.address (1, [])) = t := by
  intro Θ
  have hs := admissibleShaped_of_isAdmissibleArrow (Θ := Θ) (Φ := typedArrow t)
    (List.cons_ne_nil _ _)
    (typedArrow_isAdmissibleArrow h)
  have site₀ : placedSites Θ (.address (0, [])) := ⟨_, List.mem_cons_self, rfl⟩
  have site₁ : placedSites Θ (.address (1, [])) :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  obtain ⟨k₀, p₀, w₀, h₀⟩ := hs.cover _ site₀
  obtain ⟨k₁, p₁, w₁, h₁⟩ := hs.cover _ site₁
  obtain ⟨rfl, (⟨rfl, e₀⟩ | ⟨rfl, e₀⟩)⟩ := twoRay_rayRef h₀
  · obtain ⟨-, -, rfl⟩ := siteRay_inj e₀
    obtain ⟨rfl, (⟨rfl, e₁⟩ | ⟨rfl, e₁⟩)⟩ := twoRay_rayRef h₁
    · exact absurd (StableSite.address.inj (siteRay_inj e₁).2.1) (by decide)
    · obtain ⟨-, -, rfl⟩ := siteRay_inj e₁
      exact ⟨⟨0, _, h₀⟩, ⟨1, _, h₁⟩, leafPayload_eq hs.uniq h₀,
        leafPayload_eq hs.uniq h₁⟩
  · exact absurd (StableSite.address.inj (siteRay_inj e₀).2.1) (by decide)

/-- **A renaming that fixes `x` fixes a unary term.** -/
theorem rename_of_isUnary {ρ : Nat → Nat} (hρ : ρ 0 = 0) (ht : IsUnary t) :
    Term.rename ρ t = t := by
  rw [Term.rename_eq_subst]
  refine (Term.subst_congr_hasVar _ (fun x => .var x) fun x hx => ?_).trans (Term.subst_var t)
  rw [ht.2 x hx, hρ]

/-- **`F` is faithful on `M(i, i′)`**: equal classes `[h_t] = [h_t′]` have equal terms. -/
theorem typedClass_inj {t t' : Term signature} (h : InM i i' t) (h' : InM i i' t')
    (e : typedClass hMGU h = typedClass hMGU h') : t = t' := by
  let Θ := rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0
  have e₁ := ((isAdmissibleArrow_closed hMGU).laws.cls_eq_iff _ _).mp e
  have hs := admissibleShaped_of_isAdmissibleArrow (Θ := Θ) (Φ := typedArrow t)
    (List.cons_ne_nil _ _)
    (typedArrow_isAdmissibleArrow h)
  have hs' := admissibleShaped_of_isAdmissibleArrow (Θ := Θ) (Φ := typedArrow t')
    (List.cons_ne_nil _ _)
    (typedArrow_isAdmissibleArrow h')
  obtain ⟨-, hB⟩ := (erasedEquivalent_iff_blocks hs hs').mp
    (ErasedEquivalent.of_plainSite e₁)
  obtain ⟨hu, hv, pu, pv⟩ := typedArrow_payloads h
  obtain ⟨-, -, pu', pv'⟩ := typedArrow_payloads h'
  obtain ⟨ν, hν⟩ := hB 0 rfl
  have e₀ := hν _ hu
  have e₂ := hν _ hv
  rw [pu, pu'] at e₀
  rw [pv, pv'] at e₂
  have hν0 : ν.forward 0 = 0 := by
    have : (Term.var (ν.forward 0) : Term signature) = Term.var 0 := e₀.symm
    injection this
  rw [e₂, rename_of_isUnary hν0 h.isUnary]

/-- **Lemma S at the literals**: an admissible arrow of `Yᵢ^⊥, Yᵢ′` has exactly one star, and it
holds both leaves. Lemma S's other parts give its two site rays `+s₀(p)` and `−s₁(q)` and make
every other ray plain (`literal_listStar_shape`); the two-ray normal form, with no plain ray, is
not Lemma S's but (M2)'s (`exists_typedArrow_of_presEps`). -/
theorem literal_arrow_one_star {Φ : RawConstellation signature}
    (h : IsAdmissibleArrow (rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0) Φ) :
    ∃ k₀, (Φ k₀).isSome ∧ (∀ k, (Φ k).isSome → k = k₀) ∧
      HoldsSite Φ (placedSign (rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0)) k₀
        (.address (0, [])) ∧
      HoldsSite Φ (placedSign (rootPlacement [(Formula.negAtom i).dual, .negAtom i'] 0)) k₀
        (.address (1, [])) := by
  obtain ⟨h1, h2, -, -, -⟩ := negParArrow_shape (N := .negAtom i) (a := (0, []))
    (Θ := [(.negAtom i', (1, []))]) (.negAtom i)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact .negAtom i') h
  obtain ⟨k₀, hk₀, hu₀⟩ := h2 (.address (0, [])) ⟨_, List.mem_cons_self, rfl⟩
  obtain ⟨k₁, hk₁, -⟩ := h2 (.address (1, [])) ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hall : ∀ k, (Φ k).isSome → k = k₀ := fun k hk => by
    obtain ⟨x, hx, hkx, -⟩ := h1 k hk
    have hx' : x = .address (0, []) := hx
    subst hx'
    exact hu₀ k hkx
  refine ⟨k₀, holds_isSome hk₀, hall, hk₀, ?_⟩
  rw [← hall k₁ (holds_isSome hk₁)]
  exact hk₁

end Roots

end TranscendentalSyntax.MLL.LocalisedStellar
