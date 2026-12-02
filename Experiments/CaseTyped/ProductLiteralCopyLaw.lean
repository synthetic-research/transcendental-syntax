import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.LiteralCopyLaw

/-!
# R_c⁺: the copy law on the nose and up to erasure, in `×` form (VDT's R1, its `×` pair)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves VDT's R1 for the `×` pair, per pair of
executions and for every `f × f`, on the nose and up to erasure, and with it the target
`copyLawLiteralErased`, whose `⅋` pair `CaseTyped.LiteralCopyLaw` proves.

**What it proves.** For a non-empty R_c-shaped `f : A → B`, pads allowed, at `copyLawProduct`'s
cuts and sites:
- *Per-key syntactic normal forms*, for every execution, every representative and every principal
  solution that `IsExecution` admits, and for every joint refinement, whatever its unifiers and
  variants (the review of #493, §3), each through one star `k` of `f`, with input payload `π` and
  output payload `t`:
  - `Diag_B ∘ f` (`DiagOutNF`, `diagOut_execution_nf`): the rays `+(0)(πγ)`, `−(3)(pair(tγ, tγ))`
    and the star's pads renamed, `γ` a renaming of the star's variables;
  - `f ∘ π_j`, the projection class (`ProjStarNF`, `projCut_execution_nf`): an arrow star with the
    guard `projPair j (πθ) y` and the output `tθ`, the hub's variable `y` kept apart from the
    renamed ones;
  - `f × f`, the joint unifier (`JointStarNF`, `prodTwice_nf`): through every ordered pair of stars
    `k`, `l`, two rays, `+(5)(pair(πθ₀, π'θ₁))` and `−(3)(pair(tθ₀, t'θ₁))`, the two scopes renamed
    apart; the pads are dropped;
  - `(f × f) ∘ Diag_A`, the `Diag_A` class (`DiagInNF`, `diagIn_execution_nf`): only the diagonal
    pairs `k = l` survive, with the rays `+(0)(πσ)` and `−(3)(pair(tσ, tσ'))`, where the two
    factors' solutions agree on the guard (`πσ = πσ'`) and keep every other variable's images apart.
  Each comes from a renaming argument with a shifted solution and principality, as
  `copyCut_fresh_apart` does for `⅋`: the identity or `z ↦ z + 1` on the star, the hub's variable
  at `0`; `z ↦ 2z` and `z ↦ 2z + 1` for the two scopes; and, on the diagonal, both scopes back to
  `z` on the guard's variables, to `z` and `z + 1` elsewhere. Each normal form names its star
  (`DiagOutNF.key_unique`, `JointStarNF.key_unique`, `DiagInNF.key_unique`), since the guards of
  distinct stars do not unify, and keys the execution one-to-one onto the stars of `f`.
- *The occurrence correspondences*, as interfaces under arbitrary witnesses (the reviews of #499,
  4(b), and #507, 4(c)): every `f × f`'s occurrences correspond one to one to the ordered pairs of
  stars of `f` (`prodTwice_bijection`), each occurrence to the pair whose joint normal form its star
  has: every pair is covered (`prodTwice_nf`), and one pair names one occurrence, the diagonal
  pairs and the others alike (`jointStarNF_occurrence_unique`, by `f × f`'s split disjointness;
  `jointStarNF_eq_of_splits` is its diagonal case). Every execution of `Diag_B ∘ f`, and every
  execution of `(f × f) ∘ Diag_A` for every `f × f`, corresponds one to one to the stars of `f`
  (`diagOut_bijection`, `diagIn_bijection`): the diagonal cut keeps, of the pairs, exactly the one
  that pairs each star with itself. The two final executions correspond through them
  (`prodExecutions_bijection`).
- *R1's `×` pair, per pair*: every execution `E₁` of `Diag_B ∘ f`, every `f × f` and every
  execution `E₂` of `(f × f) ∘ Diag_A` are `~ps` iff `f` is pad-free and literally determinate
  (`prodPair_plainSiteEquivalent_iff`), and `~E` iff it is literally determinate
  (`prodPair_erasedEquivalent_iff`); no `HMGU` is needed, the executions being given. With `HMGU`,
  the quantified forms (`copy_law_prod_literal`, `copy_law_prod_erased`), at executions that exist
  (`copyLawProduct_executions`); over the generated sorts, the target `copyLawLiteralErased`, with
  its `⅋` pair (`copyLawLiteralErased_holds`).
- *Necessity* (`prodStars_of_starRel`): a relation of two stars, once transformed (`~ps` itself, or
  after erasure), matches their keys, and carries `pair(tγ, tγ)` to `pair(tσ, tσ')`, so a fresh
  output variable would have one image in both factors, which the `Diag_A` normal form keeps apart,
  at every sort, a singleton one included. *The pads count `p` against `0`*
  (`prodStars_padFree_of_starRel`): `~ps` carries a plain ray to a plain ray, and `E₂` has none.
- *Sufficiency*: through one determinate star, the stars are variants, on the nose without pads
  (`prodStars_variant`) and once erased with them (`prodStars_variant_erased`), one permutation
  matching their payloads (`prodStars_payloads`); the stars of `f` key both executions one-to-one
  (`prodExecutions_bijection`).
- *The class ray forms*: every execution of `(f × f) ∘ Diag_A` is pad-free (`diagIn_padFree`), and
  an execution of `Diag_B ∘ f` is pad-free only if `f` is (`padFree_of_diagOut`).

**Source contract.** VDT's final report §2, l. 291 ("R1, D2(e). For f ≠ ∅, each pair is ~ps iff f
is pad-free and no output has a fresh variable. Each pair is ~E iff no output has a fresh
variable."), l. 201 ("Diag∘f keeps the pad, while DT's f×f drops it (or doubles it, if pads are
kept)") and ll. 198–205; DT's final report §0, l. 58 ("Diag_B∘f and (f×f)∘Diag_A are analogous,
with outputs pair(t_k, t_k) and pair(t_k, t̃_k)"), §1.8 (e), ll. 292–294, and l. 273; TFb's final
report l. 168 (R7) and l. 314 ("(f×f)∘Diag ~ps Diag∘f: 80/80"). The review of #493, §3: "Recommend
proving the stronger per-key syntactic normal forms under arbitrary admitted principal solutions
(up to variant), including exactly the surviving pad positions and no frozen boundary rays"; "in
the pre-copy cut only guard-variable images are shared. Prove arbitrary MGUs preserve precisely
these sharing patterns"; "A variable permutation cannot identify the two fresh images that the
pre-copy side separates. This applies equally at a singleton sort"; "in the chosen product form p
versus zero"; "For erasure, use the exact signed-ray presentation with shared variables";
"#492's f° ... must not be substituted for f in a literal-law argument"; and "Keep the distinction
when recording results". The review of #499, 4(b): "Expose the actual composed occurrence-key
correspondence F↔Occ(f)×Occ(f) and final diagonal execution↔Occ(f), under arbitrary witnesses";
and of #507, 4(c): "expose the full F.Occurrence ↔ Occ(f)×Occ(f) bijection (same-pair occurrence
uniqueness, not just key uniqueness), and final E↔Occ(f) bijections as reusable interfaces".

**What is not claimed.** The `×` form beyond R_c shape (DT's `P` has no `P × P`,
`CaseTyped.LiteralCalibration`); the other reading of the joint refinement's pads, which keeps
them (VDT's "or doubles it"), under which the `~ps` half fails too but is not proved here; the
universal property of products. `f°` (`CaseTyped.FreshNormalisation`) enters no argument here.

**Choices made here.**
- *The stronger, per-pair form is the primary statement*, as for the `⅋` pair: the iff for every
  pair of executions and every `f × f`, from which the quantified iff follows at executions that
  exist (the review of #493, §3, "Keep the distinction").
- *The normal forms are properties of stars, closed under variants* (`DiagOutNF.of_variant`,
  `ProjStarNF.of_variant`, `DiagInNF.of_variant`), so they hold of every star of every execution,
  not only of the representatives' output stars; the executions then correspond through the stars
  of `f` they name, not through diagrams.
- *Renamings are recorded by left inverses*: a substitution `μ` sending each renamed variable back
  to a tagged one (`z`, `z + 1`, `2z`, `2z + 1`), which survives composition with further
  principal solutions and variants (`subst_inv_rename`).
- *The `×` pair's quantifiers are `copyLawProduct`'s*: every execution and every `f × f`, with
  existence from `copyLawProduct_executions`.
- *The correspondences are bijections of occurrence types* (`IndexBijection`), characterised by
  the normal forms: an occurrence goes to a star, or a pair of stars, of `f` exactly when its star
  has that one's normal form. So they are unique, and existing statements that use them are
  derived from them, unchanged (`jointStarNF_eq_of_splits`, `prodExecutions_bijection`).
- *A split from `CaseTyped.LiteralCopyLaw`*: the `×` pair needs the hub chains of
  `CaseTyped.ProductExecutions`, which `CaseTyped.LiteralCopyLaw` does not import; this module
  imports both, and closes the target.

**Choice.** The output stars' rays (through Gate 0's `outputStar` and the hub chains' sorted
contexts), the execution normal forms and their keys, the variants of erased stars (R00's
`starKeep`), the correspondence (`Classical.choose`), the laws, the class ray forms and the target
use `Classical.choice`: `HubChain.Line.outputStar_rays`, `HubChain.Line.exists_outputStar_free₀`,
`HubChain.Line.exists_outputStar_freeHub`, `diagOut_outputStar_nf`, `diagOut_execution_nf`,
`proj_outputStar_nf`, `projCut_execution_nf`, `prodTwice_nf`, `diagIn_outputStar_nf`,
`diagIn_execution_nf`, the correspondences (`diagOut_bijection`, `prodTwice_bijection`,
`diagIn_bijection`, `prodExecutions_bijection`), `prodStars_variant`, `prodStars_variant_erased`,
`prodPair_plainSiteEquivalent_iff`, `prodPair_erasedEquivalent_iff`, `copy_law_prod_literal`,
`copy_law_prod_erased`, `diagIn_padFree`, `padFree_of_diagOut` and `copyLawLiteralErased_holds`.
The others use none: `variant_ray_eq`, `rename_perm_inj`, `rename_pairTerm`, `subst_inv_rename`,
`IsArrowStar.of_variant`, `plainTerm_of_sameRayUpToSite`, the three normal forms and their
`of_variant` and `key_unique` lemmas, `rename_projPair`, `projGuards_meet`, `jointStar_nf`,
`JointStarNF.guard_meet`, `jointStarNF_occurrence_unique`, `jointStarNF_eq_of_splits`,
`prodStars_of_starRel`, `prodStars_padFree_of_starRel` and `prodStars_payloads`.

**Ledger** (plan §4). Scope: base. Generated here: `prodPair_plainSiteEquivalent_iff` and
`prodPair_erasedEquivalent_iff` (G1.D4, given S0.*, S1.syntax and S1.wire), `copy_law_prod_literal`,
`copy_law_prod_erased` and `copyLawLiteralErased_holds` (G1.D4, given S0.*, S1.syntax, S1.wire and
L.hMGU). Support rows (S0.exec, S0.H3c, S0.pres, S0.interface, S1.syntax, L.encoding), proved; the
`HubChain.Line` lemmas share `HubChain.Line`'s row. Supplied here: nothing.

**Imports.** `CaseTyped.ProductExecutions`, for the hub chains of the four cuts and their sorted
contexts (`projChain`, `diagOutChain`, `diagInChain`, `prodTwice_execution`,
`copyLawProduct_executions`), and through it `CaseTyped.HubChains` (`HubChain.Line`,
`HubChain.execution_keys`); `CaseTyped.LiteralCopyLaw`, for R1's `⅋` pair
(`copyLawLiteralErased_par`) and the star relations' lemmas (`key_eq_of_starRel`,
`starRel_siteRays`, `variant_of_starShape_sites`, `exists_perm_of_renamings`,
`exists_bijection_of_keys`, `determinate_iff_outputs`), and through it `CaseTyped.CopyLaw`
(`plainTerm_subst_of_inv`, `exists_var_of_subst_eq_var`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Renamings, variants and arrow stars -/

/-- **A ray of a star, read back from a variant** (support; ledger S0.pres): the variant's ray,
renamed back by the inverse permutation. -/
theorem variant_ray_eq {s s' : RawStar signature} {π : IndexBijection (Fin s.1) (Fin s'.1)}
    {ν : VariablePermutation} (hν : ∀ i, Term.rename ν.forward (s.2 i) = s'.2 (π.forward i))
    (i : Fin s.1) : s.2 i = Term.rename ν.backward (s'.2 (π.forward i)) := by
  rw [← hν, Term.rename_comp, show ν.backward ∘ ν.forward = id from funext ν.leftInv,
    Term.rename_id]

/-- **Renaming by a permutation is injective** (support; ledger S0.pres). -/
theorem rename_perm_inj (ν : VariablePermutation) {t t' : Term signature}
    (h : Term.rename ν.forward t = Term.rename ν.forward t') : t = t' := by
  have h' := congrArg (Term.rename ν.backward) h
  rwa [Term.rename_comp, Term.rename_comp, show ν.backward ∘ ν.forward = id from funext ν.leftInv,
    Term.rename_id, Term.rename_id] at h'

/-- **Renaming a pair renames its components** (support; ledger L.encoding). -/
theorem rename_pairTerm (ρ : Nat → Nat) (u v : Term signature) :
    Term.rename ρ (pairTerm u v) = pairTerm (Term.rename ρ u) (Term.rename ρ v) := by
  rw [Term.rename_eq_subst, subst_pairTerm, ← Term.rename_eq_subst, ← Term.rename_eq_subst]

/-- **A renamed substitution keeps a left inverse** (support; ledger S0.pres): if `μ` sends each
`θ z` to `ζ z`, then `μ`, read through the inverse permutation, sends each renamed `θ z` to
`ζ z`. -/
theorem subst_inv_rename (ν : VariablePermutation) {θ μ ζ : Nat → Term signature}
    (h : ∀ z, Term.subst μ (θ z) = ζ z) (z : Nat) :
    Term.subst (fun w => μ (ν.backward w)) (Term.rename ν.forward (θ z)) = ζ z := by
  rw [Term.subst_rename]
  simp only [ν.leftInv]
  exact h z

/-- **A variant of an arrow star is an arrow star, its payloads renamed** (support; ledger
S1.syntax): the rays are carried back by the inverse permutation. -/
theorem IsArrowStar.of_variant {i o : StableSite} {s s' : RawStar signature}
    {π t : Term signature} (h : IsArrowStar i o s' π t) (hv : s.Variant s') :
    ∃ ν : VariablePermutation,
      IsArrowStar i o s (Term.rename ν.forward π) (Term.rename ν.forward t) := by
  obtain ⟨e, ρ, hρ⟩ := hv
  obtain ⟨p, q, hp, hq, hpl⟩ := h
  have back := variant_ray_eq hρ
  refine ⟨ρ.symm, e.backward p, e.backward q, ?_, ?_, fun j hjp hjq => ?_⟩
  · rw [back, e.rightInv, hp, LocalisedStellar.rename_siteRay]
    rfl
  · rw [back, e.rightInv, hq, LocalisedStellar.rename_siteRay]
    rfl
  · rw [back, LocalisedStellar.plainTerm_rename_iff]
    exact hpl _ (fun h => hjp (by rw [← h, e.leftInv])) (fun h => hjq (by rw [← h, e.leftInv]))

/-- **A ray one up to the site of a plain ray with a plain ray is plain** (support; ledger
S0.interface). -/
theorem plainTerm_of_sameRayUpToSite {x y : Term signature}
    (h : LocalisedStellar.SameRayUpToSite x y) (hx : PlainTerm x) : PlainTerm y := by
  rcases h with rfl | ⟨ℓ, ℓ', u, hu, -, rfl⟩
  · exact hx
  · exact LocalisedStellar.plainTerm_unaryApp hu

/-! ## The output star of a hub chain's line, ray by ray -/

namespace HubChain.Line

variable {U : RawConstellation signature} {H : HubChain U} {δ : LinkDiagram U DualD}
  (l : H.Line δ)

/-- **The rays of an output star of a sorted line, unfrozen** (support; ledger S0.exec): each is
the image of a free ray of the first star, under the principal solution at the first vertex, a
pad's image plain, or the image of a free ray of the hub, under the solution at the hub. -/
theorem outputStar_rays {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (j : Fin (δ.outputStar u Lcut).1) :
    (∃ p x, H.Free₀ (δ.map.vertex l.v₀) p x ∧
      (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x ∧
      (PlainTerm x → PlainTerm (Term.subst (δ.solutionAt u l.v₀) x))) ∨
    (∃ p x, H.FreeHub p x ∧ (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x) := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨hty, h | h⟩ := l.outputStar_ray SC hsat u hΓv hσs hσn j
  · obtain ⟨p, x, hx, -, -, he, hs⟩ := h
    refine .inl ⟨p, x, hx, he, fun hpl => ?_⟩
    rw [he] at hty
    rcases hty with ⟨c, ℓ, w, hw, -⟩ | hpad
    · obtain ⟨t, rfl, -⟩ := hs c ℓ w hw
      exact absurd hpl LocalisedStellar.siteRay_not_plain
    · exact hpad.1
  · obtain ⟨p, x, hx, -, -, he, -⟩ := h
    exact .inr ⟨p, x, hx, he⟩

/-- **A free ray of the first star has its image in the output star** (support; ledger S0.exec). -/
theorem exists_outputStar_free₀ {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation) {p : Nat}
    {x : Term signature} (h : H.Free₀ (δ.map.vertex l.v₀) p x) :
    ∃ j, (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨j, hj, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn h
  exact ⟨j, hj⟩

/-- **A free ray of the hub has its image in the output star** (support; ledger S0.exec). -/
theorem exists_outputStar_freeHub {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation) {p : Nat}
    {x : Term signature} (h : H.FreeHub p x) :
    ∃ j, (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨j, hj, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn h
  exact ⟨j, hj⟩

end HubChain.Line

/-! ## `Diag_B ∘ f`: the per-key normal form of every execution -/

/-- **The per-key normal form of a star of `Diag_B ∘ f`** (support; ledger S0.exec; DT report
l. 58: "Diag_B∘f … with outputs pair(t_k, t_k)"; the review of #493, §3, "per-key syntactic normal
forms ... including exactly the surviving pad positions and no frozen boundary rays"): through the
star `k` of `f`, with input payload `π` and output payload `t`, under a renaming `γ` of its
variables (a left inverse `μ`), the star has the shape with the input `(0, [])` and the output
`(3, [])`, its rays are `+(0)(πγ)`, `−(3)(pair(tγ, tγ))` and the images of the star's pads, plain,
and each of these occurs. -/
def DiagOutNF (f : RawConstellation signature) (k : Nat) (e : RawStar signature) : Prop :=
  ∃ (π t : Term signature) (γ μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    (∀ y, Term.subst μ (γ y) = .var y) ∧ StarShape (rootSite 0) [rootSite 3] e ∧
    (∀ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst γ π) ∨
      e.2 j = LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (Term.subst γ t) (Term.subst γ t)) ∨
      (PlainTerm (e.2 j) ∧ ∃ p r, f.rayRef k p = some r ∧ PlainTerm r)) ∧
    (∃ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst γ π)) ∧
    (∃ j, e.2 j = LocalisedStellar.siteRay false (rootSite 3)
      (pairTerm (Term.subst γ t) (Term.subst γ t))) ∧
    ∀ p r, f.rayRef k p = some r → PlainTerm r → ∃ j, e.2 j = Term.subst γ r

/-- **The normal form passes to variants** (support; ledger S0.exec): the renaming and its left
inverse are carried through the variant's permutation. -/
theorem DiagOutNF.of_variant {f : RawConstellation signature} {k : Nat}
    {e e' : RawStar signature} (h : DiagOutNF f k e') (hv : e.Variant e') : DiagOutNF f k e := by
  obtain ⟨π, t, γ, μ, hp, hq, hμ, hsh, hcases, hin, hout, hpads⟩ := h
  obtain ⟨e₀, ν, hν⟩ := hv
  have back := variant_ray_eq hν
  refine ⟨π, t, fun y => Term.rename ν.backward (γ y), fun w => μ (ν.forward w), hp, hq,
    fun y => ?_, hsh.variant (RawStar.Variant.symm ⟨e₀, ν, hν⟩), fun j => ?_, ?_, ?_,
    fun p r hr hpl => ?_⟩
  · exact subst_inv_rename ν.symm hμ y
  · rw [back]
    rcases hcases (e₀.forward j) with h | h | ⟨hpl, hr⟩
    · rw [h, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
      exact .inl rfl
    · rw [h, LocalisedStellar.rename_siteRay, rename_pairTerm, SourceDualDescent.rename_subst]
      exact .inr (.inl rfl)
    · exact .inr (.inr ⟨(LocalisedStellar.plainTerm_rename_iff _ _).mpr hpl, hr⟩)
  · obtain ⟨j, hj⟩ := hin
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
  · obtain ⟨j, hj⟩ := hout
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, LocalisedStellar.rename_siteRay, rename_pairTerm,
      SourceDualDescent.rename_subst]
  · obtain ⟨j, hj⟩ := hpads p r hr hpl
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, SourceDualDescent.rename_subst]

section DiagOut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The normal form names its star** (support; ledger S0.H3c): two normal forms of one star go
through one star of `f`, since its input ray instantiates both guards, and the guards of distinct
stars do not unify (`arrow_guards_apart`). -/
theorem DiagOutNF.key_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} {e : RawStar signature} (h : DiagOutNF f k e) (h' : DiagOutNF f k' e) :
    k = k' := by
  obtain ⟨π, t, γ, μ, ⟨p, hp⟩, -, -, -, -, ⟨j, hj⟩, -, -⟩ := h
  obtain ⟨π', t', γ', μ', ⟨p', hp'⟩, -, -, -, hcases', -, -, -⟩ := h'
  refine Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp hp' ⟨γ, γ', ?_⟩
  rcases hcases' j with h | h | ⟨hpl, -⟩
  · rw [hj] at h
    exact (LocalisedStellar.siteRay_inj h).2.2
  · rw [hj] at h
    exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
  · exact absurd hpl (by rw [hj]; exact LocalisedStellar.siteRay_not_plain)

/-- **A class of `Diag_B ∘ f` has the normal form of its star of `f`** (support; ledger S0.exec;
the review of #493, §3), under every principal solution: the identity on the star of `f`, with the
wire and the diagonal taking its output payload, solves the line, so the principal solution renames
the star's variables (a left inverse); the free rays are the star's input and pads, renamed, and
the diagonal's `−(3)(pair(x, x))`, whose `x` the line sends to the output payload. Nothing is
frozen. -/
theorem diagOut_outputStar_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (diagOutCut b f) DualD} (hsat : δ.Saturated)
    (l : (diagOutChain hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 4 * k) :
    DiagOutNF f k (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) := by
  obtain ⟨k', hk', hfk⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  obtain rfl : k' = k := by omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hout : ∀ {p : Nat} {t : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay false (rootSite 1) t) → t = t₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hq₀))).2.2
  have hin : ∀ {p : Nat} {π : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  -- the line's solution carries the output payload to the diagonal
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hhub : δ.solutionAt u l.v₂ 0 = Term.subst (δ.solutionAt u l.v₀) t₀ :=
    ((hsol.1 q₀ t₀ (by rw [hk]; exact downChain_rPort_arrow.mpr hq₀)).trans
      (hsol.2 0 X (downChain_lPort_hub.mpr ⟨rfl, rfl⟩))).symm
  -- the principal solution renames the star of `f`
  have h02 := l.v₀_ne_v₂
  have h01 := l.v₀_ne_v₁
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then Term.var else fun _ => t₀
  have hξ₀ : ξ l.v₀ = Term.var := ite_eq_left rfl
  have hξ₁ : ξ l.v₁ = fun _ => t₀ := ite_eq_right fun h => h01 h.symm
  have hξ₂ : ξ l.v₂ = fun _ => t₀ := ite_eq_right fun h => h02 h.symm
  have hsolξ : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · rw [hk] at hR
      rw [hout (downChain_rPort_arrow.mp hR), hξ₀, hξ₁, Term.subst_var]
      rfl
    · obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
      rw [hξ₁, hξ₂]
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsolξ
  have hμ₀ : ∀ y, Term.subst μ (δ.solutionAt u l.v₀ y) = .var y := fun y => by
    rw [← hμ, hξ₀]
  refine ⟨π₀, t₀, δ.solutionAt u l.v₀, μ, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, hμ₀,
    diagOut_starShape O K hinh hA hB hf hne hsat l u, fun j => ?_, ?_, ?_, fun p r hr hpl => ?_⟩
  · rcases l.outputStar_rays (diagOutSorted hinh hA hB hf hne) O K hinh hsat u j with
      ⟨p, x, hx, he, hpl⟩ | ⟨p, x, hx, he⟩
    · rw [hk] at hx
      obtain ⟨hx, hnot⟩ := downChain_free₀.mp hx
      rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
      · rw [he, LocalisedStellar.subst_siteRay, hin hx]
        exact .inl rfl
      · exact absurd rfl (hnot t)
      · exact .inr (.inr ⟨he ▸ hpl hp, p, x, hx, hp⟩)
    · obtain ⟨-, rfl⟩ := downChain_freeHub.mp hx
      rw [he, LocalisedStellar.subst_siteRay, subst_pairTerm]
      refine .inr (.inl ?_)
      show LocalisedStellar.siteRay false (rootSite 3)
          (pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 0)) = _
      rw [hhub]
  · obtain ⟨j, hj⟩ := l.exists_outputStar_free₀ (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (p := p₀)
      (x := LocalisedStellar.siteRay true (rootSite 0) π₀)
      (by rw [hk]; exact downChain_free₀.mpr ⟨hp₀, fun t he =>
        absurd (LocalisedStellar.siteRay_inj he).1 (by decide)⟩)
    exact ⟨j, by rw [hj, LocalisedStellar.subst_siteRay]⟩
  · obtain ⟨j, hj⟩ := l.exists_outputStar_freeHub (diagOutSorted hinh hA hB hf hne) O K hinh hsat
      u (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (downChain_freeHub.mpr ⟨rfl, rfl⟩)
    refine ⟨j, ?_⟩
    rw [hj, LocalisedStellar.subst_siteRay, subst_pairTerm]
    show LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 0)) = _
    rw [hhub]
  · obtain ⟨j, hj⟩ := l.exists_outputStar_free₀ (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (p := p) (x := r)
      (by rw [hk]; exact downChain_free₀.mpr ⟨hr, fun t he =>
        LocalisedStellar.siteRay_not_plain (he ▸ hpl)⟩)
    exact ⟨j, hj⟩

/-- **Every execution of `Diag_B ∘ f` has the per-key normal form** (support; ledger S0.exec; the
review of #493, §3): for every representative and every principal solution that `IsExecution`
admits, each star has the normal form of one star of `f`; two stars with the normal form of one
star of `f` are one; and every star of `f` has a star of the execution in its normal form. -/
theorem diagOut_execution_nf (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E) :
    (∀ o, ∃ k, DiagOutNF f k (E.starAt o)) ∧
      (∀ o o' k, DiagOutNF f k (E.starAt o) → DiagOutNF f k (E.starAt o') → o = o') ∧
      ∀ k, Occurs f k → ∃ o, DiagOutNF f k (E.starAt o) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k', k = 4 * k' ∧ DiagOutNF f k' s
  obtain ⟨key, hinj, hP, hon⟩ := (diagOutChain hA hf hne).execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨k', hk, -⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      exact ⟨k', hk, diagOut_outputStar_nf O K hinh hA hB hf hne hδ.2 l u hk⟩)
    (fun k s s' hv ⟨k', hk, h⟩ => ⟨k', hk, h.of_variant hv⟩)
  refine ⟨fun o => ?_, fun o o' k h h' => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, k', -, h⟩ := hP o
    exact ⟨k', h⟩
  · obtain ⟨-, -, k₁, h₁, hn₁⟩ := hP o
    obtain ⟨-, -, k₂, h₂, hn₂⟩ := hP o'
    obtain rfl := hn₁.key_unique hA hf h
    obtain rfl := hn₂.key_unique hA hf h'
    exact hinj o o' (h₁.trans h₂.symm)
  · obtain ⟨o, ho⟩ := hon (4 * k) (downCut_isSome_arrow hk) (downSlot_arrow (by omega))
      (diagOut_chainSolves hA hf hne hk)
    obtain ⟨-, -, k', hk', h⟩ := hP o
    rw [ho] at hk'
    obtain rfl : k = k' := by omega
    exact ⟨o, h⟩

/-- **The stars of `f` key every execution of `Diag_B ∘ f` one to one** (support; ledger S0.exec;
the review of #499, 4(b): "final diagonal execution↔Occ(f), under arbitrary witnesses"; the review
of #507, 4(c): "final E↔Occ(f) bijections as reusable interfaces"): for every representative and
every principal solution that `IsExecution` admits, a bijection of the execution's occurrences with
`f`'s, which sends an occurrence to the star of `f` whose normal form its star has
(`diagOut_execution_nf`, `DiagOutNF.key_unique`). -/
theorem diagOut_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E) :
    ∃ e : IndexBijection E.Occurrence f.Occurrence,
      ∀ o (k : f.Occurrence), e.forward o = k ↔ DiagOutNF f k.val (E.starAt o) := by
  obtain ⟨n₁, n₂, n₃⟩ := diagOut_execution_nf O K hinh hA hB hf hne hE
  obtain ⟨e, he⟩ := exists_bijection_of_keys (X := E) (Y := f)
    (K₁ := fun o k => DiagOutNF f k (E.starAt o)) (K₂ := fun o k => o.val = k) n₁
    (fun o => ⟨o.val, rfl⟩) (fun _ _ _ h h' => h.key_unique hA hf h')
    (fun _ _ _ h h' => h.symm.trans h') n₂ (fun _ _ _ h h' => Subtype.ext (h.trans h'.symm))
    (fun _ k h => by
      obtain ⟨_, _, _, _, ⟨p, hp⟩, -⟩ := h
      exact ⟨⟨k, RawConstellation.isSome_of_rayRef hp⟩, rfl⟩)
    (fun o k h => by
      subst h
      exact n₃ o.val o.property)
  refine ⟨e, fun o k => ⟨fun h => ?_, fun h => Subtype.ext (he o k.val h)⟩⟩
  obtain ⟨k', hk'⟩ := n₁ o
  have e₁ : k.val = k' := by rw [← h]; exact he o k' hk'
  rw [e₁]
  exact hk'

end DiagOut

/-! ## `f ∘ π_j`: the per-key normal form of every execution (the projection class) -/

/-- **Renaming the pair a projection reads renames its components** (support; ledger S1.syntax). -/
theorem rename_projPair (ρ : Nat → Nat) (j : Bool) (c d : Term signature) :
    Term.rename ρ (projPair j c d) = projPair j (Term.rename ρ c) (Term.rename ρ d) := by
  cases j <;> exact rename_pairTerm ρ _ _

/-- **The per-key normal form of a star of `f ∘ π_j`** (support; ledger S0.exec; the review of
#493, §3: "the projection class (the hub's variable kept apart)"): through the star `k` of `f`, with
input payload `π` and output payload `t`, under a renaming `θ` of its variables, the star is an
arrow star from `(5, [])` to `(1, [])` with the guard `projPair j (πθ) y` and the output `tθ`, the
projected-away factor a variable `y` kept apart from the renamed ones: one substitution `μ` sends
each `θ z` to `z + 1` and `y` to `0`. -/
def ProjStarNF (f : RawConstellation signature) (j : Bool) (k : Nat) (s : RawStar signature) :
    Prop :=
  ∃ (π t : Term signature) (θ : Nat → Term signature) (y : Nat) (μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    IsArrowStar (rootSite 5) (rootSite 1) s (projPair j (Term.subst θ π) (.var y))
      (Term.subst θ t) ∧
    (∀ z, Term.subst μ (θ z) = .var (z + 1)) ∧ μ y = .var 0

/-- **The projection's normal form passes to variants** (support; ledger S0.exec). -/
theorem ProjStarNF.of_variant {f : RawConstellation signature} {j : Bool} {k : Nat}
    {s s' : RawStar signature} (h : ProjStarNF f j k s') (hv : s.Variant s') :
    ProjStarNF f j k s := by
  obtain ⟨π, t, θ, y, μ, hp, hq, ha, hμ, hy⟩ := h
  obtain ⟨ν, ha'⟩ := ha.of_variant hv
  refine ⟨π, t, fun z => Term.rename ν.forward (θ z), ν.forward y, fun w => μ (ν.backward w), hp,
    hq, ?_, fun z => subst_inv_rename ν hμ z, ?_⟩
  · rw [rename_projPair, SourceDualDescent.rename_subst, SourceDualDescent.rename_subst] at ha'
    exact ha'
  · show μ (ν.backward (ν.forward y)) = _
    rw [ν.leftInv, hy]

section Projections

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **A class of `f ∘ π_j` has the projection's normal form of its star of `f`** (support; ledger
S0.exec; the review of #493, §3), under every principal solution: the star renamed by
`z ↦ z + 1`, the wire and the hub's consumed factor taking its guard, and the hub's other factor
`0`, solve the line, so the principal solution renames the star's variables and sends the hub's
free factor to a variable apart from them (a left inverse). The free rays are the hub's
`+(5)(pair(x, y))` and the star's output and pads, renamed. -/
theorem proj_outputStar_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (projCut a j f) DualD} (hsat : δ.Saturated)
    (l : (projChain j hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 2 * k + 1) :
    ProjStarNF f j k (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) := by
  obtain ⟨k', hk', hfk⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  obtain rfl : k' = k := by omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hin : ∀ {p : Nat} {π : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  have hsh := proj_starShape O K hinh j hA hB hf hne hsat l u
  -- the line carries the guard to the hub's consumed factor
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hhub : δ.solutionAt u l.v₂ j.toNat = Term.subst (δ.solutionAt u l.v₀) π₀ :=
    ((hsol.1 p₀ π₀ (by rw [hk]; exact upChain_rPort_arrow.mpr hp₀)).trans
      (hsol.2 1 (.var j.toNat) (upChain_lPort_hub.mpr ⟨rfl, rfl⟩))).symm
  -- principality: the star renamed by `z ↦ z + 1`, the free factor at `0`
  let sh : Nat → Term signature := fun z => .var (z + 1)
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then sh else if w = l.v₂ then
      (fun z => if z = j.toNat then Term.subst sh π₀ else .var 0) else fun _ => Term.subst sh π₀
  have hξ₀ : ξ l.v₀ = sh := ite_eq_left rfl
  have hξ₂ : ξ l.v₂ = fun z => if z = j.toNat then Term.subst sh π₀ else .var 0 := by
    show (if l.v₂ = l.v₀ then _ else if l.v₂ = l.v₂ then _ else _) = _
    rw [ite_eq_right l.v₀_ne_v₂.symm, ite_eq_left rfl]
  have hξ₁ : ξ l.v₁ = fun _ => Term.subst sh π₀ := by
    show (if l.v₁ = l.v₀ then _ else if l.v₁ = l.v₂ then _ else _) = _
    rw [ite_eq_right l.v₀_ne_v₁.symm, ite_eq_right l.v₁_ne_v₂]
  have hsolξ : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · rw [hk] at hR
      rw [hin (upChain_rPort_arrow.mp hR), hξ₀, hξ₁]
      rfl
    · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      rw [hξ₁, hξ₂]
      show Term.subst sh π₀ = if j.toNat = j.toNat then Term.subst sh π₀ else .var 0
      rw [ite_eq_left rfl]
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsolξ
  have hμ₀ : ∀ z, Term.subst μ (δ.solutionAt u l.v₀ z) = .var (z + 1) := fun z => by
    rw [← hμ, hξ₀]
  have hμ₂ : Term.subst μ (δ.solutionAt u l.v₂ (!j).toNat) = .var 0 := by
    rw [← hμ, hξ₂]
    show (if (!j).toNat = j.toNat then Term.subst sh π₀ else .var 0) = .var 0
    rw [ite_eq_right (by cases j <;> decide)]
  obtain ⟨y, hy, hμy⟩ := exists_var_of_subst_eq_var hμ₂
  have hpair : pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 1) =
      projPair j (Term.subst (δ.solutionAt u l.v₀) π₀) (.var y) := by
    cases j
    · show pairTerm (δ.solutionAt u l.v₂ (false.toNat)) (δ.solutionAt u l.v₂ ((!false).toNat)) =
        pairTerm _ _
      rw [hhub, hy]
    · show pairTerm (δ.solutionAt u l.v₂ ((!true).toNat)) (δ.solutionAt u l.v₂ (true.toNat)) =
        pairTerm _ _
      rw [hhub, hy]
  -- the arrow star: the hub's guard, the star's output, and plain rays besides
  let Lc := cutSites (.negAtom a) (6, []) (0, [])
  obtain ⟨jp, hjp⟩ := l.exists_outputStar_freeHub (projSorted hinh j hA hB hf hne) O K hinh hsat u
    (Lcut := Lc) (upChain_freeHub.mpr ⟨rfl, rfl⟩)
  rw [LocalisedStellar.subst_siteRay, subst_pairTerm] at hjp
  obtain ⟨jq, hjq⟩ := l.exists_outputStar_free₀ (projSorted hinh j hA hB hf hne) O K hinh hsat u
    (Lcut := Lc) (p := q₀) (x := LocalisedStellar.siteRay false (rootSite 1) t₀)
    (by rw [hk]; exact upChain_free₀.mpr ⟨hq₀, fun π he =>
      absurd (LocalisedStellar.siteRay_inj he).1 (by decide)⟩)
  rw [LocalisedStellar.subst_siteRay] at hjq
  refine ⟨π₀, t₀, δ.solutionAt u l.v₀, y, μ, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, ⟨jp, jq, ?_, hjq, ?_⟩, hμ₀, hμy⟩
  · rw [hjp]
    exact congrArg _ hpair
  · intro i hip hiq
    rcases l.outputStar_rays (projSorted hinh j hA hB hf hne) O K hinh hsat u i with
      ⟨p, x, hx, he, hpl⟩ | ⟨p, x, hx, he⟩
    · rw [hk] at hx
      obtain ⟨hx, hnot⟩ := upChain_free₀.mp hx
      rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
      · exact absurd rfl (hnot π)
      · rw [LocalisedStellar.subst_siteRay] at he
        exact absurd (hsh.uniq he hjq) hiq
      · rw [he]
        exact hpl hp
    · obtain ⟨-, rfl⟩ := upChain_freeHub.mp hx
      rw [LocalisedStellar.subst_siteRay, subst_pairTerm] at he
      exact absurd (hsh.uniq he hjp) hip

/-- **Every execution of `f ∘ π_j` has the projection's per-key normal form** (support; ledger
S0.exec; the review of #493, §3), for every representative and principal solution that
`IsExecution` admits: each star has the normal form of a star of `f`, and every star of `f` has a
star of the execution in its normal form. -/
theorem projCut_execution_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    (∀ o, ∃ k, ProjStarNF f j k (G.starAt o)) ∧
      ∀ k, Occurs f k → ∃ o, ProjStarNF f j k (G.starAt o) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k', k = 2 * k' + 1 ∧ ProjStarNF f j k' s
  obtain ⟨key, -, hP, hon⟩ := (projChain j hA hf hne).execution_keys hG P
    (fun δ l u hδ => by
      obtain ⟨k', hk, -⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      exact ⟨k', hk, proj_outputStar_nf O K hinh j hA hB hf hne hδ.2 l u hk⟩)
    (fun k s s' hv ⟨k', hk, h⟩ => ⟨k', hk, h.of_variant hv⟩)
  refine ⟨fun o => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, k', -, h⟩ := hP o
    exact ⟨k', h⟩
  · obtain ⟨o, ho⟩ := hon (2 * k + 1) (upCut_isSome_arrow hk) (upSlot_arrow (by omega))
      (proj_chainSolves j hA hf hne hk)
    obtain ⟨-, -, k', hk', h⟩ := hP o
    rw [ho] at hk'
    obtain rfl : k = k' := by omega
    exact ⟨o, h⟩

end Projections

/-! ## `f × f`: the per-key normal form of every joint refinement (the joint unifier) -/

/-- **The guards of the two projections' stars meet, their scopes kept apart** (support; ledger
S1.syntax): from the projections' normal forms, `z ↦ 2z` on the first star's renamed variables and
`z ↦ 2z + 1` on the second's make `pair(πθ₁, y₁)` and `pair(y₂, π'θ₂)` one term, the free factors
taking the other guard. -/
theorem projGuards_meet {π π' : Term signature} {θ₁ θ₂ μ₁ μ₂ : Nat → Term signature}
    {y₁ y₂ : Nat} (hμ₁ : ∀ z, Term.subst μ₁ (θ₁ z) = .var (z + 1)) (hy₁ : μ₁ y₁ = .var 0)
    (hμ₂ : ∀ z, Term.subst μ₂ (θ₂ z) = .var (z + 1)) (hy₂ : μ₂ y₂ = .var 0) :
    ∃ α₁ α₂ : Nat → Term signature,
      Term.subst α₁ (projPair false (Term.subst θ₁ π) (.var y₁)) =
        Term.subst α₂ (projPair true (Term.subst θ₂ π') (.var y₂)) ∧
      (∀ z, Term.subst α₁ (θ₁ z) = .var (2 * z)) ∧
        ∀ z, Term.subst α₂ (θ₂ z) = .var (2 * z + 1) := by
  let ev : Nat → Term signature := fun z => .var (2 * z)
  let od : Nat → Term signature := fun z => .var (2 * z + 1)
  let κ₀ : Nat → Term signature := fun n => if n = 0 then Term.subst od π' else .var (2 * (n - 1))
  let κ₁ : Nat → Term signature := fun n =>
    if n = 0 then Term.subst ev π else .var (2 * (n - 1) + 1)
  have h₁ : ∀ z, Term.subst (fun v => Term.subst κ₀ (μ₁ v)) (θ₁ z) = .var (2 * z) := fun z => by
    rw [← SourceDualDescent.subst_subst, hμ₁]
    show (if z + 1 = 0 then Term.subst od π' else .var (2 * (z + 1 - 1))) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have h₂ : ∀ z, Term.subst (fun v => Term.subst κ₁ (μ₂ v)) (θ₂ z) = .var (2 * z + 1) := fun z => by
    rw [← SourceDualDescent.subst_subst, hμ₂]
    show (if z + 1 = 0 then Term.subst ev π else .var (2 * (z + 1 - 1) + 1)) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  refine ⟨fun v => Term.subst κ₀ (μ₁ v), fun v => Term.subst κ₁ (μ₂ v), ?_, h₁, h₂⟩
  show Term.subst _ (pairTerm (Term.subst θ₁ π) (.var y₁)) =
    Term.subst _ (pairTerm (.var y₂) (Term.subst θ₂ π'))
  rw [subst_pairTerm, subst_pairTerm, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst,
    show (fun z => Term.subst (fun v => Term.subst κ₀ (μ₁ v)) (θ₁ z)) = ev from funext h₁,
    show (fun z => Term.subst (fun v => Term.subst κ₁ (μ₂ v)) (θ₂ z)) = od from funext h₂]
  show pairTerm (Term.subst ev π) (Term.subst κ₀ (μ₁ y₁)) =
    pairTerm (Term.subst κ₁ (μ₂ y₂)) (Term.subst od π')
  rw [hy₁, hy₂]
  rfl

/-- **The per-key normal form of a star of `f × f`** (support; ledger S0.exec; the review of #493,
§3: "the joint unifier (scopes renamed apart)"; TFb's R7): through the stars `k` and `l` of `f`,
with input payloads `π`, `π'` and output payloads `t`, `t'`, under renamings `θ₀` and `θ₁` of their
variables kept apart (one `μ` sends `θ₀ z` to `2z` and `θ₁ z` to `2z + 1`), the star has two rays,
the guard `+(5)(pair(πθ₀, π'θ₁))` and the output `−(3)(pair(tθ₀, t'θ₁))`: the pads are dropped. -/
def JointStarNF (f : RawConstellation signature) (k l : Nat) (s : RawStar signature) : Prop :=
  ∃ (π t π' t' : Term signature) (θ₀ θ₁ μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    (∃ p, f.rayRef l p = some (LocalisedStellar.siteRay true (rootSite 0) π')) ∧
    (∃ q, f.rayRef l q = some (LocalisedStellar.siteRay false (rootSite 1) t')) ∧
    s.1 = 2 ∧
    IsArrowStar (rootSite 5) (rootSite 3) s (pairTerm (Term.subst θ₀ π) (Term.subst θ₁ π'))
      (pairTerm (Term.subst θ₀ t) (Term.subst θ₁ t')) ∧
    (∀ z, Term.subst μ (θ₀ z) = .var (2 * z)) ∧ ∀ z, Term.subst μ (θ₁ z) = .var (2 * z + 1)

/-- **A joint star of two projection stars has the joint normal form** (support; ledger S0.exec;
the review of #493, §3), for every principal unifier of their guards and every variant: the guards
`pair(πθ₁, y₁)` and `pair(y₂, π'θ₂)` meet (`projGuards_meet`), so the principal unifier, followed by
some `μ`, is that meeting point, which renames the two stars apart (`jointAt_principal`); the joint
guard is `pair(πθ₁, π'θ₂)` under the unifier, each component from its own scope. -/
theorem jointStar_nf {f : RawConstellation signature} {k l : Nat} {s s₁ s₂ : RawStar signature}
    {π₁ t₁ π₂ t₂ : Term signature} (ha₁ : IsArrowStar (rootSite 5) (rootSite 1) s₁ π₁ t₁)
    (ha₂ : IsArrowStar (rootSite 5) (rootSite 1) s₂ π₂ t₂) (h₁ : ProjStarNF f false k s₁)
    (h₂ : ProjStarNF f true l s₂) (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (hv : s.Variant (jointStar (rootSite 5) (rootSite 3) u t₁ t₂)) : JointStarNF f k l s := by
  obtain ⟨π, t, θ₁, y₁, μ₁, hp, hq, ha₁', hμ₁, hy₁⟩ := h₁
  obtain ⟨π', t', θ₂, y₂, μ₂, hp', hq', ha₂', hμ₂, hy₂⟩ := h₂
  obtain ⟨rfl, rfl⟩ := ha₁.unique ha₁'
  obtain ⟨rfl, rfl⟩ := ha₂.unique ha₂'
  obtain ⟨α₁, α₂, hα, hα₁, hα₂⟩ := projGuards_meet (π := π) (π' := π') hμ₁ hy₁ hμ₂ hy₂
  obtain ⟨μ, hm₁, hm₂⟩ := jointAt_principal u hα
  have hsolves : Term.subst (jointAt u 0) (pairTerm (Term.subst θ₁ π) (.var y₁)) =
      Term.subst (jointAt u 1) (pairTerm (.var y₂) (Term.subst θ₂ π')) := jointAt_solves u
  rw [subst_pairTerm, subst_pairTerm] at hsolves
  obtain ⟨-, e₂⟩ := pairTerm_inj hsolves
  let Θ₀ : Nat → Term signature := fun z => Term.subst (jointAt u 0) (θ₁ z)
  let Θ₁ : Nat → Term signature := fun z => Term.subst (jointAt u 1) (θ₂ z)
  have hguard : Term.subst (jointAt u 0) (projPair false (Term.subst θ₁ π) (.var y₁)) =
      pairTerm (Term.subst Θ₀ π) (Term.subst Θ₁ π') := by
    show Term.subst (jointAt u 0) (pairTerm (Term.subst θ₁ π) (.var y₁)) = _
    rw [subst_pairTerm, e₂, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst]
  have hjs : IsArrowStar (rootSite 5) (rootSite 3) (jointStar (rootSite 5) (rootSite 3) u
      (Term.subst θ₁ t) (Term.subst θ₂ t')) (pairTerm (Term.subst Θ₀ π) (Term.subst Θ₁ π'))
      (pairTerm (Term.subst Θ₀ t) (Term.subst Θ₁ t')) := by
    refine ⟨⟨0, show 0 < 2 by decide⟩, ⟨1, show 1 < 2 by decide⟩, ?_, ?_, fun i h0 h1 => ?_⟩
    · rw [jointStar_ray_zero, hguard]
    · rw [jointStar_ray_one, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst]
    · rcases jointStar_ray_cases u (Term.subst θ₁ t) (Term.subst θ₂ t') i with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (Fin.ext h) h0
      · exact absurd (Fin.ext h) h1
  obtain ⟨ν, hs⟩ := hjs.of_variant hv
  have hsize : s.1 = 2 := let ⟨e, _, _⟩ := hv; e.eq_of_fin
  have hm₀ : ∀ z, Term.subst μ (Θ₀ z) = .var (2 * z) := fun z => by
    rw [SourceDualDescent.subst_subst, ← hα₁ z]
    exact Term.subst_congr_hasVar _ _ fun w _ => (hm₁ w).symm
  have hm₁' : ∀ z, Term.subst μ (Θ₁ z) = .var (2 * z + 1) := fun z => by
    rw [SourceDualDescent.subst_subst, ← hα₂ z]
    exact Term.subst_congr_hasVar _ _ fun w _ => (hm₂ w).symm
  refine ⟨π, t, π', t', fun z => Term.rename ν.forward (Θ₀ z),
    fun z => Term.rename ν.forward (Θ₁ z), fun w => μ (ν.backward w), hp, hq, hp', hq', hsize, ?_,
    fun z => subst_inv_rename ν hm₀ z, fun z => subst_inv_rename ν hm₁' z⟩
  rw [rename_pairTerm, rename_pairTerm, SourceDualDescent.rename_subst,
    SourceDualDescent.rename_subst, SourceDualDescent.rename_subst,
    SourceDualDescent.rename_subst] at hs
  exact hs

section ProdTwiceNF

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The joint normal form names its two stars** (support; ledger S0.H3c): the guard instantiates
both stars' guards, componentwise, and the guards of distinct stars of `f` do not unify. -/
theorem JointStarNF.key_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k l k' l' : Nat} {s : RawStar signature} (h : JointStarNF f k l s)
    (h' : JointStarNF f k' l' s) : k = k' ∧ l = l' := by
  obtain ⟨π, t, π', t', θ₀, θ₁, -, ⟨p, hp⟩, -, ⟨p', hp'⟩, -, -, ha, -⟩ := h
  obtain ⟨ρ, τ, ρ', τ', η₀, η₁, -, ⟨r, hr⟩, -, ⟨r', hr'⟩, -, -, ha', -⟩ := h'
  obtain ⟨e, -⟩ := ha.unique ha'
  obtain ⟨e₁, e₂⟩ := pairTerm_inj e
  exact ⟨Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp hr ⟨θ₀, η₀, e₁⟩,
    Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp' hr' ⟨θ₁, η₁, e₂⟩⟩

/-- **Every `f × f` has the joint per-key normal form** (support; ledger S0.exec; the review of
#493, §2 and §3: "matching pairs are all ordered pairs of source keys"): for every execution of
`f ∘ π₁` and of `f ∘ π₂` and every joint refinement of the two, whatever its principal unifiers and
variants, each star has the joint normal form of two stars of `f`, and every ordered pair of stars
of `f` has a star of `f × f` in its normal form. -/
theorem prodTwice_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F) :
    (∀ c, ∃ k l, JointStarNF f k l (F.starAt c)) ∧
      ∀ k l, Occurs f k → Occurs f l → ∃ c, JointStarNF f k l (F.starAt c) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, key, -, hcov, hstar⟩ := hF
  have n₁ := projCut_execution_nf O K hinh false hA hB hf hne hG₁
  have n₂ := projCut_execution_nf O K hinh true hA hB hf hne hG₂
  refine ⟨fun c => ?_, fun k l hk hl => ?_⟩
  · obtain ⟨π₁, t₁, π₂, t₂, ha₁, ha₂, u, hv⟩ := hstar c
    obtain ⟨k, hk⟩ := n₁.1 (key c).1
    obtain ⟨l, hl⟩ := n₂.1 (key c).2
    exact ⟨k, l, jointStar_nf ha₁ ha₂ hk hl u hv⟩
  · obtain ⟨o₁, ho₁⟩ := n₁.2 k hk
    obtain ⟨o₂, ho₂⟩ := n₂.2 l hl
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ o₁
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ o₂
    have hunif : LocalisedStellar.Unifiable π₁ π₂ := by
      obtain ⟨π, t, θ₁, y₁, μ₁, -, -, ha₁', hμ₁, hy₁⟩ := ho₁
      obtain ⟨π', t', θ₂, y₂, μ₂, -, -, ha₂', hμ₂, hy₂⟩ := ho₂
      obtain ⟨rfl, -⟩ := ha₁.unique ha₁'
      obtain ⟨rfl, -⟩ := ha₂.unique ha₂'
      obtain ⟨α₁, α₂, hα, -, -⟩ := projGuards_meet (π := π) (π' := π') hμ₁ hy₁ hμ₂ hy₂
      exact ⟨α₁, α₂, hα⟩
    obtain ⟨c, hc⟩ := hcov o₁ o₂ π₁ t₁ π₂ t₂ ha₁ ha₂ hunif
    obtain ⟨π₁', t₁', π₂', t₂', ha₁', ha₂', u, hv⟩ := hstar c
    rw [hc] at ha₁' ha₂'
    exact ⟨c, jointStar_nf ha₁' ha₂' ho₁ ho₂ u hv⟩

/-- **A joint star of one star twice meets the diagonal** (support; ledger S0.H3c): the
substitution `n ↦ n / 2` after `μ` identifies the two renamed copies of the star's variables, so
the guard `pair(πθ₀, πθ₁)` becomes `pair(π, π)`. -/
theorem JointStarNF.guard_meet (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} {s : RawStar signature} (h : JointStarNF f k k s) :
    ∃ (π G : Term signature) (α : Nat → Term signature) (p : Fin s.1),
      (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
      s.2 p = LocalisedStellar.siteRay true (rootSite 5) G ∧ Term.subst α G = pairTerm π π := by
  obtain ⟨π, t, π', t', θ₀, θ₁, μ, ⟨p₀, hp₀⟩, -, ⟨p₁, hp₁⟩, -, -, ⟨pG, -, hpG, -, -⟩, hμ₀, hμ₁⟩ := h
  have hπ' : π' = π := by
    obtain rfl := arrow_ray_unique hA hf hp₁ hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp₁.symm.trans hp₀))).2.2
  subst hπ'
  let half : Nat → Term signature := fun n => .var (n / 2)
  have h₀ : ∀ z, Term.subst (fun v => Term.subst half (μ v)) (θ₀ z) = .var z := fun z => by
    rw [← SourceDualDescent.subst_subst, hμ₀]
    show Term.var (2 * z / 2) = _
    rw [show 2 * z / 2 = z by omega]
  have h₁ : ∀ z, Term.subst (fun v => Term.subst half (μ v)) (θ₁ z) = .var z := fun z => by
    rw [← SourceDualDescent.subst_subst, hμ₁]
    show Term.var ((2 * z + 1) / 2) = _
    rw [show (2 * z + 1) / 2 = z by omega]
  refine ⟨π', _, fun v => Term.subst half (μ v), pG, ⟨p₁, hp₁⟩, hpG, ?_⟩
  rw [subst_pairTerm, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst,
    show (fun z => Term.subst (fun v => Term.subst half (μ v)) (θ₀ z)) = Term.var from funext h₀,
    show (fun z => Term.subst (fun v => Term.subst half (μ v)) (θ₁ z)) = Term.var from funext h₁,
    Term.subst_var]

/-- **Two occurrences of `f × f` with the joint normal form of one pair of stars are one**
(support; ledger S0.H3c; the review of #507, 4(c): "same-pair occurrence uniqueness, not just key
uniqueness"): the normal forms' `μ` send both guards to `pair(π[2z], π'[2z + 1])`, `π` and `π'`
the input payloads of the two stars of `f`, each star's own, so the guards unify, and `f × f`'s
splits are well-shaped (`prodTwice_execution`). For every ordered pair, the diagonal ones and the
others alike. -/
theorem jointStarNF_occurrence_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {F : RawConstellation signature} (hsp : SplitsWellShaped (prodLoc A B) F)
    {c c' : F.Occurrence} {k l : Nat} (h : JointStarNF f k l (F.starAt c))
    (h' : JointStarNF f k l (F.starAt c')) : c = c' := by
  refine Decidable.byContradiction fun hne => ?_
  have hne' : c.val ≠ c'.val := fun e => hne (Subtype.ext e)
  obtain ⟨π, t, π', t', θ₀, θ₁, μ, ⟨p₀, hp₀⟩, -, ⟨p₁, hp₁⟩, -, -, ⟨pG, -, hpG, -, -⟩, hμ₀,
    hμ₁⟩ := h
  obtain ⟨ρ, τ, ρ', τ', η₀, η₁, ν, ⟨r₀, hr₀⟩, -, ⟨r₁, hr₁⟩, -, -, ⟨rG, -, hrG, -, -⟩, hν₀,
    hν₁⟩ := h'
  have hρ : ρ = π := by
    obtain rfl := arrow_ray_unique hA hf hr₀ hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hr₀.symm.trans hp₀))).2.2
  have hρ' : ρ' = π' := by
    obtain rfl := arrow_ray_unique hA hf hr₁ hp₁
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hr₁.symm.trans hp₁))).2.2
  subst hρ hρ'
  have hFs : F c.val = some (F.starAt c) := (Option.some_get c.property).symm
  have hFs' : F c'.val = some (F.starAt c') := (Option.some_get c'.property).symm
  have hr : F.rayRef c.val pG.val = some (LocalisedStellar.siteRay true (rootSite 5)
      (pairTerm (Term.subst θ₀ ρ) (Term.subst θ₁ ρ'))) := by
    rw [rayRef_eq_rayAt hFs, starRayAt_val, hpG]
  have hr' : F.rayRef c'.val rG.val = some (LocalisedStellar.siteRay true (rootSite 5)
      (pairTerm (Term.subst η₀ ρ) (Term.subst η₁ ρ'))) := by
    rw [rayRef_eq_rayAt hFs', starRayAt_val, hrG]
  -- both guards go to `pair(π[2z], π'[2z + 1])`
  have hmeet : Term.subst μ (pairTerm (Term.subst θ₀ ρ) (Term.subst θ₁ ρ')) =
      Term.subst ν (pairTerm (Term.subst η₀ ρ) (Term.subst η₁ ρ')) := by
    rw [subst_pairTerm, subst_pairTerm, SourceDualDescent.subst_subst,
      SourceDualDescent.subst_subst, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst,
      show (fun z => Term.subst μ (θ₀ z)) = fun z => Term.subst ν (η₀ z) from
        funext fun z => (hμ₀ z).trans (hν₀ z).symm,
      show (fun z => Term.subst μ (θ₁ z)) = fun z => Term.subst ν (η₁ z) from
        funext fun z => (hμ₁ z).trans (hν₁ z).symm]
  have hct : (prodLoc A B).IsCaseTyped (rootSite 5) :=
    ⟨.prod A A, .inl rfl, union_single_sortAt_left⟩
  exact hsp.disjoint c.val c'.val (rootSite 5) ⟨hct, ⟨_, _, hr⟩, c'.val, hne'.symm, ⟨_, _, hr'⟩⟩
    ⟨hct, ⟨_, _, hr'⟩, c.val, hne', ⟨_, _, hr⟩⟩ hne' pG.val rG.val _ _ hr hr' ⟨μ, ν, hmeet⟩

/-- **Two stars of `f × f` with the joint normal form of one star twice are one** (support; ledger
S0.H3c): the diagonal case of `jointStarNF_occurrence_unique`. -/
theorem jointStarNF_eq_of_splits (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {F : RawConstellation signature} (hsp : SplitsWellShaped (prodLoc A B) F)
    {c c' : F.Occurrence} {k : Nat} (h : JointStarNF f k k (F.starAt c))
    (h' : JointStarNF f k k (F.starAt c')) : c = c' :=
  jointStarNF_occurrence_unique hA hf hsp h h'

/-- **The occurrences of every `f × f` correspond one to one to the ordered pairs of stars of `f`**
(support; ledger S0.exec; the review of #499, 4(b): "the actual composed occurrence-key
correspondence F↔Occ(f)×Occ(f) ... under arbitrary witnesses"; the review of #507, 4(c): "expose
the full F.Occurrence ↔ Occ(f)×Occ(f) bijection (same-pair occurrence uniqueness, not just key
uniqueness)"): for every execution of `f ∘ π₁` and of `f ∘ π₂` and every joint refinement of the
two, whatever its principal unifiers and variants, a bijection of `F`'s occurrences with the
ordered pairs of `f`'s, which sends an occurrence to the pair whose joint normal form its star has,
the stars of `f` that its two operand stars come from (`jointStar_nf`): every pair has an
occurrence (`prodTwice_nf`), each star names one pair (`JointStarNF.key_unique`), and one pair
names one occurrence (`jointStarNF_occurrence_unique`). The pair is chosen by `Classical.choose`
and is unique. -/
theorem prodTwice_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F) :
    ∃ e : IndexBijection F.Occurrence (f.Occurrence × f.Occurrence),
      ∀ c (k l : f.Occurrence), e.forward c = (k, l) ↔ JointStarNF f k.val l.val (F.starAt c) := by
  obtain ⟨-, -, hsp, -, -⟩ := prodTwice_execution O K hinh hA hB hf hne hF
  obtain ⟨nF₁, nF₂⟩ := prodTwice_nf O K hinh hA hB hf hne hF
  have hocc : ∀ {k l : Nat} {s : RawStar signature}, JointStarNF f k l s →
      Occurs f k ∧ Occurs f l := fun h => by
    obtain ⟨_, _, _, _, _, _, _, ⟨p, hp⟩, -, ⟨p', hp'⟩, -⟩ := h
    exact ⟨RawConstellation.isSome_of_rayRef hp, RawConstellation.isSome_of_rayRef hp'⟩
  let fw : F.Occurrence → f.Occurrence × f.Occurrence := fun c =>
    (⟨Classical.choose (nF₁ c), (hocc (Classical.choose_spec (Classical.choose_spec (nF₁ c)))).1⟩,
      ⟨Classical.choose (Classical.choose_spec (nF₁ c)),
        (hocc (Classical.choose_spec (Classical.choose_spec (nF₁ c)))).2⟩)
  have hfw : ∀ c, JointStarNF f (fw c).1.val (fw c).2.val (F.starAt c) := fun c =>
    Classical.choose_spec (Classical.choose_spec (nF₁ c))
  have hkey : ∀ c (k l : f.Occurrence), JointStarNF f k.val l.val (F.starAt c) → fw c = (k, l) :=
    fun c k l h => by
      obtain ⟨e₁, e₂⟩ := (hfw c).key_unique hA hf h
      exact Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)
  refine ⟨IndexBijection.ofBijective fw (fun c c' h => ?_) (fun kl => ?_),
    fun c k l => ⟨fun h => ?_, hkey c k l⟩⟩
  · have h' := hfw c'
    rw [← h] at h'
    exact jointStarNF_occurrence_unique hA hf hsp (hfw c) h'
  · obtain ⟨c, hc⟩ := nF₂ kl.1.val kl.2.val kl.1.property kl.2.property
    exact ⟨c, hkey c kl.1 kl.2 hc⟩
  · have hc := hfw c
    change fw c = (k, l) at h
    rw [h] at hc
    exact hc

end ProdTwiceNF

/-! ## `(f × f) ∘ Diag_A`: the per-key normal form of every execution (the `Diag_A` class) -/

/-- **The per-key normal form of a star of `(f × f) ∘ Diag_A`** (support; ledger S0.exec; DT report
l. 58: "(f×f)∘Diag_A … with outputs pair(t_k, t̃_k)"; the review of #493, §3: "the Diag_A class (the
guards' images identified, the fresh images kept apart)"; "in the pre-copy cut only guard-variable
images are shared"): through the star `k` of `f`, with input payload `π` and output payload `t`,
under two substitutions `σ` and `σ'`, one for each factor, that agree on the guard (`πσ = πσ'`) and
keep every other variable's two images apart, `σ` a renaming (a left inverse `μ`), the star has the
shape with the input `(0, [])` and the output `(3, [])`, and its rays are `+(0)(πσ)` and
`−(3)(pair(tσ, tσ'))`: no pad survives. -/
def DiagInNF (f : RawConstellation signature) (k : Nat) (e : RawStar signature) : Prop :=
  ∃ (π t : Term signature) (σ σ' μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    (∀ y, Term.subst μ (σ y) = .var y) ∧ Term.subst σ π = Term.subst σ' π ∧
    (∀ x, ¬ π.HasVar x → σ x ≠ σ' x) ∧ StarShape (rootSite 0) [rootSite 3] e ∧
    ∀ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst σ π) ∨
      e.2 j = LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (Term.subst σ t) (Term.subst σ' t))

/-- **The `Diag_A` normal form passes to variants** (support; ledger S0.exec). -/
theorem DiagInNF.of_variant {f : RawConstellation signature} {k : Nat}
    {e e' : RawStar signature} (h : DiagInNF f k e') (hv : e.Variant e') : DiagInNF f k e := by
  obtain ⟨π, t, σ, σ', μ, hp, hq, hμ, hσσ, hfresh, hsh, hcases⟩ := h
  obtain ⟨e₀, ν, hν⟩ := hv
  have back := variant_ray_eq hν
  refine ⟨π, t, fun y => Term.rename ν.backward (σ y), fun y => Term.rename ν.backward (σ' y),
    fun w => μ (ν.forward w), hp, hq, fun y => subst_inv_rename ν.symm hμ y, ?_,
    fun x hx he => hfresh x hx (rename_perm_inj ν.symm he),
    hsh.variant (RawStar.Variant.symm ⟨e₀, ν, hν⟩), fun j => ?_⟩
  · have h' := congrArg (Term.rename ν.backward) hσσ
    rwa [SourceDualDescent.rename_subst, SourceDualDescent.rename_subst] at h'
  · rw [back]
    rcases hcases (e₀.forward j) with h | h
    · rw [h, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
      exact .inl rfl
    · rw [h, LocalisedStellar.rename_siteRay, rename_pairTerm, SourceDualDescent.rename_subst,
        SourceDualDescent.rename_subst]
      exact .inr rfl

section DiagIn

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The `Diag_A` normal form names its star** (support; ledger S0.H3c): its input ray
instantiates both guards. -/
theorem DiagInNF.key_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} {e : RawStar signature} (h : DiagInNF f k e) (h' : DiagInNF f k' e) : k = k' := by
  obtain ⟨π, t, σ, σ', μ, ⟨p, hp⟩, -, -, -, -, hsh, hcases⟩ := h
  obtain ⟨π₂, t₂, ρ, ρ', μ₂, ⟨p', hp'⟩, -, -, -, -, -, hcases'⟩ := h'
  obtain ⟨j, w, hj⟩ := hsh.input
  have e₁ : w = Term.subst σ π := by
    rcases hcases j with h | h <;> rw [hj] at h
    · exact (LocalisedStellar.siteRay_inj h).2.2
    · exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
  have e₂ : w = Term.subst ρ π₂ := by
    rcases hcases' j with h | h <;> rw [hj] at h
    · exact (LocalisedStellar.siteRay_inj h).2.2
    · exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
  exact Decidable.byContradiction fun hne =>
    arrow_guards_apart hA hf hne hp hp' ⟨σ, ρ, e₁.symm.trans e₂⟩

/-- **A class of `(f × f) ∘ Diag_A` has the `Diag_A` normal form** (support; ledger S0.exec; the
review of #493, §3), under every principal solution, for a star of `f × f` with the joint normal
form of the stars `k` and `k'` of `f`: the line makes the guard `pair(πθ₀, π'θ₁)` equal to
`pair(x, x)`, so the two guards have a common instance and `k' = k`; the solution `σ`, `σ'` of the
two factors agrees on the guard. By principality, with the joint form's `μ` followed by `2z ↦ z` and
`2z + 1 ↦ z` on the guard's variables, `z + 1` elsewhere: `σ` renames, and a variable outside the
guard has distinct images (the review's "A variable permutation cannot identify the two fresh images
that the pre-copy side separates"). The free rays are the star's output and `Diag_A`'s `+(0)(x)`. -/
theorem diagIn_outputStar_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) {F : RawConstellation signature}
    (hJ : JointShape (rootSite 5) [rootSite 3] F) (hT : Typed S (prodLoc A B) F)
    (hFne : ∃ c, Occurs F c) {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (diagInChain hJ hT hFne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {c : Nat} (hc : δ.map.vertex l.v₀ = 2 * c + 1) (hFc : (F c).isSome = true) {k k' : Nat}
    (hn : JointStarNF f k k' (F.starAt ⟨c, hFc⟩)) :
    k' = k ∧ DiagInNF f k (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) := by
  obtain ⟨π, t, π', t', θ₀, θ₁, μ, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, ⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩, hsize, ha, hμ₀,
    hμ₁⟩ := hn
  obtain ⟨pG, qO, hpG, hqO, -⟩ := ha
  have hFs : F c = some (F.starAt ⟨c, hFc⟩) := (Option.some_get hFc).symm
  have hrG : F.rayRef c pG.val = some (LocalisedStellar.siteRay true (rootSite 5)
      (pairTerm (Term.subst θ₀ π) (Term.subst θ₁ π'))) := by
    rw [rayRef_eq_rayAt hFs, starRayAt_val, hpG]
  have hrO : F.rayRef c qO.val = some (LocalisedStellar.siteRay false (rootSite 3)
      (pairTerm (Term.subst θ₀ t) (Term.subst θ₁ t'))) := by
    rw [rayRef_eq_rayAt hFs, starRayAt_val, hqO]
  have hpq : pG.val ≠ qO.val := fun h => by
    have h' := hrG
    rw [h, hrO] at h'
    exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj h')).1 (by decide)
  -- the star's two rays, its guard and its output
  have hrays : ∀ p x, F.rayRef c p = some x →
      (p = pG.val ∧ x = LocalisedStellar.siteRay true (rootSite 5)
        (pairTerm (Term.subst θ₀ π) (Term.subst θ₁ π'))) ∨
      (p = qO.val ∧ x = LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (Term.subst θ₀ t) (Term.subst θ₁ t'))) := by
    intro p x hx
    have hlt := lt_of_rayRef hFs hx
    have hG2 := pG.isLt
    have hO2 := qO.isLt
    rcases (show p = pG.val ∨ p = qO.val by omega) with rfl | rfl
    · exact .inl ⟨rfl, Option.some.inj (hx.symm.trans hrG)⟩
    · exact .inr ⟨rfl, Option.some.inj (hx.symm.trans hrO)⟩
  -- the line makes the guard `pair(x, x)`
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hmeet := (hsol.1 pG.val _ (by rw [hc]; exact upChain_rPort_arrow.mpr hrG)).trans
    (hsol.2 1 (pairTerm X X) (upChain_lPort_hub.mpr ⟨rfl, rfl⟩))
  rw [subst_pairTerm, subst_pairTerm, SourceDualDescent.subst_subst,
    SourceDualDescent.subst_subst] at hmeet
  obtain ⟨hm₁, hm₂⟩ := pairTerm_inj hmeet
  have hkk : k' = k := Decidable.byContradiction fun hne =>
    arrow_guards_apart hA hf (Ne.symm hne) hp₀ hp₁ ⟨_, _, hm₁.trans hm₂.symm⟩
  subst hkk
  have hπ' : π' = π := by
    obtain rfl := arrow_ray_unique hA hf hp₁ hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp₁.symm.trans hp₀))).2.2
  have ht' : t' = t := by
    obtain rfl := arrow_ray_unique hA hf hq₁ hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hq₁.symm.trans hq₀))).2.2
  subst hπ' ht'
  -- principality: `μ`, then the two copies identified on the guard, kept apart elsewhere
  let κ' : Nat → Term signature := fun n =>
    if n % 2 = 0 then .var (n / 2) else if n / 2 ∈ π'.varList then .var (n / 2)
      else .var (n / 2 + 1)
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then (fun v => Term.subst κ' (μ v)) else if w = l.v₂ then (fun _ => π')
      else fun _ => pairTerm π' π'
  have hξ₀ : ξ l.v₀ = fun v => Term.subst κ' (μ v) := ite_eq_left rfl
  have hξ₂ : ξ l.v₂ = fun _ => π' := by
    show (if l.v₂ = l.v₀ then _ else if l.v₂ = l.v₂ then _ else _) = _
    rw [ite_eq_right l.v₀_ne_v₂.symm, ite_eq_left rfl]
  have hξ₁ : ξ l.v₁ = fun _ => pairTerm π' π' := by
    show (if l.v₁ = l.v₀ then _ else if l.v₁ = l.v₂ then _ else _) = _
    rw [ite_eq_right l.v₀_ne_v₁.symm, ite_eq_right l.v₁_ne_v₂]
  have hθ₀ : ∀ z, Term.subst (ξ l.v₀) (θ₀ z) = .var z := fun z => by
    rw [hξ₀, ← SourceDualDescent.subst_subst, hμ₀]
    show (if 2 * z % 2 = 0 then Term.var (2 * z / 2) else _) = _
    rw [ite_eq_left (by omega), show 2 * z / 2 = z by omega]
  have hθ₁ : ∀ z, Term.subst (ξ l.v₀) (θ₁ z) =
      if z ∈ π'.varList then .var z else .var (z + 1) := fun z => by
    rw [hξ₀, ← SourceDualDescent.subst_subst, hμ₁]
    show (if (2 * z + 1) % 2 = 0 then Term.var ((2 * z + 1) / 2) else
      if (2 * z + 1) / 2 ∈ π'.varList then Term.var ((2 * z + 1) / 2)
        else Term.var ((2 * z + 1) / 2 + 1)) = _
    rw [ite_eq_right (by omega), show (2 * z + 1) / 2 = z by omega]
  have hfix₀ : Term.subst (fun z => Term.subst (ξ l.v₀) (θ₀ z)) π' = π' :=
    (Term.subst_congr_hasVar _ Term.var fun y _ => hθ₀ y).trans (Term.subst_var π')
  have hfix₁ : Term.subst (fun z => Term.subst (ξ l.v₀) (θ₁ z)) π' = π' := by
    refine (Term.subst_congr_hasVar _ Term.var fun y hy => ?_).trans (Term.subst_var π')
    rw [hθ₁, ite_eq_left (Term.mem_varList hy)]
  have hsolξ : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p x hR => ?_, fun q x hL => ?_⟩
    · rw [hc] at hR
      rcases hrays p _ (upChain_rPort_arrow.mp hR) with ⟨-, he⟩ | ⟨-, he⟩
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        rw [subst_pairTerm, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst, hfix₀,
          hfix₁, hξ₁]
        rfl
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      rw [hξ₁, hξ₂, subst_pairTerm]
      rfl
  obtain ⟨μ₃, hμ₃⟩ := δ.exists_eq_subst_solutionAt u hsolξ
  have hinv : ∀ w, Term.subst μ₃ (Term.subst (δ.solutionAt u l.v₀) w) = Term.subst (ξ l.v₀) w :=
    fun w => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun y _ => (hμ₃ l.v₀ y).symm
  refine ⟨rfl, π', t', fun z => Term.subst (δ.solutionAt u l.v₀) (θ₀ z),
    fun z => Term.subst (δ.solutionAt u l.v₀) (θ₁ z), μ₃, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩,
    fun z => (hinv (θ₀ z)).trans (hθ₀ z), hm₁.trans hm₂.symm, fun x hx he => ?_,
    diagIn_starShape O K hinh hJ hT hFne hsat l u, fun j => ?_⟩
  · have h₂ := (hinv (θ₁ x)).trans (hθ₁ x)
    rw [ite_eq_right (fun hm => hx (Term.hasVar_of_mem_varList hm))] at h₂
    have h₁ := (hinv (θ₀ x)).trans (hθ₀ x)
    have := Term.var.inj (h₁.symm.trans ((congrArg (Term.subst μ₃) he).trans h₂))
    omega
  · rcases l.outputStar_rays (diagInSorted hinh hJ hT hFne) O K hinh hsat u j with
      ⟨p, x, hx, he, -⟩ | ⟨p, x, hx, he⟩
    · rw [hc] at hx
      obtain ⟨hx, hnot⟩ := upChain_free₀.mp hx
      rcases hrays p x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd rfl (hnot _)
      · rw [he, LocalisedStellar.subst_siteRay, subst_pairTerm, SourceDualDescent.subst_subst,
          SourceDualDescent.subst_subst]
        exact .inr rfl
    · obtain ⟨-, rfl⟩ := upChain_freeHub.mp hx
      rw [he, LocalisedStellar.subst_siteRay]
      exact .inl (congrArg _ hm₁.symm)

/-- **Every execution of `(f × f) ∘ Diag_A` has the `Diag_A` per-key normal form, for every
`f × f`** (support; ledger S0.exec; the review of #493, §2 and §3: "Only the subsequent diagonal
cut restricts to equal keys by disjointness"): for every representative and principal solution
that `IsExecution` admits, each star has the normal form of one star of `f`; two stars with the
normal form of one star of `f` are one, their stars of `f × f` being one
(`jointStarNF_eq_of_splits`);
and every star of `f` has a star of the execution in its normal form, through the star of `f × f`
that pairs it with itself. -/
theorem diagIn_execution_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    (∀ o, ∃ k, DiagInNF f k (E.starAt o)) ∧
      (∀ o o' k, DiagInNF f k (E.starAt o) → DiagInNF f k (E.starAt o') → o = o') ∧
      ∀ k, Occurs f k → ∃ o, DiagInNF f k (E.starAt o) := by
  obtain ⟨hJ, hU, hsp, hFne, -⟩ := prodTwice_execution O K hinh hA hB hf hne hF
  obtain ⟨nF₁, nF₂⟩ := prodTwice_nf O K hinh hA hB hf hne hF
  let H := diagInChain (a := a) hJ hU.1 hFne
  let P : Nat → RawStar signature → Prop := fun n s => ∃ (c : F.Occurrence) (k : Nat),
    n = 2 * c.val + 1 ∧ JointStarNF f k k (F.starAt c) ∧ DiagInNF f k s
  obtain ⟨key, hinj, hP, hon⟩ := H.execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      obtain ⟨k, k', hn⟩ := nF₁ ⟨c, hFc⟩
      obtain ⟨hkk, hd⟩ := diagIn_outputStar_nf O K hinh hA hf hJ hU.1 hFne hδ.2 l u hc hFc hn
      rw [hkk] at hn
      exact ⟨⟨c, hFc⟩, k, hc, hn, hd⟩)
    (fun n s s' hv ⟨c, k, hn, hj, hd⟩ => ⟨c, k, hn, hj, hd.of_variant hv⟩)
  refine ⟨fun o => ?_, fun o o' k h h' => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, c, k, -, -, hd⟩ := hP o
    exact ⟨k, hd⟩
  · obtain ⟨-, -, c, k₁, h₁, hj₁, hd₁⟩ := hP o
    obtain ⟨-, -, c', k₂, h₂, hj₂, hd₂⟩ := hP o'
    obtain rfl := hd₁.key_unique hA hf h
    obtain rfl := hd₂.key_unique hA hf h'
    obtain rfl := jointStarNF_eq_of_splits hA hf hsp hj₁ hj₂
    exact hinj o o' (h₁.trans h₂.symm)
  · obtain ⟨c, hc⟩ := nF₂ k k hk hk
    obtain ⟨π, G, α, pG, -, hpG, hα⟩ := hc.guard_meet hA hf
    have hFs : F c.val = some (F.starAt c) := (Option.some_get c.property).symm
    have hrG : F.rayRef c.val pG.val = some (LocalisedStellar.siteRay true (rootSite 5) G) := by
      rw [rayRef_eq_rayAt hFs, starRayAt_val, hpG]
    have hθ : ∃ θ, H.C.ChainSolves θ (H.key (2 * c.val + 1)) :=
      H.exists_chainSolves_key (upCut_isSome_arrow c.property) (upSlot_arrow (by omega))
        (α := α) (β := fun _ => π) fun p x q y hR hL => by
          have hR' := upChain_rPort_arrow.mp hR
          obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
          rw [hJ.payload_eq hR' hrG, hα, subst_pairTerm]
          rfl
    obtain ⟨o, ho⟩ := hon (2 * c.val + 1) (upCut_isSome_arrow c.property) (upSlot_arrow (by omega))
      hθ
    obtain ⟨-, -, c', k', hk', hj', hd'⟩ := hP o
    rw [ho] at hk'
    obtain rfl : c' = c := Subtype.ext (by omega)
    obtain ⟨rfl, -⟩ := hj'.key_unique hA hf hc
    exact ⟨o, hd'⟩

/-- **The stars of `f` key every execution of `(f × f) ∘ Diag_A` one to one, for every `f × f`**
(support; ledger S0.exec; the review of #499, 4(b): "final diagonal execution↔Occ(f), under
arbitrary witnesses"; the review of #507, 4(c): "final E↔Occ(f) bijections as reusable
interfaces"): for every `f × f` and every representative and principal solution that
`IsExecution` admits, a bijection of the execution's occurrences with `f`'s, which sends an
occurrence to the star of `f` whose `Diag_A` normal form its star has (`diagIn_execution_nf`,
`DiagInNF.key_unique`): the diagonal cut keeps one occurrence of the four-way `f × f` for each star
of `f`, the one that pairs it with itself. -/
theorem diagIn_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    ∃ e : IndexBijection E.Occurrence f.Occurrence,
      ∀ o (k : f.Occurrence), e.forward o = k ↔ DiagInNF f k.val (E.starAt o) := by
  obtain ⟨n₁, n₂, n₃⟩ := diagIn_execution_nf O K hinh hA hB hf hne hF hE
  obtain ⟨e, he⟩ := exists_bijection_of_keys (X := E) (Y := f)
    (K₁ := fun o k => DiagInNF f k (E.starAt o)) (K₂ := fun o k => o.val = k) n₁
    (fun o => ⟨o.val, rfl⟩) (fun _ _ _ h h' => h.key_unique hA hf h')
    (fun _ _ _ h h' => h.symm.trans h') n₂ (fun _ _ _ h h' => Subtype.ext (h.trans h'.symm))
    (fun _ k h => by
      obtain ⟨_, _, _, _, _, ⟨p, hp⟩, -⟩ := h
      exact ⟨⟨k, RawConstellation.isSome_of_rayRef hp⟩, rfl⟩)
    (fun o k h => by
      subst h
      exact n₃ o.val o.property)
  refine ⟨e, fun o k => ⟨fun h => ?_, fun h => Subtype.ext (he o k.val h)⟩⟩
  obtain ⟨k', hk'⟩ := n₁ o
  have e₁ : k.val = k' := by rw [← h]; exact he o k' hk'
  rw [e₁]
  exact hk'

end DiagIn

/-! ## The `×` pair's stars, compared -/

section ProdStars

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **Related stars of the `×` pair go through one star of `f`, which has no fresh output
variable** (support; ledger S0.exec; the review of #493, §3: "a star bijection must match the source
key to itself by equality up to renaming of the unchanged guard and disjointness of distinct
guards. A variable permutation cannot identify the two fresh images that the pre-copy side
separates. This applies equally at a singleton sort"): for any transformation `T` of the stars that
keeps their site rays (the identity, for `~ps`, or the erasure of the plain rays, for `~E`), if a
star of `Diag_B ∘ f` through the star `k` and a star of `(f × f) ∘ Diag_A` through the star `k'` are
related once transformed, the input rays match the keys (`key_eq_of_starRel`), and the output
`pair(tγ, tγ)` goes to `pair(tσ, tσ')`, so `tσ = tσ'`: a variable of `t` outside the guard would
have one image in both factors, which the normal form keeps apart. -/
theorem prodStars_of_starRel (T : RawStar signature → RawStar signature)
    (hT : ∀ (s : RawStar signature) c ℓ w,
      (∃ j, (T s).2 j = LocalisedStellar.siteRay c ℓ w) ↔
        ∃ j, s.2 j = LocalisedStellar.siteRay c ℓ w)
    (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) {k k' : Nat}
    {e₁ e₂ : RawStar signature} (h₁ : DiagOutNF f k e₁) (h₂ : DiagInNF f k' e₂)
    (h : LocalisedStellar.StarRel (T e₁) (T e₂)) :
    k = k' ∧ ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x := by
  obtain ⟨π, t, γ, μ, ⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩, -, -, -, hin₁, hout₁, -⟩ := h₁
  obtain ⟨π₂, t₂, σ, σ', μ₂, ⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩, -, -, hfresh, -, hcases₂⟩ := h₂
  have hkey : k = k' := key_eq_of_starRel hA hf h hp₁ hp₂ ((hT _ _ _ _).mpr hin₁)
    fun j w hj => by
      obtain ⟨j', hj'⟩ := (hT _ _ _ _).mp ⟨j, hj⟩
      rcases hcases₂ j' with h' | h' <;> rw [hj'] at h'
      · exact (LocalisedStellar.siteRay_inj h').2.2
      · exact absurd (LocalisedStellar.siteRay_inj h').1 (by decide)
  subst hkey
  refine ⟨rfl, fun p q π₀ t₀ hp hq x hx => ?_⟩
  have hπ : ∀ {p' : Nat} {π' : Term signature},
      f.rayRef k p' = some (LocalisedStellar.siteRay true (rootSite 0) π') → π' = π := fun hp' => by
    obtain rfl := arrow_ray_unique hA hf hp' hp₁
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp'.symm.trans hp₁))).2.2
  have ht : ∀ {q' : Nat} {t' : Term signature},
      f.rayRef k q' = some (LocalisedStellar.siteRay false (rootSite 1) t') → t' = t :=
        fun hq' => by
    obtain rfl := arrow_ray_unique hA hf hq' hq₁
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hq'.symm.trans hq₁))).2.2
  rw [hπ hp] at ⊢
  rw [ht hq] at hx
  rw [hπ hp₂] at hfresh hcases₂
  rw [ht hq₂] at hcases₂
  obtain ⟨ν, hν⟩ := starRel_siteRays h
  obtain ⟨j, hj⟩ := (hT _ _ _ _).mpr hout₁
  obtain ⟨j', hj'⟩ := hν j _ _ _ hj
  obtain ⟨j'', hj''⟩ := (hT _ _ _ _).mp ⟨j', hj'⟩
  have heq : Term.subst σ t = Term.subst σ' t := by
    rcases hcases₂ j'' with h' | h' <;> rw [hj''] at h'
    · exact absurd (LocalisedStellar.siteRay_inj h').1 (by decide)
    · have e := (LocalisedStellar.siteRay_inj h').2.2
      rw [rename_pairTerm] at e
      obtain ⟨e₁, e₂⟩ := pairTerm_inj e
      exact e₁.symm.trans e₂
  by_cases hm : x ∈ π.varList
  · exact Term.hasVar_of_mem_varList hm
  · exact absurd (eq_of_subst_eq_of_hasVar heq hx) (hfresh x fun h' => hm (Term.mem_varList h'))

/-- **Stars of the `×` pair related on the nose come from a star of `f` with no pad** (support;
ledger S0.exec; the review of #493, §3: "in the chosen product form p versus zero"; VDT report
l. 201): a pad of the star of `f` survives, renamed and plain, in the star of `Diag_B ∘ f`, and
`~ps` carries a plain ray to a plain ray (`plainTerm_of_sameRayUpToSite`), while every ray of the
star of `(f × f) ∘ Diag_A` is a site ray. -/
theorem prodStars_padFree_of_starRel {k k' : Nat} {e₁ e₂ : RawStar signature}
    (h₁ : DiagOutNF f k e₁) (h₂ : DiagInNF f k' e₂) (h : LocalisedStellar.StarRel e₁ e₂) :
    ∀ p r, f.rayRef k p = some r → ¬ PlainTerm r := by
  obtain ⟨π, t, γ, μ, -, -, hμ, -, -, -, -, hpads⟩ := h₁
  obtain ⟨π₂, t₂, σ, σ', μ₂, -, -, -, -, -, -, hcases₂⟩ := h₂
  intro p r hr hpl
  obtain ⟨j, hj⟩ := hpads p r hr hpl
  obtain ⟨e, ν, hν⟩ := h
  have hp : PlainTerm (e₂.2 (e.forward j)) := plainTerm_of_sameRayUpToSite (hν j) (by
    rw [hj, LocalisedStellar.plainTerm_rename_iff]
    exact plainTerm_subst_of_inv hμ hpl)
  rcases hcases₂ (e.forward j) with h' | h' <;> rw [h'] at hp <;>
    exact LocalisedStellar.siteRay_not_plain hp

/-- **The payloads of the `×` pair's stars through one determinate star, matched by one
permutation** (support; ledger S0.exec; DT report l. 294): `γ` and `σ` rename the star's variables,
so a permutation takes the first's renaming of the guard's variables to the second's
(`exists_perm_of_renamings`); the output payload's variables are among them, and the two factors
agree on them. -/
theorem prodStars_payloads (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat}
    {e₁ e₂ : RawStar signature} (h₁ : DiagOutNF f k e₁) (h₂ : DiagInNF f k e₂)
    (hdet : ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x) :
    ∃ ν : VariablePermutation, ∀ j j' c ℓ w w', e₁.2 j = LocalisedStellar.siteRay c ℓ w →
      e₂.2 j' = LocalisedStellar.siteRay c ℓ w' → Term.rename ν.forward w = w' := by
  obtain ⟨π, t, γ, μ, ⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩, hμ, -, hcases₁, -, -, -⟩ := h₁
  obtain ⟨π₂, t₂, σ, σ', μ₂, ⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩, hμ₂, hσσ, -, -, hcases₂⟩ := h₂
  have hππ : π₂ = π := by
    obtain rfl := arrow_ray_unique hA hf hp₂ hp₁
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp₂.symm.trans hp₁))).2.2
  have htt : t₂ = t := by
    obtain rfl := arrow_ray_unique hA hf hq₂ hq₁
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hq₂.symm.trans hq₁))).2.2
  rw [hππ] at hσσ hcases₂
  rw [htt] at hcases₂
  have hsub := hdet p₁ q₁ π t hp₁ hq₁
  obtain ⟨ν, hν⟩ := exists_perm_of_renamings π hμ hμ₂
  have hπ : Term.rename ν.forward (Term.subst γ π) = Term.subst σ π := by
    rw [SourceDualDescent.rename_subst]
    exact Term.subst_congr_hasVar _ _ hν
  have ht : Term.rename ν.forward (Term.subst γ t) = Term.subst σ t := by
    rw [SourceDualDescent.rename_subst]
    exact Term.subst_congr_hasVar _ _ fun y hy => hν y (hsub y hy)
  have ht' : Term.subst σ t = Term.subst σ' t :=
    Term.subst_congr_hasVar _ _ fun y hy => eq_of_subst_eq_of_hasVar hσσ (hsub y hy)
  refine ⟨ν, fun j j' c ℓ w w' hj hj' => ?_⟩
  have e₁ : (c = true ∧ ℓ = rootSite 0 ∧ w = Term.subst γ π) ∨
      (c = false ∧ ℓ = rootSite 3 ∧ w = pairTerm (Term.subst γ t) (Term.subst γ t)) := by
    rcases hcases₁ j with h | h | ⟨hpl, -⟩
    · rw [hj] at h
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
      exact .inl ⟨rfl, rfl, rfl⟩
    · rw [hj] at h
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
      exact .inr ⟨rfl, rfl, rfl⟩
    · rw [hj] at hpl
      exact absurd hpl LocalisedStellar.siteRay_not_plain
  have e₂ : (c = true ∧ ℓ = rootSite 0 ∧ w' = Term.subst σ π) ∨
      (c = false ∧ ℓ = rootSite 3 ∧ w' = pairTerm (Term.subst σ t) (Term.subst σ' t)) := by
    rcases hcases₂ j' with h | h
    · rw [hj'] at h
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
      exact .inl ⟨rfl, rfl, rfl⟩
    · rw [hj'] at h
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
      exact .inr ⟨rfl, rfl, rfl⟩
  rcases e₁ with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rcases e₂ with ⟨h1, -, rfl⟩ | ⟨h1, -, rfl⟩
  · exact hπ
  · cases h1
  · cases h1
  · rw [rename_pairTerm, ht, ht']

/-- **Stars of the `×` pair through one determinate star with no pad are variants** (support;
ledger S0.exec; DT report l. 294; TFb report l. 314, "(f×f)∘Diag ~ps Diag∘f: 80/80"): both have the
shape with the output `(3, [])`, their rays are all site rays, and one permutation matches their
payloads (`prodStars_payloads`). -/
theorem prodStars_variant (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat}
    {e₁ e₂ : RawStar signature} (h₁ : DiagOutNF f k e₁) (h₂ : DiagInNF f k e₂)
    (hdet : ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x)
    (hpad : ∀ p r, f.rayRef k p = some r → ¬ PlainTerm r) : e₁.Variant e₂ := by
  obtain ⟨ν, hν⟩ := prodStars_payloads hA hf h₁ h₂ hdet
  obtain ⟨π, t, γ, μ, -, -, -, hsh₁, hcases₁, -, -, -⟩ := h₁
  obtain ⟨π₂, t₂, σ, σ', μ₂, -, -, -, -, -, hsh₂, hcases₂⟩ := h₂
  refine variant_of_starShape_sites hsh₁ hsh₂ (fun j => ?_) (fun j => ?_) ν hν
  · rcases hcases₁ j with h | h | ⟨-, p, r, hr, hpl⟩
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩
    · exact absurd hpl (hpad p r hr)
  · rcases hcases₂ j with h | h
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩

/-- **Stars of the `×` pair through one determinate star are variants once their plain rays are
erased** (support; ledger S0.exec; VDT report l. 291, "Each pair is ~E iff no output has a fresh
variable"): pads allowed, the erased stars have the shape, only site rays, and the same permutation
matches their payloads. -/
theorem prodStars_variant_erased (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k : Nat} {e₁ e₂ : RawStar signature} (h₁ : DiagOutNF f k e₁) (h₂ : DiagInNF f k e₂)
    (hdet : ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x) :
    (LocalisedStellar.eraseStar e₁).Variant (LocalisedStellar.eraseStar e₂) := by
  obtain ⟨ν, hν⟩ := prodStars_payloads hA hf h₁ h₂ hdet
  obtain ⟨π, t, γ, μ, -, -, -, hsh₁, hcases₁, -, -, -⟩ := h₁
  obtain ⟨π₂, t₂, σ, σ', μ₂, -, -, -, -, -, hsh₂, hcases₂⟩ := h₂
  have hkeep : ∀ c ℓ w, (fun t => ¬ PlainTerm t) (LocalisedStellar.siteRay c ℓ w) :=
    fun _ _ _ => LocalisedStellar.siteRay_not_plain
  refine variant_of_starShape_sites (hsh₁.starKeep hkeep) (hsh₂.starKeep hkeep)
    (isSiteRayPos_eraseStar fun i => ?_) (isSiteRayPos_eraseStar fun i => ?_) ν
    fun j j' c ℓ w w' hj hj' => ?_
  · rcases hcases₁ i with h | h | ⟨hpl, -⟩
    · exact .inl ⟨_, _, _, h⟩
    · exact .inl ⟨_, _, _, h⟩
    · exact .inr hpl
  · rcases hcases₂ i with h | h
    · exact .inl ⟨_, _, _, h⟩
    · exact .inl ⟨_, _, _, h⟩
  · obtain ⟨i, hi, -⟩ := starKeep_ray j
    obtain ⟨i', hi', -⟩ := starKeep_ray j'
    exact hν i i' c ℓ w w' (hi.symm.trans hj) (hi'.symm.trans hj')

end ProdStars

/-! ## VDT's R1 in `×` form -/

section ProdLaws

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The executions of the `×` pair correspond, star by star, through the stars of `f`** (support;
ledger S0.exec): both are keyed one-to-one onto the stars of `f` by their normal forms
(`diagOut_bijection`, `diagIn_bijection`), so the first's bijection followed by the second's
inverse matches stars through one star of `f`. -/
theorem prodExecutions_bijection (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E₁ F E₂ : RawConstellation signature}
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E₁)
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    (hE₂ : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F
      E₂) :
    ∃ e : IndexBijection E₁.Occurrence E₂.Occurrence,
      ∀ o k, DiagOutNF f k (E₁.starAt o) → DiagInNF f k (E₂.starAt (e.forward o)) := by
  obtain ⟨e₁, he₁⟩ := diagOut_bijection O K hinh hA hB hf hne hE₁
  obtain ⟨e₂, he₂⟩ := diagIn_bijection O K hinh hA hB hf hne hF hE₂
  refine ⟨e₁.trans e₂.symm, fun o k h => ?_⟩
  have hk : Occurs f k := by
    obtain ⟨_, _, _, _, ⟨p, hp⟩, -⟩ := h
    exact RawConstellation.isSome_of_rayRef hp
  have h₁ : e₁.forward o = ⟨k, hk⟩ := (he₁ o ⟨k, hk⟩).mpr h
  show DiagInNF f k (E₂.starAt (e₂.backward (e₁.forward o)))
  rw [h₁]
  exact (he₂ (e₂.backward ⟨k, hk⟩) ⟨k, hk⟩).mp (e₂.rightInv _)

/-- **Each pair of executions of the `×` pair is `~ps` exactly when `f` is pad-free and literally
determinate** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire; VDT report §2, l. 291; DT
report §1.8 (e), ll. 292–294; TFb report l. 314; the review of #493, §3), pads allowed, for
non-empty R_c-shaped `f : A → B`, every execution `E₁` of `Diag_B ∘ f`, every `f × f` and every
execution `E₂` of `(f × f) ∘ Diag_A`: the stronger, per-pair form of R1's `×` pair on the nose.
(⇒) the correspondence of a `~ps` pair matches each star of `E₁` with the star of `E₂` through the
same star of `f` (`prodStars_of_starRel`); `~ps` keeps plain rays plain, and `E₂` has none, so that
star has no pad (`prodStars_padFree_of_starRel`; the pads count `p` against `0`); and a fresh output
variable would be shared after the copy and separated before it. (⇐) the stars through one star
are variants (`prodStars_variant`), and the stars of `f` key both executions one-to-one
(`prodExecutions_bijection`). -/
theorem prodPair_plainSiteEquivalent_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E₁ F E₂ : RawConstellation signature}
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E₁)
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    (hE₂ : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F
      E₂) :
    LocalisedStellar.PlainSiteEquivalent E₁ E₂ ↔
      PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  rw [determinate_iff_outputs hA hB hf]
  obtain ⟨n₁a, -, n₁c⟩ := diagOut_execution_nf O K hinh hA hB hf hne hE₁
  obtain ⟨n₂a, -, -⟩ := diagIn_execution_nf O K hinh hA hB hf hne hF hE₂
  constructor
  · intro h
    obtain ⟨e, he⟩ := LocalisedStellar.plainSiteEquivalent_iff.mp h
    have key : ∀ k, Occurs f k → (∀ p r, f.rayRef k p = some r → ¬ PlainTerm r) ∧
        ∀ p q π t, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
          f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
          ∀ x, t.HasVar x → π.HasVar x := fun k hk => by
      obtain ⟨o, ho⟩ := n₁c k hk
      obtain ⟨k', ho'⟩ := n₂a (e.forward o)
      obtain ⟨-, hdet⟩ := prodStars_of_starRel id (fun _ _ _ _ => Iff.rfl) hA hf ho ho' (he o)
      exact ⟨prodStars_padFree_of_starRel ho ho' (he o), hdet⟩
    exact ⟨fun k p r hr => (key k (RawConstellation.isSome_of_rayRef hr)).1 p r hr,
      fun k p q π t hp hq => (key k (RawConstellation.isSome_of_rayRef hp)).2 p q π t hp hq⟩
  · rintro ⟨hpad, hdet⟩
    obtain ⟨e, he⟩ := prodExecutions_bijection O K hinh hA hB hf hne hE₁ hF hE₂
    refine LocalisedStellar.plainSiteEquivalent_iff.mpr ⟨e, fun o => ?_⟩
    obtain ⟨k, ho⟩ := n₁a o
    exact starRel_of_variant (prodStars_variant hA hf ho (he o k ho) (hdet k) (hpad k))

/-- **Each pair of executions of the `×` pair is `~E` exactly when `f` is literally determinate**
(generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire; VDT report §2, l. 291: "Each pair is ~E
iff no output has a fresh variable"; the review of #493, §3: "For erasure, use the exact signed-ray
presentation with shared variables"), pads allowed, for non-empty R_c-shaped `f : A → B`, every
execution of `Diag_B ∘ f`, every `f × f` and every execution of `(f × f) ∘ Diag_A`: the per-pair
form of R1's `×` pair up to erasure. Erasure drops the pads, one copy in the first and none in the
second, so only the fresh output variables count (`prodStars_of_starRel` with the erasure, and
`prodStars_variant_erased`). -/
theorem prodPair_erasedEquivalent_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E₁ F E₂ : RawConstellation signature}
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E₁)
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    (hE₂ : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F
      E₂) :
    LocalisedStellar.ErasedEquivalent E₁ E₂ ↔
      Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  rw [determinate_iff_outputs hA hB hf]
  obtain ⟨n₁a, -, n₁c⟩ := diagOut_execution_nf O K hinh hA hB hf hne hE₁
  obtain ⟨n₂a, -, -⟩ := diagIn_execution_nf O K hinh hA hB hf hne hF hE₂
  constructor
  · intro h k p q π t hp hq
    obtain ⟨e, he⟩ := LocalisedStellar.erasedEquivalent_iff_stars.mp h
    obtain ⟨o, ho⟩ := n₁c k (RawConstellation.isSome_of_rayRef hp)
    obtain ⟨k', ho'⟩ := n₂a (e.forward o)
    exact (prodStars_of_starRel LocalisedStellar.eraseStar (fun _ _ _ _ => eraseStar_siteRay_iff)
      hA hf ho ho' (LocalisedStellar.eStar_iff.mp (he o))).2 p q π t hp hq
  · intro hdet
    obtain ⟨e, he⟩ := prodExecutions_bijection O K hinh hA hB hf hne hE₁ hF hE₂
    refine LocalisedStellar.erasedEquivalent_iff_stars.mpr ⟨e, fun o => ?_⟩
    obtain ⟨k, ho⟩ := n₁a o
    exact LocalisedStellar.eStar_iff.mpr
      (starRel_of_variant (prodStars_variant_erased hA hf ho (he o k ho) (hdet k)))

/-- **VDT's R1 in `×` form, on the nose** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire,
L.hMGU; VDT report §2, l. 291; the review of #493, §3): with principal unifiers, for a non-empty
R_c-shaped `f : A → B`, pads allowed, every execution of `Diag_B ∘ f` is `~ps` to every execution of
`(f × f) ∘ Diag_A`, for every `f × f`, iff `f` is pad-free and literally determinate: the per-pair
form (`prodPair_plainSiteEquivalent_iff`), at executions that exist
(`copyLawProduct_executions`). -/
theorem copy_law_prod_literal (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    (∀ E₁ F E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        LocalisedStellar.PlainSiteEquivalent E₁ E₂) ↔
      PadFree f ∧ Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  obtain ⟨⟨⟨E₁, hE₁⟩, -⟩, ⟨F, hF⟩, hE₂ex⟩ := copyLawProduct_executions hMGU O K hinh hA hB hf hne
  obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
  exact ⟨fun h => (prodPair_plainSiteEquivalent_iff O K hinh hA hB hf hne hE₁ hF hE₂).mp
      (h E₁ F E₂ hE₁ hF hE₂),
    fun h E₁ F E₂ hE₁ hF hE₂ =>
      (prodPair_plainSiteEquivalent_iff O K hinh hA hB hf hne hE₁ hF hE₂).mpr h⟩

/-- **VDT's R1 in `×` form, up to erasure** (generated; ledger G1.D4, given S0.*, S1.syntax,
S1.wire, L.hMGU; VDT report §2, l. 291; the review of #493, §3): with principal unifiers, for a
non-empty R_c-shaped `f : A → B`, pads allowed, every execution of `Diag_B ∘ f` is `~E` to every
execution of `(f × f) ∘ Diag_A`, for every `f × f`, iff `f` is literally determinate: the per-pair
form (`prodPair_erasedEquivalent_iff`), at executions that exist (`copyLawProduct_executions`). -/
theorem copy_law_prod_erased (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    (∀ E₁ F E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        LocalisedStellar.ErasedEquivalent E₁ E₂) ↔
      Determinate (arrowLocation κ a b) (arrowPlacement a b) f := by
  obtain ⟨⟨⟨E₁, hE₁⟩, -⟩, ⟨F, hF⟩, hE₂ex⟩ := copyLawProduct_executions hMGU O K hinh hA hB hf hne
  obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
  exact ⟨fun h => (prodPair_erasedEquivalent_iff O K hinh hA hB hf hne hE₁ hF hE₂).mp
      (h E₁ F E₂ hE₁ hF hE₂),
    fun h E₁ F E₂ hE₁ hF hE₂ =>
      (prodPair_erasedEquivalent_iff O K hinh hA hB hf hne hE₁ hF hE₂).mpr h⟩

/-- **Every execution of `(f × f) ∘ Diag_A` is pad-free** (support; ledger S0.exec; VDT report
l. 201: "DT's f×f drops it"): each star has the `Diag_A` normal form, whose rays are site rays. -/
theorem diagIn_padFree (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F E : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    PadFree E := by
  obtain ⟨n₂a, -, -⟩ := diagIn_execution_nf O K hinh hA hB hf hne hF hE
  intro k p r hr hpl
  have hk : (E k).isSome = true := RawConstellation.isSome_of_rayRef hr
  obtain ⟨k', hk'⟩ := n₂a ⟨k, hk⟩
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hcases⟩ := hk'
  have hEs : E k = some (E.starAt ⟨k, hk⟩) := (Option.some_get hk).symm
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hEs p).symm.trans hr)
  rcases hcases i with h | h <;> rw [hi] at h <;> rw [h] at hpl <;>
    exact LocalisedStellar.siteRay_not_plain hpl

/-- **An execution of `Diag_B ∘ f` is pad-free only if `f` is** (support; ledger S0.exec; VDT report
l. 201: "Diag∘f keeps the pad"): a pad of a star of `f` survives, renamed and plain, in the star of
the execution through it. -/
theorem padFree_of_diagOut (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E)
    (h : PadFree E) : PadFree f := by
  obtain ⟨-, -, n₁c⟩ := diagOut_execution_nf O K hinh hA hB hf hne hE
  intro k p r hr hpl
  obtain ⟨o, ho⟩ := n₁c k (RawConstellation.isSome_of_rayRef hr)
  obtain ⟨_, _, γ, μ, -, -, hμ, -, -, -, -, hpads⟩ := ho
  obtain ⟨j, hj⟩ := hpads p r hr hpl
  have hEs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
  exact h o.val j.val _ (by rw [rayRef_eq_rayAt hEs, starRayAt_val, hj])
    (plainTerm_subst_of_inv hμ hpl)

end ProdLaws

/-- **`copyLawLiteralErased` holds** (generated; ledger G1.D4; VDT report §2, l. 291): over the
generated sorts (`SortOracle.gen`, `SortCode.gen`, `sortInhabited_gen`), its `⅋` pair
(`copyLawLiteralErased_par`) and its `×` pair (`copy_law_prod_literal`, `copy_law_prod_erased`). -/
theorem copyLawLiteralErased_holds : copyLawLiteralErased := by
  intro hMGU κ a b A B hA hB f hf hne
  exact ⟨fun ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o =>
      copyLawLiteralErased_par hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o,
    copy_law_prod_literal hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne,
    copy_law_prod_erased hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne⟩

end TranscendentalSyntax.MLL.CaseTyped
