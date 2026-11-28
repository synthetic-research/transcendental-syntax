import Probe.R00BridgeStatements

/-!
# Research probe (#58, C3): the bridge from `Fam_×(M)` to `C`, the basic statements proved

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

Proofs of the basic statements of `Probe/R00BridgeStatements.lean`, as stated there; that file is
not edited. Its transfer and its transported theorems (`CarrableTransferStatement`, the F3.4, F3.6
and F3.7 statements, and `IndexDotXPullbackOrNoConeStatement`) are not proved here. Of its
section 4, only the two statements on `groundSigma` are.

1. **(a) The identification** of L2's `FamHom` with L4's `Hom`.
   - `ctxOfList_spec : CtxOfListStatement`. The first equation is core's `List.ofFn_getElem`. The
     second is propositional: the lengths by `List.length_ofFn`, the sorts by
     `List.getElem_ofFn`, joined by `bb_ctx_ext`. The third is `List.length_pos_iff`.
   - `mIffInM : MIffInMStatement`. `M` and `InM` have one shape, and L4's `OneVar` is L2's
     `IsUnary` (`bb_oneVar_iff_isUnary`, through L4's `ProbeFamM.hasVar_iff_main`).
   - `homFamHom_bijection : HomFamHomBijectionStatement` and
     `homFamHom_functor : HomFamHomFunctorStatement`, both by `rfl`: the data agree on the nose,
     the typings are proofs, and `inst w t` is `substX t w` by definition (`inst_eq_substX`).
2. **Every object of `C` is reusable**:
   `everyObjectReusable hMGU : EveryObjectReusableStatement hMGU`. The laws of an object are a
   commutative `⅋`-comonoid on classes, and representatives form one in L1's sense
   (`exists_commParComonoid_of_isComonoid`). L1's `d4`, (ii) ⇒ (iii), makes the carrier a `⅋` of
   negative literals, and `isNegPar_iff_L1` with `isReusable_iff` concludes.
3. **(b) Essential surjectivity.**
   - `leafAtoms_spec : LeafListStatement`, by induction. `leafAtoms` is nonempty on every formula,
     not only on a `⅋` of negative literals (`bb_leafAtoms_ne_nil`).
   - `negParIsoFamObj hMGU : NegParIsoFamObjStatement hMGU`, by induction on `IsNegPar`: the
     identity at a literal, and at `B ⅋ C` the uniqueness of products (`bb_iso_famObj_append`).
   - `reusableIsoFamObj hMGU : ReusableIsoFamObjStatement hMGU`, its corollary.
4. **`groundSigma` on `FamHom`.** `famGroundSigma_exists : FamGroundSigmaExistsStatement`, with the
   explicit hom `bb_famGroundSigma`, whose typing at `k₀` is L4's `M.of_ground` read on `InM`
   (`bb_inM_of_ground`); and `famGroundSigma_matches : FamGroundSigmaMatchesStatement`.

**The categorical lemmas**, on the binary products of `C`, in `CHom` terms. Past the reading of
`IsProductIn`, they use `CHom.comp`, `CHom.id` and the category laws only.
- `bb_IsProd p₁ p₂`: `P`, with `p₁` and `p₂`, is a product, the pairing existing and unique. L2's
  `IsProductIn` gives one (`bb_isProd_of_isProductIn`).
- An isomorphism cancels on the left (`bb_cancel_left`). A product stays one after isomorphisms on
  its factors (`bb_isProd_postIso`). Two products of the same factors are isomorphic
  (`bb_isProd_iso`).
- A product of a product is a product of the regrouped factors: if `P = A × Q`, `Q = B × C` and
  `T = A × B`, then `P = T × C` (`bb_isProd_assoc`).
- So `famObj ((i :: l) ++ (j :: l'))` is a product of `famObj (i :: l)` and `famObj (j :: l')`
  (`bb_famObj_append_isProd`, by induction on `l`), the step at `B ⅋ C` above.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## 1. (a) The identification of `FamHom` with L4's `Hom` -/

section Identification

/-- **Two families are equal** when their lengths are and their sorts agree along the cast. -/
theorem bb_ctx_ext {Γ Γ' : ProbeFamM.Ctx} (h : Γ.len = Γ'.len)
    (hs : ∀ j : Fin Γ.len, Γ.sort j = Γ'.sort (Fin.cast h j)) : Γ = Γ' := by
  obtain ⟨n, s⟩ := Γ
  obtain ⟨n', s'⟩ := Γ'
  obtain rfl : n = n' := h
  exact congrArg (ProbeFamM.Ctx.mk n) (funext hs)

/-- **`CtxOfListStatement`**: `ctxOfList` and `listOfCtx` are inverse, and `ctxOfList l` is an
object of `Fam_×(M)` exactly when `l ≠ []`. The first equation is core's `List.ofFn_getElem`. The
second is propositional (`bb_ctx_ext`, with `List.length_ofFn` and `List.getElem_ofFn`). The third
is `List.length_pos_iff`. -/
theorem ctxOfList_spec : CtxOfListStatement :=
  ⟨fun _ => List.ofFn_getElem,
    fun _ => bb_ctx_ext List.length_ofFn fun _ => List.getElem_ofFn _,
    fun _ => List.length_pos_iff⟩

/-- **L4's `OneVar` is L2's `IsUnary`**: the two notions of occurrence agree
(`ProbeFamM.hasVar_iff_main`). -/
theorem bb_oneVar_iff_isUnary (b : Term signature) : ProbeFamM.OneVar b ↔ IsUnary b :=
  ⟨fun h => ⟨h.1, fun v hv => h.2 v (ProbeFamM.hasVar_iff_main.mpr hv)⟩,
    fun h => ⟨h.1, fun y hy => h.2 y (ProbeFamM.hasVar_iff_main.mp hy)⟩⟩

/-- **`MIffInMStatement`**: L4's `M` is L2's `InM`. The two definitions have one shape, and their
unary terms agree (`bb_oneVar_iff_isUnary`). -/
theorem mIffInM : MIffInMStatement := by
  intro i i' t
  constructor
  · rintro (h | ⟨b, hb, e⟩)
    · exact .inl h
    · exact .inr ⟨b, (bb_oneVar_iff_isUnary b).mp hb, e⟩
  · rintro (h | ⟨b, hb, e⟩)
    · exact .inl h
    · exact .inr ⟨b, (bb_oneVar_iff_isUnary b).mpr hb, e⟩

/-- **`HomFamHomBijectionStatement`**: `homOfFamHom` and `famHomOfHom` are inverse, both ways by
`rfl`. The data are the same on the nose, and the typings are proofs. -/
theorem homFamHom_bijection : HomFamHomBijectionStatement :=
  fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- **`HomFamHomFunctorStatement`**: the identification preserves identities and composition, by
`rfl`. The composites take output `k` from input `φ_f (φ_g k)`, with the terms
`substX (t_g k) (t_f (φ_g k))` and `inst (t_f (φ_g k)) (t_g k)`, which are one term by definition
(`inst_eq_substX`). -/
theorem homFamHom_functor : HomFamHomFunctorStatement :=
  fun _ => ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩

end Identification

/-! ## 2. Every object of `C` is reusable -/

/-- **`EveryObjectReusableStatement`**: every object of `C` is reusable, so the stage class
`IsReusable hMGU` is all of `C`'s objects. The laws of `Z` give a commutative `⅋`-comonoid in L1's
sense on representatives (`exists_commParComonoid_of_isComonoid`); L1's `d4`, (ii) ⇒ (iii), makes
`Z.carrier` a `⅋` of negative literals; `isNegPar_iff_L1` and `isReusable_iff` conclude. -/
theorem everyObjectReusable : EveryObjectReusableStatement hMGU := fun Z => by
  obtain ⟨δ₀, ε₀, -, -, -, -, hc⟩ := exists_commParComonoid_of_isComonoid hMGU Z.laws
  exact (isReusable_iff hMGU Z).mpr (isNegPar_iff_L1.mpr
    ((TranscendentalSyntax.MLL.ProbeR00.d4 hMGU Z.carrier).2.1.mp ⟨δ₀, ε₀, hc⟩))

/-! ## 3. (b) Essential surjectivity -/

section Leaves

/-- **`leafAtoms` has one entry per leaf route.** -/
theorem bb_leafAtoms_length : ∀ A : Formula, (leafAtoms A).length = A.leafRoutes.length
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [leafAtoms, Formula.leafRoutes, List.length_append, List.length_map,
        bb_leafAtoms_length a, bb_leafAtoms_length b]
  | .par a b => by
      simp only [leafAtoms, Formula.leafRoutes, List.length_append, List.length_map,
        bb_leafAtoms_length a, bb_leafAtoms_length b]

/-- **`leafAtoms` is nonempty on every formula**, not only on a `⅋` of negative literals. -/
theorem bb_leafAtoms_ne_nil : ∀ A : Formula, leafAtoms A ≠ []
  | .atom _ => List.cons_ne_nil _ _
  | .negAtom _ => List.cons_ne_nil _ _
  | .tensor a _ => fun h => bb_leafAtoms_ne_nil a (List.append_eq_nil_iff.mp h).1
  | .par a _ => fun h => bb_leafAtoms_ne_nil a (List.append_eq_nil_iff.mp h).1

/-- **`leafAtoms` inverts `parList` on nonempty lists.** -/
theorem bb_leafAtoms_parList : ∀ (i : Nat) (l : List Nat), leafAtoms (parList (i :: l)) = i :: l
  | _, [] => rfl
  | i, j :: l => by
      show [i] ++ leafAtoms (parList (j :: l)) = i :: j :: l
      rw [bb_leafAtoms_parList j l]
      rfl

/-- **`LeafListStatement`**: `leafAtoms` has one entry per leaf route (`bb_leafAtoms_length`), is
nonempty (`bb_leafAtoms_ne_nil`, on every formula), and inverts `parList` on nonempty lists
(`bb_leafAtoms_parList`). -/
theorem leafAtoms_spec : LeafListStatement :=
  ⟨bb_leafAtoms_length, fun A _ => bb_leafAtoms_ne_nil A, bb_leafAtoms_parList⟩

end Leaves

/-! ### Binary products of `C`, in `CHom` terms -/

section Products

variable {hMGU}

/-- **`P`, with `p₁ : P → X` and `p₂ : P → Y`, is a product of `X` and `Y` in `C`**: every pair of
comonoid morphisms into `X` and `Y` factors through `p₁` and `p₂`, and the factorisation is
unique. -/
def bb_IsProd {P X Y : CObj (admStar hMGU)} (p₁ : CHom hMGU P X) (p₂ : CHom hMGU P Y) : Prop :=
  (∀ (Z : CObj (admStar hMGU)) (f : CHom hMGU Z X) (g : CHom hMGU Z Y),
      ∃ h : CHom hMGU Z P, p₁.comp h = f ∧ p₂.comp h = g) ∧
    ∀ (Z : CObj (admStar hMGU)) (h h' : CHom hMGU Z P),
      p₁.comp h = p₁.comp h' → p₂.comp h = p₂.comp h' → h = h'

/-- **L2's `IsProductIn`, in `CHom` terms**, as `fam_pair_exists` and `fam_pair_ext` read it on
`famObj`. -/
theorem bb_isProd_of_isProductIn {X Y P : CObj (admStar hMGU)}
    {p₁ : (admStar hMGU).Hom [(admStar hMGU).dual P.carrier, X.carrier]}
    {p₂ : (admStar hMGU).Hom [(admStar hMGU).dual P.carrier, Y.carrier]}
    (h : IsProductIn X Y P p₁ p₂) :
    bb_IsProd (⟨p₁, h.1⟩ : CHom hMGU P X) (⟨p₂, h.2.1⟩ : CHom hMGU P Y) := by
  refine ⟨fun Z f g => ?_, fun Z k k' e₁ e₂ => ?_⟩
  · obtain ⟨p, hp, e₁, e₂, -⟩ := h.2.2 Z f.1 g.1 f.2 g.2
    exact ⟨⟨p, hp⟩, Subtype.ext e₁, Subtype.ext e₂⟩
  · obtain ⟨p, -, -, -, hu⟩ :=
      h.2.2 Z _ _ (CHom.comp ⟨p₁, h.1⟩ k).2 (CHom.comp ⟨p₂, h.2.1⟩ k).2
    exact Subtype.ext ((hu k.1 k.2 rfl rfl).trans
      (hu k'.1 k'.2 (congrArg Subtype.val e₁).symm (congrArg Subtype.val e₂).symm).symm)

/-- **The identity is an isomorphism.** -/
theorem bb_isIso_id (X : CObj (admStar hMGU)) : CIsIso (CHom.id X) :=
  ⟨CHom.id X, CHom.id_comp _, CHom.id_comp _⟩

/-- **An isomorphism cancels on the left.** -/
theorem bb_cancel_left {X Y Z : CObj (admStar hMGU)} {u : CHom hMGU Y Z} (hu : CIsIso u)
    {a b : CHom hMGU X Y} (e : u.comp a = u.comp b) : a = b := by
  obtain ⟨u', -, hu₂⟩ := hu
  rw [← CHom.id_comp a, ← CHom.id_comp b, ← hu₂, ← CHom.comp_assoc, ← CHom.comp_assoc, e]

/-- **A product stays one after isomorphisms on its factors**: if `P` is a product of `X` and `Y`,
with `p₁` and `p₂`, and `u : X → X′` and `v : Y → Y′` are isomorphisms, then `P` is a product of
`X′` and `Y′`, with `u ∘ p₁` and `v ∘ p₂`. -/
theorem bb_isProd_postIso {X Y X' Y' P : CObj (admStar hMGU)} {p₁ : CHom hMGU P X}
    {p₂ : CHom hMGU P Y} (hP : bb_IsProd p₁ p₂) {u : CHom hMGU X X'} {v : CHom hMGU Y Y'}
    (hu : CIsIso u) (hv : CIsIso v) : bb_IsProd (u.comp p₁) (v.comp p₂) := by
  refine ⟨fun Z f g => ?_, fun Z h h' e₁ e₂ => hP.2 Z h h' ?_ ?_⟩
  · obtain ⟨u', hu₁, -⟩ := hu
    obtain ⟨v', hv₁, -⟩ := hv
    obtain ⟨h, e₁, e₂⟩ := hP.1 Z (u'.comp f) (v'.comp g)
    refine ⟨h, ?_, ?_⟩
    · rw [← CHom.comp_assoc, e₁, CHom.comp_assoc, hu₁, CHom.id_comp]
    · rw [← CHom.comp_assoc, e₂, CHom.comp_assoc, hv₁, CHom.id_comp]
  · rw [← CHom.comp_assoc, ← CHom.comp_assoc] at e₁
    exact bb_cancel_left hu e₁
  · rw [← CHom.comp_assoc, ← CHom.comp_assoc] at e₂
    exact bb_cancel_left hv e₂

/-- **Two products of the same factors are isomorphic**: the uniqueness of products up to
isomorphism. -/
theorem bb_isProd_iso {X Y P Q : CObj (admStar hMGU)} {p₁ : CHom hMGU P X} {p₂ : CHom hMGU P Y}
    {q₁ : CHom hMGU Q X} {q₂ : CHom hMGU Q Y} (hP : bb_IsProd p₁ p₂) (hQ : bb_IsProd q₁ q₂) :
    ∃ θ : CHom hMGU P Q, CIsIso θ := by
  obtain ⟨θ, eθ₁, eθ₂⟩ := hQ.1 P p₁ p₂
  obtain ⟨η, eη₁, eη₂⟩ := hP.1 Q q₁ q₂
  refine ⟨θ, η, hQ.2 Q _ _ ?_ ?_, hP.2 P _ _ ?_ ?_⟩
  · rw [CHom.comp_assoc, eθ₁, eη₁, CHom.comp_id]
  · rw [CHom.comp_assoc, eθ₂, eη₂, CHom.comp_id]
  · rw [CHom.comp_assoc, eη₁, eθ₁, CHom.comp_id]
  · rw [CHom.comp_assoc, eη₂, eθ₂, CHom.comp_id]

/-- **A product of a product is a product of the regrouped factors**: if `P` is a product of `A`
and `Q` (with `a`, `q`), `Q` one of `B` and `C` (with `b`, `c`), and `T` one of `A` and `B`, then
`P` is a product of `T` and `C`, with the pairing `⟨a, b ∘ q⟩ : P → T` and `c ∘ q`. -/
theorem bb_isProd_assoc {A B C P Q T : CObj (admStar hMGU)} {a : CHom hMGU P A}
    {q : CHom hMGU P Q} (hP : bb_IsProd a q) {b : CHom hMGU Q B} {c : CHom hMGU Q C}
    (hQ : bb_IsProd b c) {t₁ : CHom hMGU T A} {t₂ : CHom hMGU T B} (hT : bb_IsProd t₁ t₂) :
    ∃ r : CHom hMGU P T, bb_IsProd r (c.comp q) := by
  obtain ⟨r, er₁, er₂⟩ := hT.1 P a (b.comp q)
  refine ⟨r, fun Z f g => ?_, fun Z h h' e₁ e₂ => ?_⟩
  · obtain ⟨k, ek₁, ek₂⟩ := hQ.1 Z (t₂.comp f) g
    obtain ⟨h, eh₁, eh₂⟩ := hP.1 Z (t₁.comp f) k
    refine ⟨h, hT.2 Z _ _ ?_ ?_, ?_⟩
    · rw [CHom.comp_assoc, er₁, eh₁]
    · rw [CHom.comp_assoc, er₂, ← CHom.comp_assoc, eh₂, ek₁]
    · rw [← CHom.comp_assoc, eh₂, ek₂]
  · have ea : a.comp h = a.comp h' := by
      rw [← er₁, ← CHom.comp_assoc, ← CHom.comp_assoc, e₁]
    have eb : b.comp (q.comp h) = b.comp (q.comp h') := by
      rw [CHom.comp_assoc, CHom.comp_assoc, ← er₂, ← CHom.comp_assoc, ← CHom.comp_assoc, e₁]
    have ec : c.comp (q.comp h) = c.comp (q.comp h') := by
      rw [CHom.comp_assoc, CHom.comp_assoc]
      exact e₂
    exact hP.2 Z h h' ea (hQ.2 Z _ _ eb ec)

end Products

/-- **`famObj ((i :: l) ++ (j :: l'))` is a product of `famObj (i :: l)` and `famObj (j :: l')`**
in `C`, by induction on `l`.
- For `l = []`, `famObj (i :: j :: l')` is `Yᵢ × famObj (j :: l')` (`famObj_isProductIn`).
- For `k :: l`, `famObj (i :: k :: (l ++ j :: l'))` is `Yᵢ × famObj (k :: (l ++ j :: l'))`
  (`famObj_isProductIn`), that is `Yᵢ × (famObj (k :: l) × famObj (j :: l'))` by induction.
  `bb_isProd_assoc` regroups it as a product of `famObj (i :: k :: l) = Yᵢ × famObj (k :: l)`
  (`famObj_isProductIn`) and `famObj (j :: l')`. -/
theorem bb_famObj_append_isProd (j : Nat) (l' : List Nat) : ∀ (i : Nat) (l : List Nat),
    ∃ (p₁ : CHom hMGU (famObj hMGU ((i :: l) ++ j :: l')) (famObj hMGU (i :: l)))
      (p₂ : CHom hMGU (famObj hMGU ((i :: l) ++ j :: l')) (famObj hMGU (j :: l'))),
      bb_IsProd p₁ p₂
  | i, [] => ⟨famHead hMGU i j l', famTail hMGU i j l',
      bb_isProd_of_isProductIn (famObj_isProductIn hMGU i j l')⟩
  | i, k :: l => by
      obtain ⟨_, _, hQ⟩ := bb_famObj_append_isProd j l' k l
      obtain ⟨r, hr⟩ := bb_isProd_assoc
        (bb_isProd_of_isProductIn (famObj_isProductIn hMGU i k (l ++ j :: l'))) hQ
        (bb_isProd_of_isProductIn (famObj_isProductIn hMGU i k l))
      exact ⟨r, _, hr⟩

section EssentialSurjectivity

variable {hMGU}

/-- **The step at `B ⅋ C`**: a product of two objects isomorphic to `famObj lB` and `famObj lC`,
for nonempty `lB` and `lC`, is isomorphic to `famObj (lB ++ lC)` (`bb_famObj_append_isProd`,
`bb_isProd_postIso`, `bb_isProd_iso`). -/
theorem bb_iso_famObj_append {X Y P : CObj (admStar hMGU)} {p₁ : CHom hMGU P X}
    {p₂ : CHom hMGU P Y} (hP : bb_IsProd p₁ p₂) {lB lC : List Nat} (hB : lB ≠ []) (hC : lC ≠ [])
    {θB : CHom hMGU X (famObj hMGU lB)} (hθB : CIsIso θB)
    {θC : CHom hMGU Y (famObj hMGU lC)} (hθC : CIsIso θC) :
    ∃ θ : CHom hMGU P (famObj hMGU (lB ++ lC)), CIsIso θ := by
  cases lB with
  | nil => exact absurd rfl hB
  | cons i l =>
    cases lC with
    | nil => exact absurd rfl hC
    | cons j l' =>
      obtain ⟨_, _, hF⟩ := bb_famObj_append_isProd hMGU j l' i l
      exact bb_isProd_iso (bb_isProd_postIso hP hθB hθC) hF

end EssentialSurjectivity

/-- **`NegParIsoFamObjStatement`**: `negParObj A ≅ famObj (leafAtoms A)` in `C`, by induction on
`IsNegPar`.
- At a literal, the identity: `negParObj (.negAtom i)` is `famObj [i]` by definition.
- At `B ⅋ C`, `negParObj (B ⅋ C)` is a product of `negParObj B` and `negParObj C`
  (`fox_negPar_canonical`), and `famObj (leafAtoms B ++ leafAtoms C)` is one of
  `famObj (leafAtoms B)` and `famObj (leafAtoms C)` (`bb_famObj_append_isProd`). The induction
  hypotheses' isomorphisms and the uniqueness of products conclude (`bb_iso_famObj_append`).

The abstract result: products are unique up to isomorphism, also after isomorphisms on the
factors, and a product of products is a product of the regrouped factors (`bb_isProd_iso`,
`bb_isProd_postIso`, `bb_isProd_assoc`). -/
theorem negParIsoFamObj : NegParIsoFamObjStatement hMGU := by
  intro A hA
  induction hA with
  | negAtom i => exact ⟨CHom.id _, bb_isIso_id _⟩
  | par hB hC ihB ihC =>
    obtain ⟨θB, hθB⟩ := ihB
    obtain ⟨θC, hθC⟩ := ihC
    exact bb_iso_famObj_append (bb_isProd_of_isProductIn (fox_negPar_canonical hMGU hB hC))
      (bb_leafAtoms_ne_nil _) (bb_leafAtoms_ne_nil _) hθB hθC

/-- **`ReusableIsoFamObjStatement`**: every reusable object `negParObj A` is isomorphic to
`famObj (leafAtoms A)` (`negParIsoFamObj`), and `leafAtoms A` has the form `i :: l`
(`bb_leafAtoms_ne_nil`). -/
theorem reusableIsoFamObj : ReusableIsoFamObjStatement hMGU := by
  rintro _ ⟨A, hA, rfl⟩
  have h := negParIsoFamObj hMGU A hA
  generalize hl : leafAtoms A = L at h
  cases L with
  | nil => exact absurd hl (bb_leafAtoms_ne_nil A)
  | cons i l =>
    obtain ⟨θ, hθ⟩ := h
    exact ⟨i, l, θ, hθ⟩

/-! ## 4. `groundSigma` on `FamHom` -/

section GroundSigma

/-- **A ground element of `M(i, i′)` lies in every `M(j, i′)`**: L4's `ProbeFamM.M.of_ground`, read
on L2's `InM`. -/
theorem bb_inM_of_ground {i i' : Nat} {t : Term signature} (h : InM i i' t)
    (hg : FreeTermLifts.Ground t) (j : Nat) : InM j i' t := by
  rcases h with ⟨-, rfl⟩ | ⟨b, hb, rfl⟩
  · exact absurd rfl (hg 0)
  · exact .inr ⟨b, hb, rfl⟩

/-- **The attachment of `bb_famGroundSigma`**: the output `k₀` from the new last input `★`, at
position `δs.length`, and every other output `k` from `f.φ k`. -/
def bb_groundAtt {δs γs : List Nat} (f : FamHom δs γs) (k₀ k : Fin γs.length) :
    Fin (δs ++ [0]).length :=
  if k = k₀ then ⟨δs.length, by simp⟩ else ⟨(f.φ k).val, by simp; omega⟩

/-- **The values of `bb_groundAtt`**, those that `IsFamGroundSigma` asks for. -/
theorem bb_groundAtt_val {δs γs : List Nat} (f : FamHom δs γs) (k₀ k : Fin γs.length) :
    (bb_groundAtt f k₀ k).val = if k = k₀ then δs.length else (f.φ k).val := by
  by_cases h : k = k₀
  · rw [bb_groundAtt, ite_eq_left h, ite_eq_left h]
  · rw [bb_groundAtt, ite_eq_right h, ite_eq_right h]

/-- **The sort of the new last input `★`** is `0`. -/
theorem bb_getElem_groundAtt_self {δs γs : List Nat} (f : FamHom δs γs) (k₀ : Fin γs.length) :
    (δs ++ [0])[bb_groundAtt f k₀ k₀] = 0 := by
  simp [bb_groundAtt]

/-- **Away from `k₀`, the sort of the input** is that of `f.φ k` in `δs`. -/
theorem bb_getElem_groundAtt_ne {δs γs : List Nat} (f : FamHom δs γs) {k₀ k : Fin γs.length}
    (h : k ≠ k₀) : (δs ++ [0])[bb_groundAtt f k₀ k] = δs[f.φ k] := by
  simp [bb_groundAtt, h, List.getElem_append_left]

/-- **L4's `groundSigma`, built on `FamHom`**: `σ : δs ++ [0] → γs` with the attachment
`bb_groundAtt` and `f`'s terms. Its typing at `k₀` is `bb_inM_of_ground`, elsewhere `f`'s. -/
def bb_famGroundSigma {δs γs : List Nat} (f : FamHom δs γs) (k₀ : Fin γs.length)
    (hg : FreeTermLifts.Ground (f.t k₀)) : FamHom (δs ++ [0]) γs where
  φ := bb_groundAtt f k₀
  t := f.t
  typed k := by
    by_cases h : k = k₀
    · rw [h, bb_getElem_groundAtt_self]
      exact bb_inM_of_ground (f.typed k₀) hg 0
    · rw [bb_getElem_groundAtt_ne f h]
      exact f.typed k

/-- **`FamGroundSigmaExistsStatement`**: at a ground output `k₀`, `bb_famGroundSigma f k₀` is
`IsFamGroundSigma f k₀`, by `bb_groundAtt_val` and by definition. Its typing at `k₀` is L4's
`M.of_ground` read on `InM` (`bb_inM_of_ground`). -/
theorem famGroundSigma_exists : FamGroundSigmaExistsStatement :=
  fun _ _ f k₀ hg => ⟨bb_famGroundSigma f k₀ hg, fun k => bb_groundAtt_val f k₀ k, fun _ => rfl⟩

/-- **`FamGroundSigmaMatchesStatement`**: `IsFamGroundSigma` is L4's `groundSigma` through
`homOfFamHom`. The value of L4's attachment at `k₀` is `(star E).val = E.len + 0`, that is
`δs.length`; elsewhere it is `(Fin.castAdd 1 (f.φ k)).val = (f.φ k).val`. The terms agree by
definition. -/
theorem famGroundSigma_matches : FamGroundSigmaMatchesStatement := by
  intro hM δs γs f k₀ hg σ
  have hatt : ∀ k : Fin γs.length,
      ((ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg).att k).val =
        if k = k₀ then δs.length else (f.φ k).val := by
    intro k
    show (if k = k₀ then ProbeFamM.star (ctxOfList δs) else
      Fin.castAdd 1 ((homOfFamHom hM f).att k)).val = _
    by_cases h : k = k₀
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => (h₁ k).trans (hatt k).symm, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun k => (h₁ k).trans (hatt k), h₂⟩⟩

end GroundSigma

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
