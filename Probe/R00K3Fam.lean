import Probe.R00UnaryK3

/-!
# Research probe (#58, C3): K3 for one input, `C(Yᵢ, Y_{l₀} ⅋ ⋯ ⅋ Y_{lₙ}) ≅ Fam_×(M)([i], l)`

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

K3 on the literals (`Probe/R00UnaryK3.lean`: `unaryF : M(i, i′) → C(Yᵢ, Yᵢ′)` is a bijection)
extends to a nonempty family of outputs, through the products of `C`.

- **The objects** (`parList`, `famObj`): for a list `l` of indices, the right-nested `⅋` of the
  negative literals `X_{lₖ}^⊥`, with its reusable structure (`negParObj`). `famObj [i]` is `Yᵢ`
  by definition (`famObj_singleton`). `parList []` is a junk value; a family is written `i :: l`,
  so it is nonempty by its shape. `CHom X Y` is the type of the comonoid morphisms `X → Y`, with
  `CHom.comp`, `CHom.id` and the category laws.
- **The projections** (`famProj`): on `[i]` the identity; on `i :: j :: l`, Fox's `π₁` at
  position `0`, and `famProj (j :: l) k ∘ π₂` at position `k + 1` (`famProj_nil`, `famProj_zero`,
  `famProj_succ`, all by definition). They are comonoid morphisms because the reusable object on
  `Xᵢ^⊥ ⅋ A` is a product of `Yᵢ` and that on `A`, with Fox's projections
  (`fox_negPar_canonical`, `famObj_isProductIn`).
- **Products of literals** (`famProj_injective`, `famProj_surjective`, `famObj_isProduct`): for
  every object `Z`, `h ↦ (k ↦ famProj k ∘ h)` is a bijection `C(Z, famObj l) → ∏ₖ C(Z, Y_{lₖ})`,
  by induction on `l`, from the existence and the uniqueness of the pairing (`IsProductIn`).
- **K3 for one input** (`oneInputF`): a tuple of typed terms `tₖ ∈ M(i, lₖ)` goes to the comonoid
  morphism `Yᵢ → famObj l` whose `k`-th projection is `F(tₖ)` (`famProj_oneInputF`; it is the only
  one, `oneInputF_eq_iff`). It is a bijection (`oneInputF_injective`, `oneInputF_surjective`): the
  products, then K3 on the literals in each coordinate. On `Fam_×(M)` (`oneInputK3`): the `φ` of a
  hom `[i] → l` is forced, `Fin 1` having one element, so `C(Yᵢ, famObj l)` is in bijection with
  `FamHom [i] l`. Faithfulness is `oneInputK3_injective`, fullness `oneInputK3_surjective`.
- **Compatibility**: one output is K3 on the literals (`oneInputF_singleton`); identities
  (`oneInputK3_id`); post-composition by a unary comonoid morphism on one coordinate,
  `F(t′) ∘ πₖ ∘ F(f) = F(t′[tₖ/x])` (`unaryF_comp_famProj_oneInputF`, `oneInputK3_comp`); and
  pre-composition by one, `F(f) ∘ F(s) = F(f ∘ s)` (`oneInputF_comp_unaryF`,
  `oneInputK3_comp_unary`). The general composition law needs K3 for many inputs, which is not
  proved here.
- **The empty family is excluded on purpose** (`oneInputK3_nil_fails`): `FamHom [i] []` has one
  element, while `famObj []` is the junk `Y₀`, and `C(Yᵢ, Y₀)` has at least two,
  `F(0·x) ≠ F(0·(0·x))`.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The objects -/

section Objects

/-- **The right-nested `⅋` of negative literals** of a family of indices:
`[i] ↦ Xᵢ^⊥`, `i :: j :: l ↦ Xᵢ^⊥ ⅋ parList (j :: l)`. The value at `[]` is junk (`X₀^⊥`). -/
def parList : List Nat → Formula
  | [] => .negAtom 0
  | [i] => .negAtom i
  | i :: j :: l => .par (.negAtom i) (parList (j :: l))

/-- **`parList l` is a `⅋` of negative literals**, the junk value included. -/
theorem isNegPar_parList : ∀ l : List Nat, IsNegPar (parList l)
  | [] => .negAtom 0
  | [i] => .negAtom i
  | i :: j :: l => .par (.negAtom i) (isNegPar_parList (j :: l))

/-- **The object of a family**: the reusable object on `parList l`. -/
noncomputable def famObj (l : List Nat) : CObj (admStar hMGU) :=
  negParObj hMGU (parList l) (isNegPar_parList l)

/-- **One index**: `famObj [i]` is `Yᵢ`, by definition. -/
theorem famObj_singleton (i : Nat) : famObj hMGU [i] = literalObj hMGU i := rfl

/-- **The comonoid morphisms** `X → Y`: the arrows of `C`. -/
abbrev CHom (X Y : CObj (admStar hMGU)) : Type :=
  {f : (admStar hMGU).Hom [(admStar hMGU).dual X.carrier, Y.carrier] // IsCMor X Y f}

end Objects

/-! ## The category `C` on `CHom` -/

section Category

variable {hMGU}

/-- **The composite** `g ∘ f` of two comonoid morphisms. -/
noncomputable def CHom.comp {X Y Z : CObj (admStar hMGU)} (g : CHom hMGU Y Z) (f : CHom hMGU X Y) :
    CHom hMGU X Z :=
  ⟨(admStar hMGU).ucomp g.1 f.1, PresDelta.ucomp f.2.1 g.2.1, PresEps.ucomp f.2.2 g.2.2⟩

/-- **The identity** `1_X`. -/
noncomputable def CHom.id (X : CObj (admStar hMGU)) : CHom hMGU X X :=
  ⟨(admStar hMGU).idt X.carrier, presDelta_idt X, presEps_idt X⟩

theorem CHom.id_comp {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) : (CHom.id Y).comp f = f :=
  Subtype.ext ((admStar hMGU).idt_ucomp f.1)

theorem CHom.comp_id {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) : f.comp (CHom.id X) = f :=
  Subtype.ext ((admStar hMGU).ucomp_idt f.1)

theorem CHom.comp_assoc {W X Y Z : CObj (admStar hMGU)} (h : CHom hMGU Y Z) (g : CHom hMGU X Y)
    (f : CHom hMGU W X) : h.comp (g.comp f) = (h.comp g).comp f :=
  Subtype.ext ((admStar hMGU).ucomp_assoc h.1 g.1 f.1)

end Category

/-! ## The projections -/

section Projections

/-- **`famObj (i :: j :: l)` is a product of `Yᵢ` and `famObj (j :: l)`**, with Fox's projections:
`famObj (i :: j :: l)` is the reusable object on `Xᵢ^⊥ ⅋ parList (j :: l)`, by definition
(`fox_negPar_canonical`). -/
theorem famObj_isProductIn (i j : Nat) (l : List Nat) :
    IsProductIn (literalObj hMGU i) (famObj hMGU (j :: l)) (famObj hMGU (i :: j :: l))
      ((admCotensor hMGU).proj₁ (literalObj hMGU i) (famObj hMGU (j :: l)))
      ((admCotensor hMGU).proj₂ (literalObj hMGU i) (famObj hMGU (j :: l))) :=
  fox_negPar_canonical hMGU (.negAtom i) (isNegPar_parList (j :: l))

/-- **Fox's first projection** `π₁ : famObj (i :: j :: l) → Yᵢ`, a comonoid morphism. -/
noncomputable def famHead (i j : Nat) (l : List Nat) :
    CHom hMGU (famObj hMGU (i :: j :: l)) (literalObj hMGU i) :=
  ⟨_, (famObj_isProductIn hMGU i j l).1⟩

/-- **Fox's second projection** `π₂ : famObj (i :: j :: l) → famObj (j :: l)`, a comonoid
morphism. -/
noncomputable def famTail (i j : Nat) (l : List Nat) :
    CHom hMGU (famObj hMGU (i :: j :: l)) (famObj hMGU (j :: l)) :=
  ⟨_, (famObj_isProductIn hMGU i j l).2.1⟩

/-- **The projections of a family** `i :: l`: the identity on `[i]`; on `i :: j :: l`, `π₁` at
position `0`, and `famProj (j :: l) k ∘ π₂` at position `k + 1`. -/
noncomputable def famProj : ∀ (i : Nat) (l : List Nat) (k : Fin (i :: l).length),
    CHom hMGU (famObj hMGU (i :: l)) (literalObj hMGU (i :: l)[k])
  | i, [], ⟨0, _⟩ => CHom.id (literalObj hMGU i)
  | _, [], ⟨_ + 1, hk⟩ => absurd hk (by simp)
  | i, j :: l, ⟨0, _⟩ => famHead hMGU i j l
  | i, j :: l, ⟨k + 1, hk⟩ =>
      (famProj j l ⟨k, Nat.lt_of_succ_lt_succ hk⟩).comp (famTail hMGU i j l)

theorem famProj_nil (i : Nat) (h : 0 < [i].length) :
    famProj hMGU i [] ⟨0, h⟩ = CHom.id (literalObj hMGU i) := rfl

theorem famProj_zero (i j : Nat) (l : List Nat) (h : 0 < (i :: j :: l).length) :
    famProj hMGU i (j :: l) ⟨0, h⟩ = famHead hMGU i j l := rfl

theorem famProj_succ (i j : Nat) (l : List Nat) (k : Fin (j :: l).length) :
    famProj hMGU i (j :: l) k.succ = (famProj hMGU j l k).comp (famTail hMGU i j l) := rfl

end Projections

/-! ## Products of literals -/

section Products

/-- **The uniqueness of Fox's pairing**, on `CHom`. -/
theorem fam_pair_ext (Z : CObj (admStar hMGU)) (i j : Nat) (l : List Nat)
    {h h' : CHom hMGU Z (famObj hMGU (i :: j :: l))}
    (e₁ : (famHead hMGU i j l).comp h = (famHead hMGU i j l).comp h')
    (e₂ : (famTail hMGU i j l).comp h = (famTail hMGU i j l).comp h') : h = h' := by
  obtain ⟨-, -, hP⟩ := famObj_isProductIn hMGU i j l
  obtain ⟨p, -, -, -, hu⟩ :=
    hP Z _ _ ((famHead hMGU i j l).comp h).2 ((famTail hMGU i j l).comp h).2
  exact Subtype.ext ((hu h.1 h.2 rfl rfl).trans
    (hu h'.1 h'.2 (congrArg Subtype.val e₁).symm (congrArg Subtype.val e₂).symm).symm)

/-- **The existence of Fox's pairing**, on `CHom`. -/
theorem fam_pair_exists (Z : CObj (admStar hMGU)) (i j : Nat) (l : List Nat)
    (f : CHom hMGU Z (literalObj hMGU i)) (g : CHom hMGU Z (famObj hMGU (j :: l))) :
    ∃ h : CHom hMGU Z (famObj hMGU (i :: j :: l)),
      (famHead hMGU i j l).comp h = f ∧ (famTail hMGU i j l).comp h = g := by
  obtain ⟨-, -, hP⟩ := famObj_isProductIn hMGU i j l
  obtain ⟨p, hp, e₁, e₂, -⟩ := hP Z f.1 g.1 f.2 g.2
  exact ⟨⟨p, hp⟩, Subtype.ext e₁, Subtype.ext e₂⟩

/-- **The projections are jointly injective**: for every object `Z`, a comonoid morphism
`Z → famObj (i :: l)` is determined by its projections. -/
theorem famProj_injective (Z : CObj (admStar hMGU)) (i : Nat) (l : List Nat) :
    Function.Injective fun (h : CHom hMGU Z (famObj hMGU (i :: l))) (k : Fin (i :: l).length) =>
      (famProj hMGU i l k).comp h := by
  induction l generalizing i with
  | nil =>
    intro h h' e
    exact (CHom.id_comp h).symm.trans ((congrFun e ⟨0, Nat.zero_lt_one⟩).trans (CHom.id_comp h'))
  | cons j l ih =>
    intro h h' e
    refine fam_pair_ext hMGU Z i j l (congrFun e ⟨0, Nat.zero_lt_succ _⟩)
      (ih j (funext fun k => ?_))
    have ek := congrFun e k.succ
    simp only [famProj_succ, ← CHom.comp_assoc] at ek
    exact ek

/-- **The projections are jointly surjective**: for every object `Z`, every family of comonoid
morphisms `Z → Y_{(i :: l)ₖ}` is the projections of a comonoid morphism `Z → famObj (i :: l)`. -/
theorem famProj_surjective (Z : CObj (admStar hMGU)) (i : Nat) (l : List Nat) :
    Function.Surjective fun (h : CHom hMGU Z (famObj hMGU (i :: l))) (k : Fin (i :: l).length) =>
      (famProj hMGU i l k).comp h := by
  induction l generalizing i with
  | nil =>
    intro g
    refine ⟨g ⟨0, Nat.zero_lt_one⟩, funext fun k => ?_⟩
    match k with
    | ⟨0, _⟩ => exact CHom.id_comp _
    | ⟨_ + 1, hk⟩ => exact absurd hk (by simp)
  | cons j l ih =>
    intro g
    obtain ⟨h₂, e₂⟩ := ih j fun k => g k.succ
    obtain ⟨h, eh₁, eh₂⟩ := fam_pair_exists hMGU Z i j l (g ⟨0, Nat.zero_lt_succ _⟩) h₂
    refine ⟨h, funext fun k => ?_⟩
    match k with
    | ⟨0, _⟩ => exact eh₁
    | ⟨k + 1, hk⟩ =>
      have ek := congrFun e₂ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      show ((famProj hMGU j l ⟨k, Nat.lt_of_succ_lt_succ hk⟩).comp (famTail hMGU i j l)).comp h =
        g ⟨k + 1, hk⟩
      rw [← CHom.comp_assoc, eh₂]
      exact ek

/-- **`famObj (i :: l)` is a product of the `Y_{(i :: l)ₖ}`** in `C`, with the projections
`famProj`: every family of comonoid morphisms into the `Y_{(i :: l)ₖ}` factors through them, and
uniquely. -/
theorem famObj_isProduct (Z : CObj (admStar hMGU)) (i : Nat) (l : List Nat)
    (g : ∀ k : Fin (i :: l).length, CHom hMGU Z (literalObj hMGU (i :: l)[k])) :
    ∃ h : CHom hMGU Z (famObj hMGU (i :: l)), (∀ k, (famProj hMGU i l k).comp h = g k) ∧
      ∀ h' : CHom hMGU Z (famObj hMGU (i :: l)), (∀ k, (famProj hMGU i l k).comp h' = g k) →
        h' = h := by
  obtain ⟨h, e⟩ := famProj_surjective hMGU Z i l g
  exact ⟨h, congrFun e, fun h' e' => famProj_injective hMGU Z i l ((funext e').trans e.symm)⟩

end Products

/-! ## K3 for one input -/

section OneInput

/-- **K3 for one input, on tuples of typed terms**: `(tₖ)ₖ`, `tₖ ∈ M(i, (j :: l)ₖ)`, goes to the
comonoid morphism `Yᵢ → famObj (j :: l)` whose `k`-th projection is `F(tₖ)`. -/
noncomputable def oneInputF (i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t}) :
    CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l)) :=
  Classical.choose (famProj_surjective hMGU (literalObj hMGU i) j l
    fun k => unaryF hMGU i (j :: l)[k] (ts k))

/-- **The projections of `oneInputF ts`** are the `F(tₖ)`. -/
theorem famProj_oneInputF (i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (k : Fin (j :: l).length) :
    (famProj hMGU j l k).comp (oneInputF hMGU i j l ts) = unaryF hMGU i (j :: l)[k] (ts k) :=
  congrFun (Classical.choose_spec (famProj_surjective hMGU (literalObj hMGU i) j l
    fun k => unaryF hMGU i (j :: l)[k] (ts k))) k

/-- **`oneInputF ts` is the comonoid morphism whose projections are the `F(tₖ)`**: the choice in
its definition is immaterial. -/
theorem oneInputF_eq_iff (i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (h : CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l))) :
    oneInputF hMGU i j l ts = h ↔
      ∀ k, (famProj hMGU j l k).comp h = unaryF hMGU i (j :: l)[k] (ts k) :=
  ⟨fun e k => e ▸ famProj_oneInputF hMGU i j l ts k, fun e =>
    famProj_injective hMGU _ j l
      (funext fun k => (famProj_oneInputF hMGU i j l ts k).trans (e k).symm)⟩

/-- **Faithfulness**: `oneInputF` is injective. -/
theorem oneInputF_injective (i j : Nat) (l : List Nat) :
    Function.Injective (oneInputF hMGU i j l) := by
  intro ts ts' e
  funext k
  apply unaryF_injective hMGU i (j :: l)[k]
  rw [← famProj_oneInputF hMGU i j l ts k, ← famProj_oneInputF hMGU i j l ts' k, e]

/-- **Fullness**: every comonoid morphism `Yᵢ → famObj (j :: l)` is `oneInputF ts` for a tuple of
typed terms. -/
theorem oneInputF_surjective (i j : Nat) (l : List Nat) :
    Function.Surjective (oneInputF hMGU i j l) := by
  intro h
  have hs := fun k : Fin (j :: l).length =>
    unaryF_surjective hMGU i (j :: l)[k] ((famProj hMGU j l k).comp h)
  refine ⟨fun k => Classical.choose (hs k),
    famProj_injective hMGU (literalObj hMGU i) j l (funext fun k => ?_)⟩
  exact (famProj_oneInputF hMGU i j l _ k).trans (Classical.choose_spec (hs k))

/-- **The one input of a family hom out of `[i]` is `i`.** -/
theorem fam_singleton_getElem (i : Nat) (k : Fin [i].length) : [i][k] = i := by
  match k with
  | ⟨0, _⟩ => rfl

/-- **`Fin [i].length` has one element.** -/
theorem fam_fin_singleton_eq {i : Nat} (a : Fin [i].length) : a = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (Nat.lt_one_iff.mp a.isLt)

/-- **The typing of a family hom out of `[i]`**, with its input read off: `f.t k ∈ M(i, lₖ)`. -/
theorem fam_typed_singleton {i : Nat} {l : List Nat} (f : FamHom [i] l) (k : Fin l.length) :
    InM i l[k] (f.t k) := by
  have h := f.typed k
  rwa [fam_singleton_getElem] at h

/-- **K3 for one input, on `Fam_×(M)`**: a hom `[i] → j :: l` of `Fam_×(M)` goes to `oneInputF` of
its terms; its `φ` is forced. -/
noncomputable def oneInputK3 (i j : Nat) (l : List Nat) (f : FamHom [i] (j :: l)) :
    CHom hMGU (literalObj hMGU i) (famObj hMGU (j :: l)) :=
  oneInputF hMGU i j l fun k => ⟨f.t k, fam_typed_singleton f k⟩

/-- **K3 for one input, faithfulness**: `oneInputK3` is injective. -/
theorem oneInputK3_injective (i j : Nat) (l : List Nat) :
    Function.Injective (oneInputK3 hMGU i j l) := by
  intro f g e
  have e' := oneInputF_injective hMGU i j l e
  refine FamHom.ext (funext fun k => (fam_fin_singleton_eq (f.φ k)).trans
    (fam_fin_singleton_eq (g.φ k)).symm) (funext fun k => congrArg Subtype.val (congrFun e' k))

/-- **K3 for one input, fullness**: every comonoid morphism `Yᵢ → famObj (j :: l)` is
`oneInputK3 f` for a hom `f : [i] → j :: l` of `Fam_×(M)`. -/
theorem oneInputK3_surjective (i j : Nat) (l : List Nat) :
    Function.Surjective (oneInputK3 hMGU i j l) := by
  intro h
  obtain ⟨ts, rfl⟩ := oneInputF_surjective hMGU i j l h
  exact ⟨⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun k => (ts k).1, fun k => (ts k).2⟩, rfl⟩

/-- **K3 for one input**: `C(Yᵢ, famObj (j :: l))` is in bijection with the homs
`[i] → j :: l` of `Fam_×(M)`. -/
theorem oneInputK3_bijective (i j : Nat) (l : List Nat) :
    Function.Injective (oneInputK3 hMGU i j l) ∧ Function.Surjective (oneInputK3 hMGU i j l) :=
  ⟨oneInputK3_injective hMGU i j l, oneInputK3_surjective hMGU i j l⟩

end OneInput

/-! ## Compatibility with identities and with unary composites -/

section Compatibility

/-- **One output**: on `[j]`, `oneInputF` is K3 on the literals. -/
theorem oneInputF_singleton (i j : Nat)
    (ts : ∀ k : Fin [j].length, {t : Term signature // InM i [j][k] t}) :
    oneInputF hMGU i j [] ts = unaryF hMGU i j (ts ⟨0, Nat.zero_lt_one⟩) :=
  (CHom.id_comp _).symm.trans (famProj_oneInputF hMGU i j [] ts ⟨0, Nat.zero_lt_one⟩)

/-- **Identities**: the identity of `[i]` in `Fam_×(M)` goes to `1_{Yᵢ}`. -/
theorem oneInputK3_id (i : Nat) :
    oneInputK3 hMGU i i [] (FamHom.id [i]) = CHom.id (literalObj hMGU i) :=
  (oneInputF_singleton hMGU i i _).trans (Subtype.ext (typedClass_X hMGU i))

/-- **Post-composition by a unary comonoid morphism, on one coordinate**:
`F(t′) ∘ πₖ ∘ oneInputF ts = F(t′[tₖ/x])`. -/
theorem unaryF_comp_famProj_oneInputF (i i' j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (k : Fin (j :: l).length) (t' : {t : Term signature // InM (j :: l)[k] i' t}) :
    CHom.comp (unaryF hMGU (j :: l)[k] i' t')
        ((famProj hMGU j l k).comp (oneInputF hMGU i j l ts)) =
      unaryF hMGU i i' ⟨substX t'.1 (ts k).1, inM_substX (ts k).2 t'.2⟩ := by
  rw [famProj_oneInputF]
  exact Subtype.ext (typedClass_comp hMGU (ts k).2 t'.2)

/-- **Post-composition, on `Fam_×(M)`**: for `f : [i] → j :: l` and `g : j :: l → [i′]`, the
composite `g ∘ f` of `Fam_×(M)` goes to `F(g.t 0) ∘ π_{g.φ 0} ∘ oneInputK3 f`; the comonoid
morphism `F(g.t 0) ∘ π_{g.φ 0}` is the unary one on one coordinate. -/
theorem oneInputK3_comp (i i' j : Nat) (l : List Nat) (f : FamHom [i] (j :: l))
    (g : FamHom (j :: l) [i']) :
    oneInputK3 hMGU i i' [] (FamHom.comp g f) =
      CHom.comp (unaryF hMGU (j :: l)[g.φ ⟨0, Nat.zero_lt_one⟩] i'
          ⟨g.t ⟨0, Nat.zero_lt_one⟩, g.typed ⟨0, Nat.zero_lt_one⟩⟩)
        ((famProj hMGU j l (g.φ ⟨0, Nat.zero_lt_one⟩)).comp (oneInputK3 hMGU i j l f)) :=
  (oneInputF_singleton hMGU i i' _).trans
    (unaryF_comp_famProj_oneInputF hMGU i i' j l (fun k => ⟨f.t k, fam_typed_singleton f k⟩)
      (g.φ ⟨0, Nat.zero_lt_one⟩) ⟨g.t ⟨0, Nat.zero_lt_one⟩, g.typed ⟨0, Nat.zero_lt_one⟩⟩).symm

/-- **Pre-composition by a unary comonoid morphism**:
`oneInputF ts ∘ F(s) = oneInputF (tₖ[s/x])ₖ`. -/
theorem oneInputF_comp_unaryF (i'' i j : Nat) (l : List Nat)
    (ts : ∀ k : Fin (j :: l).length, {t : Term signature // InM i (j :: l)[k] t})
    (s : {t : Term signature // InM i'' i t}) :
    CHom.comp (oneInputF hMGU i j l ts) (unaryF hMGU i'' i s) =
      oneInputF hMGU i'' j l fun k => ⟨substX (ts k).1 s.1, inM_substX s.2 (ts k).2⟩ := by
  refine ((oneInputF_eq_iff hMGU i'' j l _ _).mpr fun k => ?_).symm
  rw [CHom.comp_assoc, famProj_oneInputF]
  exact Subtype.ext (typedClass_comp hMGU s.2 (ts k).2)

/-- **Pre-composition, on `Fam_×(M)`**: for `s : [i″] → [i]` and `f : [i] → j :: l`, the composite
`f ∘ s` of `Fam_×(M)` goes to `oneInputK3 f ∘ oneInputK3 s`. -/
theorem oneInputK3_comp_unary (i'' i j : Nat) (l : List Nat) (f : FamHom [i] (j :: l))
    (s : FamHom [i''] [i]) :
    oneInputK3 hMGU i'' j l (FamHom.comp f s) =
      CHom.comp (oneInputK3 hMGU i j l f) (oneInputK3 hMGU i'' i [] s) := by
  have e₁ : oneInputK3 hMGU i'' i [] s =
      unaryF hMGU i'' i ⟨s.t ⟨0, Nat.zero_lt_one⟩, fam_typed_singleton s ⟨0, Nat.zero_lt_one⟩⟩ :=
    oneInputF_singleton hMGU i'' i _
  rw [e₁]
  refine Eq.trans ?_ (oneInputF_comp_unaryF hMGU i'' i j l
    (fun k => ⟨f.t k, fam_typed_singleton f k⟩)
    ⟨s.t ⟨0, Nat.zero_lt_one⟩, fam_typed_singleton s ⟨0, Nat.zero_lt_one⟩⟩).symm
  refine congrArg (oneInputF hMGU i'' j l) (funext fun k => Subtype.ext ?_)
  show substX (f.t k) (s.t (f.φ k)) = substX (f.t k) (s.t ⟨0, Nat.zero_lt_one⟩)
  rw [fam_fin_singleton_eq (f.φ k)]

end Compatibility

/-! ## The empty family -/

section Empty

/-- **Why the family is nonempty**: with the junk value `famObj [] = Y₀`, there is no map from
`FamHom [i] []`, which has one element, onto `C(Yᵢ, Y₀)`, which has the two distinct elements
`F(0·x)` and `F(0·(0·x))`. -/
theorem oneInputK3_nil_fails (i : Nat) :
    ¬ ∃ F : FamHom [i] [] → CHom hMGU (literalObj hMGU i) (famObj hMGU []),
      Function.Surjective F := by
  rintro ⟨F, hF⟩
  have h₁ : InM i 0 (dot (indexTerm 0) X) := .inr ⟨X, isUnary_X, rfl⟩
  have h₂ : InM i 0 (dot (indexTerm 0) (dot (indexTerm 0) X)) := .inr ⟨_, h₁.isUnary, rfl⟩
  obtain ⟨a, ea⟩ := hF (unaryF hMGU i 0 ⟨_, h₁⟩)
  obtain ⟨b, eb⟩ := hF (unaryF hMGU i 0 ⟨_, h₂⟩)
  have hab : a = b := FamHom.ext (funext fun k => k.elim0) (funext fun k => k.elim0)
  subst hab
  have e := (dot_inj (congrArg Subtype.val (unaryF_injective hMGU i 0 (ea.symm.trans eb)))).2
  unfold X dot at e
  cases e

end Empty

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
