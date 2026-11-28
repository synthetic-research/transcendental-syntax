import Probe.R00GeneralK3
import Probe.FamMZero

/-!
# Research probe (#58, C3): the bridge from `Fam_×(M)` to `C`, statements

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

Statements only, written before any proof. They carry agent L4's results on `Fam_×(M)`
(`Probe/FamM.lean`, `Probe/FamMCarrable.lean`, `Probe/FamMZero.lean`, namespace `ProbeFamM`) to
`C`, the category of commutative `⅋`-comonoids of R00's admissible `∗`-polycategory
(`CObj (admStar hMGU)`, `CHom`). The vehicle is K3: `famK3F` is a bijection on every hom-set
between nonempty families, and it preserves identities and composition (`generalK3`). Each
`…Statement` is a `Prop`, and none is proved here. The maps of (a) take `MIffInMStatement` as an
argument, and so do the statements that use them. No other declaration takes a statement as a
hypothesis.

1. **`C`'s own notions**, L4's field for field, relative to a class `Ob` of stages: `CIsIso`,
   `CCone`, `CCone.IsPullback`, `CHasPullback`, `CCarrable`, and the slice versions `CSliceCone`,
   `CSliceCone.IsPullback`, `CHasSlicePullback`, `CSliceCarrable`. For R00 the stages are the
   reusable objects, `IsReusable hMGU`, in the place of L4's `ObC`. By
   `EveryObjectReusableStatement` [to do], they are all of `C`'s objects. Fox's `parObj` and its
   `π₁` (`parProj₁`) stand for L4's concatenation `Ctx.append` and `fst`.
2. **(a) The identification** of L2's `FamHom` with L4's `Hom`, through `ctxOfList`.
   - `listOfCtx` and `CtxOfListStatement` give the objects.
   - `MIffInMStatement` says that L4's `M` is L2's `InM`.
   - `inst_eq_substX` (`rfl`) says that L4's `inst w t` is L2's `substX t w`.
   - `homOfFamHom` and `famHomOfHom` are the explicit maps, with `att ↔ φ` and `term ↔ t`.
   - `HomFamHomBijectionStatement` and `HomFamHomFunctorStatement` say that the maps are inverse
     and preserve identities and composition.
3. **(b) Essential surjectivity**: `leafAtoms`, `LeafListStatement`, `NegParIsoFamObjStatement`
   (`negParObj A ≅ famObj (leafAtoms A)`), and `ReusableIsoFamObjStatement`: every reusable
   object is isomorphic to a `famObj (i :: l)`.
4. **(c) The transported theorems**, each named after L4's original. They are preceded by the
   transfer, `CarrableTransferStatement`: `famK3F f` is carrable in `C` exactly when L4's
   `homOfFamHom f` is carrable in `Fam_×(M)`. That is not one of L4's theorems; it is the step that
   the transports are expected to go through, with (b).
   - F3.4: `CarrableIffProjectionStatement`, `CarrableIffInjectiveXStatement`,
     `SliceCarrableIffProjectionStatement`;
   - F3.7: `NotCarrableOfGroundStatement` and `NoWeakPullbackOfGroundStatement`. The latter uses
     `IsFamGroundSigma`, L4's `groundSigma` read on `FamHom`; `FamGroundSigmaExistsStatement` and
     `FamGroundSigmaMatchesStatement` support it;
   - F3.6: `famIndexDotX` and `NotCarrableIndexDotXStatement`.
5. **What is not transported** (section 5): `Fam_×(M)⁰` (F3.6's `carrableZero_indexDotX`, F3.7's
   `not_carrableZero_of_ground`, F3.8's `sections_of_carrableZero`) and `C⁺`'s formal terminal
   object (`carrablePlus_iff_projection`). One precise weaker statement is kept:
   `IndexDotXPullbackOrNoConeStatement`, the `0`-free content of `carrableZero_iff` for
   `famIndexDotX`. It lives in `C`, not in a `C⁰`.

**The deliberate differences from L4**, in general; each statement's docstring has its own.
- The stages `IsReusable hMGU` replace `ObC`. L4's theorems with a general class `Ob`
  (`carrable_iff_injective_X`, `not_carrable_of_ground`) are stated for this one class only.
- L4's families are any `Ctx`, the empty one included. Here the objects are those of `C`, which
  correspond, through K3 and (b), to the nonempty families only. `famK3F` takes lists of the form
  `i :: l`.
- Fox's `⅋` replaces concatenation in the abstract statements. In the concrete ones, `famK3F`
  carries concatenation to `famObj (δs ++ δs')`. That object is isomorphic to Fox's
  `parObj (famObj δs) (famObj δs')`, but not equal to it.
- The concrete statements are about `famK3F f`, for `f : FamHom`. L4's are about `p : Hom E Γ`.
- `groundSigma` is characterised (`IsFamGroundSigma`), not constructed. Its typing needs
  `M.of_ground` read on `InM`, which is a proof.

The labels: [Lean research] for every declaration here. Every `…Statement` is stated, not proved.
Every "proof route" in a docstring is [to do], and every "[hand]" remark is unchecked in Lean.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## 1. `C`'s own notions -/

section CNotions

variable {hMGU}

/-- **An isomorphism of `C`** (L4's `ProbeFamM.Hom.IsIso`): a comonoid morphism with a two-sided
inverse. -/
def CIsIso {X Y : CObj (admStar hMGU)} (f : CHom hMGU X Y) : Prop :=
  ∃ g : CHom hMGU Y X, f.comp g = CHom.id Y ∧ g.comp f = CHom.id X

/-- **Fox's first projection `π₁ : Γ ⅋ B → Γ`, as an arrow of `C`**: the R00 analogue of L4's
`ProbeFamM.fst Γ B`. Fox's `(admCotensor hMGU).parObj Γ B` is the analogue of L4's `Γ.append B`.
Both are products. In `C` this is Fox's theorem (`fox_R00`). In `Fam_×(M)` it is concatenation's
product property, proved on L2's side (`FamHom.fst_pair`, `FamHom.snd_pair`,
`FamHom.pair_fst_snd`) and recorded in L4's docstring of `Ctx.append`. -/
noncomputable def parProj₁ (Γ B : CObj (admStar hMGU)) :
    CHom hMGU ((admCotensor hMGU).parObj Γ B) Γ :=
  ⟨(admCotensor hMGU).proj₁ Γ B, (admCotensor hMGU).proj₁_isCMor Γ B⟩

variable {E Γ Δ : CObj (admStar hMGU)}

/-- **A cone of `C`** over the cospan `E →p Γ ←σ Δ`, from the stage `D` (L4's `ProbeFamM.Cone`):
a commuting square. -/
structure CCone (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) (D : CObj (admStar hMGU)) where
  /-- The leg into `E`. -/
  fst : CHom hMGU D E
  /-- The leg into `Δ`. -/
  snd : CHom hMGU D Δ
  /-- The square commutes. -/
  comm : p.comp fst = σ.comp snd

/-- **A pullback cone of `C`**, relative to the class `Ob` of stages (L4's
`ProbeFamM.Cone.IsPullback`): every cone from a stage in `Ob` factors through it, uniquely. -/
def CCone.IsPullback (Ob : CObj (admStar hMGU) → Prop) {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ}
    {P : CObj (admStar hMGU)} (c : CCone p σ P) : Prop :=
  ∀ D, Ob D → ∀ d : CCone p σ D, ∃ m : CHom hMGU D P,
    (c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) ∧
      ∀ m' : CHom hMGU D P, c.fst.comp m' = d.fst → c.snd.comp m' = d.snd → m' = m

/-- **`p` has a pullback along `σ` in `C`**, relative to `Ob` (L4's `ProbeFamM.HasPullback`): a
pullback cone whose apex is in `Ob`. -/
def CHasPullback (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) :
    Prop :=
  ∃ P, Ob P ∧ ∃ c : CCone p σ P, c.IsPullback Ob

/-- **`p` is carrable in `C`**, relative to `Ob` (L4's `ProbeFamM.Carrable`): it has a pullback
along every arrow into its codomain from an object of `Ob`. -/
def CCarrable (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ) : Prop :=
  ∀ Δ, Ob Δ → ∀ σ : CHom hMGU Δ Γ, CHasPullback Ob p σ

variable {B₀ : CObj (admStar hMGU)}

/-- **A cone in the slice of `C` over `B₀`** (L4's `ProbeFamM.SliceCone`). It starts from the
stage `(D, d)` and lies over `p : (E, γ ∘ p) → (Γ, γ)` and `σ : (Δ, γ ∘ σ) → (Γ, γ)`. It is a cone
whose first leg is a map over `B₀`. -/
structure CSliceCone (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ)
    (D : CObj (admStar hMGU)) (d : CHom hMGU D B₀) extends CCone p σ D where
  /-- The first leg is a map over `B₀`. -/
  over : (γ.comp p).comp fst = d

/-- **A pullback cone in the slice of `C`** (L4's `ProbeFamM.SliceCone.IsPullback`): every slice
cone from an object of `Ob` over `B₀` factors through it by a unique map over `B₀`. -/
def CSliceCone.IsPullback (Ob : CObj (admStar hMGU) → Prop) {γ : CHom hMGU Γ B₀}
    {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} {P : CObj (admStar hMGU)} {π : CHom hMGU P B₀}
    (c : CSliceCone γ p σ P π) : Prop :=
  ∀ D, Ob D → ∀ (d : CHom hMGU D B₀) (e : CSliceCone γ p σ D d), ∃ m : CHom hMGU D P,
    (π.comp m = d ∧ c.fst.comp m = e.fst ∧ c.snd.comp m = e.snd) ∧
      ∀ m' : CHom hMGU D P, π.comp m' = d → c.fst.comp m' = e.fst → c.snd.comp m' = e.snd →
        m' = m

/-- **`p` has a pullback along `σ` in the slice of `C` over `B₀`** (L4's
`ProbeFamM.HasSlicePullback`). -/
def CHasSlicePullback (Ob : CObj (admStar hMGU) → Prop) (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ)
    (σ : CHom hMGU Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ (π : CHom hMGU P B₀) (c : CSliceCone γ p σ P π), c.IsPullback Ob

/-- **`p : (E, γ ∘ p) → (Γ, γ)` is carrable in the slice of `C` over `B₀`** (L4's
`ProbeFamM.SliceCarrable`): it has a pullback along every map `σ : (Δ, γ ∘ σ) → (Γ, γ)` from an
object of `Ob`. -/
def CSliceCarrable (Ob : CObj (admStar hMGU) → Prop) (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ) :
    Prop :=
  ∀ Δ, Ob Δ → ∀ σ : CHom hMGU Δ Γ, CHasSlicePullback Ob γ p σ

end CNotions

/-- **Every object of `C` is reusable.** This is the R00 reading of L4's `ObC`, which holds of
every object of `Fam_×(M)` by definition. If it holds, the stage class `IsReusable hMGU` is all of
`C`'s objects, and `CCarrable (IsReusable hMGU)` is carrability in `C` itself.

Proof route [to do]. The laws of an object give a commutative `⅋`-comonoid on its carrier, in
L1's sense (`exists_commParComonoid_of_isComonoid`). L1's `d4`, (ii) ⇒ (iii), then makes the
carrier a `⅋` of negative literals. `isNegPar_iff_L1` and `isReusable_iff` conclude. -/
def EveryObjectReusableStatement : Prop :=
  ∀ Z : CObj (admStar hMGU), IsReusable hMGU Z

/-! ## 2. (a) The identification of `FamHom` with L4's `Hom` -/

section Identification

/-- **The family of a list** `l`: L4's `Ctx` with `len = l.length` and `sort j = l[j]`. Under it,
L2's `FamHom δs γs` is L4's `Hom (ctxOfList δs) (ctxOfList γs)` (`homOfFamHom`, `famHomOfHom`).
L2's nonempty lists `i :: l` correspond to L4's objects, the `ObC` families. -/
def ctxOfList (l : List Nat) : ProbeFamM.Ctx :=
  ⟨l.length, fun j => l[j]⟩

/-- **The list of a family** `Γ`: `List.ofFn Γ.sort`, the inverse of `ctxOfList`
(`CtxOfListStatement`). -/
def listOfCtx (Γ : ProbeFamM.Ctx) : List Nat :=
  List.ofFn Γ.sort

/-- **`ctxOfList` and `listOfCtx` are inverse.** Moreover `ctxOfList l` is an object of
`Fam_×(M)` (L4's `ObC`) exactly when `l` is nonempty. The second equation is between structures
whose `sort` lives over `Fin (List.ofFn Γ.sort).length`, so it is propositional only
(`List.length_ofFn`). -/
def CtxOfListStatement : Prop :=
  (∀ l : List Nat, listOfCtx (ctxOfList l) = l) ∧
    (∀ Γ : ProbeFamM.Ctx, ctxOfList (listOfCtx Γ) = Γ) ∧
      ∀ l : List Nat, ProbeFamM.ObC (ctxOfList l) ↔ l ≠ []

/-- **L4's `M` is L2's `InM`**: `ProbeFamM.M i i′` (built on `OneVar`) and `InM i i′` (built on
`IsUnary`) have the same members. The two definitions have one shape. They differ only in the
notion of occurrence: `OneVar` uses `FreeTermLifts.HasVar`, `IsUnary` uses main's `Term.HasVar`.

Proof route [to do]: unfold both sides and rewrite with L4's `ProbeFamM.hasVar_iff_main`. -/
def MIffInMStatement : Prop :=
  ∀ (i i' : Nat) (t : Term signature), ProbeFamM.M i i' t ↔ InM i i' t

/-- **L4's composition term is L2's**: `inst w t`, every variable of `t` replaced by `w`, is
`substX t w`, by definition. -/
theorem inst_eq_substX (w t : Term signature) : ProbeFamM.inst w t = substX t w :=
  rfl

/-- **L2's hom as L4's**: `att = φ`, `term = t`, and the typing read through `MIffInMStatement`.
It takes that statement as an argument, until it is proved. -/
def homOfFamHom (hM : MIffInMStatement) {δs γs : List Nat} (f : FamHom δs γs) :
    ProbeFamM.Hom (ctxOfList δs) (ctxOfList γs) where
  att := f.φ
  term := f.t
  typed k := (hM _ _ _).mpr (f.typed k)

/-- **L4's hom as L2's**: `φ = att`, `t = term`, and the typing read through `MIffInMStatement`. -/
def famHomOfHom (hM : MIffInMStatement) {δs γs : List Nat}
    (f : ProbeFamM.Hom (ctxOfList δs) (ctxOfList γs)) : FamHom δs γs where
  φ := f.att
  t := f.term
  typed k := (hM _ _ _).mp (f.typed k)

/-- **L4's `Hom` and L2's `FamHom` are in bijection**: `homOfFamHom` and `famHomOfHom` are
inverse. The data are the same (`att = φ`, `term = t`) and the typings are proofs, so both
conjuncts are expected by `rfl`, or else by `ProbeFamM.Hom.ext` and `FamHom.ext` [to do]. -/
def HomFamHomBijectionStatement : Prop :=
  ∀ (hM : MIffInMStatement) (δs γs : List Nat),
    (∀ f : FamHom δs γs, famHomOfHom hM (homOfFamHom hM f) = f) ∧
      ∀ g : ProbeFamM.Hom (ctxOfList δs) (ctxOfList γs), homOfFamHom hM (famHomOfHom hM g) = g

/-- **The identification preserves identities and composition** (L4's `ProbeFamM.Hom.id` and
`ProbeFamM.Hom.comp`, against L2's `FamHom.id` and `FamHom.comp`). Both composites take output `k`
from input `φ_f (φ_g k)`. Their terms are `inst (t_f (φ_g k)) (t_g k)` and
`substX (t_g k) (t_f (φ_g k))`, equal by `inst_eq_substX`. Expected by `rfl` [to do]. -/
def HomFamHomFunctorStatement : Prop :=
  ∀ hM : MIffInMStatement,
    (∀ δs : List Nat, homOfFamHom hM (FamHom.id δs) = ProbeFamM.Hom.id (ctxOfList δs)) ∧
      ∀ (δs γs εs : List Nat) (f : FamHom δs γs) (g : FamHom γs εs),
        homOfFamHom hM (FamHom.comp g f) = (homOfFamHom hM g).comp (homOfFamHom hM f)

end Identification

/-! ## 3. (b) Essential surjectivity -/

section EssentialSurjectivity

/-- **The atom indices of a formula's leaves**, left to right, in the order of
`Formula.leafRoutes`: at a `⊗` or a `⅋`, the leaves of the left factor come first. (Named
`leafAtoms`, not `leafList`, which main uses for the sites of a placement.) -/
def leafAtoms : Formula → List Nat
  | .atom i => [i]
  | .negAtom i => [i]
  | .tensor a b => leafAtoms a ++ leafAtoms b
  | .par a b => leafAtoms a ++ leafAtoms b

/-- **`leafAtoms` has one entry per leaf route.** It is nonempty on a `⅋` of negative literals (in
fact on every formula), and it inverts `parList` on nonempty lists. So `famObj (leafAtoms A)` is a
genuine family, never the junk `famObj []`. -/
def LeafListStatement : Prop :=
  (∀ A : Formula, (leafAtoms A).length = A.leafRoutes.length) ∧
    (∀ A : Formula, IsNegPar A → leafAtoms A ≠ []) ∧
      ∀ (i : Nat) (l : List Nat), leafAtoms (parList (i :: l)) = i :: l

/-- **The reusable object on `A` is isomorphic to the family of `A`'s leaves**:
`negParObj A ≅ famObj (leafAtoms A)` in `C`. Both carriers are `⅋`s of the same negative literals,
in the same order but bracketed differently. `famObj` nests to the right. This is the essential
surjectivity of K3's object map `famObj`; L4 needs no analogue, since its objects are the
families.

Proof route [to do]: both sides are products of the literals `Y_{(leafAtoms A)ₖ}`, by
`fox_negPar_canonical` and `famObj_isProduct`, and two products of the same objects are
isomorphic. -/
def NegParIsoFamObjStatement : Prop :=
  ∀ (A : Formula) (hA : IsNegPar A),
    ∃ θ : CHom hMGU (negParObj hMGU A hA) (famObj hMGU (leafAtoms A)), CIsIso θ

/-- **Every reusable object is isomorphic to the family of a nonempty list**: the corollary of
`NegParIsoFamObjStatement` and `LeafListStatement`, with the list written `i :: l` so that
`famK3F` applies. -/
def ReusableIsoFamObjStatement : Prop :=
  ∀ Z : CObj (admStar hMGU), IsReusable hMGU Z →
    ∃ (i : Nat) (l : List Nat) (θ : CHom hMGU Z (famObj hMGU (i :: l))), CIsIso θ

end EssentialSurjectivity

/-! ## 4. (c) The transported theorems -/

section Transfer

/-- **Carrability transfers through K3**: `famK3F f` is carrable in `C`, with the reusable
stages, exactly when L4's `homOfFamHom f` is carrable in `Fam_×(M)`, with the stages `ObC`. This
is not one of L4's theorems. It is the step through which the theorems below are expected to
follow from L4's.

Proof route [to do]: K3 (`generalK3`) and (b) make `famK3F`, with `famObj` on the objects, an
equivalence between `Fam_×(M)` on the nonempty families and `C` on the reusable objects. Pullbacks
and the class of stages correspond under it. -/
def CarrableTransferStatement : Prop :=
  ∀ (hM : MIffInMStatement) (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')),
    CCarrable (IsReusable hMGU) (famK3F hMGU i l j l' f) ↔
      ProbeFamM.Carrable ProbeFamM.ObC (homOfFamHom hM f)

end Transfer

section F34

/-- **F3.4 in `C`** (L4's `ProbeFamM.carrable_iff_projection`). Take reusable `E` and `Γ`. A
comonoid morphism `p : E → Γ` has a pullback along every `σ` from a reusable object exactly in two
cases: `p` is isomorphic over `Γ` to Fox's projection `π₁ : Γ ⅋ B → Γ`, with `B` reusable, or `p`
is an isomorphism.

Differences from L4.
- `IsReusable hMGU` replaces `ObC`.
- Fox's `parObj Γ B` and `parProj₁ Γ B` replace `Γ.append B` and `fst Γ B`.
- `E` and `Γ` are reusable; L4's are any families, the empty one included.
- For `Γ = famObj γs` and `B = famObj βs`, K3 carries `Γ.append B` to `famObj (γs ++ βs)`, not to
  Fox's `parObj`. The two are isomorphic over `Γ` [hand], so the statement does not depend on the
  choice. -/
def CarrableIffProjectionStatement : Prop :=
  ∀ E Γ : CObj (admStar hMGU), IsReusable hMGU E → IsReusable hMGU Γ →
    ∀ p : CHom hMGU E Γ,
      CCarrable (IsReusable hMGU) p ↔
        (∃ B, IsReusable hMGU B ∧ ∃ θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B),
          CIsIso θ ∧ (parProj₁ Γ B).comp θ = p) ∨ CIsIso p

/-- **Agent E's Theorem S in `C`, concretely** (L4's `ProbeFamM.carrable_iff_injective_X`):
`famK3F (φ, t)` is carrable in `C` exactly when `φ` is injective and every `t_k` is `x`. Here `φ`
and `t` are L4's `att` and `term` (`homOfFamHom`).

Differences from L4.
- L4's theorem is for every class of stages `Ob` with `Ob (single 0)` and closed under
  `Ctx.append`. Here `Ob = IsReusable hMGU`, which contains `Y₀ = literalObj 0` and is closed under
  Fox's `⅋` (`IsReusable.par`).
- L4's `p : Hom E Γ` runs between any families. Here it is `famK3F f`, for
  `f : FamHom (i :: l) (j :: l')`, between nonempty families, as K3 requires. -/
def CarrableIffInjectiveXStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l')),
    CCarrable (IsReusable hMGU) (famK3F hMGU i l j l' f) ↔
      Function.Injective f.φ ∧ ∀ k, f.t k = X

/-- **F3.4 in every slice of `C`** (L4's `ProbeFamM.sliceCarrable_iff_projection`): over any object
`B₀`, the carrable maps over `(Γ, γ)` are those of `CarrableIffProjectionStatement`.

Differences from L4: as in `CarrableIffProjectionStatement`. `B₀` is any object of `C`, as L4's is
any family; neither is required to be a stage.

Proof route [to do]: L4's reduction is categorical. Its `hasSlicePullback_iff` says that cones in
the slice are the cones of the category, and it reads in `C` verbatim. -/
def SliceCarrableIffProjectionStatement : Prop :=
  ∀ B₀ E Γ : CObj (admStar hMGU), IsReusable hMGU E → IsReusable hMGU Γ →
    ∀ (γ : CHom hMGU Γ B₀) (p : CHom hMGU E Γ),
      CSliceCarrable (IsReusable hMGU) γ p ↔
        (∃ B, IsReusable hMGU B ∧ ∃ θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B),
          CIsIso θ ∧ (parProj₁ Γ B).comp θ = p) ∨ CIsIso p

end F34

section F37

/-- **F3.7 in `C`** (L4's `ProbeFamM.not_carrable_of_ground`): if some output term `f.t k₀` is
ground, `famK3F f` is not carrable in `C`.

Differences from L4.
- L4's theorem takes a class `Ob` with `Ob (single 0)` and `Ob (E.append (single 0))`. For
  `IsReusable hMGU` their analogues `literalObj 0` and `famObj ((i :: l) ++ [0])` are reusable by
  definition, so the two hypotheses are dropped.
- `Ground` is L4's `FreeTermLifts.Ground`, applied to L2's terms. -/
def NotCarrableOfGroundStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l'))
    (k₀ : Fin (j :: l').length), FreeTermLifts.Ground (f.t k₀) →
      ¬ CCarrable (IsReusable hMGU) (famK3F hMGU i l j l' f)

/-- **L4's `groundSigma`, read on `FamHom`**. The hom `σ : δs ++ [0] → γs` takes the output `k₀`
from the new last input `★`, at position `δs.length`, and every other output `k` from `f.φ k`; its
terms are `f`'s. L4's `ProbeFamM.groundSigma p k₀ hg` has
`att k = if k = k₀ then star E else Fin.castAdd 1 (p.att k)` and `term k = p.term k`, where
`star E` has the value `E.len`.

This is a characterisation, not a construction. The typing of `σ` at `k₀` needs L4's
`M.of_ground` read on `InM`, which is a proof; `FamGroundSigmaExistsStatement` asks for it. When
`σ` exists it is unique, by `FamHom.ext` and `Fin.ext` [hand]. -/
def IsFamGroundSigma {δs γs : List Nat} (f : FamHom δs γs) (k₀ : Fin γs.length)
    (σ : FamHom (δs ++ [0]) γs) : Prop :=
  (∀ k, (σ.φ k).val = if k = k₀ then δs.length else (f.φ k).val) ∧ ∀ k, σ.t k = f.t k

/-- **`groundSigma` exists on `FamHom`** (the definition of L4's `ProbeFamM.groundSigma`, whose
typing at `k₀` is `M.of_ground`): at a ground output `k₀`, some `σ` is `IsFamGroundSigma f k₀`. -/
def FamGroundSigmaExistsStatement : Prop :=
  ∀ (δs γs : List Nat) (f : FamHom δs γs) (k₀ : Fin γs.length), FreeTermLifts.Ground (f.t k₀) →
    ∃ σ : FamHom (δs ++ [0]) γs, IsFamGroundSigma f k₀ σ

/-- **`IsFamGroundSigma` is L4's `groundSigma`**, through `homOfFamHom`: their attachments agree
in value, and their terms agree. The two sources differ in form. L4's is
`(ctxOfList δs).append (single 0)`; L2's is `δs ++ [0]`, that is `ctxOfList (δs ++ [0])`. The two
are equal as families only up to a cast of `Fin`, so the attachments are compared by value. -/
def FamGroundSigmaMatchesStatement : Prop :=
  ∀ (hM : MIffInMStatement) (δs γs : List Nat) (f : FamHom δs γs) (k₀ : Fin γs.length)
    (hg : FreeTermLifts.Ground (f.t k₀)) (σ : FamHom (δs ++ [0]) γs),
      IsFamGroundSigma f k₀ σ ↔
        (∀ k, (σ.φ k).val = ((ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg).att k).val) ∧
          ∀ k, σ.t k = (ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg).term k

/-- **The core of F3.7 in `C`** (L4's `ProbeFamM.no_weak_pullback_of_ground`). Take `σ`, the
`groundSigma` of `f` at a ground output `k₀`. Then no cone of `C` over `famK3F f` and
`famK3F σ` is a weak pullback for the stage `Y₀`: some cone from `literalObj 0` does not factor
through it.

The mismatches, all deliberate.
- L4's `σ : E ⅋ Y₀ → Γ` has the source `E.append (single 0)`, a concatenation. `famK3F` carries it
  to `famObj ((i :: l) ++ [0])`, the right-nested `⅋` of the literals of `i :: l` and `X₀^⊥`. This
  is not Fox's `parObj (famObj (i :: l)) (literalObj 0)`; the two are isomorphic [hand], not
  equal.
- `groundSigma` is characterised by `IsFamGroundSigma`, not constructed. See
  `FamGroundSigmaExistsStatement` and `FamGroundSigmaMatchesStatement`.
- The stage `single 0` is `literalObj 0`, which is `famObj [0]` (`famObj_singleton`).
- L4's apex `R` is any family, the empty one included. Here `R` is any object of `C`. By (b) and
  `EveryObjectReusableStatement` [to do], these are, up to isomorphism, the nonempty families
  only. So the statement is the image of L4's for nonempty `R`.
- The weak-pullback hypothesis has L4's shape: a mediator for every cone from `Y₀`, with no
  uniqueness asked. -/
def NoWeakPullbackOfGroundStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l'))
    (k₀ : Fin (j :: l').length), FreeTermLifts.Ground (f.t k₀) →
    ∀ σ : FamHom (i :: (l ++ [(0 : Nat)])) (j :: l'), IsFamGroundSigma f k₀ σ →
    ∀ (R : CObj (admStar hMGU))
      (c : CCone (famK3F hMGU i l j l' f) (famK3F hMGU i (l ++ [0]) j l' σ) R),
      (∀ d : CCone (famK3F hMGU i l j l' f) (famK3F hMGU i (l ++ [0]) j l' σ)
          (literalObj hMGU 0),
        ∃ m : CHom hMGU (literalObj hMGU 0) R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) →
      False

end F37

section F36

/-- **L4's `indexDotX i e`, the map `(indexTerm i)·x : Y_e → Y_i`, as a hom of L2's `Fam_×(M)`**,
with the same attachment and term. L4's is a `Hom (single e) (single i)`. Now
`single e = ⟨1, fun _ => e⟩` and `ctxOfList [e] = ⟨1, fun j => [e][j]⟩` are equal, but not by
definition, so the hom is written directly. Its typing is a `match` on `Fin 1`, where `[i][⟨0, _⟩]`
reduces to `i`. -/
def famIndexDotX (i e : Nat) : FamHom [e] [i] where
  φ _ := ⟨0, Nat.zero_lt_one⟩
  t _ := dot (indexTerm i) X
  typed k := match k with
    | ⟨0, _⟩ => .inr ⟨X, isUnary_X, rfl⟩

/-- **F3.6's negative half in `C`** (L4's `ProbeFamM.not_carrable_indexDotX`): the arrow
`famK3F (famIndexDotX i e) : Y_e → Y_i` of `C` is not carrable. By `famK3F_singleton` and
`oneInputF_singleton`, this arrow is K3 on the literals, `unaryF e i ((indexTerm i)·x)` [hand]. -/
def NotCarrableIndexDotXStatement : Prop :=
  ∀ i e : Nat, ¬ CCarrable (IsReusable hMGU) (famK3F hMGU e [] i [] (famIndexDotX i e))

end F36

/-! ## 5. What is not transported

- **`Fam_×(M)⁰`.** L4's `carrableZero_indexDotX` and `carrableZero_rDotX` (F3.6),
  `not_carrableZero_of_ground` (F3.7) and `sections_of_carrableZero` (F3.8) are about
  `Fam_×(M)⁰`, which is `Fam_×(M)` with a strict initial object `0` adjoined (`ObZero`, `HomZero`).
  No `C⁰` is defined here, and K3 says nothing about one. So none of them is transported.
  - F3.6 keeps one precise weaker statement, `IndexDotXPullbackOrNoConeStatement` below. It is the
    `0`-free content of L4's `carrableZero_iff` for `famIndexDotX`, in `C` itself.
  - F3.8 has no such statement. Its hypothesis `CarrableZero p` is about `Fam_×(M)⁰`. Its constant
    type `E.unused p.att` may be the empty family, the formal terminal object of `C⁺`, and `C`
    has no counterpart (next item). For a nonempty unused family, its core, agent E's Theorem R
    (`sectionsBijection`, for maps without ground outputs), lives in `Fam_×(M)` and would transport
    by K3 [hand]. It is not stated here.
- **`C⁺`'s formal terminal object.** L4's `ObCPlus` and `carrablePlus_iff_projection` use the
  empty family as a terminal object. No transport is possible. By Theorem T, `C` has no terminal
  object (`noTerminal_C`), and neither does its full subcategory on the reusable objects
  (`noTerminal_negPar`). On the K3 side, the empty family is excluded on purpose, and `famObj []`
  is junk (`oneInputK3_nil_fails`, `famHom_nil_input_fails`). In `CarrableIffProjectionStatement`,
  the empty `B` of L4's `C⁺` version is the disjunct `CIsIso p`, as in L4's `ObC` version.
-/

/-- **F3.6's positive half, read in `C` without `0`.** This is not a transport of L4's
`carrableZero_indexDotX`, which lives in `Fam_×(M)⁰`. L4's `ProbeFamM.carrableZero_iff` reduces
carrability in `Fam_×(M)⁰` to a property of `Fam_×(M)` alone: along every `σ` from an object,
either no object has a cone, or a pullback exists in `Fam_×(M)`. This statement is that property
for `famK3F (famIndexDotX i e)` in `C`, with `IsReusable hMGU` for `ObC`. In `Fam_×(M)`, the
property is equivalent to `CarrableZero (indexDotX i e)` by `carrableZero_iff`, and L4's
`carrableZero_indexDotX` proves it. In `C` it claims nothing about an adjoined initial object. -/
def IndexDotXPullbackOrNoConeStatement : Prop :=
  ∀ (i e : Nat) (Δ : CObj (admStar hMGU)), IsReusable hMGU Δ →
    ∀ σ : CHom hMGU Δ (famObj hMGU [i]),
      (∀ D, IsReusable hMGU D → CCone (famK3F hMGU e [] i [] (famIndexDotX i e)) σ D → False) ∨
        CHasPullback (IsReusable hMGU) (famK3F hMGU e [] i [] (famIndexDotX i e)) σ

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
