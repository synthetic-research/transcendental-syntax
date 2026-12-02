import Experiments.LocalisedStellar.InstanceTerms

/-!
# R_c⁺: sorts, constructors and their encoding in R00's signature

The case-typed regime R_c⁺ (#58, C3: H's R_c with VH's repairs, extended by generated finite types,
as TFa's brief fixes it at ll. 64–103) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the
established reconstruction in the main library. This module carries its sorts and the terms of
each sort, B1–B4 of the plan (issuecomment-7284732686, §1.1), statement first.

**What it defines.**
- *Sorts* (B1, A12): `CaseSort B`, the generated types `τ ::= 1 | τ+τ | τ×τ` over base sorts `B`. A
  `SortSignature` gives the base sorts and their constructors; `b4Signature` is B4's (`B`, `E`, `U`
  with constants, `N` with `0` and `s`), and `genSignature` has no base sort. `emptyBaseSignature`
  has one base sort and no constructor, so its base sort is uninhabited: the review of #480's
  calibration signature, moved here from `CaseTyped.EmptySortCalibration` when
  `CaseTyped.EmptyTypeCalibration` became its second consumer.
- *Constructors* (B2) and *their encoding* (B2′, H's repair R7 extended): each constructor is a
  plain unary symbol of R00's `signature` applied to its arguments, `l` for none, the argument for
  one, `a·b` for two: `⋆ := h_⋆(l)`, `inl(t) := h_inl(t)`, `inr(t) := h_inr(t)`,
  `pair(a, b) := h_pair(a·b)`, and a base constructor `c` gets `h_c` with `h_c` the symbol
  `baseSymbol (code c)`.
- *Source terms* (`GTerm`): the terms of the sources, with a sort on every variable occurrence, as
  the executors carry them (vh `Var`, l. 19; tfsorts `inst`, gvh `tvar_occ`), and their sort
  judgement `GTerm.HasSort`.
- *Lean-level term languages* (B3): `InT S Γ τ t`, `t ∈ T_τ` under a sort context `Γ` (a partial
  map from variable names to sorts), with Z2 built in: a variable of an uninhabited sort is in no
  `T_τ` (tfsorts `in_T`, ll. 94–100, `CONFIG['empty_vars'] = False`). Values `IsValue S τ v` (V_τ,
  tfsorts `values`, ll. 72–83) and instance sets `InstanceSet` (⟦t⟧, tfsorts `inst`, ll. 274–280).

**What it proves: the encoding corresponds** (decision of 30 November 2026, requirement 2).
- *Injectivity*, on the source terms sorted by one context: `GTerm.encode_injective`.
- *No confusion*: distinct constructors have distinct heads (`ctorTerm_ne_of_ne`), `pair` is never
  R00's `dot` (`pairTerm_ne_dot`, `ctorTerm_ne_dot`), and no encoded constructor is a variable, `l`,
  `r` or a site ray (`ctorTerm_ne_var`, `ctorTerm_ne_branchTerm`, `ctorTerm_ne_siteRay`); encoded
  terms are plain (`GTerm.plainTerm_encode`), and substitution commutes with the encoding
  (`GTerm.encode_subst`).
- *Sorting is preserved*, both ways: `GTerm.inT_encode_iff` (a source term sorted by `Γ` is in the
  Lean-level `T_τ` exactly when it has sort `τ` and satisfies Z2) and `GTerm.exists_of_inT` (every
  Lean term of `T_τ` is the encoding of such a source term); for values, `GTerm.isValue_encode_iff`
  and `GTerm.exists_of_isValue` (`V_τ` is the image of the closed source terms of sort `τ`).
- *The common fragment with R00, named*: R00's universe admits any plain payload (its `LocatedRay`
  asks only `PlainTerm`), so R00's payloads are not limited to symbols below `6`, and the reserved
  symbols `6`, `8`, `10` and `12` are symbols of the ambient `signature`. The fragment that R00 and
  R_c⁺ share is therefore named, not inferred from the numbering: the payloads with no reserved
  constructor symbol (`NoGenCtor`), which is what R_c⁺ asks at R00 positions. The payloads of R00's
  own constructions, whose symbols lie below `6`, are in it (`noGenCtor_of_symbolsBelow`), and no
  encoded constructor term has its symbols below `6` (`not_symbolsBelow_ctorTerm`,
  `GTerm.not_symbolsBelow_encode`). Conservativity over R00 (plan §1.2 (f)), a target to come, is
  claimed on this fragment only (the review of #474, issuecomment-7288615250).
- *The two-sort rejection*, per occurrence (plan §1.4, following the text, TFa brief l. 85, and gvh
  `tvar_occ`, ll. 158–166, 300–306): a list of source terms is sorted by one context exactly when no
  name occurs with two sorts in it (`GTerm.exists_sortedBy_iff`).
- *Inhabitedness*: when every base sort is inhabited, every sort is (`sortInhabited_of_bases`); so
  every generated type is (`sortInhabited_gen`, at `genSignature`, which has no base sort). The
  latter was proved twice, in `CaseTyped.CoPoints` (`sortInhabited_gen`) and
  `CaseTyped.ChainExecutions` (`genSortInhabited`); the layering follow-up after D4 (the review of
  #486) keeps one definition here, under the first name, with the second's choice-free proof.
- *Sorted terms are plain* (`InTWith.plainTerm`), moved here from `CaseTyped.PointTests` once
  `CaseTyped.Grounding` also needed it.

**The named hypotheses.** Sorting: `GTerm.SortedBy Γ t`, every variable occurrence of `t` carries
the sort `Γ` gives its name. Z2: `GTerm.VarsInhabited t`, no variable of `t` has an uninhabited
sort. Inhabitedness: `BasesInhabited S`, every base sort has a closed value (VH report ll. 52–53,
the second fact of VH's step 4, which Z2 alone does not give). Each theorem states which it uses.

**Choices made here, where the sources leave them open.**
- *The symbol numbers.* The sources fix none (H report ll. 142–145: "fresh unary h's"). The even
  symbols `6`, `8`, `10`, `12` serve `⋆`, `inl`, `inr`, `pair`, and `14 + 2k` the base constructor
  of code `k`: all are plain and unary in R00's `signature` (arity one outside `{1, 2, 3, 5}`), and
  none is a colour (the colours are `0`, `4` and `7 + 4k`). They are ES2022's position symbols `p_v`
  of the proof translation (`ProofStructureVehicle`), which R00's own constructions do not use in
  payloads. They are not fresh for R00's universe, which admits any plain payload: `signature` has
  no symbol that no construction names. So nothing is claimed from the numbering alone; the common
  fragment with R00 is the payloads with no reserved constructor symbol (`NoGenCtor`, above).
- *Arguments.* A base constructor has a list of argument sorts, encoded as `l`, `a` or
  `a·(b·…)`; with zero, one and two arguments this is exactly B2′'s pattern.
- *Sorts of variables.* A sort context `Γ : Nat → Option (CaseSort S.Base)` gives each name of a
  star one sort, or none for an R00 variable. This is the per-occurrence two-sort rejection, built
  into the representation and proved equivalent to it on source terms (`GTerm.exists_sortedBy_iff`).

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** That interaction generates the sorts or the constructors: they are
supplied (TFa §4). The encoding is Lean's representation of the sources' terms (L.encoding), and its
correspondence theorems are about terms only.

**Ledger** (plan §4). Scope: base. Supplied here: S0.sorts (B1–B3: the sort grammar, the generated
constructors and their symbols, nested sorts with Z2; TFa brief ll. 85–95; tfsorts ll. 3–4, 19–22,
51–135; gvh ll. 73–128, 158–166, 261–316; vh ll. 31, 173–209), and S0.pres's values and instance
sets (B4; tfsorts ll. 72–83, 274–280). Lean-only: L.encoding, the encoding B2′ and its
correspondence theorems (H report ll. 142–145; B4 synthesis l. 14). Support, proved: the other
lemmas, among them `sortInhabited_gen` (S0.sorts, the row it had in `CaseTyped.CoPoints`).
Calibration: `emptyBaseSignature` (S0.sorts), with the row it had in
`CaseTyped.EmptySortCalibration`. Generated here: nothing.

**Scope.** First-order terms over R00's `signature`, with syntactic equality; no constellation, no
diagram and no `hMGU`. Not ES2022 as printed: the constructors and sorts are supplied (TFa §4).

**Imports.** `LocalisedStellar.InstanceTerms`, for `SymbolsBelow` (the symbols of R00's own
constructions); through it the library's terms (`Term`, `Term.subst`, `PlainTerm`) and R00's
`signature`, `dot`, `branchTerm` and `siteRay`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Sorts (B1, A12) -/

/-- **The sorts of R_c⁺** (B1; ledger S0.sorts): the generated types `τ ::= 1 | τ+τ | τ×τ` (TFa
brief l. 89; tfsorts `parse`, ll. 51–65; gvh ll. 73–128) over the base sorts `B` (vh `CASE`, l. 31;
tfsorts docstring, ll. 3–4), parametric in the base sorts (plan §1.4, A12). -/
inductive CaseSort (B : Type) where
  /-- The unit type `1`. -/
  | one
  /-- The sum `a + b`. -/
  | sum (a b : CaseSort B)
  /-- The product `a × b`. -/
  | prod (a b : CaseSort B)
  /-- A base sort of the signature. -/
  | base (b : B)
  deriving DecidableEq

/-- **A sort signature** (A12, A19; ledger S0.sorts): the base sorts, and for each base constructor
the sort it builds, its argument sorts and a code that allocates its symbol (B2′). Recursive base
sorts are entries whose constructors take the sort itself, as `s : N → N` (plan §1.4, A19). -/
structure SortSignature where
  /-- The base sorts. -/
  Base : Type
  /-- The base constructors. -/
  Ctor : Type
  /-- The sort each constructor builds. -/
  result : Ctor → Base
  /-- Its argument sorts. -/
  args : Ctor → List (CaseSort Base)
  /-- Its code: the constructor gets the symbol `baseSymbol (code c)`. -/
  code : Ctor → Nat
  /-- Distinct constructors have distinct codes. -/
  code_injective : ∀ {c c' : Ctor}, code c = code c' → c = c'

/-- **The generated constructors** (B2; ledger S0.sorts): `⋆`, `inl`, `inr` and `pair`, fresh
symbols in the sources, supplied (TFa brief l. 88; tfsorts `GEN_CTORS`, l. 22); in Lean, reserved
symbols of R00's `signature` (`GenCtor.symbol`). -/
inductive GenCtor where
  /-- `⋆`, the point of `1`. -/
  | unit
  /-- `inl`. -/
  | inl
  /-- `inr`. -/
  | inr
  /-- `pair`. -/
  | pair
  deriving DecidableEq

/-- **The symbol of a generated constructor** (B2′; ledger L.encoding): `6`, `8`, `10` and `12`,
plain and unary in R00's `signature`, never a colour. A choice: the sources fix no number (H report
ll. 142–145). They are symbols of `signature`, which R00's plain payloads may use, so nothing is
claimed from the numbering: the common fragment with R00 is `NoGenCtor`. -/
def GenCtor.symbol : GenCtor → Nat
  | .unit => 6
  | .inl => 8
  | .inr => 10
  | .pair => 12

/-- **The symbol of the base constructor with code `k`** (B2′; ledger L.encoding): `14 + 2k`, above
the generated constructors' symbols. -/
def baseSymbol (k : Nat) : Nat := 14 + 2 * k

/-- **A generated constructor's symbol** (B3's constructor clause; ledger S0.sorts). -/
def IsGenSymbol (f : Nat) : Prop := ∃ g : GenCtor, g.symbol = f

/-! ## The encoding (B2′) -/

section Encoding

/-- **The plain unary symbol `f` applied to `u`**, `h_f(u)` (B2′; ledger L.encoding). -/
def ctorTerm (f : Nat) (u : Term signature) : Term signature :=
  .app (.plain f) fun _ => u

/-- **The arguments of a constructor as one term** (B2′; ledger L.encoding): `l` for none, the
argument itself for one, and `a·(b·…)` for more. -/
def argsTerm : (n : Nat) → (Fin n → Term signature) → Term signature
  | 0, _ => branchTerm .left
  | 1, u => u 0
  | n + 2, u => dot (u 0) (argsTerm (n + 1) fun i => u i.succ)

/-- **`⋆ := h_⋆(l)`** (B2′; ledger L.encoding). -/
def unitTerm : Term signature := ctorTerm GenCtor.unit.symbol (branchTerm .left)

/-- **`inl(u) := h_inl(u)`** (B2′; ledger L.encoding). -/
def inlTerm (u : Term signature) : Term signature := ctorTerm GenCtor.inl.symbol u

/-- **`inr(u) := h_inr(u)`** (B2′; ledger L.encoding). -/
def inrTerm (u : Term signature) : Term signature := ctorTerm GenCtor.inr.symbol u

/-- **`pair(u, v) := h_pair(u·v)`** (B2′; ledger L.encoding): the wrapper keeps `pair` apart from
R00's `dot` (`pairTerm_ne_dot`). -/
def pairTerm (u v : Term signature) : Term signature := ctorTerm GenCtor.pair.symbol (dot u v)

/-- **The base constructor `c` applied to `us`** (B2′; ledger L.encoding): `ĉ := h_c(l)` for a
constant, `s(u) := h_s(u)` for one argument (H report ll. 143–144). -/
def baseTerm (S : SortSignature) (c : S.Ctor) (us : Fin (S.args c).length → Term signature) :
    Term signature :=
  ctorTerm (baseSymbol (S.code c)) (argsTerm _ us)

theorem lt_arity_of_six_le {f : Nat} (hf : 6 ≤ f) : 0 < signature.arity f := by
  show 0 < (if f = 1 then 2 else if f = 2 ∨ f = 3 ∨ f = 5 then 0 else 1)
  split
  · omega
  · split
    · omega
    · exact Nat.one_pos

theorem GenCtor.six_le_symbol : ∀ g : GenCtor, 6 ≤ g.symbol
  | .unit | .inl | .inr | .pair => by decide

theorem GenCtor.symbol_injective : ∀ {g g' : GenCtor}, g.symbol = g'.symbol → g = g'
  | .unit, .unit, _ | .inl, .inl, _ | .inr, .inr, _ | .pair, .pair, _ => rfl
  | .unit, .inl, h | .unit, .inr, h | .unit, .pair, h | .inl, .unit, h | .inl, .inr, h
  | .inl, .pair, h | .inr, .unit, h | .inr, .inl, h | .inr, .pair, h | .pair, .unit, h
  | .pair, .inl, h | .pair, .inr, h => absurd h (by decide)

theorem GenCtor.symbol_ne_baseSymbol (g : GenCtor) (k : Nat) : g.symbol ≠ baseSymbol k := by
  cases g <;> simp only [GenCtor.symbol, baseSymbol] <;> omega

theorem baseSymbol_injective {k k' : Nat} (h : baseSymbol k = baseSymbol k') : k = k' := by
  unfold baseSymbol at h; omega

theorem six_le_baseSymbol (k : Nat) : 6 ≤ baseSymbol k := by
  unfold baseSymbol; omega

/-- **`h_f(u) = h_g(v)` determines the symbol and the argument** (ledger L.encoding), for a unary
`g`. -/
theorem ctorTerm_inj {f g : Nat} {u v : Term signature} (hg : 6 ≤ g)
    (h : ctorTerm f u = ctorTerm g v) : f = g ∧ u = v := by
  unfold ctorTerm at h
  injection h with hh ha
  injection hh with hfg
  subst hfg
  exact ⟨rfl, congrFun (eq_of_heq ha) ⟨0, lt_arity_of_six_le hg⟩⟩

/-- **No confusion between constructors** (ledger L.encoding): distinct symbols give distinct terms.
-/
theorem ctorTerm_ne_of_ne {f g : Nat} {u v : Term signature} (hg : 6 ≤ g) (hfg : f ≠ g) :
    ctorTerm f u ≠ ctorTerm g v :=
  fun h => hfg (ctorTerm_inj hg h).1

/-- **No encoded constructor is R00's `dot`** (ledger L.encoding). -/
theorem ctorTerm_ne_dot {f : Nat} {u x y : Term signature} (hf : f ≠ 1) :
    ctorTerm f u ≠ dot x y := by
  intro h
  unfold ctorTerm dot at h
  injection h with hh
  injection hh with h1
  exact hf h1

/-- **`pair(u, v)` is never `x·y`** (ledger L.encoding; B2′, B3): the wrapper keeps `pair` apart
from R00's `dot`. -/
theorem pairTerm_ne_dot (u v x y : Term signature) : pairTerm u v ≠ dot x y :=
  ctorTerm_ne_dot (by decide)

/-- **No encoded constructor is a variable** (ledger L.encoding). -/
theorem ctorTerm_ne_var {f x : Nat} {u : Term signature} : ctorTerm f u ≠ .var x := by
  intro h
  unfold ctorTerm at h
  cases h

/-- **No encoded constructor is `l` or `r`** (ledger L.encoding). -/
theorem ctorTerm_ne_branchTerm {f : Nat} {u : Term signature} (hf : 6 ≤ f) (b : Branch) :
    ctorTerm f u ≠ branchTerm b := by
  intro h
  cases b <;> (unfold ctorTerm branchTerm at h; injection h with hh; injection hh with h1; omega)

/-- **No encoded constructor is a site ray** (ledger L.encoding): its head is plain, a site ray's is
a colour. -/
theorem ctorTerm_ne_siteRay {f : Nat} {u : Term signature} (b : Bool) (ℓ : StableSite)
    (t : Term signature) : ctorTerm f u ≠ LocalisedStellar.siteRay b ℓ t := by
  intro h
  unfold ctorTerm LocalisedStellar.siteRay colouredBy at h
  injection h with hh
  cases hh

/-- **`argsTerm n` is injective** (ledger L.encoding), for each number of arguments. -/
theorem argsTerm_injective : ∀ (n : Nat) {us vs : Fin n → Term signature},
    argsTerm n us = argsTerm n vs → us = vs
  | 0, _, _, _ => funext fun i => i.elim0
  | 1, _, _, h => funext fun
      | ⟨0, _⟩ => h
      | ⟨_ + 1, hi⟩ => absurd hi (by omega)
  | n + 2, us, vs, h => by
      obtain ⟨h0, hrest⟩ := dot_inj h
      have ih := argsTerm_injective (n + 1) hrest
      funext i
      induction i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun ih j

theorem subst_ctorTerm (θ : Nat → Term signature) (f : Nat) (u : Term signature) :
    Term.subst θ (ctorTerm f u) = ctorTerm f (Term.subst θ u) := rfl

theorem subst_argsTerm (θ : Nat → Term signature) : ∀ (n : Nat) (us : Fin n → Term signature),
    Term.subst θ (argsTerm n us) = argsTerm n fun i => Term.subst θ (us i)
  | 0, _ => subst_branchTerm θ .left
  | 1, _ => rfl
  | n + 2, us => by
      show Term.subst θ (dot _ _) = dot _ _
      rw [subst_dot, subst_argsTerm θ (n + 1)]

theorem plainTerm_ctorTerm {f : Nat} {u : Term signature} (hu : PlainTerm u) :
    PlainTerm (ctorTerm f u) :=
  .app f _ fun _ => hu

theorem plainTerm_argsTerm : ∀ (n : Nat) {us : Fin n → Term signature}, (∀ i, PlainTerm (us i)) →
    PlainTerm (argsTerm n us)
  | 0, _, _ => plainTerm_branchTerm _
  | 1, _, h => h 0
  | n + 2, _, h => plainTerm_dot (h 0) (plainTerm_argsTerm (n + 1) fun i => h i.succ)

end Encoding

/-! ## The Lean-level term languages (B3) and values (B4) -/

section TermLanguages

variable (S : SortSignature)

/-- **The terms of sort `τ`, with a condition `V` on variables** (B3; ledger S0.sorts): `T_1 = {⋆}`,
`T_{a+b} = inl(T_a) ∪ inr(T_b)`, `T_{a×b} = pair(T_a, T_b)`, the base constructors at their sorts,
and the variables `x` of sort `s` with `V x s` (TFa brief ll. 91–93; tfsorts `in_T`, ll. 94–115;
gvh `in_T`, ll. 261–286). `InT` and `IsValue` are its two instances. -/
inductive InTWith (V : Nat → CaseSort S.Base → Prop) : CaseSort S.Base → Term signature → Prop
  /-- A variable, under the condition `V`. -/
  | var {x : Nat} {s : CaseSort S.Base} : V x s → InTWith V s (.var x)
  /-- `⋆ ∈ T_1`. -/
  | unit : InTWith V .one unitTerm
  /-- `inl(T_a) ⊆ T_{a+b}`. -/
  | inl {a b : CaseSort S.Base} {u : Term signature} :
      InTWith V a u → InTWith V (.sum a b) (inlTerm u)
  /-- `inr(T_b) ⊆ T_{a+b}`. -/
  | inr {a b : CaseSort S.Base} {u : Term signature} :
      InTWith V b u → InTWith V (.sum a b) (inrTerm u)
  /-- `pair(T_a, T_b) ⊆ T_{a×b}`. -/
  | pair {a b : CaseSort S.Base} {u v : Term signature} :
      InTWith V a u → InTWith V b v → InTWith V (.prod a b) (pairTerm u v)
  /-- A base constructor applied to terms of its argument sorts. -/
  | base {c : S.Ctor} {us : Fin (S.args c).length → Term signature} :
      (∀ i, InTWith V ((S.args c).get i) (us i)) → InTWith V (.base (S.result c)) (baseTerm S c us)

/-- **The closed values `V_τ`** (B4; ledger S0.pres): the terms of `T_τ` with no variable (tfsorts
`values`, ll. 72–83). -/
def IsValue (τ : CaseSort S.Base) (v : Term signature) : Prop :=
  InTWith S (fun _ _ => False) τ v

/-- **An inhabited sort**: it has a closed value (ledger S0.sorts; tfsorts `inhabited`, ll. 86–87).
-/
def SortInhabited (τ : CaseSort S.Base) : Prop := ∃ v, IsValue S τ v

/-- **Inhabitedness, the named hypothesis** (ledger S0.sorts): every base sort has a closed value.
With it every sort is inhabited (`sortInhabited_of_bases`); it is VH's second fact of step 4 (VH
report ll. 52–53), which Z2 alone does not give. Grounding does not need it: Z2 keeps the sort
of every variable inhabited, which is all that grounding uses
(`pairDiagram_correct_iff_groundCorrect`, in `CaseTyped.Grounding`; plan §0, Finding 3). -/
def BasesInhabited : Prop := ∀ b : S.Base, SortInhabited S (.base b)

/-- **A sort context** (B3, B5; ledger S0.sorts): the sort of each variable name of one star, or
none for an R00 variable. -/
abbrev SortCtx := Nat → Option (CaseSort S.Base)

/-- **The variable condition of Z2** (B3; ledger S0.sorts): the variable has its sort in `Γ`, and
that sort is inhabited (tfsorts `in_T`, l. 100, with `CONFIG['empty_vars'] = False`, l. 19). -/
def Z2Var (Γ : SortCtx S) (x : Nat) (s : CaseSort S.Base) : Prop :=
  Γ x = some s ∧ SortInhabited S s

/-- **`t ∈ T_τ` under the sort context `Γ`** (B3; ledger S0.sorts), with Z2: a variable occurs at a
position of its own sort, and no variable has an uninhabited sort. -/
def InT (Γ : SortCtx S) (τ : CaseSort S.Base) (t : Term signature) : Prop :=
  InTWith S (Z2Var S Γ) τ t

/-- **A closed sorted substitution** for `Γ` (B4; ledger S0.pres): a closed value of its sort for
every sorted variable. -/
def ClosedSorted (Γ : SortCtx S) (θ : Nat → Term signature) : Prop :=
  ∀ x s, Γ x = some s → IsValue S s (θ x)

/-- **The instance set `⟦t⟧`** (B4; ledger S0.pres): the closed instances of `t` under closed sorted
substitutions (tfsorts `inst`, ll. 274–280). -/
def InstanceSet (Γ : SortCtx S) (t : Term signature) (v : Term signature) : Prop :=
  ∃ θ, ClosedSorted S Γ θ ∧ Term.subst θ t = v

variable {S}

/-- **With inhabited bases, every sort is inhabited** (ledger S0.sorts). -/
theorem sortInhabited_of_bases (h : BasesInhabited S) : ∀ τ : CaseSort S.Base, SortInhabited S τ
  | .one => ⟨_, InTWith.unit⟩
  | .sum a _ => let ⟨_, hv⟩ := sortInhabited_of_bases h a; ⟨_, InTWith.inl hv⟩
  | .prod a b =>
      let ⟨_, hv⟩ := sortInhabited_of_bases h a
      let ⟨_, hw⟩ := sortInhabited_of_bases h b
      ⟨_, InTWith.pair hv hw⟩
  | .base b => h b

/-- **The terms of a sort are plain** (support; ledger S0.sorts): they are built from variables and
the plain constructor symbols. Moved here from `CaseTyped.PointTests` once `CaseTyped.Grounding`
also needed it. -/
theorem InTWith.plainTerm {V : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base}
    {t : Term signature} (h : InTWith S V τ t) : PlainTerm t := by
  induction h with
  | var _ => exact .var _
  | unit => exact plainTerm_ctorTerm (plainTerm_branchTerm _)
  | inl _ ih => exact plainTerm_ctorTerm ih
  | inr _ ih => exact plainTerm_ctorTerm ih
  | pair _ _ ih₁ ih₂ => exact plainTerm_ctorTerm (plainTerm_dot ih₁ ih₂)
  | base _ ih => exact plainTerm_ctorTerm (plainTerm_argsTerm _ ih)

/-- **Inversion at a constructor head** (ledger S0.sorts): a term `h_f(u)` of `T_τ` is `⋆`, an
`inl`, an `inr`, a `pair` or a base constructor, at the matching sort. -/
theorem InTWith.inv_ctorTerm {V : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base} {f : Nat}
    {u : Term signature} (h : InTWith S V τ (ctorTerm f u)) :
    (f = GenCtor.unit.symbol ∧ u = branchTerm .left ∧ τ = .one) ∨
    (f = GenCtor.inl.symbol ∧ ∃ a b, τ = .sum a b ∧ InTWith S V a u) ∨
    (f = GenCtor.inr.symbol ∧ ∃ a b, τ = .sum a b ∧ InTWith S V b u) ∨
    (f = GenCtor.pair.symbol ∧ ∃ a b u₁ u₂, u = dot u₁ u₂ ∧ τ = .prod a b ∧
      InTWith S V a u₁ ∧ InTWith S V b u₂) ∨
    (∃ (c : S.Ctor) (us : Fin (S.args c).length → Term signature), f = baseSymbol (S.code c) ∧
      u = argsTerm _ us ∧ τ = .base (S.result c) ∧ ∀ i, InTWith S V ((S.args c).get i) (us i)) := by
  generalize ht : ctorTerm f u = t at h
  cases h with
  | var _ => exact absurd ht ctorTerm_ne_var
  | unit =>
      obtain ⟨rfl, rfl⟩ := ctorTerm_inj (GenCtor.six_le_symbol .unit) ht
      exact .inl ⟨rfl, rfl, rfl⟩
  | inl hu =>
      obtain ⟨rfl, rfl⟩ := ctorTerm_inj (GenCtor.six_le_symbol .inl) ht
      exact .inr (.inl ⟨rfl, _, _, rfl, hu⟩)
  | inr hu =>
      obtain ⟨rfl, rfl⟩ := ctorTerm_inj (GenCtor.six_le_symbol .inr) ht
      exact .inr (.inr (.inl ⟨rfl, _, _, rfl, hu⟩))
  | pair hu hv =>
      obtain ⟨rfl, rfl⟩ := ctorTerm_inj (GenCtor.six_le_symbol .pair) ht
      exact .inr (.inr (.inr (.inl ⟨rfl, _, _, _, _, rfl, rfl, hu, hv⟩)))
  | @base c us hus =>
      obtain ⟨rfl, rfl⟩ := ctorTerm_inj (six_le_baseSymbol _) ht
      exact .inr (.inr (.inr (.inr ⟨c, us, rfl, rfl, rfl, hus⟩)))

/-- **Inversion at a variable** (ledger S0.sorts). -/
theorem InTWith.inv_var {V : Nat → CaseSort S.Base → Prop} {τ : CaseSort S.Base} {x : Nat}
    (h : InTWith S V τ (.var x)) : V x τ := by
  generalize ht : (Term.var x : Term signature) = t at h
  cases h with
  | var hv => cases ht; exact hv
  | unit => exact absurd ht.symm ctorTerm_ne_var
  | inl _ => exact absurd ht.symm ctorTerm_ne_var
  | inr _ => exact absurd ht.symm ctorTerm_ne_var
  | pair _ _ => exact absurd ht.symm ctorTerm_ne_var
  | base _ => exact absurd ht.symm ctorTerm_ne_var

/-- **A weaker condition on variables keeps a term in its language** (ledger S0.sorts). -/
theorem InTWith.mono {V V' : Nat → CaseSort S.Base → Prop} (hV : ∀ x s, V x s → V' x s)
    {τ : CaseSort S.Base} {t : Term signature} (h : InTWith S V τ t) : InTWith S V' τ t := by
  induction h with
  | var hv => exact .var (hV _ _ hv)
  | unit => exact .unit
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | base _ ih => exact .base ih

/-- **The values are the terms of `T_τ` under the empty sort context** (ledger S0.pres), which sorts
no variable. -/
theorem isValue_iff_inT_none {τ : CaseSort S.Base} {v : Term signature} :
    IsValue S τ v ↔ InT S (fun _ => none) τ v := by
  constructor
  · intro h
    exact InTWith.mono (fun _ _ hx => hx.elim) h
  · intro h
    refine InTWith.mono (fun x s (hx : Z2Var S (fun _ => none) x s) => ?_) h
    cases hx.1

end TermLanguages

/-! ## Source terms, with a sort on every variable occurrence -/

section Source

variable {S : SortSignature}

/-- **Finite choice, without the axiom of choice** (a helper, no ledger item): a family of witnesses
over `Fin n`. -/
theorem exists_fin_family {α : Type} :
    ∀ {n : Nat} {P : Fin n → α → Prop}, (∀ i, ∃ a, P i a) → ∃ f : Fin n → α, ∀ i, P i (f i)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | _ + 1, P, h => by
      obtain ⟨a₀, h₀⟩ := h 0
      obtain ⟨f, hf⟩ := exists_fin_family (P := fun i => P i.succ) fun i => h i.succ
      refine ⟨fun i => Fin.cases a₀ f i, fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact h₀
      | succ j => exact hf j

/-- **A list with no member is empty** (a helper, no ledger item), without the axiom of choice. -/
theorem eq_nil_of_forall_not_mem {α : Type} : ∀ {l : List α}, (∀ a, a ∉ l) → l = []
  | [], _ => rfl
  | a :: _, h => absurd List.mem_cons_self (h a)

/-- **The terms of the sources** (B2, B3; ledger S0.sorts): variables with their sort, as the
executors carry them (vh `Var`, l. 19; tfsorts `inl`, `inr`, `pair`, ll. 25–34; gvh `INL`, `INR`,
`PAIR`, ll. 89–98), and the constructors as free symbols. -/
inductive GTerm (S : SortSignature) : Type where
  /-- A variable occurrence `x : s`. -/
  | var (x : Nat) (s : CaseSort S.Base)
  /-- `⋆`. -/
  | unit
  /-- `inl(t)`. -/
  | inl (t : GTerm S)
  /-- `inr(t)`. -/
  | inr (t : GTerm S)
  /-- `pair(t, u)`. -/
  | pair (t u : GTerm S)
  /-- A base constructor applied to its arguments. -/
  | base (c : S.Ctor) (args : Fin (S.args c).length → GTerm S)

namespace GTerm

/-- **The encoding of a source term** (B2′; ledger L.encoding): constructors to their h-symbols,
variables to themselves, their sorts forgotten (`SortCtx` keeps them). -/
def encode : GTerm S → Term signature
  | .var x _ => .var x
  | .unit => unitTerm
  | .inl t => inlTerm t.encode
  | .inr t => inrTerm t.encode
  | .pair t u => pairTerm t.encode u.encode
  | .base c args => baseTerm S c fun i => (args i).encode

/-- **The sort judgement of the sources** (B3; ledger S0.sorts): every variable occurrence at a
position of its own sort (TFa brief ll. 90–95), without Z2. -/
inductive HasSort : GTerm S → CaseSort S.Base → Prop
  /-- `x : s` has sort `s`. -/
  | var (x : Nat) (s : CaseSort S.Base) : HasSort (.var x s) s
  /-- `⋆ : 1`. -/
  | unit : HasSort .unit .one
  /-- `inl(t) : a + b` for `t : a`. -/
  | inl {t : GTerm S} {a b : CaseSort S.Base} : HasSort t a → HasSort (.inl t) (.sum a b)
  /-- `inr(t) : a + b` for `t : b`. -/
  | inr {t : GTerm S} {a b : CaseSort S.Base} : HasSort t b → HasSort (.inr t) (.sum a b)
  /-- `pair(t, u) : a × b`. -/
  | pair {t u : GTerm S} {a b : CaseSort S.Base} :
      HasSort t a → HasSort u b → HasSort (.pair t u) (.prod a b)
  /-- A base constructor at its arguments' sorts. -/
  | base {c : S.Ctor} {args : Fin (S.args c).length → GTerm S} :
      (∀ i, HasSort (args i) ((S.args c).get i)) → HasSort (.base c args) (.base (S.result c))

/-- **Sorting, the named hypothesis** (B3; ledger L.encoding): every variable occurrence of `t`
carries the sort that `Γ` gives its name. -/
def SortedBy (Γ : SortCtx S) : GTerm S → Prop
  | .var x s => Γ x = some s
  | .unit => True
  | .inl t => t.SortedBy Γ
  | .inr t => t.SortedBy Γ
  | .pair t u => t.SortedBy Γ ∧ u.SortedBy Γ
  | .base _ args => ∀ i, (args i).SortedBy Γ

/-- **Z2, the named hypothesis** (B3; ledger L.encoding): no variable occurrence of `t` has an
uninhabited sort (tfsorts `CONFIG['empty_vars'] = False`, l. 19). -/
def VarsInhabited : GTerm S → Prop
  | .var _ s => SortInhabited S s
  | .unit => True
  | .inl t => t.VarsInhabited
  | .inr t => t.VarsInhabited
  | .pair t u => t.VarsInhabited ∧ u.VarsInhabited
  | .base _ args => ∀ i, (args i).VarsInhabited

/-- **Every variable occurrence, with its sort** (ledger L.encoding; gvh `tvar_occ`, ll. 158–166).
-/
def varOccs : GTerm S → List (Nat × CaseSort S.Base)
  | .var x s => [(x, s)]
  | .unit => []
  | .inl t => t.varOccs
  | .inr t => t.varOccs
  | .pair t u => t.varOccs ++ u.varOccs
  | .base _ args => (List.ofFn fun i => (args i).varOccs).flatten

/-- **Substitution of source terms** (ledger L.encoding) for variables, whatever their annotated
sort. -/
def subst (θ : Nat → GTerm S) : GTerm S → GTerm S
  | .var x _ => θ x
  | .unit => .unit
  | .inl t => .inl (t.subst θ)
  | .inr t => .inr (t.subst θ)
  | .pair t u => .pair (t.subst θ) (u.subst θ)
  | .base c args => .base c fun i => (args i).subst θ

/-- **No name with two sorts** (ledger S0.sorts): the per-occurrence two-sort rejection of the text
(TFa brief l. 85) and of gvh (`typed`, ll. 300–306), on a list of occurrences. -/
def OneSortPerName (occs : List (Nat × CaseSort S.Base)) : Prop :=
  ∀ x s s', (x, s) ∈ occs → (x, s') ∈ occs → s = s'

theorem sortedBy_iff_varOccs {Γ : SortCtx S} :
    ∀ t : GTerm S, t.SortedBy Γ ↔ ∀ p ∈ t.varOccs, Γ p.1 = some p.2
  | .var x s => by simp [SortedBy, varOccs]
  | .unit => by simp [SortedBy, varOccs]
  | .inl t => sortedBy_iff_varOccs t
  | .inr t => sortedBy_iff_varOccs t
  | .pair t u => by
      simp only [SortedBy, varOccs, List.mem_append]
      rw [sortedBy_iff_varOccs t, sortedBy_iff_varOccs u]
      exact ⟨fun ⟨h₁, h₂⟩ p hp => hp.elim (h₁ p) (h₂ p),
        fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩⟩
  | .base _ args => by
      simp only [SortedBy, varOccs, List.mem_flatten, List.mem_ofFn]
      constructor
      · rintro h p ⟨l, ⟨i, rfl⟩, hp⟩
        exact (sortedBy_iff_varOccs (args i)).mp (h i) p hp
      · intro h i
        exact (sortedBy_iff_varOccs (args i)).mpr fun p hp => h p ⟨_, ⟨i, rfl⟩, hp⟩

/-- **The sort of the first occurrence of a name** (ledger L.encoding) in a list of occurrences, or
none. -/
def firstSort : List (Nat × CaseSort S.Base) → Nat → Option (CaseSort S.Base)
  | [], _ => none
  | p :: l, x => if p.1 = x then some p.2 else firstSort l x

/-- **A name that occurs has a first occurrence** (ledger L.encoding), with its sort. -/
theorem firstSort_of_mem : ∀ {l : List (Nat × CaseSort S.Base)} {x : Nat} {s : CaseSort S.Base},
    (x, s) ∈ l → ∃ s', firstSort l x = some s' ∧ (x, s') ∈ l
  | p :: l, x, _, h => by
      unfold firstSort
      by_cases hp : p.1 = x
      · rw [ite_eq_left hp]
        refine ⟨p.2, rfl, ?_⟩
        have hpx : (x, p.2) = p := by rw [← hp]
        rw [hpx]
        exact List.mem_cons_self
      · rw [ite_eq_right hp]
        rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg Prod.fst h).symm hp
        · obtain ⟨s', h₁, h₂⟩ := firstSort_of_mem h
          exact ⟨s', h₁, List.mem_cons_of_mem _ h₂⟩

/-- **The two-sort rejection is exactly sortability** (ledger L.encoding): the terms of a list (the
payloads of one star) are sorted by one context exactly when no name occurs in them with two sorts,
every occurrence counted (plan §1.4; gvh `tvar_occ`). -/
theorem exists_sortedBy_iff (ts : List (GTerm S)) :
    (∃ Γ : SortCtx S, ∀ t ∈ ts, t.SortedBy Γ) ↔ OneSortPerName (ts.flatMap varOccs) := by
  constructor
  · rintro ⟨Γ, hΓ⟩ x s s' hs hs'
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨t', ht', hs'⟩ := List.mem_flatMap.mp hs'
    have e := ((sortedBy_iff_varOccs t).mp (hΓ t ht) (x, s) hs).symm.trans
      ((sortedBy_iff_varOccs t').mp (hΓ t' ht') (x, s') hs')
    exact Option.some.inj e
  · intro h
    refine ⟨firstSort (ts.flatMap varOccs), fun t ht => ?_⟩
    refine (sortedBy_iff_varOccs t).mpr fun p hp => ?_
    have hmem : (p.1, p.2) ∈ ts.flatMap varOccs := List.mem_flatMap.mpr ⟨t, ht, hp⟩
    obtain ⟨s', h₁, h₂⟩ := firstSort_of_mem hmem
    rw [h₁, h p.1 s' p.2 h₂ hmem]

/-! ### The encoding corresponds (requirement 2) -/

/-- **Encoded source terms are plain** (ledger L.encoding), so they are payloads of site rays. -/
theorem plainTerm_encode : ∀ t : GTerm S, PlainTerm t.encode
  | .var x _ => .var x
  | .unit => plainTerm_ctorTerm (plainTerm_branchTerm _)
  | .inl t => plainTerm_ctorTerm (plainTerm_encode t)
  | .inr t => plainTerm_ctorTerm (plainTerm_encode t)
  | .pair t u => plainTerm_ctorTerm (plainTerm_dot (plainTerm_encode t) (plainTerm_encode u))
  | .base _ args => plainTerm_ctorTerm (plainTerm_argsTerm _ fun i => plainTerm_encode (args i))

/-- **Substitution commutes with the encoding** (ledger L.encoding). -/
theorem encode_subst (θ : Nat → GTerm S) :
    ∀ t : GTerm S, (t.subst θ).encode = Term.subst (fun x => (θ x).encode) t.encode
  | .var _ _ => rfl
  | .unit => by
      show unitTerm = Term.subst _ unitTerm
      unfold unitTerm
      rw [subst_ctorTerm, subst_branchTerm]
  | .inl t => by
      show inlTerm _ = Term.subst _ (inlTerm _)
      unfold inlTerm
      rw [subst_ctorTerm, encode_subst θ t]
  | .inr t => by
      show inrTerm _ = Term.subst _ (inrTerm _)
      unfold inrTerm
      rw [subst_ctorTerm, encode_subst θ t]
  | .pair t u => by
      show pairTerm _ _ = Term.subst _ (pairTerm _ _)
      unfold pairTerm
      rw [subst_ctorTerm, subst_dot, encode_subst θ t, encode_subst θ u]
  | .base c args => by
      show baseTerm S c _ = Term.subst _ (baseTerm S c _)
      unfold baseTerm
      rw [subst_ctorTerm, subst_argsTerm]
      exact congrArg _ (congrArg _ (funext fun i => encode_subst θ (args i)))

/-- **Injectivity of the encoding** (ledger L.encoding), on source terms sorted by one context
(`SortedBy`, the named sorting hypothesis): two occurrences of a name with one sort in `Γ` are
equal. -/
theorem encode_injective {Γ : SortCtx S} :
    ∀ {t u : GTerm S}, t.SortedBy Γ → u.SortedBy Γ → t.encode = u.encode → t = u
  | .var x s, .var y s', ht, hu, h => by
      injection h with hxy
      subst hxy
      cases (Option.some.inj (ht.symm.trans hu))
      rfl
  | .var _ _, .unit, _, _, h | .var _ _, .inl _, _, _, h | .var _ _, .inr _, _, _, h
  | .var _ _, .pair _ _, _, _, h | .var _ _, .base _ _, _, _, h =>
      absurd h.symm ctorTerm_ne_var
  | .unit, .var _ _, _, _, h | .inl _, .var _ _, _, _, h | .inr _, .var _ _, _, _, h
  | .pair _ _, .var _ _, _, _, h | .base _ _, .var _ _, _, _, h =>
      absurd h ctorTerm_ne_var
  | .unit, .unit, _, _, _ => rfl
  | .inl t, .inl u, ht, hu, h => congrArg GTerm.inl
      (encode_injective ht hu (ctorTerm_inj (GenCtor.six_le_symbol _) h).2)
  | .inr t, .inr u, ht, hu, h => congrArg GTerm.inr
      (encode_injective ht hu (ctorTerm_inj (GenCtor.six_le_symbol _) h).2)
  | .pair t t', .pair u u', ht, hu, h => by
      obtain ⟨h₁, h₂⟩ := dot_inj (ctorTerm_inj (GenCtor.six_le_symbol _) h).2
      rw [encode_injective ht.1 hu.1 h₁, encode_injective ht.2 hu.2 h₂]
  | .base c args, .base c' args', ht, hu, h => by
      obtain ⟨hs, ha⟩ := ctorTerm_inj (six_le_baseSymbol _) h
      cases S.code_injective (baseSymbol_injective hs)
      have e := argsTerm_injective _ ha
      exact congrArg (GTerm.base c) (funext fun i =>
        encode_injective (ht i) (hu i) (congrFun e i))
  | .unit, .inl _, _, _, h | .unit, .inr _, _, _, h | .unit, .pair _ _, _, _, h
  | .inl _, .unit, _, _, h | .inl _, .inr _, _, _, h | .inl _, .pair _ _, _, _, h
  | .inr _, .unit, _, _, h | .inr _, .inl _, _, _, h | .inr _, .pair _ _, _, _, h
  | .pair _ _, .unit, _, _, h | .pair _ _, .inl _, _, _, h | .pair _ _, .inr _, _, _, h =>
      absurd (ctorTerm_inj (GenCtor.six_le_symbol _) h).1 (by decide)
  | .unit, .base _ _, _, _, h | .inl _, .base _ _, _, _, h | .inr _, .base _ _, _, _, h
  | .pair _ _, .base _ _, _, _, h =>
      absurd (ctorTerm_inj (six_le_baseSymbol _) h).1 (GenCtor.symbol_ne_baseSymbol _ _)
  | .base _ _, .unit, _, _, h | .base _ _, .inl _, _, _, h | .base _ _, .inr _, _, _, h
  | .base _ _, .pair _ _, _, _, h =>
      absurd (ctorTerm_inj (GenCtor.six_le_symbol _) h).1.symm
        (GenCtor.symbol_ne_baseSymbol _ _)

/-- **Sorting is preserved by the encoding, forwards** (ledger L.encoding): a source term of sort
`τ` that satisfies the sorting hypothesis for `Γ` and Z2 encodes a term of the Lean-level `T_τ`
under `Γ`. -/
theorem inT_encode {Γ : SortCtx S} {t : GTerm S} {τ : CaseSort S.Base} (hs : t.HasSort τ) :
    t.SortedBy Γ → t.VarsInhabited → InT S Γ τ t.encode := by
  induction hs with
  | var x s => exact fun hΓ hz => InTWith.var ⟨hΓ, hz⟩
  | unit => exact fun _ _ => InTWith.unit
  | inl _ ih => exact fun hΓ hz => InTWith.inl (ih hΓ hz)
  | inr _ ih => exact fun hΓ hz => InTWith.inr (ih hΓ hz)
  | pair _ _ ih₁ ih₂ => exact fun hΓ hz => InTWith.pair (ih₁ hΓ.1 hz.1) (ih₂ hΓ.2 hz.2)
  | base _ ih => exact fun hΓ hz => InTWith.base fun i => ih i (hΓ i) (hz i)

/-- **Sorting is reflected by the encoding** (ledger L.encoding): if the encoding of a source term
sorted by `Γ` is in the Lean-level `T_τ`, the source term has sort `τ` and satisfies Z2. -/
theorem hasSort_of_inT {Γ : SortCtx S} :
    ∀ {t : GTerm S} {τ : CaseSort S.Base}, t.SortedBy Γ → InT S Γ τ t.encode →
      t.HasSort τ ∧ t.VarsInhabited
  | .var x s, τ, hΓ, h => by
      obtain ⟨hx, hz⟩ := InTWith.inv_var h
      cases Option.some.inj (hΓ.symm.trans hx)
      exact ⟨.var x s, hz⟩
  | .unit, _, _, h => by
      rcases InTWith.inv_ctorTerm h with ⟨-, -, rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, -, e, -⟩
      · exact ⟨.unit, trivial⟩
      all_goals first
        | exact absurd e (by decide)
        | exact absurd e (GenCtor.symbol_ne_baseSymbol _ _)
  | .inl t, _, hΓ, h => by
      rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨-, a, b, rfl, hu⟩ | ⟨e, -⟩ | ⟨e, -⟩ |
        ⟨c, -, e, -⟩
      · exact absurd e (by decide)
      · obtain ⟨h₁, h₂⟩ := hasSort_of_inT (t := t) hΓ hu
        exact ⟨.inl h₁, h₂⟩
      all_goals first
        | exact absurd e (by decide)
        | exact absurd e (GenCtor.symbol_ne_baseSymbol _ _)
  | .inr t, _, hΓ, h => by
      rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, a, b, rfl, hu⟩ | ⟨e, -⟩ |
        ⟨c, -, e, -⟩
      · exact absurd e (by decide)
      · exact absurd e (by decide)
      · obtain ⟨h₁, h₂⟩ := hasSort_of_inT (t := t) hΓ hu
        exact ⟨.inr h₁, h₂⟩
      all_goals first
        | exact absurd e (by decide)
        | exact absurd e (GenCtor.symbol_ne_baseSymbol _ _)
  | .pair t u, _, hΓ, h => by
      rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ |
        ⟨-, a, b, u₁, u₂, hd, rfl, h₁, h₂⟩ | ⟨c, -, e, -⟩
      · exact absurd e (by decide)
      · exact absurd e (by decide)
      · exact absurd e (by decide)
      · obtain ⟨rfl, rfl⟩ := dot_inj hd
        obtain ⟨k₁, z₁⟩ := hasSort_of_inT hΓ.1 h₁
        obtain ⟨k₂, z₂⟩ := hasSort_of_inT hΓ.2 h₂
        exact ⟨.pair k₁ k₂, z₁, z₂⟩
      · exact absurd e (GenCtor.symbol_ne_baseSymbol _ _)
  | .base c args, _, hΓ, h => by
      rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ |
        ⟨c', us, e, hu, rfl, hus⟩
      all_goals try exact absurd e.symm (GenCtor.symbol_ne_baseSymbol _ _)
      cases S.code_injective (baseSymbol_injective e)
      have he := argsTerm_injective _ hu
      have key : ∀ i, (args i).HasSort ((S.args c).get i) ∧ (args i).VarsInhabited := fun i => by
        have hi : (args i).encode = us i := congrFun he i
        exact hasSort_of_inT (hΓ i) (by rw [hi]; exact hus i)
      exact ⟨.base fun i => (key i).1, fun i => (key i).2⟩

/-- **Sorting corresponds** (ledger L.encoding; requirement 2): for a source term sorted by `Γ`, its
encoding is in the Lean-level `T_τ` exactly when it has sort `τ` and satisfies Z2. -/
theorem inT_encode_iff {Γ : SortCtx S} {t : GTerm S} {τ : CaseSort S.Base} (hΓ : t.SortedBy Γ) :
    InT S Γ τ t.encode ↔ t.HasSort τ ∧ t.VarsInhabited :=
  ⟨hasSort_of_inT hΓ, fun ⟨h₁, h₂⟩ => inT_encode h₁ hΓ h₂⟩

/-- **The Lean-level `T_τ` is the image of the encoding** (ledger L.encoding; requirement 2): every
term of `T_τ` under `Γ` encodes a source term of sort `τ`, sorted by `Γ` and satisfying Z2. No
choice is used: the base case takes a finite family of witnesses (`exists_fin_family`). -/
theorem exists_of_inT {Γ : SortCtx S} {τ : CaseSort S.Base} {u : Term signature}
    (h : InT S Γ τ u) :
    ∃ t : GTerm S, t.SortedBy Γ ∧ t.HasSort τ ∧ t.VarsInhabited ∧ t.encode = u := by
  unfold InT at h
  induction h with
  | @var x s hv => exact ⟨.var x s, hv.1, .var x s, hv.2, rfl⟩
  | unit => exact ⟨.unit, trivial, .unit, trivial, rfl⟩
  | inl _ ih =>
      obtain ⟨t, h₁, h₂, h₃, rfl⟩ := ih
      exact ⟨.inl t, h₁, .inl h₂, h₃, rfl⟩
  | inr _ ih =>
      obtain ⟨t, h₁, h₂, h₃, rfl⟩ := ih
      exact ⟨.inr t, h₁, .inr h₂, h₃, rfl⟩
  | pair _ _ ih₁ ih₂ =>
      obtain ⟨t, h₁, h₂, h₃, rfl⟩ := ih₁
      obtain ⟨t', h₁', h₂', h₃', rfl⟩ := ih₂
      exact ⟨.pair t t', ⟨h₁, h₁'⟩, .pair h₂ h₂', ⟨h₃, h₃'⟩, rfl⟩
  | @base c us _ ih =>
      obtain ⟨args, hargs⟩ := exists_fin_family ih
      refine ⟨.base c args, fun i => (hargs i).1, .base fun i => (hargs i).2.1,
        fun i => (hargs i).2.2.1, ?_⟩
      show baseTerm S c _ = baseTerm S c us
      exact congrArg (baseTerm S c) (funext fun i => (hargs i).2.2.2)

/-- **A source term with no variable occurrence** (ledger L.encoding), a closed term of the sources.
-/
def Closed (t : GTerm S) : Prop := t.varOccs = []

/-- **A closed source term satisfies every condition on its variable occurrences** (ledger
L.encoding): it is sorted by every context and satisfies Z2. -/
theorem Closed.sortedBy {t : GTerm S} (hc : t.Closed) (Γ : SortCtx S) : t.SortedBy Γ :=
  (sortedBy_iff_varOccs t).mpr fun p hp => by
    unfold Closed at hc
    rw [hc] at hp
    cases hp

theorem varsInhabited_of_closed : ∀ {t : GTerm S}, t.Closed → t.VarsInhabited
  | .var _ _, hc => by unfold Closed varOccs at hc; cases hc
  | .unit, _ => trivial
  | .inl t, hc => varsInhabited_of_closed (t := t) hc
  | .inr t, hc => varsInhabited_of_closed (t := t) hc
  | .pair t u, hc => by
      unfold Closed varOccs at hc
      obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.mp hc
      exact ⟨varsInhabited_of_closed h₁, varsInhabited_of_closed h₂⟩
  | .base _ args, hc => fun i => by
      unfold Closed varOccs at hc
      apply varsInhabited_of_closed
      unfold Closed
      apply eq_nil_of_forall_not_mem
      intro p hp
      have hmem : p ∈ (List.ofFn fun i => (args i).varOccs).flatten :=
        List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩
      rw [hc] at hmem
      cases hmem

/-- **Values correspond to closed source terms** (ledger L.encoding; requirement 2, for `V_τ`): the
encoding of a closed source term is a value of `τ` exactly when the term has sort `τ`. -/
theorem isValue_encode_iff {t : GTerm S} {τ : CaseSort S.Base} (hc : t.Closed) :
    IsValue S τ t.encode ↔ t.HasSort τ := by
  rw [isValue_iff_inT_none, inT_encode_iff (hc.sortedBy _)]
  exact ⟨And.left, fun h => ⟨h, varsInhabited_of_closed hc⟩⟩

/-- **Every value of `τ` is the encoding of a closed source term of sort `τ`** (ledger L.encoding).
-/
theorem exists_of_isValue {τ : CaseSort S.Base} {v : Term signature} (h : IsValue S τ v) :
    ∃ t : GTerm S, t.Closed ∧ t.HasSort τ ∧ t.encode = v := by
  obtain ⟨t, hΓ, hs, -, rfl⟩ := exists_of_inT (isValue_iff_inT_none.mp h)
  refine ⟨t, eq_nil_of_forall_not_mem fun p hp => ?_, hs, rfl⟩
  cases (sortedBy_iff_varOccs t).mp hΓ p hp

end GTerm

end Source

/-! ## Generated constructors at R00 positions (B3) -/

section R00Positions

/-- **No generated constructor in a term** (B3; ledger S0.universe): no head of `t` is `h_⋆`,
`h_inl`, `h_inr` or `h_pair`, the check that tfsorts makes at R00 positions and in pads
(`sorted_ctors`, ll. 19, 118–135). Base constructors are not generated (tfsorts `GEN_CTORS`, l. 22).
It names the payloads common to R00 and R_c⁺: conservativity over R00 is claimed for the payloads
with no reserved constructor symbol, not for every plain payload, and not from the numbering. -/
def NoGenCtor : Term signature → Prop
  | .var _ => True
  | .app head args => ¬ IsGenSymbol head.underlying ∧ ∀ i, NoGenCtor (args i)

/-- **The payloads of R00's own constructions have no generated constructor** (ledger L.encoding):
a term whose symbols lie below `6`, as those payloads over `·`, `l`, `r` and the variables are, has
none (through `LocalisedStellar.SymbolsBelow`). R00's universe admits other plain payloads too,
which may carry the reserved symbols; the common fragment is `NoGenCtor`, not the numbering. -/
theorem noGenCtor_of_symbolsBelow : ∀ {t : Term signature}, LocalisedStellar.SymbolsBelow 6 t →
    NoGenCtor t
  | .var _, _ => trivial
  | .app _ args, ⟨h, h'⟩ =>
      ⟨fun ⟨g, hg⟩ => absurd (hg ▸ GenCtor.six_le_symbol g) (by omega),
        fun i => noGenCtor_of_symbolsBelow (h' i)⟩

/-- **No encoded constructor has its symbols below `6`** (ledger L.encoding): `h_f(u)`, with `f` a
constructor's symbol, has a symbol above those of R00's own constructions, so it is none of their
payloads (the converse of `noGenCtor_of_symbolsBelow`, for base constructors too). It says nothing
of R00's universe, whose plain payloads may use any symbol. -/
theorem not_symbolsBelow_ctorTerm {f : Nat} (hf : 6 ≤ f) (u : Term signature) :
    ¬ LocalisedStellar.SymbolsBelow 6 (ctorTerm f u) :=
  fun h => absurd h.1 (show ¬ f < 6 by omega)

/-- **The encoding of a source term with a constructor at its head has a symbol not below `6`**
(ledger L.encoding), so it is no payload of R00's own constructions. -/
theorem GTerm.not_symbolsBelow_encode {S : SortSignature} :
    ∀ {t : GTerm S}, (∀ x s, t ≠ .var x s) → ¬ LocalisedStellar.SymbolsBelow 6 t.encode
  | .var x s, h => absurd rfl (h x s)
  | .unit, _ => not_symbolsBelow_ctorTerm (GenCtor.six_le_symbol .unit) _
  | .inl _, _ => not_symbolsBelow_ctorTerm (GenCtor.six_le_symbol .inl) _
  | .inr _, _ => not_symbolsBelow_ctorTerm (GenCtor.six_le_symbol .inr) _
  | .pair _ _, _ => not_symbolsBelow_ctorTerm (GenCtor.six_le_symbol .pair) _
  | .base _ _, _ => not_symbolsBelow_ctorTerm (six_le_baseSymbol _) _

end R00Positions

/-! ## Three sort signatures -/

section Signatures

/-- **The generated types alone** (ledger S0.sorts; TFa's brief, ll. 87–95): no base sort. -/
def genSignature : SortSignature where
  Base := Empty
  Ctor := Empty
  result := fun c => nomatch c
  args := fun c => nomatch c
  code := fun c => nomatch c
  code_injective := fun {c} => nomatch c

/-- **Every generated type is inhabited** (support; ledger S0.sorts): `genSignature` has no base
sort, so `sortInhabited_of_bases` applies vacuously. One definition for the two that the generated
types had, in the owner of `genSignature` (the layering follow-up after D4, the review of #486):
`CaseTyped.CoPoints`' `sortInhabited_gen`, whose name and statement this keeps and which was proved
there from `genValue`, a lemma this module does not have, and `CaseTyped.ChainExecutions`'
`genSortInhabited`, whose proof this is and which is gone, its uses adapted. Both were choice-free,
and so is this. -/
theorem sortInhabited_gen (τ : CaseSort genSignature.Base) : SortInhabited genSignature τ :=
  sortInhabited_of_bases (fun b => nomatch (b : Empty)) τ

/-- **B4's base sorts** (ledger S0.sorts; H report §1.2, ll. 142–151; vh `CASE`, l. 31): `B`, `E`,
`U` and `N`. -/
inductive B4Sort where
  /-- `B = {â, b̂}`. -/
  | B
  /-- `E = {x̂, ŷ, ẑ}`. -/
  | E
  /-- `U = {û}`, the singleton of (J-H3c). -/
  | U
  /-- `N`, with `0` and `s`. -/
  | N
  deriving DecidableEq

/-- **B4's constructors** (ledger S0.sorts; H report ll. 143–151): the constants `â`, `b̂`, `x̂`,
`ŷ`, `ẑ` and `û`, and `0` and `s` of `N`. -/
inductive B4Ctor where
  /-- `â`. -/
  | a
  /-- `b̂`. -/
  | b
  /-- `x̂`. -/
  | x
  /-- `ŷ`. -/
  | y
  /-- `ẑ`. -/
  | z
  /-- `û`. -/
  | u
  /-- `0`. -/
  | zero
  /-- `s`. -/
  | succ
  deriving DecidableEq

/-- (ledger S0.sorts) The codes of B4's constructors, in order. -/
def B4Ctor.code : B4Ctor → Nat
  | .a => 0
  | .b => 1
  | .x => 2
  | .y => 3
  | .z => 4
  | .u => 5
  | .zero => 6
  | .succ => 7

/-- **B4's sort signature** (ledger S0.sorts; H report §1.2, ll. 142–151, with repair R7's
h-encoding): `â`, `b̂ : B`, `x̂`, `ŷ`, `ẑ : E`, `û : U`, `0 : N` and `s : N → N`. -/
def b4Signature : SortSignature where
  Base := B4Sort
  Ctor := B4Ctor
  result
    | .a | .b => .B
    | .x | .y | .z => .E
    | .u => .U
    | .zero | .succ => .N
  args
    | .succ => [.base .N]
    | _ => []
  code := B4Ctor.code
  code_injective := by
    intro c c' h
    cases c <;> cases c' <;> first | rfl | exact absurd h (by decide)

/-- **One base sort and no base constructor** (calibration; ledger S0.sorts; the review of #480,
§3): its base sort `b` has no value. Moved here unchanged from `CaseTyped.EmptySortCalibration`, its
lowest actual owner, once `CaseTyped.EmptyTypeCalibration` became its second consumer: no module may
import a calibration module. -/
def emptyBaseSignature : SortSignature where
  Base := Unit
  Ctor := Empty
  result := fun c => nomatch c
  args := fun c => nomatch c
  code := fun c => nomatch c
  code_injective := fun {c} => nomatch c

end Signatures

end TranscendentalSyntax.MLL.CaseTyped
