import Experiments.LocalisedStellar.ComonoidCategory

/-!
# The localised stellar model: Fox's theorem and Theorem T in an abstract `∗`-polycategory

For a right-sided `∗`-polycategory with units `S : StarPoly α` (`LocalisedStellar.ComonoidCategory`)
with a cotensor `T : Cotensor S`, in the category `C` of commutative `⅋`-comonoids and comonoid
morphisms of that module:
- **Fox's theorem** (`Cotensor.fox`, agent K's Theorem F): `A ⅋ B` is a product of `A` and `B` in
  `C`, with the projections through the counits and the pairing `(f ⅋ g) ∘ δ_Γ`;
- **its two halves** need one law each: the pairing and the projection laws need only (M2)
  (`Cotensor.fox_eps`), and uniqueness only (M1) (`Cotensor.fox_delta`);
- **Theorem T, abstractly** (`Cotensor.no_terminal`): a class of objects closed under `⅋`, on which
  the two projections of `X ⅋ X` differ, has no terminal object in its full subcategory of `C`.

The module is model-free. It imports only `LocalisedStellar.ComonoidCategory`, and nothing in it is
about stellar resolution or the localised stellar model ((V0) in #58, C3). Its reading in R00, with
the cotensor of the admissible arrows, R00's objects of `C` and projections that differ, is in
`LocalisedStellar.AdmissibleCotensor`, `LocalisedStellar.NoTerminal` and
`LocalisedStellar.ReusableComonoids` (E6); `Cotensor.fox` read as a product of `CategoryData` is
`Cotensor.fox_isProd`, in `LocalisedStellar.ComonoidCategoryData`. Like
`LocalisedStellar.ComonoidCategory`, it is in the experiments (role X).

**The classical arguments, and what is new here.** Fox's theorem proper (T. Fox, *Coalgebras and
cartesian categories*, 1976) is about symmetric monoidal categories: there the cocommutative
comonoids form a cartesian category, with the monoidal product as the product. The argument here is
that classical one: the projections through the counits, the pairing through the comultiplication,
and the medial law for the pairing's δ-preservation. Theorem T is the elementary obstruction: two
distinct arrows into a terminal object contradict its uniqueness. Neither is claimed as new. What
is new is their formalisation for a right-sided `∗`-polycategory with a cotensor `⅋`, as agent K
transcribed them and agent L2 proved them in #58's research: binary products only, since there is no
unit of `⅋`. The monoidal statement is not formalised.

**The cotensor** (`Cotensor S`). For every two objects `A` and `B`: an object `par A B`, `A ⅋ B`,
and an arrow `cot A B`, `∂ ∈ P(A ⅋ B; A, B)`, such that for every list `Λ`, composing `∂` into the
last entry, from `S.Hom (Λ ++ [A ⅋ B])` (`P(; Λ, A ⅋ B)`) to `S.Hom (Λ ++ [] ++ [] ++ [A, B])`
(`P(; Λ, A, B)`), is injective (`inj`) and surjective (`surj`). `pack` is the inverse, chosen by
`Classical.choose` (`unpack_pack`). Composing `∂` into an entry that is not last reduces to the last
by (2.7) (`comp_mid₁`, `comp_mid₂`, `comp_mid₃`, `comp_mid₄`), and so do injectivity and
surjectivity, at the positions the proofs use (`mid₁_inj`, `mid₁_surj`, `mid₂_inj`, `mid₂_surj`,
`mid₃_inj`, `mid₄_inj`). A `Cotensor` is a choice of one cotensor for every pair, as data, with a
bijection at each `Λ` separately: it asks for no naturality in `Λ`, and none is stated. Nor does it
ask for functoriality in `A` and `B`, which is proved instead: `⅋` on arrows is defined from it,
`f ⅋ g` with `∂ ∘ (f ⅋ g) = g ∘_B (f ∘_A ∂)` (`parArrow`, `unpack_parArrow`), and it preserves
identities and unary composites (`parArrow_idt`, `parArrow_ucomp`).

**Fox's data** (agent K), for objects `X = (A, δ_A, ε_A)` and `Y = (B, δ_B, ε_B)` of `C`:
- the projections `π₁ = ε_B ∘_B ∂ : A ⅋ B → A` (`proj₁`) and `π₂ = ε_A ∘_A ∂ : A ⅋ B → B` (`proj₂`);
- the counit `ε_P = ε_B ∘_B (ε_A ∘_A ∂)` (`parEps`);
- the comultiplication `δ_P` (`parDelta`): the arrow whose two outputs, unpacked by `∂` in turn, are
  `δ_A ⅋ δ_B = δ_B ∘_B (δ_A ∘_A ∂)` (`parDeltaRaw`) with its outputs shuffled to `a₁, b₁, a₂, b₂`
  (`unpack_parDelta`; in the other order, `unpack_parDelta_swapped`). It is chosen by
  `Classical.choose`, and the injectivity of composing `∂` makes it unique;
- the object `parObj X Y` of `C`: `A ⅋ B` with `δ_P` and `ε_P`;
- the pairing `⟨f, g⟩ : Γ → A ⅋ B` of unary arrows `f : Γ → A` and `g : Γ → B` from an object `Γ`
  (`pair`): the arrow with `∂ ∘ ⟨f, g⟩ = g ∘₂ (f ∘₁ δ_Γ)` (`pairRaw`, `unpack_pair`). It is
  `(f ⅋ g) ∘ δ_Γ`, with `δ_Γ` packed into `Γ ⅋ Γ` (`pair_eq_parArrow`).

**K's steps** P0–P4, each proved:
- P0, `parObj X Y` is an object of `C`: the counit laws, coassociativity and cocommutativity of
  `δ_P` (`parDelta_counit_left`, `parDelta_counit_right`, `parDelta_coassoc`, `parDelta_cocomm`),
  from those of `A` and `B` (`ex_parDeltaRaw₁`, `ex_parDeltaRaw₂`, `ey_dy₁`, `ey_dy₂`,
  `parDeltaRaw_symm`);
- P1, the projections are comonoid morphisms (`proj₁_presEps`, `proj₂_presEps`, `proj₁_presDelta`,
  `proj₂_presDelta`, through `unpack_proj₁_parDelta` and `unpack_proj₂_parDelta`; `proj₁_isCMor`,
  `proj₂_isCMor`);
- P2, the pairing of two comonoid morphisms is one (`pair_presEps`, `pair_presDelta`,
  `pair_isCMor`); for (M1) it uses the medial law of `Γ` (`four_swap`);
- P3, the projection laws `π₁ ∘ ⟨f, g⟩ = f` and `π₂ ∘ ⟨f, g⟩ = g` (`proj₁_pair`, `proj₂_pair`): each
  uses (M2) for the other component only, and the counit laws of `Γ`;
- P4, uniqueness (`pair_proj`): an arrow `h : Γ → A ⅋ B` with (M1) for `δ_P`, stated as an equation
  so that it does not presuppose that `A ⅋ B` is an object of `C`, is the pairing of its two
  projections. It uses (M1) for `h` and the counit laws of `A` and `B`, through
  `proj₂_proj₁_parDelta`: the two projections on the two outputs of `δ_P` give back `∂`.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar.Cotensor`, each for
`S : StarPoly α` with `α : Type` (implicit), a cotensor `T` (explicit), and the objects and arrows
named:
- `fox`, Theorem F, for objects `X` and `Y` (explicit), with no hypothesis: `π₁` and `π₂` are
  comonoid morphisms from `parObj X Y`; and for every object `Γ` and unary arrows `f` and `g` with
  `IsCMor Γ X f` and `IsCMor Γ Y g`, the pairing is a comonoid morphism, its projections are `f` and
  `g`, and every comonoid morphism `h : Γ → parObj X Y` with `π₁ ∘ h = f` and `π₂ ∘ h = g` is the
  pairing. So `parObj X Y`, with `π₁` and `π₂`, is a product of `X` and `Y` in `C`.
- `fox_eps`, the `C_ε` half, for objects `X` and `Y` (implicit) and `Γ`, and unary arrows `f` and
  `g`: hypotheses `hf : PresEps Γ X f` and `hg : PresEps Γ Y g`; conclusion: the pairing has (M2),
  and its projections are `f` and `g`.
- `fox_delta`, the `C_δ` half, for objects `X` and `Y` (implicit) and `Γ`, and arrows
  `h h' : Γ → A ⅋ B` (implicit): hypotheses `hh : PresDelta Γ (T.parObj X Y) h`,
  `hh' : PresDelta Γ (T.parObj X Y) h'`, `e₁ : π₁ ∘ h = π₁ ∘ h'` and `e₂ : π₂ ∘ h = π₂ ∘ h'`;
  conclusion: `h = h'`.
- `no_terminal`, Theorem T abstractly: hypotheses `O : CObj S → Prop`,
  `hO : ∀ X Y, O X → O Y → O (T.parObj X Y)` and `hne : ∀ X, O X → T.proj₁ X X ≠ T.proj₂ X X`;
  conclusion: `¬ ∃ T₀, IsTerminalIn O T₀`. Its proof uses `hO` only at `X = Y`.

What two of these names mean, exactly:
- Neither half is a product theorem in `C_ε` or in `C_δ`: `fox_eps` gives the pairing and the
  projection laws without uniqueness, and `fox_delta` uniqueness without the pairing. Agent K's
  counterexamples K1 in R00 (issuecomment-7224838632) show that each half needs its law: an arrow
  that does not preserve `δ` breaks uniqueness, and one that preserves `δ` but not `ε` breaks the
  projection laws.
- `IsTerminalIn O T₀` is a terminal object of the full subcategory of `C` on the class `O`: `O T₀`,
  and every object `Z` with `O Z` has exactly one comonoid morphism `Z → T₀`, unique for Lean's
  equality in `S.Hom`. With `O` every object, it is a terminal object of `C`.

**The other theorems' hypotheses**, beyond `S`, `T` and the objects, arrows and lists named:
- `proj₁_pair`: `hg : PresEps Γ Y g`; `proj₂_pair`: `hf : PresEps Γ X f`;
- `pair_presEps`: `hf : PresEps Γ X f` and `hg : PresEps Γ Y g`; `pair_presDelta`:
  `hf : PresDelta Γ X f` and `hg : PresDelta Γ Y g`; `pair_isCMor`: `hf : IsCMor Γ X f` and
  `hg : IsCMor Γ Y g`;
- `pair_proj`: `hh`, (M1) for `h` as the equation `δ_P ∘ h = h ∘₂ (h ∘₁ δ_Γ)`;
- `mid₁_inj`, `mid₂_inj`, `mid₃_inj` and `mid₄_inj`: `e`, the equality of the two composites with
  `∂`;
- `ex_parDeltaRaw₁` and `ex_parDeltaRaw₂`: `lx : IsComonoid S x dx ex`; `ey_dy₁` and `ey_dy₂`:
  `ly : IsComonoid S y dy ey`; `parDeltaRaw_symm`: both;
- every other theorem: nothing more.

**Source contract.** As `LocalisedStellar.ComonoidCategory`'s, Shulman's Definition 7.2 for
right-sided sequents as `RightStarPolycategoryUnits`, with the cotensor of his Definition 2.9 read
on `P(; Λ, −)`: the universal property is asked only of the right-sided hom-sets and with the
cotensor entry last, and the other positions are derived by (2.7). Directly, the proofs use (2.4) as
`assoc_after`, (2.6) in both orders, (2.7) and `act_refl`; the unit laws and `act_trans` they use
through `LocalisedStellar.ComonoidCategory`'s lemmas, and the other laws not at all. Fox's data and
P0–P4 follow Fox's classical argument, and Theorem T is the elementary obstruction above; their
transcription to right-sided `∗`-polycategories is agent K's, from #58's research. No model, and no
`hMGU`.

**What is not claimed.**
- That any `∗`-polycategory has a cotensor, or that `C` has objects; without objects the theorems
  hold vacuously. In R00 the cotensor (from `tensorArrow_isCotensor`, in
  `LocalisedStellar.ArrowTensor`) and Fox's theorem there are in
  `LocalisedStellar.AdmissibleCotensor`, and the objects of `C` (issuecomment-7228641003) in
  `LocalisedStellar.ReusableComonoids` (E6).
- That the two projections of `X ⅋ X` differ anywhere. Theorem T reduces the absence of a terminal
  object to that inequality, which in R00 is in `LocalisedStellar.NoTerminal` (E6).
- A product among all unary arrows: `A ⅋ B` is a product in `C`, among comonoid morphisms, and each
  half needs its law (K1, above).
- A unit of `⅋`, a terminal object, or that a cotensor is unique up to isomorphism.
- That the choices of `pack` and `parDelta` are canonical beyond the characterisations proved
  (`unpack_pack`, and `unpack_parDelta`, unique by `inj`).

**The public surface.** Every declaration is public, as the promotion's rename map files it: these
58 declarations, `Cotensor` (with its fields `par`, `cot`, `inj` and `surj`) and the 57 in its
namespace, all named above. The headlines are `fox`, `fox_eps`, `fox_delta` and `no_terminal`; with
them, Fox's data and K's steps are what a reader cites. The only private items are the proofs' local
syntax: `law`, `law'` and `cut⟦…⟧`, copied from `LocalisedStellar.ComonoidCategory`, and the
abbreviations `𝐏`, `𝐏d`, `𝐜`, `𝛅`, `𝐖`, `𝐊`, `𝐃₀`, `𝐃`, `𝐆d` and `𝐇` of two proofs.

**Axioms** (`#print axioms`), the same as on the research branch for all 58: `propext`,
`Classical.choice` and `Quot.sound` for the 34 that use `pack` or `parDelta`, through
`Classical.choose`; `propext` and `Quot.sound` for the other 24, which are `Cotensor`,
`IsTerminalIn`, `parDeltaRaw`, `pairRaw`, `proj₁`, `proj₂`, `parEps`, `comp_mid₁` to `comp_mid₄`,
the six injectivity and surjectivity lemmas `mid*`, `ex_parDeltaRaw₁`, `ex_parDeltaRaw₂`, `ey_dy₁`,
`ey_dy₂`, `parDeltaRaw_symm`, `proj₁_presEps` and `proj₂_presEps`.

**Records** (#58).
- issuecomment-7224838632 records agent K's results by hand: Fox's theorem in `C`, with one law for
  each half (transcribed step by step, and computed on 150 cases), the counterexamples K1, and
  Theorem T.
- issuecomment-7228052142 is agent L2's Lean proof [Lean research, branch `research/c3-r00-products`
  at fbd0dd4]: Fox's theorem in `C` once, abstractly (`Cotensor.fox`), with P0–P4, the two halves as
  separate theorems, `⅋` on arrows, and Theorem T abstractly (`Cotensor.no_terminal`).
- The promotion: review 32 (issuecomment-7235747978) decided it; agent PP's package
  (issuecomment-7236523004, PR E5, with its contract in §5), review 33 (issuecomment-7236752909,
  decision 2: model-free modules in the experiments), PP's addendum (issuecomment-7237456343) and
  PP's gate tools (issuecomment-7238176614) set its names, contract and checks.

**Changes from the research proofs.** Lines 532–2158 of the probe `Probe/R00Fox.lean` of branch
`research/c3-r00-products` at 408998d (blob e133763): its 58 declarations, with statements and
proofs unchanged but for the namespace, the model's for the probe's `ProbeR00`. The module begins
with a copy of the probe's local tactics `law` and `law'` and its notation `cut⟦…⟧` (its lines
72–82), since local syntax does not cross modules; they stay local. In the docstrings, the citations
of agent K's report by section are shortened to the agent, whose #58 record is above, and
`IsTerminalIn`'s says that the terminal object is in the class. The module header is new.

**Imports.** The module imports only `LocalisedStellar.ComonoidCategory`, which owns `StarPoly` and
its lemmas, `CObj`, `IsComonoid`, `PresDelta`, `PresEps`, `IsCMor` and the medial law (`four`,
`four_swap`). The proofs also use `LocalisedStellar.StarPolycategoryLaws` directly, `ListIso` with
its permutations and the laws of `RightStarPolycategoryUnits`; it is in the import closure through
`LocalisedStellar.ComonoidCategory`, so the build needs no second import. No declaration of the
three libraries has the statement of one here (by type hash).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-- **A law instance with the records' casts removed**: the casts are definitional on concrete
lists (`StarPoly.act_ofEq`). -/
local macro "law " t:term : tactic => `(tactic| (have h := $t; simp only [StarPoly.act_ofEq] at h; exact h))

/-- **The reverse of a law instance.** -/
local macro "law' " t:term : tactic => `(tactic| (have h := $t; simp only [StarPoly.act_ofEq] at h; exact h.symm))

/-- **`g` composed into the output `A` of `f`**, with `Δ₁` before it and `Δ₂` after it in `f`, and
`g`'s outputs `Ψ`: Shulman's `g ∘^r_A f` with `g`'s input first. -/
local notation:max "cut⟦" A "; " D₁ "; " D₂ "; " Ψ "⟧" =>
  StarPoly.comp _ A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := D₁) (Δ₂ := D₂)

/-! ## The cotensor -/

/-- **A cotensor** `A ⅋ B` of every two objects (Shulman's Definition 2.9 for the cotensor, read on
`P(; Λ, −)`): an arrow `∂_{A,B} ∈ P(A⅋B; A, B)` such that composing with it, from `P(; Λ, A⅋B)` to
`P(; Λ, A, B)`, is injective and surjective, for every list `Λ`. -/
structure Cotensor {α : Type} (S : StarPoly α) where
  /-- The cotensor of two objects. -/
  par : α → α → α
  /-- Its arrow `∂`. -/
  cot : ∀ A B : α, S.Hom [S.dual (par A B), A, B]
  /-- Composing with `∂` is injective. -/
  inj : ∀ (A B : α) (Λ : List α) (h h' : S.Hom (Λ ++ [par A B])),
    S.comp (par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (cot A B) h =
      S.comp (par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (cot A B) h' → h = h'
  /-- And surjective. -/
  surj : ∀ (A B : α) (Λ : List α) (k : S.Hom (Λ ++ [] ++ [] ++ [A, B])),
    ∃ h : S.Hom (Λ ++ [par A B]),
      S.comp (par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (cot A B) h = k

namespace Cotensor

variable {α : Type} {S : StarPoly α} (T : Cotensor S)

/-- **Packing**: the inverse of composing with `∂`. -/
noncomputable def pack {A B : α} (Λ : List α) (k : S.Hom (Λ ++ [] ++ [] ++ [A, B])) :
    S.Hom (Λ ++ [T.par A B]) :=
  Classical.choose (T.surj A B Λ k)

theorem unpack_pack {A B : α} (Λ : List α) (k : S.Hom (Λ ++ [] ++ [] ++ [A, B])) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (T.cot A B)
      (T.pack Λ k) = k :=
  Classical.choose_spec (T.surj A B Λ k)

/-! ### Composing `∂` into an output that is not last -/

/-- **`∂` into the middle of three entries**, as `∂` into the last after an exchange (2.7). -/
theorem comp_mid₁ {A B a b : α} (h : S.Hom [a, T.par A B, b]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b]) (Δ₂ := []) (T.cot A B)
        (S.act (ListIso.swap [a] [T.par A B] [b] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b]) (Δ₂ := []) (Δ₁' := [a]) (Δ₂' := [b])
    (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

/-- **`∂` into the second of four entries.** -/
theorem comp_mid₂ {A B a b c : α} (h : S.Hom [a, T.par A B, b, c]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b, c]) (Δ₂ := []) (T.cot A B)
        (S.act (ListIso.swap [a] [T.par A B] [b, c] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b, c]) (Δ₂ := []) (Δ₁' := [a])
    (Δ₂' := [b, c]) (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b, c] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b, c] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

theorem mid₁_inj {A B a b : α} {h h' : S.Hom [a, T.par A B, b]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₁, T.comp_mid₁] at e
  exact S.act_inj (ListIso.swap [a] [b] [T.par A B] []) rfl (T.inj A B [a, b] _ _ e)

theorem mid₁_surj {A B a b : α} (k : S.Hom [a, b, A, B]) :
    ∃ h : S.Hom [a, T.par A B, b],
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h = k := by
  obtain ⟨h₀, e⟩ := T.surj A B [a, b] k
  refine ⟨S.act (ListIso.swap [a] [b] [T.par A B] []) h₀, ?_⟩
  rw [T.comp_mid₁, S.act_act, S.act_eq_self _ rfl]
  exact e

theorem mid₂_inj {A B a b c : α} {h h' : S.Hom [a, T.par A B, b, c]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₂, T.comp_mid₂] at e
  exact S.act_inj (ListIso.swap [a] [b, c] [T.par A B] []) rfl (T.inj A B [a, b, c] _ _ e)

theorem mid₂_surj {A B a b c : α} (k : S.Hom [a, b, c, A, B]) :
    ∃ h : S.Hom [a, T.par A B, b, c],
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h =
        k := by
  obtain ⟨h₀, e⟩ := T.surj A B [a, b, c] k
  refine ⟨S.act (ListIso.swap [a] [b, c] [T.par A B] []) h₀, ?_⟩
  rw [T.comp_mid₂, S.act_act, S.act_eq_self _ rfl]
  exact e

/-- **`∂` into the second of five entries.** -/
theorem comp_mid₃ {A B a b c d : α} (h : S.Hom [a, T.par A B, b, c, d]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b, c, d]) (Δ₂ := []) (T.cot A B)
        (S.act (ListIso.swap [a] [T.par A B] [b, c, d] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b, c, d]) (Δ₂ := []) (Δ₁' := [a])
    (Δ₂' := [b, c, d]) (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b, c, d] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b, c, d] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

theorem mid₃_inj {A B a b c d : α} {h h' : S.Hom [a, T.par A B, b, c, d]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d]) (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₃, T.comp_mid₃] at e
  exact S.act_inj (ListIso.swap [a] [b, c, d] [T.par A B] []) rfl (T.inj A B [a, b, c, d] _ _ e)

/-- **`∂` into the second of six entries.** -/
theorem comp_mid₄ {A B a b c d f : α} (h : S.Hom [a, T.par A B, b, c, d, f]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d, f]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b, c, d, f]) (Δ₂ := [])
        (T.cot A B) (S.act (ListIso.swap [a] [T.par A B] [b, c, d, f] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b, c, d, f]) (Δ₂ := []) (Δ₁' := [a])
    (Δ₂' := [b, c, d, f]) (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b, c, d, f] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b, c, d, f] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

theorem mid₄_inj {A B a b c d f : α} {h h' : S.Hom [a, T.par A B, b, c, d, f]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d, f])
        (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d, f])
        (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₄, T.comp_mid₄] at e
  exact S.act_inj (ListIso.swap [a] [b, c, d, f] [T.par A B] []) rfl
    (T.inj A B [a, b, c, d, f] _ _ e)

/-! ### Fox's data (agent K) -/

variable (X Y : CObj S)

/-- **The first projection** `π₁ = ε_B ∘_B ∂ : A ⅋ B → A`. -/
def proj₁ : S.Hom [S.dual (T.par X.carrier Y.carrier), X.carrier] :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par X.carrier Y.carrier), X.carrier])
    (Δ₂ := []) Y.ε (T.cot X.carrier Y.carrier)

/-- **The second projection** `π₂ = ε_A ∘_A ∂ : A ⅋ B → B`. -/
def proj₂ : S.Hom [S.dual (T.par X.carrier Y.carrier), Y.carrier] :=
  S.comp X.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par X.carrier Y.carrier)])
    (Δ₂ := [Y.carrier]) X.ε (T.cot X.carrier Y.carrier)

/-- **The counit of `A ⅋ B`**: `ε_P = ε_B ∘_B (ε_A ∘_A ∂)`. -/
def parEps : S.Hom [S.dual (T.par X.carrier Y.carrier)] :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par X.carrier Y.carrier)])
    (Δ₂ := []) Y.ε (T.proj₂ X Y)

/-- **`δ_A ⅋ δ_B`, unpacked**: `δ_B ∘_B (δ_A ∘_A ∂)`, with the outputs `a₁, a₂, b₁, b₂`. -/
def parDeltaRaw : S.Hom [S.dual (T.par X.carrier Y.carrier), X.carrier, X.carrier, Y.carrier,
    Y.carrier] :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier, Y.carrier])
    (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [X.carrier, X.carrier]) Y.δ
    (S.comp X.carrier (Ψ₁ := []) (Ψ₂ := [X.carrier, X.carrier])
      (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [Y.carrier]) X.δ
      (T.cot X.carrier Y.carrier))

/-- **The comultiplication of `A ⅋ B`** (agent K): the arrow whose two outputs, unpacked
by `∂` in turn, are `δ_A ⅋ δ_B` with its outputs shuffled to `a₁, b₁, a₂, b₂`. It exists and is
unique by the cotensor (`unpack_parDelta`). -/
noncomputable def parDelta : S.Hom [S.dual (T.par X.carrier Y.carrier),
    T.par X.carrier Y.carrier, T.par X.carrier Y.carrier] :=
  Classical.choose (T.mid₁_surj (Classical.choose (T.mid₂_surj
    (S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier), X.carrier] [X.carrier] [Y.carrier]
      [Y.carrier]) (T.parDeltaRaw X Y)))))

/-- **The defining property of `δ_P`**: `∂` into its first output, then `∂` into its second, is
`δ_A ⅋ δ_B` shuffled. -/
theorem unpack_parDelta :
    S.comp (T.par X.carrier Y.carrier) (Ψ₁ := []) (Ψ₂ := [X.carrier, Y.carrier])
      (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [X.carrier, Y.carrier])
      (T.cot X.carrier Y.carrier)
      (S.comp (T.par X.carrier Y.carrier) (Ψ₁ := []) (Ψ₂ := [X.carrier, Y.carrier])
        (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [T.par X.carrier Y.carrier])
        (T.cot X.carrier Y.carrier) (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier), X.carrier] [X.carrier] [Y.carrier]
        [Y.carrier]) (T.parDeltaRaw X Y) := by
  unfold parDelta
  rw [Classical.choose_spec (T.mid₁_surj _), Classical.choose_spec (T.mid₂_surj _)]

/-- **The pairing, unpacked**: `g ∘₂ (f ∘₁ δ_Γ)`. -/
def pairRaw (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) : S.Hom [S.dual Γ.carrier, A, B] :=
  S.comp Γ.carrier (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := [A]) g
    (S.comp Γ.carrier (Ψ₁ := []) (Ψ₂ := [A]) (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := [Γ.carrier]) f Γ.δ)

/-- **The pairing** `⟨f, g⟩ : Γ → A ⅋ B`: the arrow with `∂ ∘ ⟨f, g⟩ = g ∘₂ (f ∘₁ δ_Γ)`. -/
noncomputable def pair (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) : S.Hom [S.dual Γ.carrier, T.par A B] :=
  T.pack [S.dual Γ.carrier] (pairRaw Γ f g)

theorem unpack_pair (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := [])
      (T.cot A B) (T.pair Γ f g) = pairRaw Γ f g :=
  T.unpack_pack _ _

/-! ### P3: the projection laws, from ε-preservation of the other component -/

variable {X Y}

/-- **P3, first projection** (agent K): `π₁ ∘ ⟨f, g⟩ = f` when `g` preserves `ε`. Only
(M2) for `g` and the counit law of `Γ` are used: the `C_ε` half of Fox's theorem. -/
theorem proj₁_pair (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hg : PresEps Γ Y g) :
    S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f := by
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Γ with ⟨γ, dγ, eγ, lγ⟩
  unfold StarPoly.ucomp proj₁
  unfold PresEps at hg
  simp only at hg ⊢
  have e₁ : S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [])
      (S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par x y), x]) (Δ₂ := []) ey (T.cot x y))
      (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) =
      S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, x]) (Δ₂ := []) ey
        (S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [x, y]) (Δ₁ := [S.dual γ]) (Δ₂ := []) (T.cot x y)
          (T.pair ⟨γ, dγ, eγ, lγ⟩ f g)) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual γ]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [x])
      (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) (T.cot x y) ey
  rw [e₁, unpack_pair]
  unfold pairRaw
  simp only
  have e₂ : S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, x]) (Δ₂ := []) ey
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := [x]) g
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)) =
      S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [x])
        (S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := []) ey g)
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ) := by
    law' S.laws.assoc_after γ y (Δ₁ := [S.dual γ]) (Δ₂ := [x]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := []) (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)
      g ey
  have e₃ : S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [x]) eγ
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ) =
      S.act (ListIso.parallelInAB [S.dual γ] [] [] [] [x] [] [])
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := []) f
          (S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, γ]) (Δ₂ := []) eγ dγ)) := by
    law S.laws.parallel_in_ab γ γ (Δ₁ := [S.dual γ]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x])
      (Ω₁ := []) (Ω₂ := []) dγ f eγ
  rw [e₂, hg, e₃, lγ.counit_right, S.comp_idt]
  exact S.act_eq_self _ rfl f

/-- **P3, second projection**: `π₂ ∘ ⟨f, g⟩ = g` when `f` preserves `ε`. -/
theorem proj₂_pair (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresEps Γ X f) :
    S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g := by
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Γ with ⟨γ, dγ, eγ, lγ⟩
  unfold StarPoly.ucomp proj₂
  unfold PresEps at hf
  simp only at hf ⊢
  have e₁ : S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := [])
      (S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) ex (T.cot x y))
      (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) =
      S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [y]) ex
        (S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [x, y]) (Δ₁ := [S.dual γ]) (Δ₂ := []) (T.cot x y)
          (T.pair ⟨γ, dγ, eγ, lγ⟩ f g)) := by
    law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual γ]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) (T.cot x y) ex
  rw [e₁, unpack_pair]
  unfold pairRaw
  simp only
  have e₂ : S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [y]) ex
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := [x]) g
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)) =
      S.act (ListIso.parallelInAB [S.dual γ] [] [] [] [y] [] [])
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := []) g
          (S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, γ]) (Δ₂ := []) ex
            (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ))) := by
    law S.laws.parallel_in_ab γ x (Δ₁ := [S.dual γ]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [y])
      (Ω₁ := []) (Ω₂ := []) (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)
      g ex
  have e₃ : S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, γ]) (Δ₂ := []) ex
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ) =
      S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [γ])
        (S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := []) ex f) dγ := by
    law' S.laws.assoc_after γ x (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := []) dγ f ex
  rw [e₂, e₃, hf, lγ.counit_left, S.comp_idt]
  exact S.act_eq_self _ rfl g

/-! ### P4: uniqueness, from δ-preservation -/

/-- **The two projections on the two outputs of `δ_P` give back `∂`** (agent K, P4):
`π₂ ∘₂ (π₁ ∘₁ δ_P) = (ε_A ∘_{A₂} δ_A) ∘_A ((ε_B ∘_{B₁} δ_B) ∘_B ∂) = ∂`, by the counit laws of
`A` and `B`. -/
theorem proj₂_proj₁_parDelta (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
        [Y.carrier]⟧ (T.proj₂ X Y)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) =
      T.cot X.carrier Y.carrier := by
  have hU := T.unpack_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₁ proj₂
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
      (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) =
      cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [T.par x y])
      (Ψ₁ := []) (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y) ey
  have e₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
      (cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) =
      cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    have h := S.laws.parallel_in_ab (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x])
      (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ey
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₃ : cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.equivariance y (Δ₁ := [S.dual (T.par x y), x, x]) (Δ₂ := [y])
      (Δ₁' := [S.dual (T.par x y), x]) (Δ₂' := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₁' := [])
      (Ψ₂' := []) (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) (ListIso.refl _) rfl rfl
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) ey
    rw [S.laws.act_refl] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₄ : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
    have h : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
        cut⟦y; [S.dual (T.par x y)]; [x, x]; [y]⟧ (cut⟦y; [S.dual y]; [y]; []⟧ ey dy)
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
      law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, x]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ey
    rw [h, ly.counit_left, S.idt_comp₁₄]
  have e₅ : cut⟦x; [S.dual (T.par x y), x]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      S.act (ListIso.cutSum (Δ₁ := [S.dual (T.par x y), y, x]) (Δ₂ := [])
          (Δ₁' := [S.dual (T.par x y), x]) (Δ₂' := [y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₁' := [])
          (Ψ₂' := []) (B := S.dual x) (ListIso.swap [S.dual (T.par x y)] [y] [x, x] []) (ListIso.refl _)
          rfl rfl)
        (cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.equivariance x (Δ₁ := [S.dual (T.par x y), y, x]) (Δ₂ := [])
      (Δ₁' := [S.dual (T.par x y), x]) (Δ₂' := [y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₁' := [])
      (Ψ₂' := []) (ListIso.swap [S.dual (T.par x y)] [y] [x, x] []) (ListIso.refl _) rfl rfl
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) ex
    rw [S.laws.act_refl] at h
    exact h
  have e₆ : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x, x]; []; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_right, S.idt_comp₁₃]
  calc _ = cut⟦x; [S.dual (T.par x y), x]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
            (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
              (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
              (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
        law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x]) (Ψ₁ := [])
          (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
            (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ex
    _ = _ := by
        rw [e₁, e₂, hU, e₃, e₄, e₅, e₆, S.act_act]
        exact S.act_eq_self _ rfl _

/-- **P4, uniqueness** (agent K): an arrow `h : Γ → A ⅋ B` that preserves `δ`, for the
comultiplication `δ_P` of `A ⅋ B`, is the pairing of its two projections. Only (M1) for `h` and
the counit laws of `A` and `B` are used: the `C_δ` half of Fox's theorem. The hypothesis is (M1)
as an equation, so that it does not presuppose that `A ⅋ B` is an object of `C`. -/
theorem pair_proj (Γ : CObj S) (h : S.Hom [S.dual Γ.carrier, T.par X.carrier Y.carrier])
    (hh : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y) h =
      cut⟦Γ.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
        [T.par X.carrier Y.carrier]⟧ h
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ)) :
    T.pair Γ (S.ucomp (T.proj₁ X Y) h) (S.ucomp (T.proj₂ X Y) h) = h := by
  have hkey := T.proj₂_proj₁_parDelta X Y
  refine T.inj X.carrier Y.carrier [S.dual Γ.carrier] _ _ ?_
  rw [unpack_pair]
  unfold pairRaw StarPoly.ucomp
  have e₁ : cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [X.carrier]⟧
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [X.carrier]⟧ (T.proj₁ X Y) h) Γ.δ =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ) := by
    law S.laws.assoc_after Γ.carrier (T.par X.carrier Y.carrier) (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := [Γ.carrier]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [X.carrier]) Γ.δ h
      (T.proj₁ X Y)
  have e₂ : cut⟦Γ.carrier; [S.dual Γ.carrier]; [X.carrier]; [Y.carrier]⟧
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [Y.carrier]⟧ (T.proj₂ X Y) h)
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ)) =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, X.carrier]; []; [Y.carrier]⟧
        (T.proj₂ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [X.carrier]; [T.par X.carrier Y.carrier]⟧ h
          (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
            (T.proj₁ X Y)
            (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h
              Γ.δ))) := by
    law S.laws.assoc_after Γ.carrier (T.par X.carrier Y.carrier) (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := [X.carrier]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [Y.carrier])
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ))
      h (T.proj₂ X Y)
  have e₃ : cut⟦Γ.carrier; [S.dual Γ.carrier]; [X.carrier]; [T.par X.carrier Y.carrier]⟧ h
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ)) =
      S.act (ListIso.swap [S.dual Γ.carrier] [T.par X.carrier Y.carrier] [X.carrier] [])
        (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
          [X.carrier]⟧ (T.proj₁ X Y)
          (cut⟦Γ.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
            [T.par X.carrier Y.carrier]⟧ h
            (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h
              Γ.δ))) := by
    have k := S.laws.parallel_in_ab Γ.carrier (T.par X.carrier Y.carrier)
      (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
      (Ψ₂ := [T.par X.carrier Y.carrier]) (Ω₁ := []) (Ω₂ := [X.carrier])
      (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ) h
      (T.proj₁ X Y)
    simp only [StarPoly.act_ofEq] at k
    exact S.eq_act_of_eq_act _ rfl k
  have e₄ : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
      [X.carrier]⟧ (T.proj₁ X Y)
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y) h) =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [T.par X.carrier Y.carrier,
        X.carrier]⟧
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) h := by
    law' S.laws.assoc_after (T.par X.carrier Y.carrier) (T.par X.carrier Y.carrier)
      (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [T.par X.carrier Y.carrier])
      (Ω₁ := []) (Ω₂ := [X.carrier]) h (T.parDelta X Y) (T.proj₁ X Y)
  have e₅ := S.laws.equivariance (T.par X.carrier Y.carrier) (Δ₁ := [S.dual Γ.carrier])
    (Δ₂ := [X.carrier]) (Δ₁' := [S.dual Γ.carrier, X.carrier]) (Δ₂' := []) (Ψ₁ := [])
    (Ψ₂ := [Y.carrier]) (Ψ₁' := []) (Ψ₂' := [Y.carrier])
    (ListIso.swap [S.dual Γ.carrier] [T.par X.carrier Y.carrier] [X.carrier] [])
    (ListIso.refl _) rfl rfl
    (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [T.par X.carrier Y.carrier,
      X.carrier]⟧
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) h)
    (T.proj₂ X Y)
  rw [S.laws.act_refl] at e₅
  have e₆ : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [X.carrier]; [Y.carrier]⟧
      (T.proj₂ X Y)
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [T.par X.carrier Y.carrier,
        X.carrier]⟧
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) h) =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [X.carrier, Y.carrier]⟧
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
          [Y.carrier]⟧ (T.proj₂ X Y)
          (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
            [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y))) h := by
    law' S.laws.assoc_after (T.par X.carrier Y.carrier) (T.par X.carrier Y.carrier)
      (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [X.carrier]) (Ω₁ := [])
      (Ω₂ := [Y.carrier]) h
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) (T.proj₂ X Y)
  rw [e₁, e₂, e₃, ← hh, e₄, e₅, e₆, hkey]
  exact S.act_eq_self _ rfl _

/-! ### P1: the projections preserve ε and δ -/

/-- **`π₁` preserves ε**: `ε_A ∘ π₁ = ε_P`, by (2.6). -/
theorem proj₁_presEps (X Y : CObj S) :
    cut⟦X.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; []⟧ X.ε (T.proj₁ X Y) =
      T.parEps X Y := by
  unfold proj₁ parEps proj₂
  have h := S.laws.parallel_in_ab X.carrier Y.carrier
    (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [])
    (Ω₁ := []) (Ω₂ := []) (T.cot X.carrier Y.carrier) X.ε Y.ε
  simp only [StarPoly.act_ofEq] at h
  exact (h.trans (S.act_eq_self _ rfl _)).symm

/-- **`π₂` preserves ε**: `ε_B ∘ π₂ = ε_P`, by definition. -/
theorem proj₂_presEps (X Y : CObj S) :
    cut⟦Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; []⟧ Y.ε (T.proj₂ X Y) =
      T.parEps X Y :=
  rfl

/-- **`π₁ ∘₁ δ_P`, unpacked**: `∂` into its remaining output gives `δ_A ∘_A ∂`, the output `B`
moved last. The counit law of `B` is used. -/
theorem unpack_proj₁_parDelta (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
        [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [Y.carrier]
        [X.carrier, X.carrier] [])
        (cut⟦X.carrier; [S.dual (T.par X.carrier Y.carrier)]; [Y.carrier];
          [X.carrier, X.carrier]⟧ X.δ (T.cot X.carrier Y.carrier)) := by
  have hU := T.unpack_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₁
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
      (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) =
      cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [T.par x y])
      (Ψ₁ := []) (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y) ey
  have e₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
      (cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) =
      cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    have h := S.laws.parallel_in_ab (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x])
      (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ey
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₃ : cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) :=
    (S.comp_act y [S.dual (T.par x y), x, x] [y] [S.dual (T.par x y), x] [x, y] []
      (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  have e₄ : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
    have h : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
        cut⟦y; [S.dual (T.par x y)]; [x, x]; [y]⟧ (cut⟦y; [S.dual y]; [y]; []⟧ ey dy)
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
      law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, x]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ey
    rw [h, ly.counit_left, S.idt_comp₁₄]
  rw [e₁, e₂, hU, e₃, e₄]

/-- **`π₂ ∘₁ δ_P`, unpacked**: `∂` into its remaining output gives `δ_B ∘_B ∂`, the output `A`
moved after the first copy of `B`. The counit law of `A` is used. -/
theorem unpack_proj₂_parDelta (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [Y.carrier];
        [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [Y.carrier]⟧ (T.proj₂ X Y) (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [X.carrier] [Y.carrier]
        [Y.carrier])
        (cut⟦Y.carrier; [S.dual (T.par X.carrier Y.carrier), X.carrier]; [];
          [Y.carrier, Y.carrier]⟧ Y.δ (T.cot X.carrier Y.carrier)) := by
  have hU := T.unpack_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₂
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
      (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) =
      cut⟦x; [S.dual (T.par x y), T.par x y]; [y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [T.par x y])
      (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y) ex
  have e₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [y]; [x, y]⟧ (T.cot x y)
      (cut⟦x; [S.dual (T.par x y), T.par x y]; [y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) =
      cut⟦x; [S.dual (T.par x y)]; [y, x, y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    have h := S.laws.parallel_in_ab (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [])
      (Δ₃ := [y]) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ex
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₃ : cut⟦x; [S.dual (T.par x y)]; [y, x, y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] [y])
        (cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
          (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
            (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) :=
    S.comp_act x [S.dual (T.par x y)] [x, y, y] [S.dual (T.par x y)] [y, x, y] []
      (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) rfl _ rfl _ _
  have e₄ : cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.parallel_in_ab y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [x])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₅ : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x]; [x]; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [x]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_left, S.idt_comp₁₃]
  have e₆ : cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) :=
    (S.comp_act y [S.dual (T.par x y), x] [] [S.dual (T.par x y)] [x] [y, y]
      (ListIso.swap [S.dual (T.par x y)] [x] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₁, e₂, hU, e₃, e₄, e₅, e₆]

/-- **`π₁` preserves δ**: `δ_A ∘ π₁ = π₁ ∘₂ (π₁ ∘₁ δ_P)`. The counit law of `B` is used. -/
theorem proj₁_presDelta (X Y : CObj S) :
    cut⟦X.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; [X.carrier, X.carrier]⟧ X.δ
        (T.proj₁ X Y) =
      cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
        [X.carrier]⟧ (T.proj₁ X Y)
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) := by
  have hB := T.unpack_proj₁_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₁ at hB ⊢
  simp only at hB ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x]⟧
      (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
        (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦y; [S.dual (T.par x y), x, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
            (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x]) (Ψ₁ := [])
      (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
        (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ey
  have e₂ : cut⟦y; [S.dual (T.par x y), x, x]; []; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x, x]; []⟧ ey
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) :=
    (S.comp_act y [S.dual (T.par x y)] [x, x] [S.dual (T.par x y), x, x] [] []
      (ListIso.swap [S.dual (T.par x y)] [y] [x, x] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  have e₃ : cut⟦y; [S.dual (T.par x y)]; [x, x]; []⟧ ey
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      cut⟦x; [S.dual (T.par x y)]; []; [x, x]⟧ dx
        (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y)) := by
    have h := S.laws.parallel_in_ab x y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [])
      (Ψ₁ := []) (Ψ₂ := [x, x]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ey
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  rw [e₁, hB, e₂, e₃]

/-- **`π₂` preserves δ**: `δ_B ∘ π₂ = π₂ ∘₂ (π₂ ∘₁ δ_P)`. The counit law of `A` is used. -/
theorem proj₂_presDelta (X Y : CObj S) :
    cut⟦Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; [Y.carrier, Y.carrier]⟧ Y.δ
        (T.proj₂ X Y) =
      cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [Y.carrier];
        [Y.carrier]⟧ (T.proj₂ X Y)
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [Y.carrier]⟧ (T.proj₂ X Y) (T.parDelta X Y)) := by
  have hB := T.unpack_proj₂_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₂ at hB ⊢
  simp only at hB ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [y]; [y]⟧
      (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦x; [S.dual (T.par x y), y]; [y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
            (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
      (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ex
  have e₂ : cut⟦x; [S.dual (T.par x y), y]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y))) =
      cut⟦x; [S.dual (T.par x y)]; [y, y]; []⟧ ex
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) :=
    (S.comp_act x [S.dual (T.par x y)] [y, y] [S.dual (T.par x y), y] [y] []
      (ListIso.swap [S.dual (T.par x y)] [x] [y] [y]) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  have e₃ : cut⟦x; [S.dual (T.par x y)]; [y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y)]; []; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) := by
    have h := S.laws.parallel_in_ba y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  rw [e₁, hB, e₂, e₃]

/-! ### P2, ε: the pairing preserves ε -/

/-- **The pairing preserves ε** (agent K, P2): `ε_P ∘ ⟨f, g⟩ = ε_B ∘ g = ε_Γ`, when both
components do. -/
theorem pair_presEps (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresEps Γ X f) (hg : PresEps Γ Y g) :
    cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; []⟧ (T.parEps X Y) (T.pair Γ f g) =
      Γ.ε := by
  have e : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; []⟧ (T.parEps X Y)
      (T.pair Γ f g) =
      cut⟦Y.carrier; [S.dual Γ.carrier]; []; []⟧ Y.ε (S.ucomp (T.proj₂ X Y) (T.pair Γ f g)) := by
    unfold parEps StarPoly.ucomp
    law S.laws.assoc_after (T.par X.carrier Y.carrier) Y.carrier (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.pair Γ f g)
      (T.proj₂ X Y) Y.ε
  rw [e, T.proj₂_pair Γ f g hf]
  exact hg

/-! ### Identities of `δ_A ⅋ δ_B` -/

section Raw

variable {x y : α} {dx : S.Hom [S.dual x, x, x]} {ex : S.Hom [S.dual x]}
  {dy : S.Hom [S.dual y, y, y]} {ey : S.Hom [S.dual y]}

/-- **`ε_A` on the first copy of `A` in `δ_A ⅋ δ_B`** leaves `δ_B ∘_B ∂`. -/
theorem ex_parDeltaRaw₁ (lx : IsComonoid S x dx ex) :
    cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) := by
  have e₄ : cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.parallel_in_ab y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [x])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₅ : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x]; [x]; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [x]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_left, S.idt_comp₁₃]
  have e₆ : cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) :=
    (S.comp_act y [S.dual (T.par x y), x] [] [S.dual (T.par x y)] [x] [y, y]
      (ListIso.swap [S.dual (T.par x y)] [x] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₄, e₅, e₆]

/-- **`ε_A` on the second copy of `A` in `δ_A ⅋ δ_B`** leaves `δ_B ∘_B ∂`. -/
theorem ex_parDeltaRaw₂ (lx : IsComonoid S x dx ex) :
    cut⟦x; [S.dual (T.par x y), x]; [y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) := by
  have e₄ : cut⟦x; [S.dual (T.par x y), x]; [y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.parallel_in_ab y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x]) (Δ₃ := [])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₅ : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x, x]; []; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_right, S.idt_comp₁₃]
  have e₆ : cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) :=
    (S.comp_act y [S.dual (T.par x y), x] [] [S.dual (T.par x y)] [x] [y, y]
      (ListIso.swap [S.dual (T.par x y)] [x] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₄, e₅, e₆]

/-- **`ε_B` on the first copy of `B` in `δ_B ∘_B ∂`** gives `∂`. -/
theorem ey_dy₁ (ly : IsComonoid S y dy ey) :
    cut⟦y; [S.dual (T.par x y), x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) = T.cot x y := by
  have h : cut⟦y; [S.dual (T.par x y), x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y]⟧ (cut⟦y; [S.dual y]; [y]; []⟧ ey dy)
        (T.cot x y) := by
    law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y), x]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dy ey
  rw [h, ly.counit_left, S.idt_comp₂]

/-- **`ε_B` on the second copy of `B` in `δ_B ∘_B ∂`** gives `∂`. -/
theorem ey_dy₂ (ly : IsComonoid S y dy ey) :
    cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) = T.cot x y := by
  have h : cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y]⟧ (cut⟦y; [S.dual y, y]; []; []⟧ ey dy)
        (T.cot x y) := by
    law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y), x]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := [y]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dy ey
  rw [h, ly.counit_right, S.idt_comp₂]

/-- **`δ_A ⅋ δ_B` is symmetric in each factor**: exchanging the two copies of `A` and the two
copies of `B` fixes it, by cocommutativity. -/
theorem parDeltaRaw_symm (lx : IsComonoid S x dx ex) (ly : IsComonoid S y dy ey) :
    S.act (ListIso.swap [S.dual (T.par x y), x, x] [y] [y] [])
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [x] [y, y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
  have hx : cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y) =
      S.act (ListIso.swap [S.dual (T.par x y), y] [x] [x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
    conv => lhs; rw [← lx.cocomm]
    exact S.act_comp x [S.dual (T.par x y)] [y] [x, x] [x, x]
      (ListIso.swap [S.dual x] [x] [x] []) rfl rfl _ rfl _ _
  have hy : cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y), x, x] [y] [y] [])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    conv => lhs; rw [← ly.cocomm]
    exact S.act_comp y [S.dual (T.par x y)] [x, x] [y, y] [y, y]
      (ListIso.swap [S.dual y] [y] [y] []) rfl rfl _ rfl _ _
  have hxy : cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [x] [y, y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    conv => lhs; rw [hx]
    exact S.comp_act y [S.dual (T.par x y)] [x, x] [S.dual (T.par x y)] [x, x] [y, y]
      (ListIso.swap [S.dual (T.par x y), y] [x] [x] []) rfl _ rfl _ _
  conv => rhs; rw [hy, hxy]

end Raw

/-! ### P0: `A ⅋ B` is a commutative ⅋-comonoid -/

/-- **`∂` into the second output of `δ_P`, then into the first**: the unpacking in the other
order, a block exchange of `U(δ_P)`, by (2.6). -/
theorem unpack_parDelta_swapped (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [X.carrier, Y.carrier]; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier),
        T.par X.carrier Y.carrier]; []; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
        (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [X.carrier, Y.carrier]
        [X.carrier, Y.carrier] [])
        (S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier), X.carrier] [X.carrier]
          [Y.carrier] [Y.carrier]) (T.parDeltaRaw X Y)) := by
  rw [← T.unpack_parDelta X Y]
  have h := S.laws.parallel_in_ab (T.par X.carrier Y.carrier) (T.par X.carrier Y.carrier)
    (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
    (Ψ₂ := [X.carrier, Y.carrier]) (Ω₁ := []) (Ω₂ := [X.carrier, Y.carrier]) (T.parDelta X Y)
    (T.cot X.carrier Y.carrier) (T.cot X.carrier Y.carrier)
  simp only [StarPoly.act_ofEq] at h
  exact S.eq_act_of_eq_act _ rfl h

/-- **The first counit law for `A ⅋ B`**: `ε_P ∘₁ δ_P = 1`, unpacked by `∂`. -/
theorem parDelta_counit_left (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; []⟧ (T.parEps X Y) (T.parDelta X Y) =
      S.idt (T.par X.carrier Y.carrier) := by
  have hK := T.unpack_parDelta_swapped X Y
  refine T.inj X.carrier Y.carrier [S.dual (T.par X.carrier Y.carrier)] _ _ ?_
  rw [S.comp_idt]
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold parEps proj₂ at *
  unfold parDeltaRaw at hK
  simp only at hK ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; []; [x, y]⟧ (T.cot x y)
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (cut⟦T.par x y; [S.dual (T.par x y), T.par x y]; []; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    have h := S.laws.parallel_in_ab (T.par x y) (T.par x y) (Δ₁ := [S.dual (T.par x y)])
      (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := []) (Ω₁ := []) (Ω₂ := [x, y])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)
      (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) (T.cot x y)
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₂ : ∀ Z : S.Hom [S.dual (T.par x y), T.par x y, x, y],
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
      cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z)) := by
    intro Z
    have k₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
        cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
            (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z) := by
      law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) Z
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) ey
    have k₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z =
        cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z) := by
      law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) Z (T.cot x y) ex
    rw [k₁, k₂]
  have e₃ : cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y)] [x, y] [x, y] [])
        (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
          (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
            (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))))) =
      S.act (ListIso.swap [S.dual (T.par x y), x] [y] [y] [])
        (cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
          (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
            (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) := by
    rw [S.act_act]
    exact S.comp_act x [S.dual (T.par x y)] [x, y, y] [S.dual (T.par x y), x, y] [y] []
      ((ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]).trans
        (ListIso.swap [S.dual (T.par x y)] [x, y] [x, y] [])) rfl _ rfl _ _
  have e₄ : cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y), x] [y] [y] [])
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y), x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) :=
    (S.comp_act y [S.dual (T.par x y), x] [y] [S.dual (T.par x y), x, y] [] []
      (ListIso.swap [S.dual (T.par x y), x] [y] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₁, e₂, hK, e₃, T.ex_parDeltaRaw₁ lx, e₄, T.ey_dy₁ ly]

/-- **The second counit law for `A ⅋ B`**: `ε_P ∘₂ δ_P = 1`, unpacked by `∂`. -/
theorem parDelta_counit_right (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier),
        T.par X.carrier Y.carrier]; []; []⟧ (T.parEps X Y) (T.parDelta X Y) =
      S.idt (T.par X.carrier Y.carrier) := by
  have hU := T.unpack_parDelta X Y
  refine T.inj X.carrier Y.carrier [S.dual (T.par X.carrier Y.carrier)] _ _ ?_
  rw [S.comp_idt]
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold parEps proj₂ at *
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; []; [x, y]⟧ (T.cot x y)
      (cut⟦T.par x y; [S.dual (T.par x y), T.par x y]; []; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    have h := S.laws.parallel_in_ab (T.par x y) (T.par x y) (Δ₁ := [S.dual (T.par x y)])
      (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y)
      (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₂ : ∀ Z : S.Hom [S.dual (T.par x y), T.par x y, x, y],
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
      cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z)) := by
    intro Z
    have k₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
        cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
            (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z) := by
      law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) Z
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) ey
    have k₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z =
        cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z) := by
      law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) Z (T.cot x y) ex
    rw [k₁, k₂]
  have e₃ : cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦x; [S.dual (T.par x y), x]; [y, y]; []⟧ ex
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) :=
    (S.comp_act x [S.dual (T.par x y), x] [y, y] [S.dual (T.par x y), x, y] [y] []
      (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₁, e₂, hU, e₃, T.ex_parDeltaRaw₂ lx, T.ey_dy₂ ly]

/-- **Cocommutativity of `A ⅋ B`**: exchanging the two outputs of `δ_P` fixes it, by the two
unpackings and cocommutativity of `A` and `B`. -/
theorem parDelta_cocomm (X Y : CObj S) :
    S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
      [T.par X.carrier Y.carrier] []) (T.parDelta X Y) = T.parDelta X Y := by
  have hK := T.unpack_parDelta_swapped X Y
  have hU := T.unpack_parDelta X Y
  have hS := T.parDeltaRaw_symm X.laws Y.laws
  refine T.mid₁_inj (T.mid₂_inj ?_)
  have e₁ : cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
      [T.par X.carrier Y.carrier]; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
        [T.par X.carrier Y.carrier] []) (T.parDelta X Y)) =
      cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier),
        T.par X.carrier Y.carrier]; []; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
        (T.parDelta X Y) :=
    (S.comp_act (T.par X.carrier Y.carrier)
      [S.dual (T.par X.carrier Y.carrier), T.par X.carrier Y.carrier] []
      [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier] [X.carrier, Y.carrier]
      (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
        [T.par X.carrier Y.carrier] []) rfl (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  rw [e₁, hK, hU]
  unfold parDeltaRaw
  conv => lhs; rw [← hS]
  rw [S.act_act, S.act_act, S.act_act]
  exact S.act_congr _ _ rfl _

set_option hygiene false in
local notation "𝐏" => T.par x y
set_option hygiene false in
local notation "𝐏d" => S.dual (T.par x y)
set_option hygiene false in
local notation "𝐜" => T.cot x y
set_option hygiene false in
local notation "𝛅" => T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩
set_option hygiene false in
local notation "𝐖" => cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
  (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)
set_option hygiene false in
local notation "𝐊" => cut⟦T.par x y; [S.dual (T.par x y), T.par x y]; []; [x, y]⟧ (T.cot x y)
  (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)
set_option hygiene false in
local notation "𝐃₀" => cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)
set_option hygiene false in
local notation "𝐃" => cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
  (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))

/-- **Coassociativity of `A ⅋ B`** (agent K, P0): `δ_P ∘₁ δ_P`, its untouched output moved
last, is `δ_P ∘₂ δ_P`. Proof: unpack the three outputs by `∂` (each unpacking is injective); both
sides become `(δ_B ∘ᵢ δ_B) ∘_B ((δ_A ∘ᵢ δ_A) ∘_A ∂)`, for `i = 1` and `i = 2`, up to the
exchange of outputs, and coassociativity of `A` and `B` identifies them. -/
theorem parDelta_coassoc (X Y : CObj S) :
    S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier] [])
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y)
        (T.parDelta X Y)) =
      cut⟦T.par X.carrier Y.carrier;
        [S.dual (T.par X.carrier Y.carrier), T.par X.carrier Y.carrier]; [];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y)
        (T.parDelta X Y) := by
  have hU := T.unpack_parDelta X Y
  have hK := T.unpack_parDelta_swapped X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold parDeltaRaw at hU hK
  simp only at hU hK ⊢
  refine T.mid₂_inj (T.mid₃_inj (T.mid₄_inj ?_))
  -- the right side, `δ_P ∘₂ δ_P`
  have r₁ : cut⟦𝐏; [𝐏d]; [𝐏, 𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d, 𝐏]; []; [𝐏, 𝐏]⟧ 𝛅 𝛅) =
      S.act (ListIso.parallelInBA [𝐏d] [] [] [] [𝐏, 𝐏] [] [x, y])
        (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖) := by
    law S.laws.parallel_in_ba 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [𝐏, 𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝛅 𝛅 𝐜
  have r₂ : cut⟦𝐏; [𝐏d]; [𝐏, x, y]; [x, y]⟧ 𝐜
      (S.act (ListIso.parallelInBA [𝐏d] [] [] [] [𝐏, 𝐏] [] [x, y])
        (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖)) =
      S.act (ListIso.swap [𝐏d] [x, y] [𝐏] [x, y])
        (cut⟦𝐏; [𝐏d, x, y]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖)) :=
    S.comp_act 𝐏 [𝐏d, x, y] [𝐏] [𝐏d] [𝐏, x, y] [x, y]
      (ListIso.parallelInBA [𝐏d] [] [] [] [𝐏, 𝐏] [] [x, y]) rfl _ rfl _ _
  have r₃ : cut⟦𝐏; [𝐏d, x, y]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖) =
      cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝐖 𝛅 𝐜
  have r₄ : cut⟦𝐏; [𝐏d]; [x, y, x, y]; [x, y]⟧ 𝐜
      (S.act (ListIso.swap [𝐏d] [x, y] [𝐏] [x, y]) (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖)) =
      cut⟦𝐏; [𝐏d, x, y]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖) :=
    (S.comp_act 𝐏 [𝐏d, x, y] [x, y] [𝐏d] [x, y, x, y] [x, y]
      (ListIso.swap [𝐏d] [x, y] [𝐏] [x, y]) rfl (ListIso.refl _) rfl _ _).trans
      (S.laws.act_refl _)
  have r₅ : cut⟦𝐏; [𝐏d, x, y]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖) =
      cut⟦𝐏; [𝐏d]; [x, y]; [x, y, x, y]⟧ (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 𝐖) 𝐖 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := [x, y]) (Ω₁ := []) (Ω₂ := [x, y]) 𝐖 𝐖 𝐜
  -- unpacking `D` composed into an arrow
  have u₁ : ∀ Z : S.Hom [𝐏d, 𝐏, x, y],
      cut⟦𝐏; [𝐏d]; [x, y]; [x, y, x, y]⟧
        (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) Z =
      S.act (ListIso.swap [𝐏d, x, y, x] [x] [y] [y])
        (cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 Z))) := by
    intro Z
    have k₁ := S.act_comp 𝐏 [𝐏d] [x, y] [x, x, y, y] [x, y, x, y]
      (ListIso.swap [𝐏d, x] [x] [y] [y]) rfl rfl (ListIso.swap [𝐏d, x, y, x] [x] [y] [y]) rfl
      𝐃 Z
    have k₂ : cut⟦𝐏; [𝐏d]; [x, y]; [x, x, y, y]⟧ 𝐃 Z =
        cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy (cut⟦𝐏; [𝐏d]; [x, y]; [y, x, x]⟧ 𝐃₀ Z) := by
      law S.laws.assoc_after 𝐏 y (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, x])
        (Ω₁ := []) (Ω₂ := [y, y]) Z 𝐃₀ dy
    have k₃ : cut⟦𝐏; [𝐏d]; [x, y]; [y, x, x]⟧ 𝐃₀ Z =
        cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 Z) := by
      law S.laws.assoc_after 𝐏 x (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y])
        (Ω₁ := []) (Ω₂ := [x, x]) Z 𝐜 dx
    rw [k₁, k₂, k₃]
  have e₁ : cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) =
      cut⟦x; [𝐏d, x]; [y, y]; [x, x]⟧ dx 𝐃 :=
    (S.comp_act x [𝐏d, x] [y, y] [𝐏d, x, y] [y] [x, x] (ListIso.swap [𝐏d, x] [x] [y] [y]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have e₂ : cut⟦x; [𝐏d, x]; [y, y]; [x, x]⟧ dx 𝐃 =
      S.act (ListIso.parallelInAB [𝐏d] [x] [] [] [y, y] [] [x, x])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy
          (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x, x]; []; [x, x]⟧ dx dx) 𝐜)) := by
    have k₁ : cut⟦x; [𝐏d, y, x]; []; [x, x]⟧ dx 𝐃₀ =
        cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x, x]; []; [x, x]⟧ dx dx) 𝐜 := by
      law' S.laws.assoc_after x x (Δ₁ := [𝐏d]) (Δ₂ := [y]) (Ψ₁ := []) (Ψ₂ := [x]) (Ψ₃ := [])
        (Ω₁ := []) (Ω₂ := [x, x]) 𝐜 dx dx
    rw [← k₁]
    law S.laws.parallel_in_ab y x (Δ₁ := [𝐏d]) (Δ₂ := [x]) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [y, y])
      (Ω₁ := []) (Ω₂ := [x, x]) 𝐃₀ dy dx
  have e₃ : ∀ Z : S.Hom [𝐏d, y, x, x, x],
      cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy
        (S.act (ListIso.parallelInAB [𝐏d] [x] [] [] [y, y] [] [x, x])
          (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z)) =
      S.act (ListIso.swap [𝐏d, x] [x, x] [y] [y, y])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y, y]; []; [y, y]⟧ dy dy) Z) := by
    intro Z
    have k₁ := S.comp_act y [𝐏d, x, x, x, y] [] [𝐏d, x, y] [x, x] [y, y]
      (ListIso.parallelInAB [𝐏d] [x] [] [] [y, y] [] [x, x]) rfl
      (ListIso.swap [𝐏d, x] [x, x] [y] [y, y]) rfl dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z)
    have k₂ : cut⟦y; [𝐏d, x, x, x, y]; []; [y, y]⟧ dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z) =
        cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y, y]; []; [y, y]⟧ dy dy) Z := by
      law' S.laws.assoc_after y y (Δ₁ := [𝐏d]) (Δ₂ := [x, x, x]) (Ψ₁ := []) (Ψ₂ := [y])
        (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [y, y]) Z dy dy
    rw [k₁, k₂]
  -- the left side, `δ_P ∘₁ δ_P` with its untouched output moved last
  have l₁ : cut⟦𝐏; [𝐏d]; [𝐏, 𝐏]; [x, y]⟧ 𝐜
      (S.act (ListIso.swap [𝐏d] [𝐏] [𝐏, 𝐏] []) (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, 𝐏]⟧ 𝛅 𝛅)) =
      S.act (ListIso.swap [𝐏d] [𝐏] [𝐏] [x, y])
        (cut⟦𝐏; [𝐏d, 𝐏]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, 𝐏]⟧ 𝛅 𝛅)) :=
    S.comp_act 𝐏 [𝐏d, 𝐏] [𝐏] [𝐏d] [𝐏, 𝐏] [x, y] (ListIso.swap [𝐏d] [𝐏] [𝐏, 𝐏] []) rfl _ rfl
      _ _
  have l₂ : cut⟦𝐏; [𝐏d, 𝐏]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, 𝐏]⟧ 𝛅 𝛅) =
      cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [𝐏]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝛅 𝛅 𝐜
  have l₃ : cut⟦𝐏; [𝐏d]; [𝐏, x, y]; [x, y]⟧ 𝐜
      (S.act (ListIso.swap [𝐏d] [𝐏] [𝐏] [x, y]) (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅)) =
      cut⟦𝐏; [𝐏d, 𝐏]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅) :=
    (S.comp_act 𝐏 [𝐏d, 𝐏] [x, y] [𝐏d] [𝐏, x, y] [x, y] (ListIso.swap [𝐏d] [𝐏] [𝐏] [x, y]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have l₄ : cut⟦𝐏; [𝐏d, 𝐏]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅) =
      cut⟦𝐏; [𝐏d]; [𝐏]; [x, y, x, y]⟧ (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 𝐖) 𝛅 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [𝐏]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, y])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝛅 𝐖 𝐜
  have l₅ : cut⟦𝐏; [𝐏d]; [x, y, x, y]; [x, y]⟧ 𝐜
      (cut⟦𝐏; [𝐏d]; [𝐏]; [x, y, x, y]⟧ (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝛅) =
      S.act (ListIso.parallelInAB [𝐏d] [] [] [] [x, y, x, y] [] [x, y])
        (cut⟦𝐏; [𝐏d]; [x, y]; [x, y, x, y]⟧ (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝐊) := by
    law S.laws.parallel_in_ab 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
      (Ψ₂ := [x, y, x, y]) (Ω₁ := []) (Ω₂ := [x, y]) 𝛅
      (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝐜
  have f₁ : cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx
      (S.act (ListIso.swap [𝐏d] [x, y] [x, y] []) (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃)) =
      S.act (ListIso.swap [𝐏d, x] [y] [y] [x, x]) (cut⟦x; [𝐏d]; [x, y, y]; [x, x]⟧ dx 𝐃) := by
    rw [S.act_act]
    exact S.comp_act x [𝐏d] [x, y, y] [𝐏d, x, y] [y] [x, x]
      ((ListIso.swap [𝐏d, x] [x] [y] [y]).trans (ListIso.swap [𝐏d] [x, y] [x, y] [])) rfl _ rfl
      _ _
  have f₂ : cut⟦x; [𝐏d]; [x, y, y]; [x, x]⟧ dx 𝐃 =
      S.act (ListIso.parallelInAB [𝐏d] [] [x] [] [y, y] [] [x, x])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy
          (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜)) := by
    have k₁ : cut⟦x; [𝐏d, y]; [x]; [x, x]⟧ dx 𝐃₀ =
        cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜 := by
      law' S.laws.assoc_after x x (Δ₁ := [𝐏d]) (Δ₂ := [y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x])
        (Ω₁ := []) (Ω₂ := [x, x]) 𝐜 dx dx
    rw [← k₁]
    law S.laws.parallel_in_ab y x (Δ₁ := [𝐏d]) (Δ₂ := []) (Δ₃ := [x]) (Ψ₁ := []) (Ψ₂ := [y, y])
      (Ω₁ := []) (Ω₂ := [x, x]) 𝐃₀ dy dx
  have f₃ : ∀ Z : S.Hom [𝐏d, y, x, x, x],
      cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy
        (S.act (ListIso.swap [𝐏d, x] [y] [y] [x, x])
          (S.act (ListIso.parallelInAB [𝐏d] [] [x] [] [y, y] [] [x, x])
            (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z))) =
      S.act (ListIso.swap [𝐏d, x] [x, x] [y] [y, y])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy) Z) := by
    intro Z
    rw [S.act_act]
    have k₁ := S.comp_act y [𝐏d, x, x, x] [y] [𝐏d, x, y] [x, x] [y, y]
      ((ListIso.parallelInAB [𝐏d] [] [x] [] [y, y] [] [x, x]).trans
        (ListIso.swap [𝐏d, x] [y] [y] [x, x])) rfl
      (ListIso.swap [𝐏d, x] [x, x] [y] [y, y]) rfl dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z)
    have k₂ : cut⟦y; [𝐏d, x, x, x]; [y]; [y, y]⟧ dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z) =
        cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy) Z := by
      law' S.laws.assoc_after y y (Δ₁ := [𝐏d]) (Δ₂ := [x, x, x]) (Ψ₁ := []) (Ψ₂ := [])
        (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [y, y]) Z dy dy
    rw [k₁, k₂]
  -- coassociativity of the factors
  have g₁ : cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x, x]; []; [x, x]⟧ dx dx) 𝐜 =
      S.act (ListIso.swap [𝐏d, y] [x] [x, x] [])
        (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜) := by
    rw [← lx.coassoc]
    exact S.act_comp x [𝐏d] [y] [x, x, x] [x, x, x] (ListIso.swap [S.dual x] [x] [x, x] []) rfl
      rfl _ rfl _ _
  have g₂ : ∀ Z : S.Hom [𝐏d, y, x, x, x],
      cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y, y]; []; [y, y]⟧ dy dy) Z =
      S.act (ListIso.swap [𝐏d, x, x, x] [y] [y, y] [])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy) Z) := by
    intro Z
    rw [← ly.coassoc]
    exact S.act_comp y [𝐏d] [x, x, x] [y, y, y] [y, y, y] (ListIso.swap [S.dual y] [y] [y, y] [])
      rfl rfl _ rfl _ _
  have g₃ : cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy)
      (S.act (ListIso.swap [𝐏d, y] [x] [x, x] [])
        (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜)) =
      S.act (ListIso.swap [𝐏d] [x] [x, x] [y, y, y])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy)
          (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜)) :=
    S.comp_act y [𝐏d] [x, x, x] [𝐏d] [x, x, x] [y, y, y] (ListIso.swap [𝐏d, y] [x] [x, x] []) rfl
      _ rfl _ _
  rw [r₁, r₂, r₃, r₄, r₅, hU, u₁, hU, e₁, e₂, e₃, g₁, g₂, g₃]
  rw [l₁, l₂, l₃, l₄, hU, l₅, u₁, hK, f₁, f₂, f₃]
  simp only [S.act_act]
  exact S.act_congr _ _ rfl _

/-- **P0** (agent K): `A ⅋ B`, with `δ_P` and `ε_P`, is a commutative `⅋`-comonoid. -/
noncomputable def parObj (X Y : CObj S) : CObj S where
  carrier := T.par X.carrier Y.carrier
  δ := T.parDelta X Y
  ε := T.parEps X Y
  laws := ⟨T.parDelta_counit_left X Y, T.parDelta_counit_right X Y, T.parDelta_coassoc X Y,
    T.parDelta_cocomm X Y⟩

/-! ### P2, δ: the pairing preserves δ -/

set_option hygiene false in
local notation "𝐆d" => S.dual γ
set_option hygiene false in
local notation "𝐇" => T.pair ⟨γ, dγ, eγ, lγ⟩ f g

/-- **The pairing preserves δ** (agent K, P2): both sides of (M1), unpacked, are `f, f, g, g`
on the four outputs of `(δ_Γ ⅋ δ_Γ) ∘ δ_Γ`, once in the order `f, f, g, g` and once in the order
`f, g, f, g`; the medial law of `Γ` (from its coassociativity and cocommutativity) identifies
them. (M1) for `f` and `g` is used. -/
theorem pair_presDelta (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresDelta Γ X f) (hg : PresDelta Γ Y g) :
    PresDelta Γ (T.parObj X Y) (T.pair Γ f g) := by
  have hU := T.unpack_parDelta X Y
  have hP := T.unpack_pair Γ f g
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Γ with ⟨γ, dγ, eγ, lγ⟩
  unfold parDeltaRaw at hU
  unfold pairRaw at hP
  unfold PresDelta at hf hg ⊢
  simp only [parObj] at hU hP hf hg ⊢
  refine T.mid₁_inj (T.mid₂_inj ?_)
  -- the left side
  have a₁ : cut⟦𝐏; [𝐆d]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐆d]; []; [𝐏, 𝐏]⟧ 𝛅 𝐇) =
      cut⟦𝐏; [𝐆d]; []; [𝐏, x, y]⟧ 𝐖 𝐇 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝐇 𝛅 𝐜
  have a₂ : cut⟦𝐏; [𝐆d]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐆d]; []; [𝐏, x, y]⟧ 𝐖 𝐇) =
      cut⟦𝐏; [𝐆d]; []; [x, y, x, y]⟧ (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 𝐖) 𝐇 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, y])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝐇 𝐖 𝐜
  have a₃ : cut⟦𝐏; [𝐆d]; []; [x, y, x, y]⟧ (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝐇 =
      S.act (ListIso.swap [𝐆d, x] [x] [y] [y]) (cut⟦𝐏; [𝐆d]; []; [x, x, y, y]⟧ 𝐃 𝐇) :=
    S.act_comp 𝐏 [𝐆d] [] [x, x, y, y] [x, y, x, y] (ListIso.swap [𝐏d, x] [x] [y] [y]) rfl rfl _
      rfl _ _
  have a₄ : cut⟦𝐏; [𝐆d]; []; [x, x, y, y]⟧ 𝐃 𝐇 =
      cut⟦y; [𝐆d]; [x, x]; [y, y]⟧ dy (cut⟦𝐏; [𝐆d]; []; [y, x, x]⟧ 𝐃₀ 𝐇) := by
    law S.laws.assoc_after 𝐏 y (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, x])
      (Ω₁ := []) (Ω₂ := [y, y]) 𝐇 𝐃₀ dy
  have a₅ : cut⟦𝐏; [𝐆d]; []; [y, x, x]⟧ 𝐃₀ 𝐇 =
      cut⟦x; [𝐆d]; [y]; [x, x]⟧ dx (cut⟦𝐏; [𝐆d]; []; [x, y]⟧ 𝐜 𝐇) := by
    law S.laws.assoc_after 𝐏 x (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y])
      (Ω₁ := []) (Ω₂ := [x, x]) 𝐇 𝐜 dx
  have a₆ : cut⟦x; [𝐆d]; [y]; [x, x]⟧ dx
      (cut⟦γ; [𝐆d]; [x]; [y]⟧ g (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ)) =
      S.act (ListIso.parallelInAB [𝐆d] [] [] [] [y] [] [x, x])
        (cut⟦γ; [𝐆d]; [x, x]; [y]⟧ g (cut⟦x; [𝐆d, γ]; []; [x, x]⟧ dx
          (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ))) := by
    law S.laws.parallel_in_ab γ x (Δ₁ := [𝐆d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [y])
      (Ω₁ := []) (Ω₂ := [x, x]) (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ) g dx
  have a₇ : cut⟦x; [𝐆d, γ]; []; [x, x]⟧ dx (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ) =
      cut⟦γ; [𝐆d]; [γ]; [x, x]⟧ (cut⟦x; [𝐆d]; []; [x, x]⟧ dx f) dγ := by
    law' S.laws.assoc_after γ x (Δ₁ := [𝐆d]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [x, x]) dγ f dx
  have a₈ : ∀ Z : S.Hom [𝐆d, x, x, y],
      cut⟦y; [𝐆d]; [x, x]; [y, y]⟧ dy
        (S.act (ListIso.parallelInAB [𝐆d] [] [] [] [y] [] [x, x]) Z) =
      cut⟦y; [𝐆d, x, x]; []; [y, y]⟧ dy Z := fun Z =>
    (S.comp_act y [𝐆d, x, x] [] [𝐆d] [x, x] [y, y]
      (ListIso.parallelInAB [𝐆d] [] [] [] [y] [] [x, x]) rfl (ListIso.refl _) rfl _ _).trans
      (S.laws.act_refl _)
  have a₉ : ∀ Z' : S.Hom [𝐆d, γ, x, x],
      cut⟦y; [𝐆d, x, x]; []; [y, y]⟧ dy (cut⟦γ; [𝐆d]; [x, x]; [y]⟧ g Z') =
      cut⟦γ; [𝐆d]; [x, x]; [y, y]⟧ (cut⟦y; [𝐆d]; []; [y, y]⟧ dy g) Z' := by
    intro Z'
    law' S.laws.assoc_after γ y (Δ₁ := [𝐆d]) (Δ₂ := [x, x]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [y, y]) Z' g dy
  -- the right side
  have b₁ : cut⟦𝐏; [𝐆d]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦γ; [𝐆d]; [𝐏]; [𝐏]⟧ 𝐇 (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ)) =
      S.act (ListIso.parallelInAB [𝐆d] [] [] [] [𝐏] [] [x, y])
        (cut⟦γ; [𝐆d]; [x, y]; [𝐏]⟧ 𝐇 (cut⟦𝐏; [𝐆d, γ]; []; [x, y]⟧ 𝐜
          (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ))) := by
    law S.laws.parallel_in_ab γ 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ) 𝐇 𝐜
  have b₂ : cut⟦𝐏; [𝐆d, γ]; []; [x, y]⟧ 𝐜 (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ) =
      cut⟦γ; [𝐆d]; [γ]; [x, y]⟧ (cut⟦𝐏; [𝐆d]; []; [x, y]⟧ 𝐜 𝐇) dγ := by
    law' S.laws.assoc_after γ 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [x, y]) dγ 𝐇 𝐜
  have b₃ : ∀ R₁ : S.Hom [𝐆d, x, y, 𝐏],
      cut⟦𝐏; [𝐆d]; [x, y]; [x, y]⟧ 𝐜 (S.act (ListIso.parallelInAB [𝐆d] [] [] [] [𝐏] [] [x, y]) R₁) =
      cut⟦𝐏; [𝐆d, x, y]; []; [x, y]⟧ 𝐜 R₁ := fun R₁ =>
    (S.comp_act 𝐏 [𝐆d, x, y] [] [𝐆d] [x, y] [x, y]
      (ListIso.parallelInAB [𝐆d] [] [] [] [𝐏] [] [x, y]) rfl (ListIso.refl _) rfl _ _).trans
      (S.laws.act_refl _)
  have b₄ : ∀ Q' : S.Hom [𝐆d, γ, x, y],
      cut⟦𝐏; [𝐆d, x, y]; []; [x, y]⟧ 𝐜 (cut⟦γ; [𝐆d]; [x, y]; [𝐏]⟧ 𝐇 Q') =
      cut⟦γ; [𝐆d]; [x, y]; [x, y]⟧ (cut⟦𝐏; [𝐆d]; []; [x, y]⟧ 𝐜 𝐇) Q' := by
    intro Q'
    law' S.laws.assoc_after γ 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [x, y]) Q' 𝐇 𝐜
  have hfour := four_swap lγ f f g g
  unfold four at hfour
  rw [a₁, a₂, hU, a₃, a₄, a₅, hP, a₆, a₇, hf, a₈, a₉, hg]
  rw [b₁, b₂, hP, b₃, b₄, hP]
  exact hfour.symm

/-! ### `A ⅋ B` in `C`, Fox's theorem in two halves, and Theorem T -/

/-- **P1**: the first projection is a comonoid morphism. -/
theorem proj₁_isCMor (X Y : CObj S) : IsCMor (T.parObj X Y) X (T.proj₁ X Y) :=
  ⟨T.proj₁_presDelta X Y, T.proj₁_presEps X Y⟩

/-- **P1**: the second projection is a comonoid morphism. -/
theorem proj₂_isCMor (X Y : CObj S) : IsCMor (T.parObj X Y) Y (T.proj₂ X Y) :=
  ⟨T.proj₂_presDelta X Y, T.proj₂_presEps X Y⟩

/-- **Fox's theorem, the `C_ε` half** (agent K): for arrows `f : Γ → A` and `g : Γ → B`
that preserve ε, the pairing preserves ε, and its projections are `f` and `g`. Each projection
law uses only (M2) for the other component (`proj₁_pair`, `proj₂_pair`); no δ-preservation is
asked. -/
theorem fox_eps (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresEps Γ X f) (hg : PresEps Γ Y g) :
    PresEps Γ (T.parObj X Y) (T.pair Γ f g) ∧ S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f ∧
      S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g :=
  ⟨T.pair_presEps Γ f g hf hg, T.proj₁_pair Γ f g hg, T.proj₂_pair Γ f g hf⟩

/-- **Fox's theorem, the `C_δ` half** (agent K): two arrows `Γ → A ⅋ B` that preserve δ
and have the same projections are equal (`pair_proj`). Only (M1) is used; no ε-preservation of
the arrows is asked. -/
theorem fox_delta (Γ : CObj S) {h h' : S.Hom [S.dual Γ.carrier, T.par X.carrier Y.carrier]}
    (hh : PresDelta Γ (T.parObj X Y) h) (hh' : PresDelta Γ (T.parObj X Y) h')
    (e₁ : S.ucomp (T.proj₁ X Y) h = S.ucomp (T.proj₁ X Y) h')
    (e₂ : S.ucomp (T.proj₂ X Y) h = S.ucomp (T.proj₂ X Y) h') : h = h' := by
  rw [← T.pair_proj Γ h hh, ← T.pair_proj Γ h' hh', e₁, e₂]

/-- **A terminal object of `C`**, relative to a class `O` of objects: an object of the class into
which every object of the class has exactly one comonoid morphism, that is, a terminal object of
the full subcategory of `C` on `O`. -/
def IsTerminalIn (O : CObj S → Prop) (T₀ : CObj S) : Prop :=
  O T₀ ∧ ∀ Z : CObj S, O Z → ∃ f, IsCMor Z T₀ f ∧ ∀ f', IsCMor Z T₀ f' → f' = f

/-- **Theorem T, abstractly** (agent K): if the two projections of `T ⅋ T` differ for every
object `T` of a class `O` closed under `⅋`, then the full subcategory of `C` on `O` has no
terminal object. By P0 and P1, `π₁` and `π₂` are two arrows `T ⅋ T → T` of `C`. With `O` all
objects, and `hne` for every object of `C`: `C` has no terminal object. -/
theorem no_terminal (O : CObj S → Prop) (hO : ∀ X Y, O X → O Y → O (T.parObj X Y))
    (hne : ∀ X : CObj S, O X → T.proj₁ X X ≠ T.proj₂ X X) : ¬ ∃ T₀, IsTerminalIn O T₀ := by
  rintro ⟨T₀, hT₀, h⟩
  obtain ⟨f, -, hf⟩ := h (T.parObj T₀ T₀) (hO T₀ T₀ hT₀ hT₀)
  exact hne T₀ hT₀ ((hf _ (T.proj₁_isCMor T₀ T₀)).trans (hf _ (T.proj₂_isCMor T₀ T₀)).symm)

/-- **P2**: the pairing of two comonoid morphisms is one. -/
theorem pair_isCMor (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : IsCMor Γ X f) (hg : IsCMor Γ Y g) :
    IsCMor Γ (T.parObj X Y) (T.pair Γ f g) :=
  ⟨T.pair_presDelta Γ f g hf.1 hg.1, T.pair_presEps Γ f g hf.2 hg.2⟩

/-- **Theorem F, Fox's theorem in `C`** (agent K): `A ⅋ B`, with the projections
`π₁ = ε_B ∘_B ∂` and `π₂ = ε_A ∘_A ∂`, is a product of `A` and `B` in the category of commutative
`⅋`-comonoids and comonoid morphisms. The pairing is `⟨f, g⟩` (`pair_eq_parArrow`: it is
`(f ⅋ g) ∘ δ_Γ`), and it is the only comonoid morphism with these projections. -/
theorem fox (X Y : CObj S) :
    IsCMor (T.parObj X Y) X (T.proj₁ X Y) ∧ IsCMor (T.parObj X Y) Y (T.proj₂ X Y) ∧
      ∀ (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
        (g : S.Hom [S.dual Γ.carrier, Y.carrier]), IsCMor Γ X f → IsCMor Γ Y g →
          IsCMor Γ (T.parObj X Y) (T.pair Γ f g) ∧ S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f ∧
            S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g ∧
            ∀ h, IsCMor Γ (T.parObj X Y) h → S.ucomp (T.proj₁ X Y) h = f →
              S.ucomp (T.proj₂ X Y) h = g → h = T.pair Γ f g := by
  refine ⟨T.proj₁_isCMor X Y, T.proj₂_isCMor X Y, fun Γ f g hf hg => ⟨T.pair_isCMor Γ f g hf hg,
    T.proj₁_pair Γ f g hg.2, T.proj₂_pair Γ f g hf.2, fun h hh e₁ e₂ => ?_⟩⟩
  rw [← T.pair_proj Γ h hh.1, e₁, e₂]

/-! ### `⅋` on arrows (agent K) -/

/-- **`f ⅋ g`**: the arrow `A ⅋ B → C ⅋ D` with `∂_{C,D} ∘ (f ⅋ g) = g ∘_B (f ∘_A ∂_{A,B})`. -/
noncomputable def parArrow {A B C D : α} (f : S.Hom [S.dual A, C]) (g : S.Hom [S.dual B, D]) :
    S.Hom [S.dual (T.par A B), T.par C D] :=
  T.pack [S.dual (T.par A B)]
    (cut⟦B; [S.dual (T.par A B)]; [C]; [D]⟧ g (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)))

theorem unpack_parArrow {A B C D : α} (f : S.Hom [S.dual A, C]) (g : S.Hom [S.dual B, D]) :
    cut⟦T.par C D; [S.dual (T.par A B)]; []; [C, D]⟧ (T.cot C D) (T.parArrow f g) =
      cut⟦B; [S.dual (T.par A B)]; [C]; [D]⟧ g
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)) :=
  T.unpack_pack _ _

/-- **`⅋` preserves identities**: `1 ⅋ 1 = 1`. -/
theorem parArrow_idt (A B : α) : T.parArrow (S.idt A) (S.idt B) = S.idt (T.par A B) := by
  refine T.inj A B [S.dual (T.par A B)] _ _ ?_
  rw [unpack_parArrow, S.comp_idt, S.idt_comp₁₃, S.idt_comp₁₃, S.act_act]
  exact S.act_eq_self _ rfl _

/-- **`⅋` is functorial**: `(f' ⅋ g') ∘ (f ⅋ g) = (f' ∘ f) ⅋ (g' ∘ g)`, by (2.4) and (2.6). -/
theorem parArrow_ucomp {A B C D C' D' : α} (f : S.Hom [S.dual A, C]) (g : S.Hom [S.dual B, D])
    (f' : S.Hom [S.dual C, C']) (g' : S.Hom [S.dual D, D']) :
    S.ucomp (T.parArrow f' g') (T.parArrow f g) = T.parArrow (S.ucomp f' f) (S.ucomp g' g) := by
  refine T.inj C' D' [S.dual (T.par A B)] _ _ ?_
  rw [unpack_parArrow]
  unfold StarPoly.ucomp
  have e₁ : cut⟦T.par C' D'; [S.dual (T.par A B)]; []; [C', D']⟧ (T.cot C' D')
      (cut⟦T.par C D; [S.dual (T.par A B)]; []; [T.par C' D']⟧ (T.parArrow f' g')
        (T.parArrow f g)) =
      cut⟦T.par C D; [S.dual (T.par A B)]; []; [C', D']⟧
        (cut⟦T.par C' D'; [S.dual (T.par C D)]; []; [C', D']⟧ (T.cot C' D') (T.parArrow f' g'))
        (T.parArrow f g) := by
    law' S.laws.assoc_after (T.par C D) (T.par C' D') (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := [])
      (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [C', D']) (T.parArrow f g)
      (T.parArrow f' g') (T.cot C' D')
  have e₂ : cut⟦T.par C D; [S.dual (T.par A B)]; []; [C', D']⟧
      (cut⟦D; [S.dual (T.par C D)]; [C']; [D']⟧ g'
        (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D))) (T.parArrow f g) =
      cut⟦D; [S.dual (T.par A B)]; [C']; [D']⟧ g'
        (cut⟦C; [S.dual (T.par A B)]; [D]; [C']⟧ f'
          (cut⟦T.par C D; [S.dual (T.par A B)]; []; [C, D]⟧ (T.cot C D) (T.parArrow f g))) := by
    have k₁ : cut⟦T.par C D; [S.dual (T.par A B)]; []; [C', D']⟧
        (cut⟦D; [S.dual (T.par C D)]; [C']; [D']⟧ g'
          (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D))) (T.parArrow f g) =
        cut⟦D; [S.dual (T.par A B)]; [C']; [D']⟧ g'
          (cut⟦T.par C D; [S.dual (T.par A B)]; []; [D, C']⟧
            (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D)) (T.parArrow f g)) := by
      law S.laws.assoc_after (T.par C D) D (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := []) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [C']) (Ω₁ := []) (Ω₂ := [D']) (T.parArrow f g)
        (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D)) g'
    have k₂ : cut⟦T.par C D; [S.dual (T.par A B)]; []; [D, C']⟧
        (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D)) (T.parArrow f g) =
        cut⟦C; [S.dual (T.par A B)]; [D]; [C']⟧ f'
          (cut⟦T.par C D; [S.dual (T.par A B)]; []; [C, D]⟧ (T.cot C D) (T.parArrow f g)) := by
      law S.laws.assoc_after (T.par C D) C (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := []) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [D]) (Ω₁ := []) (Ω₂ := [C']) (T.parArrow f g) (T.cot C D) f'
    rw [k₁, k₂]
  have e₃ : cut⟦C; [S.dual (T.par A B)]; [D]; [C']⟧ f'
      (cut⟦B; [S.dual (T.par A B)]; [C]; [D]⟧ g
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B))) =
      S.act (ListIso.parallelInAB [S.dual (T.par A B)] [] [] [] [D] [] [C'])
        (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
          (cut⟦C; [S.dual (T.par A B), B]; []; [C']⟧ f'
            (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)))) := by
    law S.laws.parallel_in_ab B C (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
      (Ψ₂ := [D]) (Ω₁ := []) (Ω₂ := [C'])
      (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)) g f'
  have e₄ : cut⟦C; [S.dual (T.par A B), B]; []; [C']⟧ f'
      (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)) =
      cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f) (T.cot A B) := by
    law' S.laws.assoc_after A C (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := [B]) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [C']) (T.cot A B) f f'
  have e₅ : cut⟦D; [S.dual (T.par A B)]; [C']; [D']⟧ g'
      (S.act (ListIso.parallelInAB [S.dual (T.par A B)] [] [] [] [D] [] [C'])
        (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
          (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
            (T.cot A B)))) =
      cut⟦D; [S.dual (T.par A B), C']; []; [D']⟧ g'
        (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
          (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
            (T.cot A B))) :=
    (S.comp_act D [S.dual (T.par A B), C'] [] [S.dual (T.par A B)] [C'] [D']
      (ListIso.parallelInAB [S.dual (T.par A B)] [] [] [] [D] [] [C']) rfl (ListIso.refl _) rfl
      _ _).trans (S.laws.act_refl _)
  have e₆ : cut⟦D; [S.dual (T.par A B), C']; []; [D']⟧ g'
      (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
          (T.cot A B))) =
      cut⟦B; [S.dual (T.par A B)]; [C']; [D']⟧ (cut⟦D; [S.dual B]; []; [D']⟧ g' g)
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
          (T.cot A B)) := by
    law' S.laws.assoc_after B D (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := [C']) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [D'])
      (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f) (T.cot A B))
      g g'
  rw [e₁, unpack_parArrow, e₂, unpack_parArrow, e₃, e₄, e₅, e₆]

/-- **The pairing is `(f ⅋ g) ∘ δ_Γ`** (agent K), with `δ_Γ` packed into `Γ ⅋ Γ`. -/
theorem pair_eq_parArrow (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) :
    T.pair Γ f g = S.ucomp (T.parArrow f g) (T.pack [S.dual Γ.carrier] Γ.δ) := by
  refine T.inj A B [S.dual Γ.carrier] _ _ ?_
  rw [unpack_pair]
  unfold StarPoly.ucomp pairRaw
  have e₁ : cut⟦T.par A B; [S.dual Γ.carrier]; []; [A, B]⟧ (T.cot A B)
      (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [T.par A B]⟧ (T.parArrow f g)
        (T.pack [S.dual Γ.carrier] Γ.δ)) =
      cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [A, B]⟧
        (cut⟦T.par A B; [S.dual (T.par Γ.carrier Γ.carrier)]; []; [A, B]⟧ (T.cot A B)
          (T.parArrow f g)) (T.pack [S.dual Γ.carrier] Γ.δ) := by
    law' S.laws.assoc_after (T.par Γ.carrier Γ.carrier) (T.par A B) (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [A, B])
      (T.pack [S.dual Γ.carrier] Γ.δ) (T.parArrow f g) (T.cot A B)
  have e₂ : cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [A, B]⟧
      (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [A]; [B]⟧ g
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
          (T.cot Γ.carrier Γ.carrier))) (T.pack [S.dual Γ.carrier] Γ.δ) =
      cut⟦Γ.carrier; [S.dual Γ.carrier]; [A]; [B]⟧ g
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [A]⟧ f
          (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, Γ.carrier]⟧
            (T.cot Γ.carrier Γ.carrier) (T.pack [S.dual Γ.carrier] Γ.δ))) := by
    have k₁ : cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [A, B]⟧
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [A]; [B]⟧ g
          (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
            (T.cot Γ.carrier Γ.carrier))) (T.pack [S.dual Γ.carrier] Γ.δ) =
        cut⟦Γ.carrier; [S.dual Γ.carrier]; [A]; [B]⟧ g
          (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, A]⟧
            (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
              (T.cot Γ.carrier Γ.carrier)) (T.pack [S.dual Γ.carrier] Γ.δ)) := by
      law S.laws.assoc_after (T.par Γ.carrier Γ.carrier) Γ.carrier (Δ₁ := [S.dual Γ.carrier])
        (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [A]) (Ω₁ := []) (Ω₂ := [B])
        (T.pack [S.dual Γ.carrier] Γ.δ)
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
          (T.cot Γ.carrier Γ.carrier)) g
    have k₂ : cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, A]⟧
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
          (T.cot Γ.carrier Γ.carrier)) (T.pack [S.dual Γ.carrier] Γ.δ) =
        cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [A]⟧ f
          (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, Γ.carrier]⟧
            (T.cot Γ.carrier Γ.carrier) (T.pack [S.dual Γ.carrier] Γ.δ)) := by
      law S.laws.assoc_after (T.par Γ.carrier Γ.carrier) Γ.carrier (Δ₁ := [S.dual Γ.carrier])
        (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [Γ.carrier]) (Ω₁ := []) (Ω₂ := [A])
        (T.pack [S.dual Γ.carrier] Γ.δ) (T.cot Γ.carrier Γ.carrier) f
    rw [k₁, k₂]
  rw [e₁, unpack_parArrow, e₂, T.unpack_pack]

end Cotensor

end TranscendentalSyntax.MLL.LocalisedStellar
