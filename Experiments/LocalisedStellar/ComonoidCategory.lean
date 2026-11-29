import Experiments.LocalisedStellar.StarPolycategoryLaws

/-!
# The localised stellar model: commutative ⅋-comonoids in an abstract `∗`-polycategory

For any right-sided `∗`-polycategory with units in the sense of the records
`RightStarPolycategoryUnits` of `LocalisedStellar.StarPolycategoryLaws` (Shulman's Definition 7.2
for right-sided sequents), bundled with its data as `StarPoly`: its unary arrows as a category; the
category `C` of commutative `⅋`-comonoids and comonoid morphisms, agent K's; and the medial law of a
commutative `⅋`-comonoid. Fox's theorem and Theorem T, which take a cotensor, are in
`LocalisedStellar.FoxTheorem`. "With units" means with the identities `1^r_A` of Shulman's
definition: nothing here is a unit of `⅋` or of `⊗`.

The module is model-free. It imports only `LocalisedStellar.StarPolycategoryLaws`, and nothing in it
is about stellar resolution or the localised stellar model ((V0) in #58, C3).
`LocalisedStellar.ArrowStarPolycategory` proves the records for the model's admissible arrows, up to
the equality of the `∗`-polycategory and under `hMGU` (`admissibleArrows_rightStarUnits`); reading
this module there, with R00's objects of `C`, is in `LocalisedStellar.AdmissibleCotensor` and
`LocalisedStellar.ReusableComonoids` (E6). Being model-independent does not put the module in the
main library (review 33): like
`LocalisedStellar.StarPolycategoryLaws`, it is in the experiments (role X).

**Conventions.** An arrow from `A` to the list `Δ` is an element of `S.Hom (S.dual A :: Δ)`:
Shulman's `P(A; Δ)`, read as `P(; A•, Δ)`. `S.comp A g f` is Shulman's `g ∘^r_A f`: with `g`'s input
`A•` its first entry (`Ψ₁ = []`), it composes `g` into the output `A` of `f` that has `Δ₁` before it
and `Δ₂` after it, and `g`'s outputs come last (Shulman's order `Δ₁, Δ₂, Ψ₁, Ψ₂`). Below, `g ∘ᵢ f`
composes `g` into the `i`-th output of `f`. The statements are about short concrete lists, so the
records' casts `ListIso.ofEq` are definitional (`StarPoly.act_ofEq`), and the permutation identities
are checked by `rfl` on positions (`StarPoly.act_eq_self`).

**The bundle** (`StarPoly α`): objects `α : Type` with the involution `dual`; the hom-sets
`Hom : List α → Type`, Shulman's `P(; Δ)`; the action `act` of the isomorphisms of lists; the
composition `comp`; the identities `ident A ∈ P(; A, A•)`; and
`laws : RightStarPolycategoryUnits dual Hom act comp ident`.

**Unary arrows.** `StarPoly.idt A ∈ P(A; A)` is Shulman's `1^r_A` with its two entries exchanged,
and `StarPoly.ucomp g f` is the composite `g ∘ f` of `f : A → B` and `g : B → C`. They form a
category (`idt_ucomp`, `ucomp_idt`, `ucomp_assoc`), with the unit laws at other entries
(`idt_comp₁`, `idt_comp₂`, `idt_comp₁₃`, `idt_comp₁₄`, `comp_idt`). The permutation lemmas say how
the action meets composition: `act_eq_self`, `act_congr`, `act_ofEq`, `act_act`, `eq_act_of_eq_act`,
`act_inj`, and the two halves of (2.7), `comp_act` and `act_comp`.

**The category `C`** (agent K). Its objects (`CObj S`) are the commutative `⅋`-comonoids
`(A, δ, ε)`, with `δ ∈ P(A; A, A)` and `ε ∈ P(A; )` satisfying `IsComonoid S A δ ε`:
- the counit laws `ε ∘₁ δ = 1 = ε ∘₂ δ` (`counit_left`, `counit_right`);
- coassociativity (`coassoc`): `δ ∘₁ δ`, its untouched output moved last, is `δ ∘₂ δ`, read on the
  three outputs in order;
- cocommutativity (`cocomm`): `δ` with its two outputs exchanged is `δ`.

Its arrows `X → Y` are the unary arrows `f` with (M1) `δ_Y ∘ f = f ∘₂ (f ∘₁ δ_X)` (`PresDelta`) and
(M2) `ε_Y ∘ f = ε_X` (`PresEps`); `IsCMor` asks both. The identities have both (`presDelta_idt`,
`presEps_idt`), and each condition is closed under the unary composite (`PresDelta.ucomp`,
`PresEps.ucomp`). So, with `idt` and `ucomp`, the comonoid morphisms form a category, and so do the
arrows with (M1) only and those with (M2) only, `C_δ` and `C_ε`. What the names mean here,
exactly:
- `C` is given here by the definitions and the closure lemmas above, not as a Lean object.
  `LocalisedStellar.ComonoidCategoryData` bundles it, once, as a `CategoryData` of
  `LocalisedStellar.CarrableTransfer` (`comonoidCategory`), with these lemmas as its laws; `C_δ` and
  `C_ε` are not bundled.
- A `⅋`-comonoid is a comonoid in the polycategorical sense: its comultiplication is one arrow with
  two outputs, `δ ∈ P(A; A, A)`, not an arrow into an object `A ⅋ A`. No cotensor is needed to state
  it, and there is no tensor of arrows: (M1)'s `(f ⅋ f) ∘ δ_X` is `f` composed into each output.
- The laws are Lean's equality in `S.Hom`. Where the hom-sets are classes, as for the admissible
  arrows up to the equality of the `∗`-polycategory, they are equalities of classes.

**The medial law** (`medial`). For a commutative `⅋`-comonoid `(γ, δ, ε)`, the four-fold
comultiplication `(δ ⅋ δ) ∘ δ`, which is `δ` composed into both outputs of `δ`, is fixed by the
exchange of its middle two outputs: `((a, b), (c, d)) = ((a, c), (b, d))`. By coassociativity it is
`(a, ((b, c), d))`, and cocommutativity exchanges `b` and `c`. `four δ a b c d` composes four unary
arrows into the four outputs (`four_eq`), and exchanging the middle two arrows exchanges the middle
two outputs (`four_swap`). Fox's pairing preserves `δ` by it (`Cotensor.pair_presDelta`, in
`LocalisedStellar.FoxTheorem`).

**Hypotheses.** Every declaration but `StarPoly` takes a `StarPoly α`, with `α : Type`: explicitly
(`S`) in the namespace `StarPoly` and in `IsComonoid` and `CObj`, implicitly elsewhere; and the
objects, arrows and lists that its statement names. Beyond these, the theorems assume exactly:
- `medial` and `four_swap`: `lγ : IsComonoid S γ dγ eγ`; `four_eq` takes no hypothesis, for any
  `dγ`;
- `PresEps.ucomp`: `hf : PresEps X Y f` and `hg : PresEps Y Z g`; `PresDelta.ucomp`:
  `hf : PresDelta X Y f` and `hg : PresDelta Y Z g`;
- `act_eq_self`: `h : σ.pos = Γ.zipIdx`; `act_congr`: `h : σ.pos = τ.pos`; `act_ofEq`: `h : Γ = Γ'`;
- `eq_act_of_eq_act`: `hτ : (σ.trans τ).pos = Γ.zipIdx` and `h : a = S.act σ b`; `act_inj`: the same
  `hτ`, and `h : S.act σ a = S.act σ b`;
- `comp_act`: `hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length)` (`σ` keeps the cut entry) and `hτ`,
  that `τ` has the positions of the permutation `ListIso.cutSum` that (2.7) induces; `act_comp`:
  `hρ : ρ.pos[0]? = some (S.dual A, 0)`, the same condition `hσ` for the identity permutation of the
  second operand, and `hτ`;
- `presDelta_idt`, `presEps_idt`, `act_act`, `ucomp_assoc` and the unit laws: nothing more.

**Source contract.** Shulman's Definition 7.2 (arXiv 1806.06082, §7) for `X = {0} × N`, the
right-sided case, as `LocalisedStellar.StarPolycategoryLaws` transcribes it in
`RightStarPolycategoryUnits`. Its unit laws are fields in a stronger form, at every position of the
cut entry; that module records, by hand, that they follow from Shulman's literal ones by (2.7) and
functoriality. Of the laws, the proofs here use `act_refl`, `act_trans`, (2.4) as `assoc_after`,
(2.6) in both orders (`parallel_in_ab`, `parallel_in_ba`), (2.7) (`equivariance`), and the unit laws
`unit_left` and `unit_right`; not `dual_dual`, `composites`, `assoc_before` or (2.5). Commutative
comonoids and comonoid morphisms are the classical notions; their reading with a two-output
comultiplication `δ ∈ P(A; A, A)`, with (M1) and (M2) in that form, is agent K's transcription to
right-sided `∗`-polycategories, from #58's research. No model, and no `hMGU`.

**What is not claimed.**
- Nothing about stellar resolution, its execution, the localised stellar model or R00. R00's
  `StarPoly` and its cotensor are in `LocalisedStellar.AdmissibleCotensor`, and its objects of `C`
  in `LocalisedStellar.ReusableComonoids` (E6); that R00's `C` has objects is recorded in
  issuecomment-7228641003.
- No category record for `C`, `C_δ` or `C_ε` in this module (`C`'s is `comonoidCategory`, in
  `LocalisedStellar.ComonoidCategoryData`), and nothing about which objects carry a commutative
  `⅋`-comonoid or how many they carry: in R00 that is D4, in later PRs of the package (E3, E4).
- Nothing of Shulman's beyond Definition 7.2 for right-sided sequents: no other sides, no two-sided
  hom-sets, no tensor or cotensor, no units of either.
- The types are in `Type`, not in an arbitrary universe, as on the research branch.

**The public surface.** Every declaration is public, as the promotion's rename map files it: these
32 declarations, `StarPoly` (with its fields `dual`, `Hom`, `act`, `comp`, `ident` and `laws`) and
the 18 in its namespace named above, `IsComonoid` (with `counit_left`, `counit_right`, `coassoc` and
`cocomm`), `CObj` (with `carrier`, `δ`, `ε` and `laws`), `PresDelta`, `PresEps`, `IsCMor`,
`presDelta_idt`, `presEps_idt`, `PresDelta.ucomp`, `PresEps.ucomp`, `medial`, `four`, `four_eq` and
`four_swap`. The headlines are the definitions of `C`, its closure lemmas and the medial law. The
only private items are the proofs' local syntax: the tactics `law` and `law'` (a law instance with
the records' casts removed, and its reverse), the notation `cut⟦A; Δ₁; Δ₂; Ψ⟧` for `S.comp A` with
its lists, and the medial section's abbreviations `𝐆`, `𝚫₃` and `𝚫₄`.

**Axioms** (`#print axioms`), the same as on the research branch for all 32: `propext` and
`Quot.sound`.

**Records** (#58).
- issuecomment-7224838632 records agent K's results by hand: the category `C` of commutative
  `⅋`-comonoids with (M1) and (M2); Fox's theorem in `C`, with one law for each half (transcribed
  step by step, and computed on 150 cases); and Theorem T.
- issuecomment-7228052142 is agent L2's Lean proof [Lean research, branch `research/c3-r00-products`
  at fbd0dd4]: `IsComonoid`, and `PresDelta` and `PresEps` as (M1) and (M2); Fox's theorem in `C`
  and Theorem T, abstractly.
- The promotion: review 32 (issuecomment-7235747978) decided it; agent PP's package
  (issuecomment-7236523004, PR E5, with its contract in §5), review 33 (issuecomment-7236752909,
  decision 2: model-free modules in the experiments), PP's addendum (issuecomment-7237456343) and
  PP's gate tools (issuecomment-7238176614) set its names, contract and checks.

**Changes from the research proofs.** Lines 1–530 of the probe `Probe/R00Fox.lean` of branch
`research/c3-r00-products` at 408998d (blob e133763, last changed in fe6d27e): its 32 declarations,
with statements and proofs unchanged but for the namespace, the model's
`TranscendentalSyntax.MLL.LocalisedStellar` for the probe's `…LocalisedStellar.ProbeR00`. Two kinds
of docstring change: `StarPoly`'s called the records "main's", and they are those of
`LocalisedStellar.StarPolycategoryLaws`, a module of the experiments; and the citations of agent K's
report by section are shortened to the agent, whose #58 record is above. The module header is new.
The probe's header also called the records main's, and cited `Probe/R00FoxModel.lean`, its instance
in R00, which is `LocalisedStellar.AdmissibleCotensor` (E6). The local syntax stays local;
`LocalisedStellar.FoxTheorem`, which needs it too, has its own copy of `law`, `law'` and `cut⟦…⟧`.

**Imports.** The module imports only `LocalisedStellar.StarPolycategoryLaws`, as the probe did. It
owns `ListIso` with its permutations, the records `RightStarPolycategoryUnits` with their laws, and
the lemmas on positions that `comp_idt` uses (`zipIdx_map_index`, `ListIso.zipIdx_map_renameBy`). No
declaration of the three libraries has the statement of one here (by type hash).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-- **A right-sided `∗`-polycategory with units**, bundled: the records
`RightStarPolycategoryUnits` of `LocalisedStellar.StarPolycategoryLaws`, with their data. -/
structure StarPoly (α : Type) where
  /-- The involution on objects. -/
  dual : α → α
  /-- Shulman's hom-sets `P(; Δ)`. -/
  Hom : List α → Type
  /-- The action of the permutations of entries. -/
  act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ'
  /-- Shulman's composition `∘^r_A`. -/
  comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)
  /-- The identities `1^r_A ∈ P(; A, A•)`. -/
  ident : ∀ A, Hom [A, dual A]
  /-- Shulman's laws, as `LocalisedStellar.StarPolycategoryLaws` transcribes them. -/
  laws : RightStarPolycategoryUnits dual Hom act comp ident

namespace StarPoly

variable {α : Type} (S : StarPoly α)

/-! ## Casts, permutations, identities -/

/-- **A permutation that fixes every position acts trivially.** -/
theorem act_eq_self {Γ : List α} (σ : ListIso Γ Γ) (h : σ.pos = Γ.zipIdx) (x : S.Hom Γ) :
    S.act σ x = x := by
  rw [show σ = ListIso.refl Γ from ListIso.ext h, S.laws.act_refl]

/-- **Two permutations with the same positions act alike.** -/
theorem act_congr {Γ Γ' : List α} (σ τ : ListIso Γ Γ') (h : σ.pos = τ.pos) (x : S.Hom Γ) :
    S.act σ x = S.act τ x := by
  rw [show σ = τ from ListIso.ext h]

/-- **The records' casts**: reading over an equal list is transport. On concrete lists equal by
definition, `h ▸ x` is `x` by definition. -/
theorem act_ofEq {Γ Γ' : List α} (h : Γ = Γ') (x : S.Hom Γ) :
    S.act (ListIso.ofEq h) x = h ▸ x := by
  subst h
  exact S.act_eq_self _ rfl x

end StarPoly

/-- **A law instance with the records' casts removed**: the casts are definitional on concrete
lists (`StarPoly.act_ofEq`). -/
local macro "law " t:term : tactic => `(tactic| (have h := $t; simp only [StarPoly.act_ofEq] at h; exact h))

/-- **The reverse of a law instance.** -/
local macro "law' " t:term : tactic => `(tactic| (have h := $t; simp only [StarPoly.act_ofEq] at h; exact h.symm))

/-- **`g` composed into the output `A` of `f`**, with `Δ₁` before it and `Δ₂` after it in `f`, and
`g`'s outputs `Ψ`: Shulman's `g ∘^r_A f` with `g`'s input first. -/
local notation:max "cut⟦" A "; " D₁ "; " D₂ "; " Ψ "⟧" =>
  StarPoly.comp _ A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := D₁) (Δ₂ := D₂)

namespace StarPoly

variable {α : Type} (S : StarPoly α)

/-- **Two actions are one.** -/
theorem act_act {Γ Γ' Γ'' : List α} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'') (x : S.Hom Γ) :
    S.act τ (S.act σ x) = S.act (σ.trans τ) x :=
  (S.laws.act_trans σ τ x).symm

/-- **The identity `1_A ∈ P(A; A)`**: Shulman's `1^r_A ∈ P(; A, A•)` with its entries exchanged. -/
def idt (A : α) : S.Hom [S.dual A, A] :=
  S.act (ListIso.swap [] [A] [S.dual A] []) (S.ident A)

/-- **The unary composite** `g ∘ f : A → C` of `f : A → B` and `g : B → C`. -/
def ucomp {A B C : α} (g : S.Hom [S.dual B, C]) (f : S.Hom [S.dual A, B]) : S.Hom [S.dual A, C] :=
  S.comp B (Ψ₁ := []) (Ψ₂ := [C]) (Δ₁ := [S.dual A]) (Δ₂ := []) g f

/-- **Left unit**, `1_B ∘ f = f`, for `f` with an output `B` last, after one other entry. -/
theorem idt_comp₁ {X B : α} (f : S.Hom [X, B]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X]) (Δ₂ := []) (S.idt B) f = f := by
  have e := S.laws.equivariance B (Δ₁ := [X]) (Δ₂ := []) (Δ₁' := [X]) (Δ₂' := [])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_eq_self _ rfl f

/-- **Left unit**, at the last of three entries. -/
theorem idt_comp₂ {X Y B : α} (f : S.Hom [X, Y, B]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X, Y]) (Δ₂ := []) (S.idt B) f = f := by
  have e := S.laws.equivariance B (Δ₁ := [X, Y]) (Δ₂ := []) (Δ₁' := [X, Y]) (Δ₂' := [])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_eq_self _ rfl f

/-- **Left unit**, at the middle of three entries: the output moves last. -/
theorem idt_comp₁₃ {X Y B : α} (f : S.Hom [X, B, Y]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X]) (Δ₂ := [Y]) (S.idt B) f =
      S.act (ListIso.swap [X] [B] [Y] []) f := by
  have e := S.laws.equivariance B (Δ₁ := [X]) (Δ₂ := [Y]) (Δ₁' := [X]) (Δ₂' := [Y])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_congr _ _ rfl f

/-- **Left unit**, at the second of four entries. -/
theorem idt_comp₁₄ {X Y Z B : α} (f : S.Hom [X, B, Y, Z]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X]) (Δ₂ := [Y, Z]) (S.idt B) f =
      S.act (ListIso.swap [X] [B] [Y, Z] []) f := by
  have e := S.laws.equivariance B (Δ₁ := [X]) (Δ₂ := [Y, Z]) (Δ₁' := [X]) (Δ₂' := [Y, Z])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_congr _ _ rfl f

/-- **Right unit**, `f ∘ 1_A = f`, for `f` with input `A•` and any outputs. -/
theorem comp_idt {A : α} {Ψ : List α} (f : S.Hom (S.dual A :: Ψ)) :
    S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := [S.dual A]) (Δ₂ := []) f (S.idt A) = f := by
  have e := S.laws.equivariance A (Δ₁ := []) (Δ₂ := [S.dual A]) (Δ₁' := [S.dual A]) (Δ₂' := [])
    (Ψ₁ := []) (Ψ₂ := Ψ) (Ψ₁' := []) (Ψ₂' := Ψ)
    (ListIso.swap [] [A] [S.dual A] []) (ListIso.refl _) rfl rfl (S.ident A) f
  rw [S.laws.act_refl, S.laws.unit_right, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  refine S.act_eq_self _ ?_ f
  simp only [ListIso.trans, ListIso.cutSum, ListIso.unitRight, ListIso.cast, ListIso.swap,
    ListIso.refl, ListIso.skipIdx, List.zipIdx_cons]
  simp
  rw [zipIdx_map_index Ψ 1 1 (fun n => 1 + (n - 1)) (fun j _ => by omega)]
  have := ListIso.zipIdx_map_renameBy Ψ [(S.dual A, 0)] (Ψ.zipIdx 1) [] (List.zipIdx_map_fst 1 Ψ)
  exact ⟨rfl, by simpa using this⟩

theorem idt_ucomp {A B : α} (f : S.Hom [S.dual A, B]) : S.ucomp (S.idt B) f = f :=
  S.idt_comp₁ f

theorem ucomp_idt {A B : α} (f : S.Hom [S.dual A, B]) : S.ucomp f (S.idt A) = f :=
  S.comp_idt f

/-- **Associativity of the unary composite**, by (2.4). -/
theorem ucomp_assoc {A B C D : α} (h : S.Hom [S.dual C, D]) (g : S.Hom [S.dual B, C])
    (f : S.Hom [S.dual A, B]) : S.ucomp h (S.ucomp g f) = S.ucomp (S.ucomp h g) f := by
  unfold ucomp
  law' S.laws.assoc_after B C (Δ₁ := [S.dual A]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
    (Ω₁ := []) (Ω₂ := [D]) f g h

end StarPoly

/-! ## Commutative ⅋-comonoids and their morphisms -/

section Comonoids

variable {α : Type} (S : StarPoly α)

/-- **A commutative `⅋`-comonoid** on `A` (agent K): `δ ∈ P(A; A, A)` and `ε ∈ P(A; )` with
- the counit laws `ε ∘₁ δ = 1 = ε ∘₂ δ`;
- coassociativity: `δ ∘₁ δ`, its untouched output moved last, is `δ ∘₂ δ`; that is,
  `(δ ⅋ 1) ∘ δ = (1 ⅋ δ) ∘ δ`, read on the three outputs in order;
- cocommutativity: `δ` with its two outputs exchanged is `δ`. -/
structure IsComonoid (A : α) (δ : S.Hom [S.dual A, A, A]) (ε : S.Hom [S.dual A]) : Prop where
  counit_left : S.comp A (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual A]) (Δ₂ := [A]) ε δ = S.idt A
  counit_right : S.comp A (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual A, A]) (Δ₂ := []) ε δ = S.idt A
  coassoc : S.act (ListIso.swap [S.dual A] [A] [A, A] [])
      (S.comp A (Ψ₁ := []) (Ψ₂ := [A, A]) (Δ₁ := [S.dual A]) (Δ₂ := [A]) δ δ) =
    S.comp A (Ψ₁ := []) (Ψ₂ := [A, A]) (Δ₁ := [S.dual A, A]) (Δ₂ := []) δ δ
  cocomm : S.act (ListIso.swap [S.dual A] [A] [A] []) δ = δ

/-- **An object of `C`**: a commutative `⅋`-comonoid. -/
structure CObj where
  /-- The underlying object. -/
  carrier : α
  /-- The comultiplication. -/
  δ : S.Hom [S.dual carrier, carrier, carrier]
  /-- The counit. -/
  ε : S.Hom [S.dual carrier]
  /-- The laws. -/
  laws : IsComonoid S carrier δ ε

variable {S}

/-- **(M1), δ-preservation**: `δ_Y ∘ f = f ∘₂ (f ∘₁ δ_X)`, both composites along one object. -/
def PresDelta (X Y : CObj S) (f : S.Hom [S.dual X.carrier, Y.carrier]) : Prop :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier, Y.carrier]) (Δ₁ := [S.dual X.carrier]) (Δ₂ := [])
      Y.δ f =
    S.comp X.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier]) (Δ₁ := [S.dual X.carrier]) (Δ₂ := [Y.carrier])
      f (S.comp X.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier]) (Δ₁ := [S.dual X.carrier])
        (Δ₂ := [X.carrier]) f X.δ)

/-- **(M2), ε-preservation**: `ε_Y ∘ f = ε_X`. -/
def PresEps (X Y : CObj S) (f : S.Hom [S.dual X.carrier, Y.carrier]) : Prop :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) Y.ε f = X.ε

/-- **A comonoid morphism**: (M1) and (M2). The arrows of `C`. -/
def IsCMor (X Y : CObj S) (f : S.Hom [S.dual X.carrier, Y.carrier]) : Prop :=
  PresDelta X Y f ∧ PresEps X Y f

/-- **The identity preserves ε.** -/
theorem presEps_idt (X : CObj S) : PresEps X X (S.idt X.carrier) :=
  S.comp_idt X.ε

/-- **The identity preserves δ.** -/
theorem presDelta_idt (X : CObj S) : PresDelta X X (S.idt X.carrier) := by
  unfold PresDelta
  rw [S.comp_idt, S.idt_comp₁₃, S.idt_comp₁₃, S.act_act]
  exact (S.act_eq_self _ rfl X.δ).symm

/-- **ε-preservation is closed under composition** (agent K): `ε ∘ g ∘ f = ε ∘ f = ε`. -/
theorem PresEps.ucomp {X Y Z : CObj S} {f : S.Hom [S.dual X.carrier, Y.carrier]}
    {g : S.Hom [S.dual Y.carrier, Z.carrier]} (hf : PresEps X Y f) (hg : PresEps Y Z g) :
    PresEps X Z (S.ucomp g f) := by
  unfold PresEps StarPoly.ucomp at *
  have e : S.comp Z.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) Z.ε
      (S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := [Z.carrier]) (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) g f) =
      S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual X.carrier]) (Δ₂ := [])
        (S.comp Z.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual Y.carrier]) (Δ₂ := []) Z.ε g) f := by
    law' S.laws.assoc_after Y.carrier Z.carrier (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) f g Z.ε
  rw [e, hg, hf]

/-- **δ-preservation is closed under composition** (agent K):
`δ ∘ g ∘ f = (g ∘₂ (g ∘₁ δ)) ∘ f = g ∘₂ g ∘₁ (δ ∘ f) = (g f) ∘₂ ((g f) ∘₁ δ)`, by (2.4), (2.6) and
(2.7). -/
theorem PresDelta.ucomp {X Y Z : CObj S} {f : S.Hom [S.dual X.carrier, Y.carrier]}
    {g : S.Hom [S.dual Y.carrier, Z.carrier]} (hf : PresDelta X Y f) (hg : PresDelta Y Z g) :
    PresDelta X Z (S.ucomp g f) := by
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Z with ⟨z, dz, ez, lz⟩
  unfold PresDelta StarPoly.ucomp at *
  simp only at hf hg ⊢
  -- the left side: `δ_z ∘ (g ∘ f) = g ∘₂ (g ∘₁ (f ∘₂ (f ∘₁ δ_x)))`
  have e₁ : S.comp z (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual x]) (Δ₂ := []) dz
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := []) g f) =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
        (S.comp z (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual y]) (Δ₂ := []) dz g) f := by
    law' S.laws.assoc_after y z (Δ₁ := [S.dual x]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [z, z]) f g dz
  have e₂ : S.comp y (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [z]) g
        (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy)) f =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [z]) g
        (S.comp y (Ψ₁ := []) (Ψ₂ := [y, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
          (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy) f) := by
    law S.laws.assoc_after y y (Δ₁ := [S.dual x]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [z])
      (Ω₁ := []) (Ω₂ := [z]) f (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy)
      g
  have e₃ : S.comp y (Ψ₁ := []) (Ψ₂ := [y, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy) f =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) g
        (S.comp y (Ψ₁ := []) (Ψ₂ := [y, y]) (Δ₁ := [S.dual x]) (Δ₂ := []) dy f) := by
    law S.laws.assoc_after y y (Δ₁ := [S.dual x]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y])
      (Ω₁ := []) (Ω₂ := [z]) f dy g
  rw [e₁, hg, e₂, e₃, hf]
  -- the right side: `(g f) ∘₂ ((g f) ∘₁ δ_x)`
  have e₄ : S.comp x (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [x])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := []) g f) dx =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx) := by
    law S.laws.assoc_after x y (Δ₁ := [S.dual x]) (Δ₂ := [x]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [z]) dx f g
  have e₅ : S.comp x (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [z])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := []) g f)
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)) =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, z]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [z]) f
          (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
            (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx))) := by
    law S.laws.assoc_after x y (Δ₁ := [S.dual x]) (Δ₂ := [z]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [z])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)) f g
  have e₆ : S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [z]) f
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)) =
      S.act (ListIso.parallelInBA [S.dual x] [] [] [] [z] [] [y])
        (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) g
          (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) f
            (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx))) := by
    law S.laws.parallel_in_ba y x (Δ₁ := [S.dual x]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [z])
      (Ω₁ := []) (Ω₂ := [y]) (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)
      g f
  rw [e₄, e₅, e₆]
  have e₇ := S.laws.equivariance y (Δ₁ := [S.dual x]) (Δ₂ := [z]) (Δ₁' := [S.dual x, z]) (Δ₂' := [])
    (Ψ₁ := []) (Ψ₂ := [z]) (Ψ₁' := []) (Ψ₂' := [z])
    (ListIso.parallelInBA [S.dual x] [] [] [] [z] [] [y]) (ListIso.refl _) rfl rfl
    (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) g
      (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) f
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx))) g
  rw [S.laws.act_refl] at e₇
  rw [e₇]
  exact (S.act_eq_self _ rfl _).symm

end Comonoids

namespace StarPoly

variable {α : Type} (S : StarPoly α)

/-- **Undoing a permutation**: from `a = σ b` and `τ` inverse to `σ`, `b = τ a`. -/
theorem eq_act_of_eq_act {Γ Γ' : List α} {σ : ListIso Γ Γ'} (τ : ListIso Γ' Γ)
    (hτ : (σ.trans τ).pos = Γ.zipIdx) {a : S.Hom Γ'} {b : S.Hom Γ} (h : a = S.act σ b) :
    b = S.act τ a := by
  rw [h, S.act_act, S.act_eq_self _ hτ]

/-- **A permutation of the second operand moves out of a composite** (2.7), as any permutation with
the positions of the one that it induces. -/
theorem comp_act (A : α) (Δ₁ Δ₂ Δ₁' Δ₂' Ψ : List α) (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (τ : ListIso (Δ₁ ++ Δ₂ ++ [] ++ Ψ) (Δ₁' ++ Δ₂' ++ [] ++ Ψ))
    (hτ : (ListIso.cutSum σ (ListIso.refl ([] ++ S.dual A :: Ψ)) hσ rfl).pos = τ.pos)
    (g : S.Hom ([] ++ S.dual A :: Ψ)) (f : S.Hom (Δ₁ ++ A :: Δ₂)) :
    S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁') (Δ₂ := Δ₂') g (S.act σ f) =
      S.act τ (S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) g f) := by
  have e := S.laws.equivariance A σ (ListIso.refl ([] ++ S.dual A :: Ψ)) hσ rfl f g
  rw [S.laws.act_refl] at e
  rw [e]
  exact S.act_congr _ _ hτ _

/-- **A permutation of the first operand that keeps its input moves out of a composite** (2.7). -/
theorem act_comp (A : α) (Δ₁ Δ₂ Ψ Ψ' : List α)
    (ρ : ListIso ([] ++ S.dual A :: Ψ) ([] ++ S.dual A :: Ψ'))
    (hρ : ρ.pos[0]? = some (S.dual A, 0))
    (hσ : (ListIso.refl (Δ₁ ++ A :: Δ₂)).pos[Δ₁.length]? = some (A, Δ₁.length))
    (τ : ListIso (Δ₁ ++ Δ₂ ++ [] ++ Ψ) (Δ₁ ++ Δ₂ ++ [] ++ Ψ'))
    (hτ : (ListIso.cutSum (ListIso.refl (Δ₁ ++ A :: Δ₂)) ρ hσ hρ).pos = τ.pos)
    (g : S.Hom ([] ++ S.dual A :: Ψ)) (f : S.Hom (Δ₁ ++ A :: Δ₂)) :
    S.comp A (Ψ₁ := []) (Ψ₂ := Ψ') (Δ₁ := Δ₁) (Δ₂ := Δ₂) (S.act ρ g) f =
      S.act τ (S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) g f) := by
  have e := S.laws.equivariance A (ListIso.refl (Δ₁ ++ A :: Δ₂)) ρ hσ hρ f g
  rw [S.laws.act_refl] at e
  rw [e]
  exact S.act_congr _ _ hτ _

/-- **A permutation with an inverse acts injectively.** -/
theorem act_inj {Γ Γ' : List α} {σ : ListIso Γ Γ'} (τ : ListIso Γ' Γ)
    (hτ : (σ.trans τ).pos = Γ.zipIdx) {a b : S.Hom Γ} (h : S.act σ a = S.act σ b) : a = b := by
  rw [← S.act_eq_self _ hτ a, ← S.act_eq_self _ hτ b, ← S.act_act, ← S.act_act, h]

end StarPoly

/-! ## The medial law of a commutative ⅋-comonoid -/

section Medial

variable {α : Type} {S : StarPoly α} {γ : α} {dγ : S.Hom [S.dual γ, γ, γ]} {eγ : S.Hom [S.dual γ]}

set_option hygiene false in
local notation "𝐆" => S.dual γ
set_option hygiene false in
local notation "𝚫₃" => cut⟦γ; [S.dual γ]; [γ]; [γ, γ]⟧ dγ dγ
set_option hygiene false in
local notation "𝚫₄" => cut⟦γ; [S.dual γ]; [γ, γ]; [γ, γ]⟧ dγ (cut⟦γ; [S.dual γ]; [γ]; [γ, γ]⟧ dγ dγ)

/-- **The medial law**: the four-fold comultiplication `(δ ⅋ δ) ∘ δ` is fixed by the exchange of
its middle two outputs, `((a, b), (c, d)) = ((a, c), (b, d))`. By coassociativity it is
`(a, ((b, c), d))`, and cocommutativity exchanges `b` and `c`. -/
theorem medial (lγ : IsComonoid S γ dγ eγ) :
    S.act (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) 𝚫₄ = 𝚫₄ := by
  have m₁ : 𝚫₃ = S.act (ListIso.swap [𝐆] [γ, γ] [γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) :=
    S.eq_act_of_eq_act _ rfl lγ.coassoc.symm
  have m₂ : cut⟦γ; [𝐆]; [γ, γ]; [γ, γ]⟧ dγ
      (S.act (ListIso.swap [𝐆] [γ, γ] [γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ)) =
      cut⟦γ; [𝐆, γ, γ]; []; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) :=
    (S.comp_act γ [𝐆, γ, γ] [] [𝐆] [γ, γ] [γ, γ] (ListIso.swap [𝐆] [γ, γ] [γ] []) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have m₃ : cut⟦γ; [𝐆, γ, γ]; []; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) =
      cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) dγ := by
    law' S.laws.assoc_after γ γ (Δ₁ := [𝐆, γ]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [γ]) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [γ, γ]) dγ dγ dγ
  have m₄ : cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) dγ =
      S.act (ListIso.swap [𝐆, γ] [γ] [γ, γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ 𝚫₃ dγ) := by
    rw [← lγ.coassoc]
    exact S.act_comp γ [𝐆, γ] [] [γ, γ, γ] [γ, γ, γ] (ListIso.swap [𝐆] [γ] [γ, γ] []) rfl rfl _
      rfl _ _
  have m₅ : 𝚫₃ = S.act (ListIso.swap [𝐆, γ] [γ] [γ] []) 𝚫₃ := by
    have k := S.act_comp γ [𝐆] [γ] [γ, γ] [γ, γ] (ListIso.swap [𝐆] [γ] [γ] []) rfl rfl
      (ListIso.swap [𝐆, γ] [γ] [γ] []) rfl dγ dγ
    rw [lγ.cocomm] at k
    exact k
  have m₆ : cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ 𝚫₃ dγ =
      S.act (ListIso.swap [𝐆, γ, γ] [γ] [γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ 𝚫₃ dγ) := by
    conv => lhs; rw [m₅]
    exact S.act_comp γ [𝐆, γ] [] [γ, γ, γ] [γ, γ, γ] (ListIso.swap [𝐆, γ] [γ] [γ] []) rfl rfl _
      rfl _ _
  rw [m₁, m₂, m₃, m₄]
  conv => rhs; rw [m₆]
  rw [S.act_act, S.act_act]
  exact S.act_congr _ _ rfl _

variable {A B C E : α}

/-- **`δ`, then `δ` on both outputs, then `a, b, c, d` on the four**: the pairing raw of `(a, b)`
and of `(c, d)` composed into the two outputs of `δ`. -/
def four (dγ : S.Hom [S.dual γ, γ, γ]) (a : S.Hom [S.dual γ, A]) (b : S.Hom [S.dual γ, B])
    (c : S.Hom [S.dual γ, C]) (d : S.Hom [S.dual γ, E]) : S.Hom [S.dual γ, A, B, C, E] :=
  cut⟦γ; [S.dual γ]; [A, B]; [C, E]⟧
    (cut⟦γ; [S.dual γ]; [C]; [E]⟧ d (cut⟦γ; [S.dual γ]; [γ]; [C]⟧ c dγ))
    (cut⟦γ; [S.dual γ]; [γ]; [A, B]⟧
      (cut⟦γ; [S.dual γ]; [A]; [B]⟧ b (cut⟦γ; [S.dual γ]; [γ]; [A]⟧ a dγ)) dγ)

/-- **The same, as the four arrows applied to the four outputs of `(δ ⅋ δ) ∘ δ`.** -/
theorem four_eq (a : S.Hom [S.dual γ, A]) (b : S.Hom [S.dual γ, B]) (c : S.Hom [S.dual γ, C])
    (d : S.Hom [S.dual γ, E]) :
    four dγ a b c d =
      cut⟦γ; [𝐆]; [A, B, C]; [E]⟧ d (cut⟦γ; [𝐆]; [γ, A, B]; [C]⟧ c
        (cut⟦γ; [𝐆]; [γ, γ, A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄))) := by
  unfold four
  have i₁ : cut⟦γ; [𝐆]; [A, B]; [C, E]⟧
      (cut⟦γ; [𝐆]; [C]; [E]⟧ d (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ))
      (cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ)) dγ) =
      cut⟦γ; [𝐆, A, B]; [C]; [E]⟧ d (cut⟦γ; [𝐆]; [A, B]; [γ, C]⟧ (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ)
        (cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ))
          dγ)) := by
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [A, B]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [C])
      (Ω₁ := []) (Ω₂ := [E])
      (cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ)) dγ)
      (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ) d
  have i₂ : ∀ Y : S.Hom [𝐆, γ, A, B],
      cut⟦γ; [𝐆]; [A, B]; [γ, C]⟧ (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ) Y =
      cut⟦γ; [𝐆, A, B]; [γ]; [C]⟧ c (cut⟦γ; [𝐆]; [A, B]; [γ, γ]⟧ dγ Y) := by
    intro Y
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [A, B]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [γ])
      (Ω₁ := []) (Ω₂ := [C]) Y dγ c
  have i₃ : cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ)) dγ =
      cut⟦γ; [𝐆, γ]; [A]; [B]⟧ b
        (cut⟦γ; [𝐆]; [γ]; [γ, A]⟧ (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ) dγ) := by
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [A])
      (Ω₁ := []) (Ω₂ := [B]) dγ (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ) b
  have i₄ : cut⟦γ; [𝐆]; [γ]; [γ, A]⟧ (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ) dγ =
      cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃ := by
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [γ])
      (Ω₁ := []) (Ω₂ := [A]) dγ dγ a
  have i₅ : cut⟦γ; [𝐆]; [A, B]; [γ, γ]⟧ dγ
      (cut⟦γ; [𝐆, γ]; [A]; [B]⟧ b (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃)) =
      S.act (ListIso.parallelInBA [𝐆] [] [A] [] [B] [] [γ, γ])
        (cut⟦γ; [𝐆]; [A, γ, γ]; [B]⟧ b
          (cut⟦γ; [𝐆]; [γ, A]; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃))) := by
    law S.laws.parallel_in_ba γ γ (Δ₁ := [𝐆]) (Δ₂ := []) (Δ₃ := [A]) (Ψ₁ := []) (Ψ₂ := [B])
      (Ω₁ := []) (Ω₂ := [γ, γ]) (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃) b dγ
  have i₆ : cut⟦γ; [𝐆]; [γ, A]; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃) =
      S.act (ListIso.parallelInBA [𝐆] [] [γ] [] [A] [] [γ, γ])
        (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄) := by
    law S.laws.parallel_in_ba γ γ (Δ₁ := [𝐆]) (Δ₂ := []) (Δ₃ := [γ]) (Ψ₁ := []) (Ψ₂ := [A])
      (Ω₁ := []) (Ω₂ := [γ, γ]) 𝚫₃ a dγ
  have i₇ : cut⟦γ; [𝐆]; [A, γ, γ]; [B]⟧ b
      (S.act (ListIso.parallelInBA [𝐆] [] [γ] [] [A] [] [γ, γ])
        (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄)) =
      S.act (ListIso.swap [𝐆] [γ, γ] [A] [B])
        (cut⟦γ; [𝐆]; [γ, γ, A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄)) :=
    S.comp_act γ [𝐆] [γ, γ, A] [𝐆] [A, γ, γ] [B]
      (ListIso.parallelInBA [𝐆] [] [γ] [] [A] [] [γ, γ]) rfl _ rfl _ _
  have i₈ : ∀ Z₂ : S.Hom [𝐆, γ, γ, A, B],
      cut⟦γ; [𝐆, A, B]; [γ]; [C]⟧ c
        (S.act (ListIso.parallelInBA [𝐆] [] [A] [] [B] [] [γ, γ])
          (S.act (ListIso.swap [𝐆] [γ, γ] [A] [B]) Z₂)) =
      S.act (ListIso.swap [𝐆] [γ] [A, B] [C]) (cut⟦γ; [𝐆]; [γ, A, B]; [C]⟧ c Z₂) := by
    intro Z₂
    rw [S.act_act]
    exact S.comp_act γ [𝐆] [γ, A, B] [𝐆, A, B] [γ] [C]
      ((ListIso.swap [𝐆] [γ, γ] [A] [B]).trans (ListIso.parallelInBA [𝐆] [] [A] [] [B] [] [γ, γ]))
      rfl _ rfl _ _
  have i₉ : ∀ Z₃ : S.Hom [𝐆, γ, A, B, C],
      cut⟦γ; [𝐆, A, B]; [C]; [E]⟧ d (S.act (ListIso.swap [𝐆] [γ] [A, B] [C]) Z₃) =
      cut⟦γ; [𝐆]; [A, B, C]; [E]⟧ d Z₃ := fun Z₃ =>
    (S.comp_act γ [𝐆] [A, B, C] [𝐆, A, B] [C] [E] (ListIso.swap [𝐆] [γ] [A, B] [C]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  rw [i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉]

/-- **The medial law, applied**: exchanging the middle two arrows exchanges the middle two
outputs. -/
theorem four_swap (lγ : IsComonoid S γ dγ eγ) (a : S.Hom [S.dual γ, A])
    (b : S.Hom [S.dual γ, B]) (c : S.Hom [S.dual γ, C]) (d : S.Hom [S.dual γ, E]) :
    four dγ a c b d = S.act (ListIso.swap [S.dual γ, A] [B] [C] [E]) (four dγ a b c d) := by
  rw [four_eq, four_eq]
  conv => lhs; rw [← medial lγ]
  have w₁ : cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a (S.act (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) 𝚫₄) =
      S.act (ListIso.swap [𝐆] [γ] [γ] [γ, A]) (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄) :=
    S.comp_act γ [𝐆] [γ, γ, γ] [𝐆] [γ, γ, γ] [A] (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) rfl _ rfl _ _
  have w₂ : ∀ Z₁ : S.Hom [𝐆, γ, γ, γ, A],
      cut⟦γ; [𝐆]; [γ, γ, A]; [C]⟧ c (S.act (ListIso.swap [𝐆] [γ] [γ] [γ, A]) Z₁) =
      cut⟦γ; [𝐆, γ]; [γ, A]; [C]⟧ c Z₁ := fun Z₁ =>
    (S.comp_act γ [𝐆, γ] [γ, A] [𝐆] [γ, γ, A] [C] (ListIso.swap [𝐆] [γ] [γ] [γ, A]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have w₃ : ∀ Z₁ : S.Hom [𝐆, γ, γ, γ, A],
      cut⟦γ; [𝐆]; [γ, A, C]; [B]⟧ b (cut⟦γ; [𝐆, γ]; [γ, A]; [C]⟧ c Z₁) =
      S.act (ListIso.swap [𝐆, γ, A] [B] [C] [])
        (cut⟦γ; [𝐆]; [γ, A, B]; [C]⟧ c (cut⟦γ; [𝐆]; [γ, γ, A]; [B]⟧ b Z₁)) := by
    intro Z₁
    have k := S.laws.parallel_in_ab γ γ (Δ₁ := [𝐆]) (Δ₂ := []) (Δ₃ := [γ, A]) (Ψ₁ := [])
      (Ψ₂ := [B]) (Ω₁ := []) (Ω₂ := [C]) Z₁ b c
    simp only [StarPoly.act_ofEq] at k
    exact S.eq_act_of_eq_act _ rfl k
  have w₄ : ∀ Z₃ : S.Hom [𝐆, γ, A, B, C],
      cut⟦γ; [𝐆]; [A, C, B]; [E]⟧ d (S.act (ListIso.swap [𝐆, γ, A] [B] [C] []) Z₃) =
      S.act (ListIso.swap [𝐆, A] [B] [C] [E]) (cut⟦γ; [𝐆]; [A, B, C]; [E]⟧ d Z₃) := fun Z₃ =>
    S.comp_act γ [𝐆] [A, B, C] [𝐆] [A, C, B] [E] (ListIso.swap [𝐆, γ, A] [B] [C] []) rfl _ rfl _ _
  rw [w₁, w₂, w₃, w₄]

end Medial

end TranscendentalSyntax.MLL.LocalisedStellar
