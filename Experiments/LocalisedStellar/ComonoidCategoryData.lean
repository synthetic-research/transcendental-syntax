import Experiments.LocalisedStellar.FoxTheorem
import Experiments.LocalisedStellar.CarrableTransfer

/-!
# The localised stellar model: the category of commutative ⅋-comonoids, as `CategoryData`

For any right-sided `∗`-polycategory with units `S : StarPoly α`
(`LocalisedStellar.ComonoidCategory`), this module bundles the category `C` of commutative
`⅋`-comonoids and comonoid morphisms of that module, once, as a `CategoryData` of
`LocalisedStellar.CarrableTransfer` (`comonoidCategory S`), and reads Fox's theorem there as a
product (`Cotensor.fox_isProd`). The product predicate `IsProductIn`, stated on the underlying
arrows, is that product (`isProductIn_iff_isProd`). From #468's S4 on, it reads Theorem T there
too: the terminal objects of a full subcategory of `C`, `Cotensor.IsTerminalIn`, are the
category's terminal objects relative to a class (`isTerminalIn_iff_isTerminal`), and under Theorem
T's hypotheses there are none (`Cotensor.no_isTerminal`); and it holds two lemmas on comonoid
morphisms along equalities, moved here from the modules that first used them
(`ExplicitRepresentative.isCMor_of_structure`, `UnaryComposites.isCMor_of_eq`).

The module is model-free. It imports only `LocalisedStellar.FoxTheorem` and
`LocalisedStellar.CarrableTransfer`, and nothing in it is about stellar resolution or the localised
stellar model ((V0) in #58, C3). R00's `C` is `comonoidCategory (admStar hMGU)`, and Fox's theorem
in it is `admCotensor_fox_isProd` (`LocalisedStellar.AdmissibleCotensor`); R00's comonoids on
representatives (E3's `CommParComonoid`, up to `~ps`) are objects of it through the bridge of
`LocalisedStellar.ReusableComonoids`. Being model-independent does not put the module in the main
library (review 33): like the two it imports, it is in the experiments (role X).

**The adapter** (`comonoidCategory S`), exactly:
- its objects are `CObj S`, the commutative `⅋`-comonoids `(A, δ, ε)`;
- its arrows `X → Y` are the unary arrows that are comonoid morphisms, as a subtype,
  `{f : S.Hom [S.dual X.carrier, Y.carrier] // IsCMor X Y f}`: (M1), `PresDelta`, and (M2),
  `PresEps`, so that they preserve both the copy and the discard;
- its composite `comp g f` is the unary composite `S.ucomp g.1 f.1`, a comonoid morphism by
  `PresDelta.ucomp` and `PresEps.ucomp`; its identity at `X` is `S.idt X.carrier`, one by
  `presDelta_idt` and `presEps_idt`;
- its laws are `S.idt_ucomp`, `S.ucomp_idt` and `S.ucomp_assoc`, on the underlying arrows.

Its equality of arrows is Lean's equality of the subtype, that is of the underlying elements of
`S.Hom`: where the hom-sets are classes, as for R00's admissible arrows up to `~ps`, it is the
equality of classes. It bundles `C` only: the arrows with (M1) only, or with (M2) only (`C_δ` and
`C_ε` of `LocalisedStellar.ComonoidCategory`), are not bundled.

**Fox's theorem as `IsProd`** (`Cotensor.fox_isProd`). For a cotensor `T : Cotensor S`
(`LocalisedStellar.FoxTheorem`) and objects `X` and `Y`, `T.parObj X Y` with the projections
`⟨T.proj₁ X Y, T.proj₁_isCMor X Y⟩` and `⟨T.proj₂ X Y, T.proj₂_isCMor X Y⟩`, arrows of
`comonoidCategory S`, is `IsProd (fun _ => True)` there: every object of `C` is a test object, the
factorisation of two comonoid morphisms is the pairing `T.pair`, and it is unique among the arrows
of the category, the comonoid morphisms. The proof reads `Cotensor.fox` in the category;
`Cotensor.fox` stays the one proof of the product property, here and in R00.

**Products in `C`, as a view of the adapter.** `IsProductIn X Y P p₁ p₂` asks that `p₁` and `p₂`
be comonoid morphisms and that every two comonoid morphisms `Γ → X` and `Γ → Y` factor through them
by a comonoid morphism, uniquely among comonoid morphisms. For arrows `π₁ : P → X` and
`π₂ : P → Y` of `comonoidCategory S`, `isProductIn_iff_isProd` says that
`IsProductIn X Y P π₁.1 π₂.1` holds exactly when `(π₁, π₂)` is `IsProd (fun _ => True)` there.
Fox's theorem as `IsProductIn` (`Cotensor.isProductIn`) is proved through it, from
`Cotensor.fox_isProd`. `CObj.eq_of_structure` and `IsProductIn.of_structure` say that an object,
and a product, may be read with its structure replaced by an equal one. From #468's S4 on,
`ExplicitRepresentative.isCMor_of_structure` says the same of a comonoid morphism and the structure
of its target, and `UnaryComposites.isCMor_of_eq` that being a comonoid morphism is a property of
the arrow, carried along an equality of arrows; both keep the names under which E10 and E7 had
them.

**Terminal objects in `C`, as a view of the adapter** (#468's S4). `Cotensor.IsTerminalIn O T₀`
(`LocalisedStellar.FoxTheorem`) asks that `T₀` be in the class `O` and that every object of `O`
have exactly one comonoid morphism to `T₀`, unique for Lean's equality in `S.Hom`: a terminal
object of the full subcategory of `C` on `O`. `isTerminalIn_iff_isTerminal` says that it holds
exactly when `T₀` is `IsTerminal O` in `comonoidCategory S` (`CategoryData.IsTerminal`), the
membership `O T₀` being part of both sides; its proof repacks the arrows as elements of the
subtype. Through it, Theorem T (`Cotensor.no_terminal`) reads in the category
(`Cotensor.no_isTerminal`): if `O` is closed under `⅋` and the two projections of `X ⅋ X` differ
for every `X` in `O`, no object is `IsTerminal O` there. With `O` every object, `IsTerminal O` is
terminality in the whole category.

**Hypotheses.** Every declaration takes `α : Type` and `S : StarPoly α`, implicit but in
`comonoidCategory`, where `S` is explicit. Beyond them, and the objects and arrows that their
statements name, the theorems assume exactly:
- `Cotensor.fox_isProd`: a cotensor `(T : Cotensor S)` and objects `(X Y : CObj S)`, nothing
  more;
- `isProductIn_iff_isProd`: arrows `(π₁ : (comonoidCategory S).Hom P X)` and
  `(π₂ : (comonoidCategory S).Hom P Y)`, for objects `{X Y P : CObj S}`, nothing more;
- `Cotensor.isProductIn`: `(T : Cotensor S) (X Y : CObj S)`, nothing more;
- `CObj.eq_of_structure`: `hδ : δ = δ'` and `hε : ε = ε'`, for the objects `⟨c, δ, ε, l⟩` and
  `⟨c, δ', ε', l'⟩`;
- `IsProductIn.of_structure`: `hδ : P.δ = δ'`, `hε : P.ε = ε'` and
  `h : IsProductIn X Y P p₁ p₂`;
- `isTerminalIn_iff_isTerminal` (#468's S4): a class `(O : CObj S → Prop)` and an object
  `(T₀ : CObj S)`, nothing more;
- `Cotensor.no_isTerminal` (#468's S4): a cotensor `(T : Cotensor S)`, a class
  `(O : CObj S → Prop)`, `hO : ∀ X Y, O X → O Y → O (T.parObj X Y)` and
  `hne : ∀ X : CObj S, O X → T.proj₁ X X ≠ T.proj₂ X X`, those of `Cotensor.no_terminal`;
- `ExplicitRepresentative.isCMor_of_structure` (moved here by #468's S4): `hδ : δ = δ'`,
  `hε : ε = ε'` and `H : IsCMor Γ ⟨c, δ, ε, l₁⟩ h`, for the targets `⟨c, δ, ε, l₁⟩` and
  `⟨c, δ', ε', l₂⟩`;
- `UnaryComposites.isCMor_of_eq` (moved here by #468's S4): `e : f = g` and `h : IsCMor X Y f`.

**Source contract.** As `LocalisedStellar.ComonoidCategory`'s and `LocalisedStellar.FoxTheorem`'s:
Shulman's Definition 7.2 (arXiv 1806.06082, §7) for right-sided sequents, as
`LocalisedStellar.StarPolycategoryLaws` transcribes it in `RightStarPolycategoryUnits`, with the
cotensor of his Definition 2.9 read on `P(; Λ, −)`; the commutative `⅋`-comonoids, (M1), (M2) and
Fox's data are agent K's transcription to right-sided `∗`-polycategories, from #58's research. The
products are `CategoryData.IsProd`'s: binary products relative to a class of test objects, here
every object, with their uniqueness for Lean's equality of arrows. The terminal objects, from
#468's S4 on, are `CategoryData.IsTerminal`'s: relative to a class of objects, the candidate in
it, with the uniqueness of its arrows for Lean's equality. Fox's theorem is classical (T. Fox,
*Coalgebras and cartesian categories*, 1976, for symmetric monoidal categories), and Theorem T is
the elementary obstruction that two distinct arrows into a terminal object give; neither they nor
their readings in the category are claimed as new. No model, and no `hMGU`.

**One category record.** `CategoryData` is a category with hom-types and Lean's equality, on which
universal properties and their transfer are stated (`LocalisedStellar.CarrableTransfer`), whereas
`LocalisedStellar.LawRecords`' `CategoryLaws` records laws up to a relation before any quotient.
`comonoidCategory` is the one `CategoryData` of `C`: no other record of `C` is defined, and the
bridge of R00 to its term category, `LocalisedStellar.TermCategoryBridge` (E12), reads `C` through
it, under the name `TermCategoryBridge.comonoidCat`, an abbreviation of
`comonoidCategory (admStar hMGU)`. Terminality there, from #468's S4 on, is a property of an object
relative to a class (`CategoryData.IsTerminal`), not a record of its own.

**What is not claimed.**
- Naturality of copying for arbitrary arrows. (M1), `δ_Y ∘ f = f ∘₂ (f ∘₁ δ_X)`, is asked of the
  arrows of `C`, which is what makes them arrows; nothing here says that `δ` commutes with a unary
  arrow that is not a comonoid morphism. Fox's pairing preserves `δ` by the medial law of `Γ` and
  (M1) for its two components (`Cotensor.pair_presDelta`), not by any naturality of copying.
- A product among all unary arrows: `IsProd` is in `comonoidCategory S`, among comonoid
  morphisms, and each half of the universal property needs its law (`LocalisedStellar.FoxTheorem`).
- That a terminal object exists: under Theorem T's hypotheses there is none
  (`Cotensor.no_isTerminal`), and nothing here gives one otherwise. Nor a unit of `⅋`, a monoidal
  structure, a functor or any universal property but binary products and relative terminal
  objects; nor that a cotensor exists or that `C` has objects. In R00 the cotensor and the objects
  are in `LocalisedStellar.AdmissibleCotensor` and `LocalisedStellar.ReusableComonoids`.
- Anything about R00, C⁺ or C⁰ (#468's S4). `isTerminalIn_iff_isTerminal` and
  `Cotensor.no_isTerminal` are abstract, for any `S` with a cotensor. R00's Theorem T keeps its
  forms with `Cotensor.IsTerminalIn` (`admCotensor_noTerminal`, in `LocalisedStellar.NoTerminal`;
  `noTerminal_C`, `noTerminal_generated` and `noTerminal_negPar`, in
  `LocalisedStellar.ReusableComonoids`), and none of them is restated through the adapter. C⁺,
  R00's term category on all families, its empty family a formal terminal object
  (`LocalisedStellar.TermCategory`), and C⁰, Fam_×(M) with a formal object `0`
  (`LocalisedStellar.TermCategoryZero`), extend R00's term category and are not `C`: nothing here
  is carried to them, or from them to `C`.
- An exponential modality, or dependent comprehension: nothing here states or suggests either.
- The types are in `Type`, not in an arbitrary universe, as in the modules imported.

**The public surface.** All eleven declarations are public: the three new ones,
`comonoidCategory`, `Cotensor.fox_isProd` and `isProductIn_iff_isProd`, which are the headlines;
four of the promotion's rename map, `IsProductIn`, `Cotensor.isProductIn`, `CObj.eq_of_structure`
and `IsProductIn.of_structure`; the two that #468's S4 adds, `isTerminalIn_iff_isTerminal` and
`Cotensor.no_isTerminal`; and the two that #468's S4 moves here, under their full names,
`ExplicitRepresentative.isCMor_of_structure` (from `LocalisedStellar.ExplicitRepresentative`) and
`UnaryComposites.isCMor_of_eq` (from `LocalisedStellar.UnaryComposites`).

**Axioms** (`#print axioms`). `propext` and `Quot.sound` for `comonoidCategory`, `IsProductIn`,
`isProductIn_iff_isProd`, `CObj.eq_of_structure`, `IsProductIn.of_structure`,
`isTerminalIn_iff_isTerminal`, `ExplicitRepresentative.isCMor_of_structure` and
`UnaryComposites.isCMor_of_eq`, the last two as before their move; `propext`, `Classical.choice`
and `Quot.sound` for `Cotensor.fox_isProd` and `Cotensor.isProductIn`, through the pairing's
`Classical.choose`, and for `Cotensor.no_isTerminal`, through `Cotensor.no_terminal` and Fox's
object `parObj`, whose comultiplication is chosen. The four declarations of the map have the
research's axioms.

**Records** (#58).
- issuecomment-7224838632 records agent K's results by hand: the category `C` of commutative
  `⅋`-comonoids with (M1) and (M2), and Fox's theorem in `C`.
- issuecomment-7228052142 is agent L2's Lean proof of Fox's theorem in `C`, abstractly
  (`Cotensor.fox`), and issuecomment-7228641003 its phase 2, with `IsProductIn` and Fox's theorem
  as a product on R00's objects [Lean research, branch `research/c3-r00-products`].
- The promotion: review 32 (issuecomment-7235747978) decided it; agent PP's package
  (issuecomment-7236523004, PR E6, its contract in §5), review 33 (issuecomment-7236752909), PP's
  addendum (issuecomment-7237456343) and PP's gate tools (issuecomment-7238176614) set its names,
  contract and checks. The adapter is the one asked for in the reviews of #455 and #460 (one
  hom-typed adapter to `CategoryData`, Fox's theorem as `CategoryData.IsProd` through it, no
  competing record), and `isProductIn_iff_isProd` makes `IsProductIn` a proved view of it, as the
  review of #453 asks of specialised predicates.

**Changes from the research proofs.** The module, its header and three declarations are new:
`comonoidCategory`, `Cotensor.fox_isProd` and `isProductIn_iff_isProd`. The promotion's four others
are the model-free declarations of the probe `Probe/R00Objects.lean` of branch
`research/c3-r00-products` at 408998d (blob 9b6cfbc, last changed in 7a45ba8), with their
statements unchanged but for the namespace, the model's `TranscendentalSyntax.MLL.LocalisedStellar`
for the probe's `…LocalisedStellar.ProbeR00`:
- `IsProductIn`, `CObj.eq_of_structure` and `IsProductIn.of_structure`, with their proofs
  unchanged;
- `Cotensor.isProductIn`, proved through the adapter (`isProductIn_iff_isProd` and
  `Cotensor.fox_isProd`) instead of from `Cotensor.fox` directly, so that the product property has
  one proof.

The promotion's plan (PP's §3) put these four in `LocalisedStellar.ReusableComonoids`, with the rest
of the probe. They are here because they are model-free and `IsProductIn` is a view of the adapter.
`IsProductIn`'s docstring now names its test objects and the adapter, and `Cotensor.isProductIn`'s
its proof.

**Imports.** The module imports the two modules that own what it uses:
- `LocalisedStellar.FoxTheorem`, which owns `Cotensor`, `Cotensor.fox`, `Cotensor.pair`,
  `Cotensor.parObj`, `Cotensor.proj₁_isCMor` and `Cotensor.proj₂_isCMor`, and, for #468's S4,
  `Cotensor.IsTerminalIn` and `Cotensor.no_terminal`; in its closure is
  `LocalisedStellar.ComonoidCategory`, which owns `StarPoly`, `CObj`, `IsComonoid`, `IsCMor`,
  `PresDelta`, `PresEps` and the closure and unit lemmas;
- `LocalisedStellar.CarrableTransfer`, which owns `CategoryData`, `CategoryData.IsProd` and, from
  #468's S4 on, `CategoryData.IsTerminal`.

No declaration of the three libraries has the statement of a new one here (by type hash), those of
#468's S4 included.

**Changes in #468's S4** (the plan of #468's section 2, issuecomment-7278319056, S4, approved with
its constraints in issuecomment-7285254931). Two theorems are new, and two lemmas move here; no
other declaration changes, and the imports are unchanged.
- *Terminal objects through the adapter*, in a section of their own after the products, as the
  review of #462 (issuecomment-7256397472, follow-up 2) asks: `isTerminalIn_iff_isTerminal`, the
  equivalence of `Cotensor.IsTerminalIn O T₀` with `(comonoidCategory S).IsTerminal O T₀`
  (`CategoryData.IsTerminal`, new in `LocalisedStellar.CarrableTransfer`), by repacking the arrows
  as elements of the subtype; and `Cotensor.no_isTerminal`, Theorem T read through it, with
  `Cotensor.no_terminal`'s hypotheses: the one corollary of `Cotensor.no_terminal` that the
  approval's constraints ask for, and the only one added.
- *Relative, and abstract.* Both keep the class `O` and the membership of `T₀`, as
  `Cotensor.IsTerminalIn` does, and both are about any `S` with a cotensor. No form for R00 is
  added, here or elsewhere: R00's `admCotensor_noTerminal`, `noTerminal_C`, `noTerminal_generated`
  and `noTerminal_negPar` keep their statements, and R00, C⁺ and C⁰ stay apart (above).
- *Two lemmas move here*, next to `CObj.eq_of_structure`, to the comonoid owner that #468 names:
  `ExplicitRepresentative.isCMor_of_structure`, from `LocalisedStellar.ExplicitRepresentative`
  (E10), and `UnaryComposites.isCMor_of_eq`, from `LocalisedStellar.UnaryComposites` (E7). Their
  full names, statements, proofs and docstrings are unchanged; only their module changes. They are
  model-free facts about the comonoid morphisms of any `S`, which their old modules, about R00,
  used as tools. Their users, `ExplicitRepresentative.cls` and `explicitRays_isCMor` (E10),
  `famCMor_eq_cls` (E9, `LocalisedStellar.Decomposition`) and `eq_typedClass_of_isCMor` (E7), see
  this module through their imports already, by way of `LocalisedStellar.AdmissibleCotensor`, so no
  import is added anywhere. The section on equal structures is renamed for them.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## The adapter -/

section Adapter

variable {α : Type}

/-- **The category `C` of commutative `⅋`-comonoids of `S`, as `CategoryData`**: its objects are
the objects of `C` (`CObj S`); its arrows `X → Y` are the unary arrows
`f ∈ S.Hom [S.dual X.carrier, Y.carrier]` that are comonoid morphisms (`IsCMor X Y f`), as a
subtype; its composite is the unary composite `S.ucomp` and its identities are `S.idt`, comonoid
morphisms by `PresDelta.ucomp`, `PresEps.ucomp`, `presDelta_idt` and `presEps_idt`; and its laws
are `S.idt_ucomp`, `S.ucomp_idt` and `S.ucomp_assoc`, on the underlying arrows. -/
def comonoidCategory (S : StarPoly α) : CategoryData where
  Obj := CObj S
  Hom X Y := {f : S.Hom [S.dual X.carrier, Y.carrier] // IsCMor X Y f}
  comp g f := ⟨S.ucomp g.1 f.1, PresDelta.ucomp f.2.1 g.2.1, PresEps.ucomp f.2.2 g.2.2⟩
  id X := ⟨S.idt X.carrier, presDelta_idt X, presEps_idt X⟩
  id_comp f := Subtype.ext (S.idt_ucomp f.1)
  comp_id f := Subtype.ext (S.ucomp_idt f.1)
  assoc h g f := Subtype.ext (S.ucomp_assoc h.1 g.1 f.1).symm

/-- **Fox's theorem, as `IsProd` in `comonoidCategory S`**: for a cotensor `T` and objects `X` and
`Y` of `C`, `T.parObj X Y` with the projections `π₁` and `π₂`, as arrows of the category, is a
product of `X` and `Y`, every object being a test object. It is `Cotensor.fox` read in the
category: the pairing is `T.pair`, and uniqueness is among the comonoid morphisms. -/
theorem Cotensor.fox_isProd {S : StarPoly α} (T : Cotensor S) (X Y : CObj S) :
    (comonoidCategory S).IsProd (fun _ => True)
      (⟨T.proj₁ X Y, T.proj₁_isCMor X Y⟩ : (comonoidCategory S).Hom (T.parObj X Y) X)
      (⟨T.proj₂ X Y, T.proj₂_isCMor X Y⟩ : (comonoidCategory S).Hom (T.parObj X Y) Y) := by
  obtain ⟨-, -, hT⟩ := T.fox X Y
  intro Γ _ f g
  obtain ⟨hp, e₁, e₂, hu⟩ := hT Γ f.1 g.1 f.2 g.2
  exact ⟨⟨T.pair Γ f.1 g.1, hp⟩, ⟨Subtype.ext e₁, Subtype.ext e₂⟩,
    fun h h₁ h₂ => Subtype.ext (hu h.1 h.2 (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))⟩

end Adapter

/-! ## Products in `C`, as a view of the adapter -/

section Products

variable {α : Type} {S : StarPoly α}

/-- **A product in `C`** of `X` and `Y`: an object `P` with comonoid morphisms `p₁ : P → X` and
`p₂ : P → Y` through which every pair of comonoid morphisms factors, uniquely, every object being a
test object. It is `IsProd` in `comonoidCategory S`, read on the underlying arrows
(`isProductIn_iff_isProd`). -/
def IsProductIn (X Y P : CObj S) (p₁ : S.Hom [S.dual P.carrier, X.carrier])
    (p₂ : S.Hom [S.dual P.carrier, Y.carrier]) : Prop :=
  IsCMor P X p₁ ∧ IsCMor P Y p₂ ∧
    ∀ (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
      (g : S.Hom [S.dual Γ.carrier, Y.carrier]), IsCMor Γ X f → IsCMor Γ Y g →
        ∃ h, IsCMor Γ P h ∧ S.ucomp p₁ h = f ∧ S.ucomp p₂ h = g ∧
          ∀ h', IsCMor Γ P h' → S.ucomp p₁ h' = f → S.ucomp p₂ h' = g → h' = h

/-- **`IsProductIn` is `IsProd` in `comonoidCategory S`**, every object being a test object: for
arrows `π₁ : P → X` and `π₂ : P → Y` of the category, `IsProductIn X Y P π₁.1 π₂.1` holds exactly
when `(π₁, π₂)` is a product there. -/
theorem isProductIn_iff_isProd {X Y P : CObj S} (π₁ : (comonoidCategory S).Hom P X)
    (π₂ : (comonoidCategory S).Hom P Y) :
    IsProductIn X Y P π₁.1 π₂.1 ↔ (comonoidCategory S).IsProd (fun _ => True) π₁ π₂ := by
  constructor
  · rintro ⟨-, -, h⟩ Γ - f g
    obtain ⟨k, hk, e₁, e₂, hu⟩ := h Γ f.1 g.1 f.2 g.2
    exact ⟨⟨k, hk⟩, ⟨Subtype.ext e₁, Subtype.ext e₂⟩, fun k' h₁ h₂ =>
      Subtype.ext (hu k'.1 k'.2 (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))⟩
  · intro h
    refine ⟨π₁.2, π₂.2, fun Γ f g hf hg => ?_⟩
    obtain ⟨⟨k, hk⟩, ⟨e₁, e₂⟩, hu⟩ := h Γ trivial ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨k, hk, congrArg Subtype.val e₁, congrArg Subtype.val e₂,
      fun k' hk' h₁ h₂ => congrArg Subtype.val (hu ⟨k', hk'⟩ (Subtype.ext h₁) (Subtype.ext h₂))⟩

/-- **Fox's theorem, as a product**, for any `∗`-polycategory with a cotensor: through the
adapter, from `Cotensor.fox_isProd`. -/
theorem Cotensor.isProductIn (T : Cotensor S) (X Y : CObj S) :
    IsProductIn X Y (T.parObj X Y) (T.proj₁ X Y) (T.proj₂ X Y) :=
  (isProductIn_iff_isProd (P := T.parObj X Y) ⟨T.proj₁ X Y, T.proj₁_isCMor X Y⟩
    ⟨T.proj₂ X Y, T.proj₂_isCMor X Y⟩).mpr (T.fox_isProd X Y)

end Products

/-! ## Terminal objects in `C`, as a view of the adapter -/

section Terminal

variable {α : Type} {S : StarPoly α}

/-- **`Cotensor.IsTerminalIn` is `IsTerminal` in `comonoidCategory S`**: `T₀` is a terminal object
of the full subcategory of `C` on the class `O`, among the comonoid morphisms, exactly when it is
one relative to `O` in the category, the membership `O T₀` being part of both. The arrows are
repacked as elements of the subtype of comonoid morphisms, and back. -/
theorem isTerminalIn_iff_isTerminal (O : CObj S → Prop) (T₀ : CObj S) :
    Cotensor.IsTerminalIn O T₀ ↔ (comonoidCategory S).IsTerminal O T₀ := by
  constructor
  · rintro ⟨hT₀, h⟩
    refine ⟨hT₀, fun Z hZ => ?_⟩
    obtain ⟨f, hf, hu⟩ := h Z hZ
    exact ⟨⟨f, hf⟩, fun f' => Subtype.ext (hu f'.1 f'.2)⟩
  · rintro ⟨hT₀, h⟩
    refine ⟨hT₀, fun Z hZ => ?_⟩
    obtain ⟨f, hu⟩ := h Z hZ
    exact ⟨f.1, f.2, fun f' hf' => congrArg Subtype.val (hu ⟨f', hf'⟩)⟩

/-- **Theorem T, as `IsTerminal` in `comonoidCategory S`**: if the two projections of `X ⅋ X`
differ for every object `X` of a class `O` closed under `⅋`, no object is terminal relative to `O`
in the category. It is `Cotensor.no_terminal`, with its hypotheses, read through
`isTerminalIn_iff_isTerminal`. -/
theorem Cotensor.no_isTerminal (T : Cotensor S) (O : CObj S → Prop)
    (hO : ∀ X Y, O X → O Y → O (T.parObj X Y))
    (hne : ∀ X : CObj S, O X → T.proj₁ X X ≠ T.proj₂ X X) :
    ¬ ∃ T₀, (comonoidCategory S).IsTerminal O T₀ := by
  rintro ⟨T₀, h⟩
  exact T.no_terminal O hO hne ⟨T₀, (isTerminalIn_iff_isTerminal O T₀).mpr h⟩

end Terminal

/-! ## Equal structures and equal arrows

An object, a comonoid morphism and a product may be read with the structure of an object replaced
by an equal one, and a comonoid morphism with its arrow replaced by an equal one.
`ExplicitRepresentative.isCMor_of_structure` and `UnaryComposites.isCMor_of_eq` are here from
#468's S4 on, under their names, moved from `LocalisedStellar.ExplicitRepresentative` and
`LocalisedStellar.UnaryComposites`. -/

/-- **Two objects of `C` on one carrier with the same structure are equal.** -/
theorem CObj.eq_of_structure {α : Type} {S : StarPoly α} {c : α}
    {δ δ' : S.Hom [S.dual c, c, c]} {ε ε' : S.Hom [S.dual c]} {l : IsComonoid S c δ ε}
    {l' : IsComonoid S c δ' ε'} (hδ : δ = δ') (hε : ε = ε') :
    (⟨c, δ, ε, l⟩ : CObj S) = ⟨c, δ', ε', l'⟩ := by
  subst hδ hε
  rfl

/-- **A comonoid morphism stays one when the structure of its target is replaced by an equal
one.** -/
theorem ExplicitRepresentative.isCMor_of_structure {α : Type} {S : StarPoly α} {Γ : CObj S} {c : α}
    {δ δ' : S.Hom [S.dual c, c, c]} {ε ε' : S.Hom [S.dual c]} {l₁ : IsComonoid S c δ ε}
    {l₂ : IsComonoid S c δ' ε'} {h : S.Hom [S.dual Γ.carrier, c]} (hδ : δ = δ') (hε : ε = ε')
    (H : IsCMor Γ ⟨c, δ, ε, l₁⟩ h) : IsCMor Γ ⟨c, δ', ε', l₂⟩ h := by
  subst hδ hε
  exact H

/-- **Being a comonoid morphism is a property of the arrow.** -/
theorem UnaryComposites.isCMor_of_eq {α : Type} {S : StarPoly α} {X Y : CObj S}
    {f g : S.Hom [S.dual X.carrier, Y.carrier]} (e : f = g) (h : IsCMor X Y f) : IsCMor X Y g :=
  e ▸ h

/-- **A product stays one when the structure of its object is replaced by an equal one.** -/
theorem IsProductIn.of_structure {α : Type} {S : StarPoly α} {X Y P : CObj S}
    {δ' : S.Hom [S.dual P.carrier, P.carrier, P.carrier]} {ε' : S.Hom [S.dual P.carrier]}
    {l' : IsComonoid S P.carrier δ' ε'} {p₁ : S.Hom [S.dual P.carrier, X.carrier]}
    {p₂ : S.Hom [S.dual P.carrier, Y.carrier]} (hδ : P.δ = δ') (hε : P.ε = ε')
    (h : IsProductIn X Y P p₁ p₂) : IsProductIn X Y ⟨P.carrier, δ', ε', l'⟩ p₁ p₂ := by
  obtain ⟨c, δ, ε, l⟩ := P
  subst hδ hε
  exact h

end TranscendentalSyntax.MLL.LocalisedStellar
