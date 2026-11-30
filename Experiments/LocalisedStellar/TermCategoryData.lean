import Experiments.LocalisedStellar.TermCategory
import Experiments.LocalisedStellar.CategoryData

/-!
# R00's term category Fam_×(M): its reading as `CategoryData`

R00's term category in its canonical presentation (`LocalisedStellar.TermCategory`), read as a
category given as data, E0's `CategoryData` (`LocalisedStellar.CategoryData`):
`TermCategoryBridge.termCat`; the bridges between TermCategory's own cones, pullbacks and
carrability and `CategoryData`'s in it; and TermCategory's `Hom.IsIso.comp`, which is
`CategoryData.IsIso.comp` read in it. Fam_×(M) is the term level of the localised stellar model's
regime R00 ((V0) in #58, C3). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**Why a module of its own** (#468, section 2, S2). TermCategory stays the owner of the canonical
syntax, its terms, families and arrows, and it does not import the transfer machinery:
imported there, `LocalisedStellar.CategoryData` would join, with `LocalisedStellar.LawRecords`,
the import closure of TermCategory and of every module above it that lacks them. So `termCat` is
here, in a thin module above both, which F3.4's module, `LocalisedStellar.TermCategoryCarrable`,
imports, so that TermCategory's generic lemmas are read from `CategoryData`'s instead of proved
again. Until S2, `termCat` and its bridges were the bridge's (`LocalisedStellar.TermCategoryBridge`,
E12), above F3.4's module, and TermCategory proved `Hom.IsIso.comp`, `carrable_of_isIso` and
`Carrable.comp_isIso` directly. The review of #467 asks for this module if importing
`CarrableTransfer` (now `LocalisedStellar.CategoryData`) into term syntax would break the
layering (issuecomment-7260826055, "Architecture / consolidation", item 3); the plan of #468's
section 2 proposes it (issuecomment-7278319056, S2 and its choice 2), and the user approved it,
with the plan's constraints (issuecomment-7285254931).

**What it holds**, each declaration under the name it had before #468's S2 moved it here.
- `TermCategoryBridge.termCat`, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`: C⁺,
  TermCategory on all families, as `CategoryData`, with TermCategory's `Ctx` as objects, `Hom` as
  arrows, `Hom.comp`, `Hom.id` and the laws `Hom.id_comp`, `Hom.comp_id` and `Hom.comp_assoc`. The
  empty family is one of its objects, C⁺'s formal terminal object (`TermCategory.ObCPlus`); R00's
  term category is its full subcategory on the nonempty families (`TermCategory.ObC`).
- *TermCategory's notions in it*, for every class `Ob` of stages: TermCategory's `HasPullback` and
  `Carrable` are `CategoryData`'s in `termCat` (`TermCategoryBridge.termHasPullback_iff`,
  `termCarrable_iff`); having no TermCategory `Cone` from a stage of `Ob` is `NoCone`
  (`termNoCone_iff`); and, one way, the conclusion of TermCategory's `no_weak_pullback_of_ground`
  (`LocalisedStellar.TermCategoryZero`, above this module) gives `NoWeak` with every family as an
  apex (`termNoWeak`).
- `TermCategory.Hom.IsIso.comp`, in the namespace `TranscendentalSyntax.MLL.TermCategory`:
  isomorphisms compose. It is `CategoryData.IsIso.comp` read in `termCat`.

TermCategory's `Hom.IsIso` is `termCat`'s `IsIso` by definition, as its composite and identities
are `termCat`'s. Its `Cone`, `HasPullback` and `Carrable` are its own, related to `CategoryData`'s
by the bridges above, not by definition. So are its slice notions, which F3.4's module defines;
their bridge, `TermCategoryBridge.termHasSlicePullback_iff`, is there, beside them, from #468's S3
on (`LocalisedStellar.TermCategoryCarrable`).

**Hypotheses.** Beyond the families, arrows and classes of stages that each statement names, the
theorems assume exactly:
- `TermCategoryBridge.termNoWeak`: that no TermCategory cone over `p` and `σ`, from any apex, is a
  weak pullback for the stage `S`, the form of the conclusion of TermCategory's
  `no_weak_pullback_of_ground`;
- `TermCategory.Hom.IsIso.comp`: `g.IsIso` and `f.IsIso`;
- the three other bridges: nothing.

No `hMGU`.

**Source contract.** As `LocalisedStellar.TermCategory`'s: terms, families and arrows only, with no
constellation, no execution and no `hMGU`; Fam_×(M) is the term level of the localised stellar
model's regime R00 ((V0) in #58, C3), and the bridge, `LocalisedStellar.TermCategoryBridge` (E12),
carries its results to R00's `C` through K3. An experimental alternative (role X), not ES2022 as
printed; (c) stays the established reconstruction. R00 is one of the regimes investigated (R00,
R10, R01 and R11; `docs/phase-report-foundational.md`, §2.4); nothing here claims that R00 is the
correct interpretation of stellar resolution, or that these results hold for Eng–Seiller's
calculus without qualification.

**What is not claimed.**
- That TermCategory's cones, pullbacks and carrability are `CategoryData`'s by definition: the
  bridges are proved, and `termNoWeak` goes one way, from TermCategory's statement to `NoWeak`; it
  is not an equivalence.
- Anything about R00's `C`, K3 or the transfers, which are the bridge's
  (`LocalisedStellar.TermCategoryBridge`, E12).
- Pullbacks among all families, unless the class of stages holds of every family, as
  `TermCategory.ObCPlus` does.
- Anything new: every statement here was the bridge's or TermCategory's before #468's S2, with the
  same text. Like theirs, it is mathematics of #58's research, not a result of the sources.

**The public surface.** All six declarations are public: `TermCategoryBridge.termCat`,
`termHasPullback_iff`, `termCarrable_iff`, `termNoCone_iff` and `termNoWeak`, and
`TermCategory.Hom.IsIso.comp`.

**Axioms** (`#print axioms`): `propext` and `Quot.sound`, for all six. `termCat` has them from
TermCategory's laws `Hom.id_comp`, `Hom.comp_id` and `Hom.comp_assoc`, which use both, and the five
others all read `termCat`. Each has the set it had before #468's S2, in the bridge or in
TermCategory; `CategoryData.IsIso.comp`, through which `Hom.IsIso.comp` is now proved, uses none.

**Changes in #468's S2** (the plan of #468's section 2, issuecomment-7278319056, S2, approved with
its constraints in issuecomment-7285254931). The module is new; its declarations are not.
- *From the bridge* (`LocalisedStellar.TermCategoryBridge`), with their full names, statements,
  values, proofs and docstrings unchanged: `TermCategoryBridge.termCat` and its four bridges. Their
  research sources, the probes of branch `research/c3-r00-products` at 408998d, and the changes
  from them, are as the bridge's header records them: the probes' `bt_l4Cat` is `termCat`, and
  their `bt_l4…_iff` are `term…_iff`. The bridge has them in its closure, through
  `LocalisedStellar.TermCategoryZero` and `LocalisedStellar.TermCategoryCarrable`, and uses them
  under the same names.
- *From TermCategory* (`LocalisedStellar.TermCategory`), with its name and statement unchanged:
  `Hom.IsIso.comp`, now `CategoryData.IsIso.comp` read in `termCat`; its own proof is deleted.
  Nothing in TermCategory used it. Its one user, F3.4's `carrable_iff_projection`, is in
  `LocalisedStellar.TermCategoryCarrable`, which imports this module.
- *For F3.4's module*: through `termCat` and `termCarrable_iff`, TermCategory's
  `carrable_of_isIso` and `Carrable.comp_isIso` (`LocalisedStellar.TermCategoryCarrable`) are
  wrappers of `CategoryData.carrable_of_isIso` and `CategoryData.Carrable.comp_iso`, which S2
  proves without choice (`LocalisedStellar.CategoryData`'s header). So TermCategory proves
  none of the three generic lemmas again.

**Its place.** An experimental alternative (role X), in `Experiments`, between TermCategory and
F3.4: above `LocalisedStellar.TermCategory` and `LocalisedStellar.CategoryData`, and below
`LocalisedStellar.TermCategoryCarrable`, so below `LocalisedStellar.TermCategoryZero` and the
bridge too.

**Imports.** The two modules that own what it reads, neither of which imports the other:
- `LocalisedStellar.TermCategory` (E11), which owns `Ctx`, `Hom`, `Hom.comp`, `Hom.id`, their laws,
  `Hom.IsIso`, `Cone`, `HasPullback` and `Carrable`;
- `LocalisedStellar.CategoryData` (E0), which owns `CategoryData`, its `IsIso`, `Cone`,
  `HasPullback`, `Carrable`, `NoCone` and `NoWeak`, and `CategoryData.IsIso.comp`. Its one import
  is `LocalisedStellar.LawRecords`, which imports nothing. So this module's closure is
  TermCategory's with these two modules added: they are added to the adapter's closure, relative to
  TermCategory's, not to TermCategory's own closure, which does not change (corrected in #468's S3,
  as the review of #473 asks).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## TermCategory as `CategoryData` -/

/-- **C⁺, TermCategory on all families, in its canonical presentation, as `CategoryData`**:
TermCategory's `Ctx`, `Hom`, `Hom.comp`, `Hom.id` and its laws, the empty family included, which is
C⁺'s formal terminal object (`TermCategory.ObCPlus`). R00's term category `Fam_×(M)` is its full
subcategory on the nonempty families, the objects `TermCategory.ObC`. -/
def TermCategoryBridge.termCat : CategoryData where
  Obj := TermCategory.Ctx
  Hom := TermCategory.Hom
  comp g f := g.comp f
  id := TermCategory.Hom.id
  id_comp := TermCategory.Hom.id_comp
  comp_id := TermCategory.Hom.comp_id
  assoc := TermCategory.Hom.comp_assoc

/-! ## TermCategory's notions are those of `CategoryData` -/

section Bridges

variable {E Γ Δ : TermCategory.Ctx}

/-- **TermCategory's `HasPullback` is `HasPullback` in `TermCategoryBridge.termCat`.** -/
theorem TermCategoryBridge.termHasPullback_iff (Ob : TermCategory.Ctx → Prop)
    (p : TermCategory.Hom E Γ) (σ : TermCategory.Hom Δ Γ) :
    TermCategory.HasPullback Ob p σ ↔ termCat.HasPullback Ob p σ := by
  constructor
  · rintro ⟨P, hP, c, hc⟩
    exact ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => hc D hD ⟨d.fst, d.snd, d.comm⟩⟩
  · rintro ⟨P, hP, c, hc⟩
    exact ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => hc D hD ⟨d.fst, d.snd, d.comm⟩⟩

/-- **TermCategory's `Carrable` is `Carrable` in `TermCategoryBridge.termCat`.** -/
theorem TermCategoryBridge.termCarrable_iff (Ob : TermCategory.Ctx → Prop)
    (p : TermCategory.Hom E Γ) : TermCategory.Carrable Ob p ↔ termCat.Carrable Ob p :=
  ⟨fun h Δ hΔ σ => (termHasPullback_iff Ob p σ).mp (h Δ hΔ σ),
    fun h Δ hΔ σ => (termHasPullback_iff Ob p σ).mpr (h Δ hΔ σ)⟩

/-- **Having no TermCategory `Cone` is `NoCone` in `TermCategoryBridge.termCat`.** -/
theorem TermCategoryBridge.termNoCone_iff (Ob : TermCategory.Ctx → Prop)
    (p : TermCategory.Hom E Γ) (σ : TermCategory.Hom Δ Γ) :
    (∀ D, Ob D → TermCategory.Cone p σ D → False) ↔ termCat.NoCone Ob p σ :=
  ⟨fun h D hD d => h D hD ⟨d.fst, d.snd, d.comm⟩, fun h D hD d => h D hD ⟨d.fst, d.snd, d.comm⟩⟩

/-- **The conclusion of TermCategory's `no_weak_pullback_of_ground` is `NoWeak` in
`TermCategoryBridge.termCat`**, for all apexes: one way, from the conclusion to `NoWeak`. -/
theorem TermCategoryBridge.termNoWeak {S : TermCategory.Ctx} {p : TermCategory.Hom E Γ}
    {σ : TermCategory.Hom Δ Γ}
    (h : ∀ (R : TermCategory.Ctx) (c : TermCategory.Cone p σ R),
      (∀ d : TermCategory.Cone p σ S, ∃ m : TermCategory.Hom S R,
        c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) → False) :
    termCat.NoWeak (fun _ => True) p σ S :=
  fun R _ c hc => h R ⟨c.fst, c.snd, c.comm⟩ fun d => hc ⟨d.fst, d.snd, d.comm⟩

end Bridges

end TranscendentalSyntax.MLL.LocalisedStellar

/-! ## Isomorphisms compose, in TermCategory -/

namespace TranscendentalSyntax.MLL.TermCategory

namespace Hom

variable {E Γ Δ : Ctx}

/-- **Isomorphisms compose**: `CategoryData.IsIso.comp`, read in `TermCategoryBridge.termCat`,
whose `IsIso`, composite and identities are TermCategory's `Hom.IsIso`, `Hom.comp` and `Hom.id` by
definition. TermCategory proved it directly until #468's S2. -/
theorem IsIso.comp {g : Hom E Γ} {f : Hom Δ E} (hg : g.IsIso) (hf : f.IsIso) :
    (g.comp f).IsIso :=
  LocalisedStellar.CategoryData.IsIso.comp (𝒞 := LocalisedStellar.TermCategoryBridge.termCat)
    hg hf

end Hom

end TranscendentalSyntax.MLL.TermCategory
