import Experiments.LocalisedStellar.StarPolycategoryLaws
import Experiments.LocalisedStellar.ArrowOperad
import Experiments.LocalisedStellar.AdmissibleCategory

/-!
# The localised stellar model: the arrows as Shulman's `∗`-polycategory, for right-sided sequents

For a closed class `K` of arrows (`LocalisedStellar.ArrowOperad`), the classes of the arrows of `K`
over the root placement of a list of formulas `Γ`, up to `PlainSiteEquivalent`, are Shulman's
hom-sets `P(; Γ)` (`Hom hMGU K Γ`). With the action and the composition below they satisfy
`RightStarPolycategory` of `LocalisedStellar.StarPolycategoryLaws`, the transcription of Shulman's
Definition 7.2 (arXiv 1806.06082) for `X = {0} × N`; the admissible arrows, with the canonical
identities, satisfy `RightStarPolycategoryUnits`. This is a literal instance of the definition as
transcribed, in the localised stellar model ((V0) in #58, C3), under the library's assumption on
unification (`hMGU`). Like the rest of the model, it is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**The operations, on representatives.**
- *Naming* (`named Q f`): an arrow over the root placement of `Γ`, relocated so that its `i`-th
  entry is at the root of index `Q[i].2`, for a list `Q` of the same formulas with distinct indices.
  Naming twice is naming once (`named_named`), and naming by the indices themselves changes nothing
  (`named_zipIdx`); both are equalities of constellations.
- *The action* (`homAct hMGU K σ`): the arrow named by `σ.pos`, that is relocated and exchanged onto
  the root placement of the permuted list. It is functorial (`homAct_refl`, `homAct_trans`), and
  reading an arrow over an equal list (`ListIso.ofEq`) does not change its class (`homAct_ofEq`).
- *The composition* (`homComp hMGU K A`, `repComp`): the two representatives named so that their
  other entries are at the roots of `Δ₁, Δ₂, Ψ₁, Ψ₂`, in Shulman's order, and their cut entries at
  the next two roots; then the wired cut. It is total, on any lists of formulas: the entries are
  positions, not names, and the representatives are named afresh, so nothing is asked of them. It
  does not depend on these choices: at any other naming of the entries and of the cut entries the
  composite is the same up to `PlainSiteEquivalent` (`named_repComp`, from (EQ)).
- *The identities* (`homIdent hMGU K hid`): the canonical identity `etaWires A` at the roots `0` and
  `1`, for a class that has it.

**The axioms.** Each is proved on representatives, for all arrows, up to `PlainSiteEquivalent`, by
naming both sides at one configuration (`named_repComp'`, `repComp_renamed`) and applying one law of
the model:
- the clause on composites, by (CO) (`repComp_composites`);
- (2.4), by (A1) (`repComp_assoc_after`, `repComp_assoc_before`);
- (2.5), by (A1) and (CO), through `comp_parallel_out` of `LocalisedStellar.ArrowLaws`
  (`repComp_parallel_out_ba`, `repComp_parallel_out_ab`);
- (2.6), by (A2) (`repComp_parallel_in_ab`, `repComp_parallel_in_ba`);
- (2.7), by (EQ), through `named_repComp` and `ListIso.map_renameBy_cut` (`repComp_equivariance`);
- the unit laws, by (U1) and (U2), for an arrow admissible at the cut entry (`repComp_unit_left`,
  `repComp_unit_right`).

`ClosedClass.rightStar` assembles them for any closed class, as equalities of classes, and
`ClosedClass.rightStarUnits` for a class of admissible arrows that has the identities. The lists are
arbitrary: a formula may occur in a list more than once, the entries being positions, and a list may
be empty. The positions and permutations take more lines than the laws: each axiom is one law of the
model, applied after two or three namings.

**The instances.**
- *All arrows* satisfy everything but the identities (`arrows_rightStar`). The canonical identities
  are arrows, but the unit law for an arrow holds exactly at the entries where it is admissible
  (`comp_identity_iff`, `LocalisedStellar.UnitLaws`), so they are left out.
- *The admissible arrows*, with the canonical identities:
  ```lean
  theorem admissibleArrows_rightStarUnits
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
      RightStarPolycategoryUnits Formula.dual (Hom hMGU (isAdmissibleArrow_closed hMGU))
        (homAct hMGU (isAdmissibleArrow_closed hMGU))
        (homComp hMGU (isAdmissibleArrow_closed hMGU))
        (homIdent hMGU (isAdmissibleArrow_closed hMGU) etaWires_roots_admissible)
  ```
  Shulman's unit axioms, `1_A ∘ f = f` when `A` is the last entry of `f` and `f ∘ 1_A = f` when `A•`
  is the first, follow from the fields (`RightStarPolycategoryUnits.unit_left_last`,
  `RightStarPolycategoryUnits.unit_right_first`).

The two carriers are kept apart: all arrows and the admissible ones are two closed classes, each
with its own hom-sets, and only the second has identities.

**The unary hom-sets and the category at the roots.** The arrows over the root placement of
`A^⊥, B`, the elements of `P(; A•, B)`, are the morphisms `A → B` at the roots of
`LocalisedStellar.AdmissibleCategory`, with `A^⊥` at the root `0` and `B` at the root `1`, and the
admissible ones are its admissible morphisms (`isArrow_rootPlacement_iff`,
`isAdmissibleArrow_rootPlacement_iff`). Shulman's composite `g ∘^r_B f` of `f` over `A^⊥, B` and `g`
over `B^⊥, C` has the representative `rootComp hMGU B f g` itself, an equality of constellations,
with no permutation, since Shulman's order `Δ₁, Δ₂, Ψ₁, Ψ₂` is `A^⊥, C` (`repComp_root`; on classes,
`homComp_root`):
  ```lean
  theorem repComp_root
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A B C : Formula} {f g : RawConstellation signature}
      (hf : IsArrow (rootPlacement [A.dual, B] 0) f)
      (hg : IsArrow (rootPlacement [B.dual, C] 0) g) :
      repComp hMGU B [] [C] [A.dual] [] g f = rootComp hMGU B f g
  ```
The identity at the roots, `rootIdent B` over `B^⊥, B`, is Shulman's identity `1^r_B` of
`P(; B, B•)` with its two entries exchanged, the one permutation that Shulman's order needs; an
equality of constellations (`named_swap_etaWires`; on classes, `homAct_swap_homIdent`). So for the
admissible arrows the unary hom-sets, with Shulman's composition and identities, are the category of
the admissible morphisms of `LocalisedStellar.AdmissibleCategory` (`admissible_category`), its
morphisms taken up to its equality `PlainSiteEquivalent`: the same arrows, composites and
identities.

**What it does not say.**
- The transcription's own differences (equal lists read by `ListIso.ofEq`, the action indexed by
  `Δ ≅ Σ`) are those of `LocalisedStellar.StarPolycategoryLaws`.
- *`(0, 0)`-ary hom-sets.* `Hom hMGU K []` is part of the structure, as `(0, 0) ∈ {0} × N` asks, and
  the composites `P(; A•) × P(; A) → P(;)` land in it. What it is in the model is not studied. By
  Shulman's Theorem 7.12 the positive-ary part determines everything but the `(0, 0)`-ary morphisms
  [hand, reading].
- *Only `X = {0} × N`.* The passage to `N × N` (Theorem 7.9), that is to Hyland's
  `∗`-polycategories, is not built.
- *No `∗`-autonomous category* is claimed: neither representability in the sense of Definition 7.2
  nor a passage to a `∗`-autonomous category is stated. The tensor and the cotensor of
  `LocalisedStellar.ArrowTensor` are those of the entries-only records.
- *Not claimed either:* coherence laws, freeness, units of the tensor, that an admissible arrow
  comes from a derivation.
- The composition is the wired cut, whose cuts freeze what the saturated classes leave; freezing is
  the model's operation, not ES2022's. The closest precedent is Girard's explicit forms
  (Transcendental syntax I, revised 2016, §2.4), which replace residual colours by uncoloured
  duplicates: there for the residues of all correct diagrams, with one duplicate for each colour,
  here only for what the saturated classes leave, with the site kept and the sign dropped. With them
  Girard states the Church–Rosser property for several cuts and anticipates the compositionality of
  cut (§4.2). The model realises that programme locally: it is neither the explicit-form
  construction nor ES2022's semantics, and it is not a proof of the result that Eng and Seiller
  state and omit (a ∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**The proof.** Each axiom is one law of the model, read on representatives at one naming. Naming,
functoriality and the independence of the choices come from the relocations of
`LocalisedStellar.PlacementRelocation` (`exists_movesPlacement`, `MovesPlacement.relocate_eq`) and
from (EQ) (`comp_equivariant`, `LocalisedStellar.ArrowLaws`); the comparison with the category at
the roots, from the same relocations, which agree with `rootOut` and `rootIn` on the arrows
(`MovesPlacement.relocate_eq`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ArrowOperad`, `LocalisedStellar.ArrowLaws`, `LocalisedStellar.UnitLaws` and
`LocalisedStellar.AdmissibleCategory`, through their theorems.

**Changes from the research proofs.** The statements of the probe `Probe/PolycategoryStar.lean`, of
branch `research/c3-v0-multiplicative` at `425e24c`, unchanged but for these.
- `hMGU` is explicit and first wherever a composite or a closed class appears; the probe left it
  implicit in the statements about a closed class.
- Library forms: `exists_movesPlacement` for the probe's `exists_moves`;
  `MovesPlacement.relocate_self`, and `MovesPlacement.relocate_eq` with
  `SiteRelocation.relocate_comp`, for `IsArrow.relocate_self` and `IsArrow.relocate_relocate`;
  `MovesPlacement.map_fst` for `map_fst_of_moves`; `PlainSiteEquivalent.wiredCut` for `comp_congr`;
  the core's `List.zipIdx_map_fst` and `List.zipIdx_map_snd` for `map_fst_zipIdx` and
  `map_snd_zipIdx`.
- `comp_parallel_out`, a law of the cut in contexts, is in `LocalisedStellar.ArrowLaws`, with the
  library's `placedApart_of_addresses` for the probe's `placedApart_of_snd_subperm` and
  `placedApart_of_snd_perm`.
- The probe's `compRep` is `repComp`, with the names made from it, as `compRep` is a declaration of
  the main library (`SitePartition.compRep`).
- The tactics `idx_nodup` and `names_eq` are local to this module.
- Not ported: the definable arrows (`etaWires_roots_definable`, `definableArrows_rightStarUnits`),
  and two helpers that nothing uses (`placedApart_of_roots`, `map_idx_rootsAt`).
- New here: the comparison with the category at the roots, in the last section.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The definable arrows as a `∗`-polycategory are not ported here. The tensor of
morphisms at the roots and interchange are not stated.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open ListIso (renameBy)

/-! ## Indexed lists as placements -/

section Roots

/-- **The placement of an indexed list**: each entry at the root of its index. -/
def rootsAt (l : List (Formula × Nat)) : Placement :=
  l.map fun c => (c.1, ((c.2, []) : SequentVertex))

theorem rootsAt_append (l l' : List (Formula × Nat)) :
    rootsAt (l ++ l') = rootsAt l ++ rootsAt l' := List.map_append

theorem rootsAt_cons (c : Formula × Nat) (l : List (Formula × Nat)) :
    rootsAt (c :: l) = (c.1, ((c.2, []) : SequentVertex)) :: rootsAt l := rfl

theorem rootPlacement_eq_rootsAt : ∀ (Γ : List Formula) (k : Nat),
    rootPlacement Γ k = rootsAt (Γ.zipIdx k)
  | [], _ => rfl
  | A :: Γ, k => by
      rw [List.zipIdx_cons, rootsAt_cons, ← rootPlacement_eq_rootsAt Γ (k + 1)]
      rfl

theorem map_fst_rootsAt (l : List (Formula × Nat)) : (rootsAt l).map Prod.fst = l.map Prod.fst := by
  simp only [rootsAt, List.map_map]
  rfl

theorem rootsAt_apart {l : List (Formula × Nat)} (h : (l.map Prod.snd).Nodup) :
    PlacedApart (rootsAt l) := placedApart_roots l h

/-- **The indices of a list with its indices are distinct.** -/
theorem zipIdx_nodup (Γ : List Formula) (k : Nat) : ((Γ.zipIdx k).map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- **An isomorphism of lists has distinct indices.** -/
theorem ListIso.nodup {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : (σ.pos.map Prod.snd).Nodup :=
  ((σ.perm.map Prod.snd).nodup_iff).mpr (zipIdx_nodup Γ' 0)

/-- **The entries of a moved placement, one by one.** -/
theorem moves_getElem? {ρ : SiteRelocation} {Θ Θ' : Placement} (h : MovesPlacement ρ Θ Θ') :
    ∀ {i : Nat} {c c' : Formula × SequentVertex}, Θ[i]? = some c → Θ'[i]? = some c' →
      c.1 = c'.1 ∧ ρ.MovesBelow c.2 c'.2 := by
  induction h with
  | nil => intro i c c' hc; simp at hc
  | cons C hw t ih =>
      intro i c c' hc hc'
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hc'
          subst hc hc'
          exact ⟨rfl, hw⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hc hc'
          exact ih hc hc'

end Roots

/-! ## Naming the entries of an arrow -/

section Naming

open Classical in
/-- **A relocation that moves a placement onto another one**, when there is one. -/
noncomputable def moveRel (Θ Θ' : Placement) : SiteRelocation :=
  if h : ∃ ρ, MovesPlacement ρ Θ Θ' then Classical.choose h
  else SiteRelocation.reindex (fun n => n) fun h => h

theorem moveRel_moves {Θ Θ' : Placement} (h : ∃ ρ, MovesPlacement ρ Θ Θ') :
    MovesPlacement (moveRel Θ Θ') Θ Θ' := by
  unfold moveRel
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **An arrow over the root placement of a list, named by an indexed list `Q` of the same
objects**: relocated so that its `i`-th entry is at the root of index `Q[i].2`. -/
noncomputable def named (Q : List (Formula × Nat)) (f : RawConstellation signature) :
    RawConstellation signature :=
  (moveRel (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q)).relocate f

/-- **The relocation of a naming moves the root placement.** -/
theorem named_moves {Q : List (Formula × Nat)} (hQ : (Q.map Prod.snd).Nodup) :
    MovesPlacement (moveRel (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q))
      (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q) :=
  moveRel_moves (by
    obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement
      (by rw [map_fst_rootsAt, map_fst_rootsAt, List.zipIdx_map_fst])
      (rootsAt_apart (zipIdx_nodup _ 0)) (rootsAt_apart hQ) [] fun _ _ _ hc =>
        absurd hc List.not_mem_nil
    exact ⟨ρ, hρ⟩)

variable {Γ Γ' : List Formula} {Q : List (Formula × Nat)} {f f' : RawConstellation signature}

/-- **A named arrow is an arrow over its naming.** -/
theorem IsArrow.naming (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) : IsArrow (rootsAt Q) (named Q f) := by
  subst hQ
  exact hf.relocate (named_moves hn)

/-- **Naming by the indices themselves changes nothing.** -/
theorem named_zipIdx (hf : IsArrow (rootsAt Γ.zipIdx) f) (h : Γ' = Γ) :
    named Γ'.zipIdx f = f := by
  subst h
  have hm := named_moves (Q := Γ'.zipIdx) (zipIdx_nodup Γ' 0)
  unfold named
  rw [List.zipIdx_map_fst] at hm ⊢
  exact hm.relocate_self hf.mem.1.2

/-- **The relocation of a naming moves the root placement of the objects.** -/
theorem named_moves' {Γ : List Formula} {Q : List (Formula × Nat)} (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) :
    MovesPlacement (moveRel (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q)) (rootsAt Γ.zipIdx)
      (rootsAt Q) := by
  have e : rootsAt Γ.zipIdx = rootsAt (Q.map Prod.fst).zipIdx := by rw [hQ]
  rw [e]
  exact named_moves hn

/-- **A named arrow, relocated, is the arrow named by the new names**, on the nose. -/
theorem relocate_named {Γ : List Formula} {Q Q' : List (Formula × Nat)} {ρ : SiteRelocation}
    {f : RawConstellation signature} (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ)
    (hQ' : Q'.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup) (hn' : (Q'.map Prod.snd).Nodup)
    (h : MovesPlacement ρ (rootsAt Q) (rootsAt Q')) : ρ.relocate (named Q f) = named Q' f := by
  unfold named
  rw [SiteRelocation.relocate_comp]
  exact ((named_moves' hQ hn).comp h).relocate_eq (named_moves' hQ' hn') hf.mem.1.2

/-- **A named arrow, with one of its entries brought first.** -/
theorem IsArrow.naming_front {Γ : List Formula} {f : RawConstellation signature}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) {P₁ P₂ : List (Formula × Nat)} {C : Formula} {k : Nat}
    (hQ : (P₁ ++ (C, k) :: P₂).map Prod.fst = Γ) (hn : ((P₁ ++ (C, k) :: P₂).map Prod.snd).Nodup) :
    IsArrow ((C, ((k, []) : SequentVertex)) :: rootsAt (P₁ ++ P₂)) (named (P₁ ++ (C, k) :: P₂) f) :=
  (hf.naming hQ hn).perm (by
    rw [rootsAt_append, rootsAt_cons, rootsAt_append]
    exact List.perm_middle)

/-- **And with two of them.** -/
theorem IsArrow.naming_front₂ {Γ : List Formula} {f : RawConstellation signature}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) {P₁ P₂ P₃ : List (Formula × Nat)} {C D : Formula}
    {k l : Nat} (hQ : (P₁ ++ (C, k) :: (P₂ ++ (D, l) :: P₃)).map Prod.fst = Γ)
    (hn : ((P₁ ++ (C, k) :: (P₂ ++ (D, l) :: P₃)).map Prod.snd).Nodup) :
    IsArrow ((C, ((k, []) : SequentVertex)) :: (D, ((l, []) : SequentVertex)) ::
      rootsAt (P₁ ++ (P₂ ++ P₃))) (named (P₁ ++ (C, k) :: (P₂ ++ (D, l) :: P₃)) f) :=
  (hf.naming hQ hn).perm (by
    rw [rootsAt_append, rootsAt_cons, rootsAt_append, rootsAt_cons, rootsAt_append,
      rootsAt_append]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.append_assoc]
    exact List.perm_middle.trans (List.Perm.cons _ (List.Perm.of_eq (List.append_assoc _ _ _))))

/-- **And with two of them, the second one first.** -/
theorem IsArrow.naming_front₂' {Γ : List Formula} {f : RawConstellation signature}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) {P₁ P₂ P₃ : List (Formula × Nat)} {C D : Formula}
    {k l : Nat} (hQ : (P₁ ++ (C, k) :: (P₂ ++ (D, l) :: P₃)).map Prod.fst = Γ)
    (hn : ((P₁ ++ (C, k) :: (P₂ ++ (D, l) :: P₃)).map Prod.snd).Nodup) :
    IsArrow ((D, ((l, []) : SequentVertex)) :: (C, ((k, []) : SequentVertex)) ::
      rootsAt (P₁ ++ (P₂ ++ P₃))) (named (P₁ ++ (C, k) :: (P₂ ++ (D, l) :: P₃)) f) :=
  (hf.naming_front₂ hQ hn).perm (List.Perm.swap _ _ _)

/-- **Four cut entries before three groups of roots, apart.** -/
theorem rootsAt_apart_cut₄ {A B C D : Formula} {a b c d : Nat} {X Y Z : List (Formula × Nat)}
    (h : (a :: b :: c :: d :: (X ++ (Y ++ Z)).map Prod.snd).Nodup) :
    PlacedApart ((A, ((a, []) : SequentVertex)) :: (B, ((b, []) : SequentVertex)) ::
      (C, ((c, []) : SequentVertex)) :: (D, ((d, []) : SequentVertex)) ::
      (rootsAt X ++ (rootsAt Y ++ rootsAt Z))) := by
  have := rootsAt_apart (l := (A, a) :: (B, b) :: (C, c) :: (D, d) :: (X ++ (Y ++ Z)))
    (by simpa using h)
  simpa only [rootsAt_append, rootsAt_cons] using this

/-- **Two cut entries before two groups of roots, apart.** -/
theorem rootsAt_apart_cut₂ {A B : Formula} {a b : Nat} {X Y : List (Formula × Nat)}
    (h : (a :: b :: (X ++ Y).map Prod.snd).Nodup) :
    PlacedApart ((A, ((a, []) : SequentVertex)) :: (B, ((b, []) : SequentVertex)) ::
      (rootsAt X ++ rootsAt Y)) := by
  have := rootsAt_apart (l := (A, a) :: (B, b) :: (X ++ Y)) (by simpa using h)
  simpa only [rootsAt_append, rootsAt_cons] using this

/-- **Three entries before roots, apart.** -/
theorem rootsAt_apart_cut₃ {A B C : Formula} {a b c : Nat} {X : List (Formula × Nat)}
    (h : (a :: b :: c :: X.map Prod.snd).Nodup) :
    PlacedApart ((A, ((a, []) : SequentVertex)) :: (B, ((b, []) : SequentVertex)) ::
      (C, ((c, []) : SequentVertex)) :: rootsAt X) :=
  rootsAt_apart (l := (A, a) :: (B, b) :: (C, c) :: X) (by simpa using h)

/-- **A moved placement has as many entries.** -/
theorem moves_length {ρ : SiteRelocation} {Θ Θ' : Placement} (h : MovesPlacement ρ Θ Θ') :
    Θ.length = Θ'.length := by
  have := congrArg List.length h.map_fst
  simpa using this

/-- **A relocation that moves the root placement of `Γ'` onto `rootsAt Q` moves every reordering of
it onto the same reordering of `Q`.** -/
theorem moves_renameBy {ρ : SiteRelocation} {Γ' : List Formula} {Q : List (Formula × Nat)}
    (h : MovesPlacement ρ (rootsAt Γ'.zipIdx) (rootsAt Q)) :
    ∀ {Ξ : List (Formula × Nat)}, (∀ c ∈ Ξ, c ∈ Γ'.zipIdx) →
      MovesPlacement ρ (rootsAt Ξ) (rootsAt (Ξ.map (ListIso.renameBy Q)))
  | [], _ => .nil
  | (C, k) :: Ξ, hΞ => by
      have hc := hΞ (C, k) List.mem_cons_self
      obtain ⟨-, hk, hC⟩ := List.mem_zipIdx hc
      have hlen : Γ'.length = Q.length := by
        have := moves_length h
        simpa [rootsAt] using this
      have hkQ : k < Q.length := by omega
      have e₁ : (rootsAt Γ'.zipIdx)[k]? = some (Γ'[k]'(by omega), ((k, []) : SequentVertex)) := by
        simp [rootsAt, List.getElem?_zipIdx, List.getElem?_eq_getElem (show k < Γ'.length by omega)]
      have e₂ : (rootsAt Q)[k]? = some ((Q[k]'hkQ).1, (((Q[k]'hkQ).2, []) : SequentVertex)) := by
        simp [rootsAt, List.getElem?_eq_getElem hkQ]
      obtain ⟨-, hw⟩ := moves_getElem? h e₁ e₂
      have e₃ : ListIso.renameBy Q (C, k) = (C, (Q[k]'hkQ).2) := by
        simp [ListIso.renameBy, List.getElem?_eq_getElem hkQ]
      rw [List.map_cons, e₃, rootsAt_cons, rootsAt_cons]
      exact .cons C hw (moves_renameBy h fun c hc => hΞ c (List.mem_cons_of_mem _ hc))

variable {Γ Γ' : List Formula} {Q : List (Formula × Nat)} {f : RawConstellation signature}

/-- **Renaming keeps the objects.** -/
theorem map_fst_renameBy (Ξ Q : List (Formula × Nat)) :
    (Ξ.map (ListIso.renameBy Q)).map Prod.fst = Ξ.map Prod.fst := by
  rw [List.map_map]
  rfl

/-- **A permutation of `Γ'`, renamed by a naming of `Γ'`, is a reordering of the naming.** -/
theorem renameBy_perm (σ : ListIso Γ Γ') (hQ : Q.map Prod.fst = Γ') :
    (σ.pos.map (ListIso.renameBy Q)).Perm Q := by
  have h := σ.perm.map (ListIso.renameBy Q)
  have e : (Γ'.zipIdx).map (ListIso.renameBy Q) = Q := by
    have := ListIso.zipIdx_map_renameBy Γ' [] Q [] hQ
    simpa using this
  rwa [e] at h

/-- **Naming twice is naming once**, on the nose: an arrow moved by a permutation `σ`, then named by
`Q`, is the arrow named by `σ` renamed through `Q`. -/
theorem named_named (σ : ListIso Γ Γ') (hf : IsArrow (rootsAt Γ.zipIdx) f)
    (hQ : Q.map Prod.fst = Γ') (hn : (Q.map Prod.snd).Nodup) :
    named Q (named σ.pos f) = named (σ.pos.map (ListIso.renameBy Q)) f := by
  have h₁ : MovesPlacement (moveRel (rootsAt (σ.pos.map Prod.fst).zipIdx) (rootsAt σ.pos))
      (rootsAt Γ.zipIdx) (rootsAt σ.pos) := by
    have e : rootsAt Γ.zipIdx = rootsAt (σ.pos.map Prod.fst).zipIdx := by rw [σ.fst]
    rw [e]
    exact named_moves σ.nodup
  have h₂ : MovesPlacement (moveRel (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q))
      (rootsAt σ.pos) (rootsAt (σ.pos.map (ListIso.renameBy Q))) := by
    have := named_moves hn
    rw [hQ] at this ⊢
    exact moves_renameBy this fun c hc => σ.perm.mem_iff.mp hc
  have hn' : ((σ.pos.map (ListIso.renameBy Q)).map Prod.snd).Nodup :=
    ((renameBy_perm σ hQ).map Prod.snd).nodup_iff.mpr hn
  have h₃ : MovesPlacement (moveRel (rootsAt ((σ.pos.map (ListIso.renameBy Q)).map Prod.fst).zipIdx)
      (rootsAt (σ.pos.map (ListIso.renameBy Q)))) (rootsAt Γ.zipIdx)
      (rootsAt (σ.pos.map (ListIso.renameBy Q))) := by
    have e : rootsAt Γ.zipIdx =
        rootsAt ((σ.pos.map (ListIso.renameBy Q)).map Prod.fst).zipIdx := by
      rw [map_fst_renameBy, σ.fst]
    rw [e]
    exact named_moves hn'
  unfold named
  rw [SiteRelocation.relocate_comp]
  exact (h₁.comp h₂).relocate_eq h₃ hf.mem.1.2

/-- **The cut entry of a placement, brought first**: a relocation that moves a placement with an
entry in the middle moves it with that entry first. -/
theorem moves_cut_front {ρ : SiteRelocation} :
    ∀ {P₁ P₂ Q₁ Q₂ : Placement} {x y : Formula × SequentVertex},
      MovesPlacement ρ (P₁ ++ x :: P₂) (Q₁ ++ y :: Q₂) → P₁.length = Q₁.length →
        MovesPlacement ρ (x :: (P₁ ++ P₂)) (y :: (Q₁ ++ Q₂))
  | [], _, [], _, _, _, h, _ => h
  | [], _, _ :: _, _, _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, _, _, hl => by simp at hl
  | (C, w) :: P₁, P₂, (C', w') :: Q₁, Q₂, x, y, h, hl => by
      cases h with
      | cons _ hw t =>
        have ih := moves_cut_front t (by simpa using hl)
        cases ih with
        | cons D hx t' => exact .cons D hx (.cons C hw t')

end Naming

/-! ## The composition -/

section Names

/-- **The index of the first cut entry of a composite**, past the indices of its entries. -/
def cutIdx (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) : Nat :=
  Δ₁.length + Δ₂.length + Ψ₁.length + Ψ₂.length

/-- **The naming of `f`'s entries in a composite**: `Δ₁` and `Δ₂` at the first roots, `A` at the
first cut index. -/
def leftNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) : List (Formula × Nat) :=
  Δ₁.zipIdx ++ (A, cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) :: Δ₂.zipIdx Δ₁.length

/-- **The naming of `g`'s entries**: `Ψ₁` and `Ψ₂` after `Δ₁, Δ₂`, and `A•` at the next cut
index. -/
def rightNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) : List (Formula × Nat) :=
  Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++ (A.dual, cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1) ::
    Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)

end Names

/-- **Distinct indices**, for lists built from lists with their indices and single entries: the
membership conditions are linear, and `omega` decides them. -/
local macro "idx_nodup" : tactic => `(tactic| (
  simp only [List.map_append, List.map_cons, List.map_nil, List.zipIdx_map_snd, List.nodup_append,
    List.nodup_cons, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
    List.nodup_nil, or_false, not_false_eq_true, and_true, true_and, List.length_append,
    List.length_cons, List.length_nil, cutIdx]
  repeat' (first | exact List.nodup_range' | apply And.intro)
  all_goals first | exact List.nodup_range' | (intro a ha b hb; omega) | omega))

/-- **Equal namings**: lists built from lists with their indices and single entries, equal once
flattened, with offsets that `omega` identifies. -/
local macro "names_eq" : tactic => `(tactic| (
  simp only [List.zipIdx_append, List.append_assoc, List.cons_append, List.nil_append,
    List.length_append, List.length_cons, List.length_nil, List.zipIdx_nil, List.append_nil,
    rightNames, leftNames, cutIdx, Nat.zero_add]
  repeat' (first | rfl | (congr 1 <;> try omega))))

section Composition

theorem map_fst_leftNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂).map Prod.fst = Δ₁ ++ A :: Δ₂ := by
  simp [leftNames]

theorem map_fst_rightNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂).map Prod.fst = Ψ₁ ++ A.dual :: Ψ₂ := by
  simp [rightNames]

theorem leftNames_nodup (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    ((leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂).map Prod.snd).Nodup := by
  unfold leftNames cutIdx
  idx_nodup

theorem rightNames_nodup (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    ((rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂).map Prod.snd).Nodup := by
  unfold rightNames cutIdx
  idx_nodup

/-- **The root placement of a composite list**, in four segments. -/
theorem zipIdx_four (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) :
    (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂).zipIdx = Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++
      Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++ Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length) := by
  simp only [List.zipIdx_append, List.length_append, Nat.zero_add]

/-- The configuration of a composite: the two cut entries first. -/
theorem repComp_apart (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    PlacedApart ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
      (A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
      (rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++
        rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
          Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)))) := by
  rw [← rootsAt_append, ← rootsAt_cons (A, cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1),
    ← rootsAt_cons (A, cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)]
  refine rootsAt_apart ?_
  unfold cutIdx
  idx_nodup

theorem rootsAt_leftNames_perm (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    (rootsAt (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)).Perm ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
      rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length)) := by
  rw [leftNames, rootsAt_append, rootsAt_cons, rootsAt_append]
  exact List.perm_middle

theorem rootsAt_rightNames_perm (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    (rootsAt (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)).Perm
      ((A.dual, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
        rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
          Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length))) := by
  rw [rightNames, rootsAt_append, rootsAt_cons, rootsAt_append]
  exact List.perm_middle

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composite of two representatives**, Shulman's `g ∘^r_A f`: `f` over `Δ₁, A, Δ₂` and `g`
over `Ψ₁, A•, Ψ₂`, named so that their other entries are at the roots of `Δ₁, Δ₂, Ψ₁, Ψ₂` in this
order and the two cut entries at the next two roots, then cut. -/
noncomputable def repComp (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula)
    (g f : RawConstellation signature) : RawConstellation signature :=
  wiredCut hMGU A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])
    (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f) (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g)

/-- **The composite, with its operands named at its roots.** -/
theorem repComp_eq (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (g f : RawConstellation signature) :
    repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f = wiredCut hMGU A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])
      (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f)
      (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g) := rfl

variable {Over : Placement → RawConstellation signature → Prop} (K : ClosedClass hMGU Over)
  {A : Formula} {Γ Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula} {Q : List (Formula × Nat)}
  {f g : RawConstellation signature}

include K in
/-- **A named arrow of the class is an arrow of the class over its naming.** -/
theorem ClosedClass.named_over (hf : Over (rootPlacement Γ 0) f) (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) : Over (rootsAt Q) (named Q f) := by
  subst hQ
  rw [rootPlacement_eq_rootsAt] at hf
  exact K.relocate (named_moves hn) hf

include K in
/-- **The composite of two arrows of the class is an arrow of the class.** -/
theorem repComp_mem (hg : Over (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    (hf : Over (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f) :
    Over (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) := by
  have hF := K.perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hG := K.perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have h := K.comp (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) hF hG
  rw [rootPlacement_eq_rootsAt, zipIdx_four, rootsAt_append, rootsAt_append, rootsAt_append]
  rw [rootsAt_append, rootsAt_append, ← List.append_assoc] at h
  exact h

/-- **Sublists of distinct indices.** -/
theorem nodup_four_left {l₁ l₂ l₃ l₄ : List Nat} {w v : Nat}
    (h : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v]).Nodup) : (l₁ ++ w :: l₂).Nodup := by
  have p : (l₁ ++ w :: l₂).Perm (l₁ ++ l₂ ++ [w]) :=
    List.perm_middle.trans (List.perm_append_comm (l₁ := [w]) (l₂ := l₁ ++ l₂))
  refine p.nodup_iff.mpr (h.sublist ?_)
  have e : l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v] = (l₁ ++ l₂) ++ ((l₃ ++ l₄) ++ [w, v]) := by simp
  rw [e]
  exact (List.Sublist.refl _).append ((List.Sublist.cons_cons w (List.nil_sublist [v])).trans
    (List.sublist_append_right _ _))

theorem nodup_four_right {l₁ l₂ l₃ l₄ : List Nat} {w v : Nat}
    (h : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v]).Nodup) : (l₃ ++ v :: l₄).Nodup := by
  have p : (l₃ ++ v :: l₄).Perm (l₃ ++ l₄ ++ [v]) :=
    List.perm_middle.trans (List.perm_append_comm (l₁ := [v]) (l₂ := l₃ ++ l₄))
  refine p.nodup_iff.mpr (h.sublist ?_)
  have e : l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v] = (l₁ ++ l₂) ++ ((l₃ ++ l₄) ++ [w, v]) := by simp
  rw [e]
  exact ((List.Sublist.refl _).append (List.Sublist.cons w (List.Sublist.refl [v]))).trans
    (List.sublist_append_right _ _)

theorem nodup_four {l₁ l₂ l₃ l₄ : List Nat} {w v : Nat}
    (h : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v]).Nodup) : (l₁ ++ l₂ ++ l₃ ++ l₄).Nodup :=
  h.sublist (List.sublist_append_left _ _)

theorem nodup_four_cut {l₁ l₂ l₃ l₄ : List Nat} {w v : Nat}
    (h : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v]).Nodup) :
    (w :: v :: ((l₁ ++ l₂) ++ (l₃ ++ l₄))).Nodup := by
  have p : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ [w, v]).Perm (w :: v :: ((l₁ ++ l₂) ++ (l₃ ++ l₄))) := by
    refine List.perm_append_comm.trans (List.Perm.of_eq ?_)
    simp
  exact p.nodup_iff.mp h

/-- **The composite, named** (Shulman's composition is independent of the choices): the composite of
two representatives, read at any naming `Q₁, Q₂, Q₃, Q₄` of its entries, is the wired cut of the two
representatives named accordingly, with their cut entries at any two other indices `w` and `v`, up
to the sites of plain rays. By (EQ). -/
theorem named_repComp (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    {Q₁ Q₂ Q₃ Q₄ : List (Formula × Nat)} (h₁ : Q₁.map Prod.fst = Δ₁) (h₂ : Q₂.map Prod.fst = Δ₂)
    (h₃ : Q₃.map Prod.fst = Ψ₁) (h₄ : Q₄.map Prod.fst = Ψ₂) {w v : Nat}
    (hn : ((Q₁ ++ Q₂ ++ Q₃ ++ Q₄).map Prod.snd ++ [w, v]).Nodup) :
    PlainSiteEquivalent (named (Q₁ ++ Q₂ ++ Q₃ ++ Q₄) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f))
      (wiredCut hMGU A (w, []) (v, []) (named (Q₁ ++ (A, w) :: Q₂) f)
        (named (Q₃ ++ (A.dual, v) :: Q₄) g)) := by
  simp only [List.map_append] at hn
  have nf : ((Q₁ ++ (A, w) :: Q₂).map Prod.snd).Nodup := by
    simpa using nodup_four_left hn
  have ng : ((Q₃ ++ (A.dual, v) :: Q₄).map Prod.snd).Nodup := by
    simpa using nodup_four_right hn
  have nq : ((Q₁ ++ Q₂ ++ Q₃ ++ Q₄).map Prod.snd).Nodup := by
    simpa using nodup_four hn
  have mf : (Q₁ ++ (A, w) :: Q₂).map Prod.fst = Δ₁ ++ A :: Δ₂ := by simp [h₁, h₂]
  have mg : (Q₃ ++ (A.dual, v) :: Q₄).map Prod.fst = Ψ₁ ++ A.dual :: Ψ₂ := by simp [h₃, h₄]
  have mq : (Q₁ ++ Q₂ ++ Q₃ ++ Q₄).map Prod.fst = Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂ := by simp [h₁, h₂, h₃, h₄]
  have hF := hf.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)
  have hG := hg.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)
  -- the relocations of the two operands
  obtain ⟨σ₁, hσ₁, -⟩ := exists_movesPlacement (Θ := rootsAt (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (Θ' := rootsAt (Q₁ ++ (A, w) :: Q₂))
    (by rw [map_fst_rootsAt, map_fst_rootsAt, map_fst_leftNames, mf]) hF.apart (rootsAt_apart nf)
    [] fun _ _ _ hc => absurd hc List.not_mem_nil
  obtain ⟨σ₂, hσ₂, -⟩ := exists_movesPlacement (Θ := rootsAt (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (Θ' := rootsAt (Q₃ ++ (A.dual, v) :: Q₄))
    (by rw [map_fst_rootsAt, map_fst_rootsAt, map_fst_rightNames, mg]) hG.apart (rootsAt_apart ng)
    [] fun _ _ _ hc => absurd hc List.not_mem_nil
  have e₁ := relocate_named hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) mf
    (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) nf hσ₁
  have e₂ := relocate_named hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) mg
    (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) ng hσ₂
  -- the cut entries first
  have k₁ : MovesPlacement σ₁ ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
      rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length)) ((A, ((w, []) : SequentVertex)) ::
      rootsAt (Q₁ ++ Q₂)) := by
    rw [leftNames, rootsAt_append, rootsAt_cons, rootsAt_append, rootsAt_cons] at hσ₁
    rw [rootsAt_append, rootsAt_append]
    exact moves_cut_front hσ₁ (by simp [rootsAt, ← h₁])
  have k₂ : MovesPlacement σ₂ ((A.dual, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
      rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
        Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length))) ((A.dual, ((v, []) : SequentVertex)) ::
      rootsAt (Q₃ ++ Q₄)) := by
    rw [rightNames, rootsAt_append, rootsAt_cons, rootsAt_append, rootsAt_cons] at hσ₂
    rw [rootsAt_append, rootsAt_append]
    exact moves_cut_front hσ₂ (by simp [rootsAt, ← h₃])
  have k₃ : MovesPlacement (moveRel (rootsAt ((Q₁ ++ Q₂ ++ Q₃ ++ Q₄).map Prod.fst).zipIdx)
      (rootsAt (Q₁ ++ Q₂ ++ Q₃ ++ Q₄)))
      (rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++ rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
        Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)))
      (rootsAt (Q₁ ++ Q₂) ++ rootsAt (Q₃ ++ Q₄)) := by
    have e₁ : rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++
        rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
          Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)) =
        rootsAt (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂).zipIdx := by
      rw [zipIdx_four]
      simp [rootsAt_append]
    have e₂ : rootsAt (Q₁ ++ Q₂) ++ rootsAt (Q₃ ++ Q₄) = rootsAt (Q₁ ++ Q₂ ++ Q₃ ++ Q₄) := by
      simp [rootsAt_append]
    rw [e₁, e₂]
    exact named_moves' mq nq
  have hap' : PlacedApart ((A, ((w, []) : SequentVertex)) :: (A, ((v, []) : SequentVertex)) ::
      (rootsAt (Q₁ ++ Q₂) ++ rootsAt (Q₃ ++ Q₄))) := by
    rw [← rootsAt_append, ← rootsAt_cons (A, v), ← rootsAt_cons (A, w)]
    exact rootsAt_apart (by simpa using nodup_four_cut hn)
  have key := comp_equivariant hMGU (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) hap'
    (hF.perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (hG.perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)) k₁ k₂ k₃
  rw [e₁, e₂] at key
  exact key.symm

/-- **The composite, named**, with the namings given by equations, so that each can be read in the
form that the next step needs. -/
theorem named_repComp' (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    {Q Qf Qg Q₁ Q₂ Q₃ Q₄ : List (Formula × Nat)} {w v : Nat} (h₁ : Q₁.map Prod.fst = Δ₁)
    (h₂ : Q₂.map Prod.fst = Δ₂) (h₃ : Q₃.map Prod.fst = Ψ₁) (h₄ : Q₄.map Prod.fst = Ψ₂)
    (hQ : Q = Q₁ ++ Q₂ ++ Q₃ ++ Q₄) (hQf : Qf = Q₁ ++ (A, w) :: Q₂)
    (hQg : Qg = Q₃ ++ (A.dual, v) :: Q₄)
    (hn : ((Q₁ ++ Q₂ ++ Q₃ ++ Q₄).map Prod.snd ++ [w, v]).Nodup) :
    PlainSiteEquivalent (named Q (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f))
      (wiredCut hMGU A (w, []) (v, []) (named Qf f) (named Qg g)) := by
  subst hQ hQf hQg
  exact named_repComp hMGU hg hf h₁ h₂ h₃ h₄ hn

/-- **A composite of arrows is an arrow.** -/
theorem isArrow_repComp (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    IsArrow (rootsAt (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂).zipIdx) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) := by
  rw [← rootPlacement_eq_rootsAt] at hg hf ⊢
  exact repComp_mem hMGU (isArrow_closed hMGU) hg hf

/-- **An arrow over a list is an arrow over an equal list.** -/
theorem isArrow_of_eq {Γ Γ' : List Formula} {f : RawConstellation signature}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) (h : Γ = Γ') : IsArrow (rootsAt Γ'.zipIdx) f := by
  subst h
  exact hf

/-- **The composite, renamed**: the same as `named_repComp'` for the composite at its own roots. -/
theorem repComp_renamed (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    {Qf Qg Q₁ Q₂ Q₃ Q₄ : List (Formula × Nat)} {w v : Nat} (h₁ : Q₁.map Prod.fst = Δ₁)
    (h₂ : Q₂.map Prod.fst = Δ₂) (h₃ : Q₃.map Prod.fst = Ψ₁) (h₄ : Q₄.map Prod.fst = Ψ₂)
    (hQ : (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂).zipIdx = Q₁ ++ Q₂ ++ Q₃ ++ Q₄) (hQf : Qf = Q₁ ++ (A, w) :: Q₂)
    (hQg : Qg = Q₃ ++ (A.dual, v) :: Q₄)
    (hn : ((Q₁ ++ Q₂ ++ Q₃ ++ Q₄).map Prod.snd ++ [w, v]).Nodup) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (wiredCut hMGU A (w, []) (v, []) (named Qf f) (named Qg g)) := by
  have e := named_zipIdx (isArrow_repComp (hMGU := hMGU) hg hf) (Γ' := Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) rfl
  rw [← e]
  exact named_repComp' hMGU hg hf h₁ h₂ h₃ h₄ hQ hQf hQg hn

end Composition

/-! ## Shulman's hom-sets and operations -/

section Hom

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Over : Placement → RawConstellation signature → Prop} (K : ClosedClass hMGU Over)

/-- **Shulman's `P(; Γ)`**: the arrows of the class over the root placement of `Γ`, up to the
equality. -/
abbrev Hom (Γ : List Formula) : Type := K.laws.Arrows (rootPlacement Γ 0)

variable {Γ Γ' : List Formula} {f g : RawConstellation signature}

include K in
theorem ClosedClass.isArrow (hf : Over (rootPlacement Γ 0) f) : IsArrow (rootsAt Γ.zipIdx) f := by
  rw [← rootPlacement_eq_rootsAt]
  exact K.arrow hf

include K in
/-- **A permuted arrow of the class is an arrow of the class.** -/
theorem ClosedClass.act_mem (σ : ListIso Γ Γ') (hf : Over (rootPlacement Γ 0) f) :
    Over (rootPlacement Γ' 0) (named σ.pos f) := by
  rw [rootPlacement_eq_rootsAt]
  exact K.perm (σ.perm.map _) (ClosedClass.named_over hMGU K hf σ.fst σ.nodup)

/-- **The action of a permutation**: the arrow named by the permutation. -/
noncomputable def homAct (σ : ListIso Γ Γ') : Hom hMGU K Γ → Hom hMGU K Γ' :=
  Quotient.lift (fun f => K.laws.cls (ClosedClass.act_mem hMGU K σ f.2)) fun _ _ e =>
    K.laws.cls_eq _ _ (PlainSiteEquivalent.relocate _ e)

/-- **Shulman's composition `∘^r_A`**, from `P(; Ψ₁, A•, Ψ₂) × P(; Δ₁, A, Δ₂)` to
`P(; Δ₁, Δ₂, Ψ₁, Ψ₂)`. -/
noncomputable def homComp (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    Hom hMGU K (Ψ₁ ++ A.dual :: Ψ₂) → Hom hMGU K (Δ₁ ++ A :: Δ₂) →
      Hom hMGU K (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun g f => K.laws.cls (repComp_mem hMGU K g.2 f.2)) fun _ _ _ _ eg ef =>
    K.laws.cls_eq _ _ (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.relocate _ ef)
      (PlainSiteEquivalent.relocate _ eg))

/-- **Shulman's identity `1^r_A ∈ P(; A, A•)`**: the canonical identity at the roots, for a class
that has it. -/
noncomputable def homIdent
    (hid : ∀ A : Formula, Over (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, [])))
    (A : Formula) : Hom hMGU K [A, A.dual] :=
  K.laws.cls (hid A)

variable {K}

theorem homAct_cls (σ : ListIso Γ Γ') (hf : Over (rootPlacement Γ 0) f) :
    homAct hMGU K σ (K.laws.cls hf) = K.laws.cls (ClosedClass.act_mem hMGU K σ hf) := rfl

theorem homComp_cls (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (hg : Over (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    (hf : Over (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f) :
    homComp hMGU K A (K.laws.cls hg) (K.laws.cls hf) = K.laws.cls (repComp_mem hMGU K hg hf) := rfl

/-- **The action is functorial: the identity permutation.** -/
theorem homAct_refl (a : Hom hMGU K Γ) : homAct hMGU K (ListIso.refl Γ) a = a := by
  refine K.laws.arrows_ind (fun f hf => ?_) a
  refine K.laws.cls_eq (ClosedClass.act_mem hMGU K _ hf) hf ?_
  show PlainSiteEquivalent (named Γ.zipIdx f) f
  rw [named_zipIdx (ClosedClass.isArrow hMGU K hf) rfl]
  exact PlainSiteEquivalent.refl _

/-- **And composition.** -/
theorem homAct_trans {Γ'' : List Formula} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'')
    (a : Hom hMGU K Γ) :
    homAct hMGU K (σ.trans τ) a = homAct hMGU K τ (homAct hMGU K σ a) := by
  refine K.laws.arrows_ind (fun f hf => ?_) a
  refine K.laws.cls_eq (ClosedClass.act_mem hMGU K _ hf)
    (ClosedClass.act_mem hMGU K τ (ClosedClass.act_mem hMGU K σ hf)) ?_
  show PlainSiteEquivalent (named (σ.pos.map (renameBy τ.pos)) f) (named τ.pos (named σ.pos f))
  rw [named_named σ (ClosedClass.isArrow hMGU K hf) τ.fst τ.nodup]
  exact PlainSiteEquivalent.refl _

/-- **The identity permutation of equal lists changes no representative.** -/
theorem homAct_ofEq (h : Γ = Γ') (hf : Over (rootPlacement Γ 0) f) :
    homAct hMGU K (ListIso.ofEq h) (K.laws.cls hf) =
      K.laws.cls (show Over (rootPlacement Γ' 0) f by rw [← h]; exact hf) := by
  refine K.laws.cls_eq (ClosedClass.act_mem hMGU K _ hf) _ ?_
  show PlainSiteEquivalent (named Γ'.zipIdx f) f
  rw [named_zipIdx (ClosedClass.isArrow hMGU K hf) h.symm]
  exact PlainSiteEquivalent.refl _

end Hom

/-! ## The axioms, on representatives -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ Ω₃ Λ₁ Λ₂ : List Formula}
  {f g h : RawConstellation signature}

/-- **The clause on composites, on representatives**: `g ∘_A f` and `(f ∘_{A•} g)^τ`. By (CO). -/
theorem repComp_composites (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (named (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos
        (repComp hMGU A.dual Δ₁ Δ₂ Ψ₁ Ψ₂ (named (Δ₁ ++ A.dual.dual :: Δ₂).zipIdx f) g)) := by
  rw [named_zipIdx hf (by rw [Formula.dual_dual])]
  have hF := isArrow_of_eq hf (show _ = Δ₁ ++ A.dual.dual :: Δ₂ by rw [Formula.dual_dual])
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ k, k = d₂ + Ψ₁.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = p₁ + Ψ₂.length := ⟨_, rfl⟩
  have eL := repComp_renamed (hMGU := hMGU) hg hf (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Ψ₁.zipIdx d₂) (Q₄ := Ψ₂.zipIdx p₁) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eR := named_repComp' (hMGU := hMGU) hF hg (Q := (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos)
    (Q₁ := Ψ₁.zipIdx d₂) (Q₂ := Ψ₂.zipIdx p₁) (Q₃ := Δ₁.zipIdx) (Q₄ := Δ₂.zipIdx Δ₁.length)
    (Qg := Δ₁.zipIdx ++ (A, n) :: Δ₂.zipIdx Δ₁.length) (w := n + 1) (v := n)
    (by simp) (by simp) (by simp) (by simp)
    (by simp only [ListIso.composites, ListIso.cast, ListIso.swap]; names_eq) rfl
    (by rw [Formula.dual_dual]) (by idx_nodup)
  refine eL.trans ((PlainSiteEquivalent.of_equivalent (comp_comm hMGU
    (rootsAt_apart_cut₂ (by idx_nodup)) (hf.naming_front (by simp) (by idx_nodup))
    (hg.naming_front (by simp) (by idx_nodup)))).trans eR.symm)

/-- **(2.4), `(h ∘_B g) ∘_A f = h ∘_B (g ∘_A f)`, with `B` after `A•` in `g`, on representatives.**
By (A1). -/
theorem repComp_assoc_after (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: (Ψ₂ ++ B :: Ψ₃)).zipIdx) g)
    (hh : IsArrow (rootsAt (Ω₁ ++ B.dual :: Ω₂).zipIdx) h) :
    PlainSiteEquivalent
      (repComp hMGU A Ψ₁ (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂) Δ₁ Δ₂
        (named (Ψ₁ ++ A.dual :: (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂)).zipIdx
          (repComp hMGU B Ω₁ Ω₂ (Ψ₁ ++ A.dual :: Ψ₂) Ψ₃ h
            (named ((Ψ₁ ++ A.dual :: Ψ₂) ++ B :: Ψ₃).zipIdx g))) f)
      (named (Δ₁ ++ Δ₂ ++ Ψ₁ ++ (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂)).zipIdx
        (repComp hMGU B Ω₁ Ω₂ (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) Ψ₃ h
          (named ((Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) ++ B :: Ψ₃).zipIdx
            (repComp hMGU A Ψ₁ (Ψ₂ ++ B :: Ψ₃) Δ₁ Δ₂ g f)))) := by
  have hg₁ := isArrow_of_eq hg (show _ = (Ψ₁ ++ A.dual :: Ψ₂) ++ B :: Ψ₃ by simp)
  have hY := isArrow_repComp (hMGU := hMGU) hh hg₁
  have hW := isArrow_repComp (hMGU := hMGU) hg hf
  rw [named_zipIdx hg (by simp), named_zipIdx hY (by simp), named_zipIdx hW (by simp)]
  have hY₁ := isArrow_of_eq hY (show _ = Ψ₁ ++ A.dual :: (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂) by simp)
  have hW₁ := isArrow_of_eq hW (show _ = (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) ++ B :: Ψ₃ by simp)
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ k, k = d₂ + Ψ₁.length := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ k, k = p₁ + Ψ₂.length := ⟨_, rfl⟩
  obtain ⟨p₃, hp₃⟩ : ∃ k, k = p₂ + Ψ₃.length := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ k, k = p₃ + Ω₁.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = o₁ + Ω₂.length := ⟨_, rfl⟩
  have eL₁ := repComp_renamed (hMGU := hMGU) hY₁ hf (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Ψ₁.zipIdx d₂)
    (Q₄ := Ψ₂.zipIdx p₁ ++ Ψ₃.zipIdx p₂ ++ Ω₁.zipIdx p₃ ++ Ω₂.zipIdx o₁)
    (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eL₂ := named_repComp' (hMGU := hMGU) hh hg₁
    (Q := Ψ₁.zipIdx d₂ ++ (A.dual, n + 1) ::
      (Ψ₂.zipIdx p₁ ++ Ψ₃.zipIdx p₂ ++ Ω₁.zipIdx p₃ ++ Ω₂.zipIdx o₁))
    (Q₁ := Ψ₁.zipIdx d₂ ++ (A.dual, n + 1) :: Ψ₂.zipIdx p₁) (Q₂ := Ψ₃.zipIdx p₂)
    (Q₃ := Ω₁.zipIdx p₃) (Q₄ := Ω₂.zipIdx o₁)
    (Qf := Ψ₁.zipIdx d₂ ++ (A.dual, n + 1) :: (Ψ₂.zipIdx p₁ ++ (B, n + 2) :: Ψ₃.zipIdx p₂))
    (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) rfl (by idx_nodup)
  have eR₁ := named_repComp' (hMGU := hMGU) hh hW₁
    (Q := (Δ₁ ++ Δ₂ ++ Ψ₁ ++ (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂)).zipIdx)
    (Q₁ := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ψ₁.zipIdx d₂ ++ Ψ₂.zipIdx p₁)
    (Q₂ := Ψ₃.zipIdx p₂) (Q₃ := Ω₁.zipIdx p₃) (Q₄ := Ω₂.zipIdx o₁)
    (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eR₂ := named_repComp' (hMGU := hMGU) hg hf
    (Q := (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ψ₁.zipIdx d₂ ++ Ψ₂.zipIdx p₁) ++ (B, n + 2) ::
      Ψ₃.zipIdx p₂)
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length) (Q₃ := Ψ₁.zipIdx d₂)
    (Q₄ := Ψ₂.zipIdx p₁ ++ (B, n + 2) :: Ψ₃.zipIdx p₂) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl rfl (by idx_nodup)
  have eL := eL₁.trans (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl _) eL₂)
  have eR := eR₁.trans (PlainSiteEquivalent.wiredCut hMGU eR₂ (PlainSiteEquivalent.refl _))
  exact eL.trans ((PlainSiteEquivalent.of_equivalent (comp_sequential hMGU
    (rootsAt_apart_cut₄ (by idx_nodup)) (hf.naming_front (by simp) (by idx_nodup))
    (hg.naming_front₂ (by simp) (by idx_nodup))
    (hh.naming_front (by simp) (by idx_nodup)))).symm.trans eR.symm)

/-- **(2.4), with `B` before `A•` in `g`, on representatives.** By (A1). -/
theorem repComp_assoc_before (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hg : IsArrow (rootsAt ((Ψ₁ ++ B :: Ψ₂) ++ A.dual :: Ψ₃).zipIdx) g)
    (hh : IsArrow (rootsAt (Ω₁ ++ B.dual :: Ω₂).zipIdx) h) :
    PlainSiteEquivalent
      (repComp hMGU A (Ψ₁ ++ Ψ₂) (Ψ₃ ++ Ω₁ ++ Ω₂) Δ₁ Δ₂
        (named ((Ψ₁ ++ Ψ₂) ++ A.dual :: (Ψ₃ ++ Ω₁ ++ Ω₂)).zipIdx
          (repComp hMGU B Ω₁ Ω₂ Ψ₁ (Ψ₂ ++ A.dual :: Ψ₃) h
            (named (Ψ₁ ++ B :: (Ψ₂ ++ A.dual :: Ψ₃)).zipIdx g))) f)
      (named (Δ₁ ++ Δ₂ ++ (Ψ₁ ++ Ψ₂) ++ (Ψ₃ ++ Ω₁ ++ Ω₂)).zipIdx
        (repComp hMGU B Ω₁ Ω₂ (Δ₁ ++ Δ₂ ++ Ψ₁) (Ψ₂ ++ Ψ₃) h
          (named ((Δ₁ ++ Δ₂ ++ Ψ₁) ++ B :: (Ψ₂ ++ Ψ₃)).zipIdx
            (repComp hMGU A (Ψ₁ ++ B :: Ψ₂) Ψ₃ Δ₁ Δ₂ g f)))) := by
  have hg₁ := isArrow_of_eq hg (show _ = Ψ₁ ++ B :: (Ψ₂ ++ A.dual :: Ψ₃) by simp)
  have hY := isArrow_repComp (hMGU := hMGU) hh hg₁
  have hW := isArrow_repComp (hMGU := hMGU) hg hf
  rw [named_zipIdx hg (by simp), named_zipIdx hY (by simp), named_zipIdx hW (by simp)]
  have hY₁ := isArrow_of_eq hY (show _ = (Ψ₁ ++ Ψ₂) ++ A.dual :: (Ψ₃ ++ Ω₁ ++ Ω₂) by simp)
  have hW₁ := isArrow_of_eq hW (show _ = (Δ₁ ++ Δ₂ ++ Ψ₁) ++ B :: (Ψ₂ ++ Ψ₃) by simp)
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ k, k = d₂ + Ψ₁.length := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ k, k = p₁ + Ψ₂.length := ⟨_, rfl⟩
  obtain ⟨p₃, hp₃⟩ : ∃ k, k = p₂ + Ψ₃.length := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ k, k = p₃ + Ω₁.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = o₁ + Ω₂.length := ⟨_, rfl⟩
  have eL₁ := repComp_renamed (hMGU := hMGU) hY₁ hf (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Ψ₁.zipIdx d₂ ++ Ψ₂.zipIdx p₁)
    (Q₄ := Ψ₃.zipIdx p₂ ++ Ω₁.zipIdx p₃ ++ Ω₂.zipIdx o₁)
    (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eL₂ := named_repComp' (hMGU := hMGU) hh hg₁
    (Q := (Ψ₁.zipIdx d₂ ++ Ψ₂.zipIdx p₁) ++ (A.dual, n + 1) ::
      (Ψ₃.zipIdx p₂ ++ Ω₁.zipIdx p₃ ++ Ω₂.zipIdx o₁))
    (Q₁ := Ψ₁.zipIdx d₂) (Q₂ := Ψ₂.zipIdx p₁ ++ (A.dual, n + 1) :: Ψ₃.zipIdx p₂)
    (Q₃ := Ω₁.zipIdx p₃) (Q₄ := Ω₂.zipIdx o₁) (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl rfl (by idx_nodup)
  have eR₁ := named_repComp' (hMGU := hMGU) hh hW₁
    (Q := (Δ₁ ++ Δ₂ ++ (Ψ₁ ++ Ψ₂) ++ (Ψ₃ ++ Ω₁ ++ Ω₂)).zipIdx)
    (Q₁ := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ψ₁.zipIdx d₂)
    (Q₂ := Ψ₂.zipIdx p₁ ++ Ψ₃.zipIdx p₂) (Q₃ := Ω₁.zipIdx p₃) (Q₄ := Ω₂.zipIdx o₁)
    (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eR₂ := named_repComp' (hMGU := hMGU) hg hf
    (Q := (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ψ₁.zipIdx d₂) ++ (B, n + 2) ::
      (Ψ₂.zipIdx p₁ ++ Ψ₃.zipIdx p₂))
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Ψ₁.zipIdx d₂ ++ (B, n + 2) :: Ψ₂.zipIdx p₁) (Q₄ := Ψ₃.zipIdx p₂)
    (Qg := Ψ₁.zipIdx d₂ ++ (B, n + 2) :: (Ψ₂.zipIdx p₁ ++ (A.dual, n + 1) :: Ψ₃.zipIdx p₂))
    (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl (by simp) (by idx_nodup)
  have eL := eL₁.trans (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl _) eL₂)
  have eR := eR₁.trans (PlainSiteEquivalent.wiredCut hMGU eR₂ (PlainSiteEquivalent.refl _))
  exact eL.trans ((PlainSiteEquivalent.of_equivalent (comp_sequential hMGU
    (rootsAt_apart_cut₄ (by idx_nodup)) (hf.naming_front (by simp) (by idx_nodup))
    (hg.naming_front₂' (by simp) (by idx_nodup))
    (hh.naming_front (by simp) (by idx_nodup)))).symm.trans eR.symm)

/-- **(2.5), `(h ∘_B g) ∘_A f = ((h ∘_A f) ∘_B g)^σ`, with `B•` before `A•` in `h`, on
representatives.** By (A1) and (CO). -/
theorem repComp_parallel_out_ba (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hg : IsArrow (rootsAt (Λ₁ ++ B :: Λ₂).zipIdx) g)
    (hh : IsArrow (rootsAt (Ω₁ ++ B.dual :: (Ω₂ ++ A.dual :: Ω₃)).zipIdx) h) :
    PlainSiteEquivalent
      (repComp hMGU A (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) Ω₃ Δ₁ Δ₂
        (named ((Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) ++ A.dual :: Ω₃).zipIdx
          (repComp hMGU B Ω₁ (Ω₂ ++ A.dual :: Ω₃) Λ₁ Λ₂ h g)) f)
      (named (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos
        (repComp hMGU B (Δ₁ ++ Δ₂ ++ Ω₁) (Ω₂ ++ Ω₃) Λ₁ Λ₂
          (named ((Δ₁ ++ Δ₂ ++ Ω₁) ++ B.dual :: (Ω₂ ++ Ω₃)).zipIdx
            (repComp hMGU A (Ω₁ ++ B.dual :: Ω₂) Ω₃ Δ₁ Δ₂
              (named ((Ω₁ ++ B.dual :: Ω₂) ++ A.dual :: Ω₃).zipIdx h) f)) g)) := by
  have hh₁ := isArrow_of_eq hh (show _ = (Ω₁ ++ B.dual :: Ω₂) ++ A.dual :: Ω₃ by simp)
  have hX := isArrow_repComp (hMGU := hMGU) hh hg
  have hY := isArrow_repComp (hMGU := hMGU) hh₁ hf
  rw [named_zipIdx hh (by simp), named_zipIdx hX (by simp), named_zipIdx hY (by simp)]
  have hX₁ := isArrow_of_eq hX (show _ = (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) ++ A.dual :: Ω₃ by simp)
  have hY₁ := isArrow_of_eq hY (show _ = (Δ₁ ++ Δ₂ ++ Ω₁) ++ B.dual :: (Ω₂ ++ Ω₃) by simp)
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ k, k = d₂ + Λ₁.length := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ k, k = l₁ + Λ₂.length := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ k, k = l₂ + Ω₁.length := ⟨_, rfl⟩
  obtain ⟨o₂, ho₂⟩ : ∃ k, k = o₁ + Ω₂.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = o₂ + Ω₃.length := ⟨_, rfl⟩
  have eL₁ := repComp_renamed (hMGU := hMGU) hX₁ hf (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Λ₁.zipIdx d₂ ++ Λ₂.zipIdx l₁ ++ Ω₁.zipIdx l₂ ++ Ω₂.zipIdx o₁)
    (Q₄ := Ω₃.zipIdx o₂) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eL₂ := named_repComp' (hMGU := hMGU) hh hg
    (Q := (Λ₁.zipIdx d₂ ++ Λ₂.zipIdx l₁ ++ Ω₁.zipIdx l₂ ++ Ω₂.zipIdx o₁) ++
      (A.dual, n + 1) :: Ω₃.zipIdx o₂)
    (Q₁ := Λ₁.zipIdx d₂) (Q₂ := Λ₂.zipIdx l₁) (Q₃ := Ω₁.zipIdx l₂)
    (Q₄ := Ω₂.zipIdx o₁ ++ (A.dual, n + 1) :: Ω₃.zipIdx o₂) (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl rfl (by idx_nodup)
  have eR₁ := named_repComp' (hMGU := hMGU) hY₁ hg
    (Q := (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos)
    (Q₁ := Λ₁.zipIdx d₂) (Q₂ := Λ₂.zipIdx l₁)
    (Q₃ := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ω₁.zipIdx l₂) (Q₄ := Ω₂.zipIdx o₁ ++ Ω₃.zipIdx o₂)
    (w := n + 2) (v := n + 3) (by simp) (by simp) (by simp) (by simp)
    (by simp only [ListIso.parallelOutBA, ListIso.cast, ListIso.swap]; names_eq) rfl rfl
    (by idx_nodup)
  have eR₂ := named_repComp' (hMGU := hMGU) hh₁ hf
    (Q := (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ω₁.zipIdx l₂) ++ (B.dual, n + 3) ::
      (Ω₂.zipIdx o₁ ++ Ω₃.zipIdx o₂))
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Ω₁.zipIdx l₂ ++ (B.dual, n + 3) :: Ω₂.zipIdx o₁) (Q₄ := Ω₃.zipIdx o₂)
    (Qg := Ω₁.zipIdx l₂ ++ (B.dual, n + 3) :: (Ω₂.zipIdx o₁ ++ (A.dual, n + 1) :: Ω₃.zipIdx o₂))
    (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl (by simp) (by idx_nodup)
  have eL := eL₁.trans (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl _) eL₂)
  have eR := eR₁.trans (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl _) eR₂)
  exact eL.trans ((comp_parallel_out hMGU (rootsAt_apart_cut₄ (by idx_nodup))
    (hf.naming_front (by simp) (by idx_nodup)) (hg.naming_front (by simp) (by idx_nodup))
    (hh.naming_front₂' (by simp) (by idx_nodup))).trans eR.symm)

/-- **(2.5), with `A•` before `B•` in `h`, on representatives.** By (A1) and (CO). -/
theorem repComp_parallel_out_ab (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hg : IsArrow (rootsAt (Λ₁ ++ B :: Λ₂).zipIdx) g)
    (hh : IsArrow (rootsAt (Ω₁ ++ A.dual :: (Ω₂ ++ B.dual :: Ω₃)).zipIdx) h) :
    PlainSiteEquivalent
      (repComp hMGU A (Λ₁ ++ Λ₂ ++ Ω₁) (Ω₂ ++ Ω₃) Δ₁ Δ₂
        (named ((Λ₁ ++ Λ₂ ++ Ω₁) ++ A.dual :: (Ω₂ ++ Ω₃)).zipIdx
          (repComp hMGU B (Ω₁ ++ A.dual :: Ω₂) Ω₃ Λ₁ Λ₂
            (named ((Ω₁ ++ A.dual :: Ω₂) ++ B.dual :: Ω₃).zipIdx h) g)) f)
      (named (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos
        (repComp hMGU B (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) Ω₃ Λ₁ Λ₂
          (named ((Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) ++ B.dual :: Ω₃).zipIdx
            (repComp hMGU A Ω₁ (Ω₂ ++ B.dual :: Ω₃) Δ₁ Δ₂ h f)) g)) := by
  have hh₁ := isArrow_of_eq hh (show _ = (Ω₁ ++ A.dual :: Ω₂) ++ B.dual :: Ω₃ by simp)
  have hX := isArrow_repComp (hMGU := hMGU) hh₁ hg
  have hY := isArrow_repComp (hMGU := hMGU) hh hf
  rw [named_zipIdx hh (by simp), named_zipIdx hX (by simp), named_zipIdx hY (by simp)]
  have hX₁ := isArrow_of_eq hX (show _ = (Λ₁ ++ Λ₂ ++ Ω₁) ++ A.dual :: (Ω₂ ++ Ω₃) by simp)
  have hY₁ := isArrow_of_eq hY (show _ = (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) ++ B.dual :: Ω₃ by simp)
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ k, k = d₂ + Λ₁.length := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ k, k = l₁ + Λ₂.length := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ k, k = l₂ + Ω₁.length := ⟨_, rfl⟩
  obtain ⟨o₂, ho₂⟩ : ∃ k, k = o₁ + Ω₂.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = o₂ + Ω₃.length := ⟨_, rfl⟩
  have eL₁ := repComp_renamed (hMGU := hMGU) hX₁ hf (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length)
    (Q₃ := Λ₁.zipIdx d₂ ++ Λ₂.zipIdx l₁ ++ Ω₁.zipIdx l₂)
    (Q₄ := Ω₂.zipIdx o₁ ++ Ω₃.zipIdx o₂) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eL₂ := named_repComp' (hMGU := hMGU) hh₁ hg
    (Q := (Λ₁.zipIdx d₂ ++ Λ₂.zipIdx l₁ ++ Ω₁.zipIdx l₂) ++
      (A.dual, n + 1) :: (Ω₂.zipIdx o₁ ++ Ω₃.zipIdx o₂))
    (Q₁ := Λ₁.zipIdx d₂) (Q₂ := Λ₂.zipIdx l₁)
    (Q₃ := Ω₁.zipIdx l₂ ++ (A.dual, n + 1) :: Ω₂.zipIdx o₁) (Q₄ := Ω₃.zipIdx o₂)
    (Qg := Ω₁.zipIdx l₂ ++ (A.dual, n + 1) :: (Ω₂.zipIdx o₁ ++ (B.dual, n + 3) :: Ω₃.zipIdx o₂))
    (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl (by simp) (by idx_nodup)
  have eR₁ := named_repComp' (hMGU := hMGU) hY₁ hg
    (Q := (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos)
    (Q₁ := Λ₁.zipIdx d₂) (Q₂ := Λ₂.zipIdx l₁)
    (Q₃ := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ω₁.zipIdx l₂ ++ Ω₂.zipIdx o₁) (Q₄ := Ω₃.zipIdx o₂)
    (w := n + 2) (v := n + 3) (by simp) (by simp) (by simp) (by simp)
    (by simp only [ListIso.parallelOutAB, ListIso.cast, ListIso.swap]; names_eq) rfl rfl
    (by idx_nodup)
  have eR₂ := named_repComp' (hMGU := hMGU) hh hf
    (Q := (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length ++ Ω₁.zipIdx l₂ ++ Ω₂.zipIdx o₁) ++
      (B.dual, n + 3) :: Ω₃.zipIdx o₂)
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length) (Q₃ := Ω₁.zipIdx l₂)
    (Q₄ := Ω₂.zipIdx o₁ ++ (B.dual, n + 3) :: Ω₃.zipIdx o₂) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl rfl (by idx_nodup)
  have eL := eL₁.trans (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl _) eL₂)
  have eR := eR₁.trans (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl _) eR₂)
  exact eL.trans ((comp_parallel_out hMGU (rootsAt_apart_cut₄ (by idx_nodup))
    (hf.naming_front (by simp) (by idx_nodup)) (hg.naming_front (by simp) (by idx_nodup))
    (hh.naming_front₂ (by simp) (by idx_nodup))).trans eR.symm)

/-- **(2.6), `h ∘_B (g ∘_A f) = (g ∘_A (h ∘_B f))^σ`, with `A` before `B` in `f`, on
representatives.** By (A2). -/
theorem repComp_parallel_in_ab (hf : IsArrow (rootsAt (Δ₁ ++ A :: (Δ₂ ++ B :: Δ₃)).zipIdx) f)
    (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hh : IsArrow (rootsAt (Ω₁ ++ B.dual :: Ω₂).zipIdx) h) :
    PlainSiteEquivalent
      (repComp hMGU B Ω₁ Ω₂ (Δ₁ ++ Δ₂) (Δ₃ ++ Ψ₁ ++ Ψ₂) h
        (named ((Δ₁ ++ Δ₂) ++ B :: (Δ₃ ++ Ψ₁ ++ Ψ₂)).zipIdx
          (repComp hMGU A Ψ₁ Ψ₂ Δ₁ (Δ₂ ++ B :: Δ₃) g f)))
      (named (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos
        (repComp hMGU A Ψ₁ Ψ₂ Δ₁ (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) g
          (named (Δ₁ ++ A :: (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂)).zipIdx
            (repComp hMGU B Ω₁ Ω₂ (Δ₁ ++ A :: Δ₂) Δ₃ h
              (named ((Δ₁ ++ A :: Δ₂) ++ B :: Δ₃).zipIdx f))))) := by
  have hf₁ := isArrow_of_eq hf (show _ = (Δ₁ ++ A :: Δ₂) ++ B :: Δ₃ by simp)
  have hX := isArrow_repComp (hMGU := hMGU) hg hf
  have hY := isArrow_repComp (hMGU := hMGU) hh hf₁
  rw [named_zipIdx hf (by simp), named_zipIdx hX (by simp), named_zipIdx hY (by simp)]
  have hX₁ := isArrow_of_eq hX (show _ = (Δ₁ ++ Δ₂) ++ B :: (Δ₃ ++ Ψ₁ ++ Ψ₂) by simp)
  have hY₁ := isArrow_of_eq hY (show _ = Δ₁ ++ A :: (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) by simp)
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ k, k = d₂ + Δ₃.length := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ k, k = d₃ + Ψ₁.length := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ k, k = p₁ + Ψ₂.length := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ k, k = p₂ + Ω₁.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = o₁ + Ω₂.length := ⟨_, rfl⟩
  have eL₁ := repComp_renamed (hMGU := hMGU) hh hX₁
    (Q₁ := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) (Q₂ := Δ₃.zipIdx d₂ ++ Ψ₁.zipIdx d₃ ++ Ψ₂.zipIdx p₁)
    (Q₃ := Ω₁.zipIdx p₂) (Q₄ := Ω₂.zipIdx o₁) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eL₂ := named_repComp' (hMGU := hMGU) hg hf
    (Q := (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++ (B, n) ::
      (Δ₃.zipIdx d₂ ++ Ψ₁.zipIdx d₃ ++ Ψ₂.zipIdx p₁))
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length ++ (B, n) :: Δ₃.zipIdx d₂)
    (Q₃ := Ψ₁.zipIdx d₃) (Q₄ := Ψ₂.zipIdx p₁) (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl rfl (by idx_nodup)
  have eR₁ := named_repComp' (hMGU := hMGU) hg hY₁
    (Q := (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos)
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length ++ Δ₃.zipIdx d₂ ++ Ω₁.zipIdx p₂ ++ Ω₂.zipIdx o₁)
    (Q₃ := Ψ₁.zipIdx d₃) (Q₄ := Ψ₂.zipIdx p₁) (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp)
    (by simp only [ListIso.parallelInAB, ListIso.cast, ListIso.swap]; names_eq) rfl rfl
    (by idx_nodup)
  have eR₂ := named_repComp' (hMGU := hMGU) hh hf₁
    (Q := Δ₁.zipIdx ++ (A, n + 2) ::
      (Δ₂.zipIdx Δ₁.length ++ Δ₃.zipIdx d₂ ++ Ω₁.zipIdx p₂ ++ Ω₂.zipIdx o₁))
    (Q₁ := Δ₁.zipIdx ++ (A, n + 2) :: Δ₂.zipIdx Δ₁.length) (Q₂ := Δ₃.zipIdx d₂)
    (Q₃ := Ω₁.zipIdx p₂) (Q₄ := Ω₂.zipIdx o₁)
    (Qf := Δ₁.zipIdx ++ (A, n + 2) :: (Δ₂.zipIdx Δ₁.length ++ (B, n) :: Δ₃.zipIdx d₂))
    (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) rfl (by idx_nodup)
  have eL := eL₁.trans (PlainSiteEquivalent.wiredCut hMGU eL₂ (PlainSiteEquivalent.refl _))
  have eR := eR₁.trans (PlainSiteEquivalent.wiredCut hMGU eR₂ (PlainSiteEquivalent.refl _))
  exact eL.trans ((PlainSiteEquivalent.of_equivalent (comp_parallel hMGU
    (rootsAt_apart_cut₄ (by idx_nodup)) (hf.naming_front₂ (by simp) (by idx_nodup))
    (hg.naming_front (by simp) (by idx_nodup)) (hh.naming_front (by simp) (by idx_nodup)))).trans
    eR.symm)

/-- **(2.6), with `B` before `A` in `f`, on representatives.** By (A2). -/
theorem repComp_parallel_in_ba (hf : IsArrow (rootsAt (Δ₁ ++ B :: (Δ₂ ++ A :: Δ₃)).zipIdx) f)
    (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hh : IsArrow (rootsAt (Ω₁ ++ B.dual :: Ω₂).zipIdx) h) :
    PlainSiteEquivalent
      (repComp hMGU B Ω₁ Ω₂ Δ₁ (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) h
        (named (Δ₁ ++ B :: (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂)).zipIdx
          (repComp hMGU A Ψ₁ Ψ₂ (Δ₁ ++ B :: Δ₂) Δ₃ g
            (named ((Δ₁ ++ B :: Δ₂) ++ A :: Δ₃).zipIdx f))))
      (named (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos
        (repComp hMGU A Ψ₁ Ψ₂ (Δ₁ ++ Δ₂) (Δ₃ ++ Ω₁ ++ Ω₂) g
          (named ((Δ₁ ++ Δ₂) ++ A :: (Δ₃ ++ Ω₁ ++ Ω₂)).zipIdx
            (repComp hMGU B Ω₁ Ω₂ Δ₁ (Δ₂ ++ A :: Δ₃) h f)))) := by
  have hf₁ := isArrow_of_eq hf (show _ = (Δ₁ ++ B :: Δ₂) ++ A :: Δ₃ by simp)
  have hX := isArrow_repComp (hMGU := hMGU) hg hf₁
  have hY := isArrow_repComp (hMGU := hMGU) hh hf
  rw [named_zipIdx hf (by simp), named_zipIdx hX (by simp), named_zipIdx hY (by simp)]
  have hX₁ := isArrow_of_eq hX (show _ = Δ₁ ++ B :: (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) by simp)
  have hY₁ := isArrow_of_eq hY (show _ = (Δ₁ ++ Δ₂) ++ A :: (Δ₃ ++ Ω₁ ++ Ω₂) by simp)
  obtain ⟨d₂, hd₂⟩ : ∃ k, k = Δ₁.length + Δ₂.length := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ k, k = d₂ + Δ₃.length := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ k, k = d₃ + Ψ₁.length := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ k, k = p₁ + Ψ₂.length := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ k, k = p₂ + Ω₁.length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ k, k = o₁ + Ω₂.length := ⟨_, rfl⟩
  have eL₁ := repComp_renamed (hMGU := hMGU) hh hX₁
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length ++ Δ₃.zipIdx d₂ ++ Ψ₁.zipIdx d₃ ++ Ψ₂.zipIdx p₁)
    (Q₃ := Ω₁.zipIdx p₂) (Q₄ := Ω₂.zipIdx o₁) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by names_eq) rfl rfl (by idx_nodup)
  have eL₂ := named_repComp' (hMGU := hMGU) hg hf₁
    (Q := Δ₁.zipIdx ++ (B, n) ::
      (Δ₂.zipIdx Δ₁.length ++ Δ₃.zipIdx d₂ ++ Ψ₁.zipIdx d₃ ++ Ψ₂.zipIdx p₁))
    (Q₁ := Δ₁.zipIdx ++ (B, n) :: Δ₂.zipIdx Δ₁.length) (Q₂ := Δ₃.zipIdx d₂)
    (Q₃ := Ψ₁.zipIdx d₃) (Q₄ := Ψ₂.zipIdx p₁)
    (Qf := Δ₁.zipIdx ++ (B, n) :: (Δ₂.zipIdx Δ₁.length ++ (A, n + 2) :: Δ₃.zipIdx d₂))
    (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) rfl (by idx_nodup)
  have eR₁ := named_repComp' (hMGU := hMGU) hg hY₁
    (Q := (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos)
    (Q₁ := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) (Q₂ := Δ₃.zipIdx d₂ ++ Ω₁.zipIdx p₂ ++ Ω₂.zipIdx o₁)
    (Q₃ := Ψ₁.zipIdx d₃) (Q₄ := Ψ₂.zipIdx p₁) (w := n + 2) (v := n + 3)
    (by simp) (by simp) (by simp) (by simp)
    (by simp only [ListIso.parallelInBA, ListIso.cast, ListIso.swap]; names_eq) rfl rfl
    (by idx_nodup)
  have eR₂ := named_repComp' (hMGU := hMGU) hh hf
    (Q := (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++ (A, n + 2) ::
      (Δ₃.zipIdx d₂ ++ Ω₁.zipIdx p₂ ++ Ω₂.zipIdx o₁))
    (Q₁ := Δ₁.zipIdx) (Q₂ := Δ₂.zipIdx Δ₁.length ++ (A, n + 2) :: Δ₃.zipIdx d₂)
    (Q₃ := Ω₁.zipIdx p₂) (Q₄ := Ω₂.zipIdx o₁) (w := n) (v := n + 1)
    (by simp) (by simp) (by simp) (by simp) (by simp) rfl rfl (by idx_nodup)
  have eL := eL₁.trans (PlainSiteEquivalent.wiredCut hMGU eL₂ (PlainSiteEquivalent.refl _))
  have eR := eR₁.trans (PlainSiteEquivalent.wiredCut hMGU eR₂ (PlainSiteEquivalent.refl _))
  exact eL.trans ((PlainSiteEquivalent.of_equivalent (comp_parallel hMGU
    (rootsAt_apart_cut₄ (by idx_nodup)) (hf.naming_front₂' (by simp) (by idx_nodup))
    (hg.naming_front (by simp) (by idx_nodup)) (hh.naming_front (by simp) (by idx_nodup)))).trans
    eR.symm)

/-- **(2.7), equivariance, on representatives**: `g^ρ ∘_A f^σ = (g ∘_A f)^τ`, for permutations that
keep the cut entries. By (EQ), through `named_repComp`. -/
theorem repComp_equivariance {Δ₁' Δ₂' Ψ₁' Ψ₂' : List Formula}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length))
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁' Ψ₂' Δ₁' Δ₂' (named ρ.pos g) (named σ.pos f))
      (named (ListIso.cutSum σ ρ hσ hρ).pos (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)) := by
  rw [repComp_eq hMGU A Ψ₁' Ψ₂' Δ₁' Δ₂',
    named_named σ hf (map_fst_leftNames A Ψ₁' Ψ₂' Δ₁' Δ₂') (leftNames_nodup A Ψ₁' Ψ₂' Δ₁' Δ₂'),
    named_named ρ hg (map_fst_rightNames A Ψ₁' Ψ₂' Δ₁' Δ₂') (rightNames_nodup A Ψ₁' Ψ₂' Δ₁' Δ₂'),
    ListIso.map_renameBy_cut σ hσ 0 (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') (leftNames A Ψ₁' Ψ₂' Δ₁' Δ₂')
      (by simp [leftNames]),
    ListIso.map_renameBy_cut ρ hρ (Δ₁'.length + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' + 1)
      (rightNames A Ψ₁' Ψ₂' Δ₁' Δ₂') rfl]
  have hpos : (ListIso.cutSum σ ρ hσ hρ).pos =
      (σ.pos.take Δ₁.length).map (fun c => (c.1, 0 + ListIso.skipIdx Δ₁'.length c.2)) ++
      (σ.pos.drop (Δ₁.length + 1)).map (fun c => (c.1, 0 + ListIso.skipIdx Δ₁'.length c.2)) ++
      (ρ.pos.take Ψ₁.length).map
        (fun c => (c.1, (Δ₁'.length + Δ₂'.length) + ListIso.skipIdx Ψ₁'.length c.2)) ++
      (ρ.pos.drop (Ψ₁.length + 1)).map
        (fun c => (c.1, (Δ₁'.length + Δ₂'.length) + ListIso.skipIdx Ψ₁'.length c.2)) := by
    simp only [ListIso.cutSum, List.eraseIdx_eq_take_drop_succ, List.map_append,
      List.append_assoc]
  have hn : (((ListIso.cutSum σ ρ hσ hρ).pos).map Prod.snd ++
      [cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂', cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' + 1]).Nodup := by
    refine (((ListIso.cutSum σ ρ hσ hρ).perm.map Prod.snd).append_right _).nodup_iff.mpr ?_
    rw [List.zipIdx_map_snd]
    idx_nodup
  rw [hpos] at hn
  exact (named_repComp' (hMGU := hMGU) hg hf
    (by rw [List.map_map]; exact ListIso.map_fst_take σ)
    (by rw [List.map_map]; exact ListIso.map_fst_drop σ)
    (by rw [List.map_map]; exact ListIso.map_fst_take ρ)
    (by rw [List.map_map]; exact ListIso.map_fst_drop ρ) hpos rfl rfl hn).symm

/-- **A canonical identity, named.** -/
theorem named_etaWires {C : Formula} {a b : Nat} (hab : a ≠ b) :
    named [(C, a), (C.dual, b)] (etaWires C (0, []) (1, [])) = etaWires C (a, []) (b, []) := by
  have hm := named_moves (Q := [(C, a), (C.dual, b)]) (by simp [hab])
  obtain ⟨-, h₀⟩ := moves_getElem? hm (i := 0) (c := (C, ((0, []) : SequentVertex)))
    (c' := (C, ((a, []) : SequentVertex))) rfl rfl
  obtain ⟨-, h₁⟩ := moves_getElem? hm (i := 1) (c := (C.dual, ((1, []) : SequentVertex)))
    (c' := (C.dual, ((b, []) : SequentVertex))) rfl rfl
  exact relocate_etaWires C h₀ h₁

/-- **Admissibility at an entry, after naming.** -/
theorem admissibleAt_named {Γ : List Formula} {Q : List (Formula × Nat)}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup)
    {i k : Nat} {C : Formula} (hi : Γ[i]? = some C) (hk : Q[i]? = some (C, k))
    (hA : AdmissibleAt C ((i, []) : SequentVertex) f) :
    AdmissibleAt C ((k, []) : SequentVertex) (named Q f) := by
  have hm := named_moves' hQ hn
  have e₁ : (rootsAt Γ.zipIdx)[i]? = some (C, ((i, []) : SequentVertex)) := by
    simp [rootsAt, List.getElem?_zipIdx, hi]
  have e₂ : (rootsAt Q)[i]? = some (C, ((k, []) : SequentVertex)) := by
    simp [rootsAt, hk]
  obtain ⟨-, hmb⟩ := moves_getElem? hm e₁ e₂
  exact (admissibleAt_relocate hf.mem.1.2 hmb).mpr hA

/-- **The left unit law, on representatives**: `1_A ∘_A f` is `f` with its entry `A` put last, where
the identity's remaining entry is. By (U1): `f` must be admissible at that entry. -/
theorem repComp_unit_left (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hA : AdmissibleAt A ((Δ₁.length, []) : SequentVertex) f) :
    PlainSiteEquivalent (repComp hMGU A [A] [] Δ₁ Δ₂ (etaWires A (0, []) (1, [])) f)
      (named (ListIso.unitLeft Δ₁ Δ₂ A).pos f) := by
  have hR : rightNames A [A] [] Δ₁ Δ₂ =
      [(A, Δ₁.length + Δ₂.length), (A.dual, cutIdx Δ₁ Δ₂ [A] [] + 1)] := by
    simp [rightNames]
  have hpos : (ListIso.unitLeft Δ₁ Δ₂ A).pos =
      Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length := by
    simp [ListIso.unitLeft, ListIso.cast, ListIso.swap]
  have eη : etaWires A ((Δ₁.length + Δ₂.length, []) : SequentVertex)
      (cutIdx Δ₁ Δ₂ [A] [] + 1, []) =
      etaWires A.dual (cutIdx Δ₁ Δ₂ [A] [] + 1, []) (Δ₁.length + Δ₂.length, []) := by
    rw [etaWires_dual, Formula.dual_dual]
  have hab : Δ₁.length + Δ₂.length ≠ cutIdx Δ₁ Δ₂ [A] [] + 1 := by
    unfold cutIdx
    simp only [List.length_cons, List.length_nil]
    omega
  rw [repComp_eq, hR, named_etaWires hab, eη, hpos]
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := rootsAt (leftNames A [A] [] Δ₁ Δ₂))
    (Θ' := rootsAt (Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length))
    (by simp [map_fst_rootsAt, leftNames]) (rootsAt_apart (leftNames_nodup A [A] [] Δ₁ Δ₂))
    (rootsAt_apart (by idx_nodup)) [] fun _ _ _ hc => absurd hc List.not_mem_nil
  rw [← relocate_named hf (map_fst_leftNames A [A] [] Δ₁ Δ₂) (by simp)
    (leftNames_nodup A [A] [] Δ₁ Δ₂) (by idx_nodup) hρ]
  have hρ' := moves_cut_front (by
    rw [leftNames, rootsAt_append, rootsAt_cons] at hρ
    rw [rootsAt_append, rootsAt_cons] at hρ
    exact hρ) (by simp [rootsAt])
  rw [← rootsAt_append] at hρ'
  have hF := (hf.naming (map_fst_leftNames A [A] [] Δ₁ Δ₂) (leftNames_nodup A [A] [] Δ₁ Δ₂)).perm
    (rootsAt_leftNames_perm A [A] [] Δ₁ Δ₂)
  have hA' := admissibleAt_named hf (map_fst_leftNames A [A] [] Δ₁ Δ₂)
    (leftNames_nodup A [A] [] Δ₁ Δ₂) (i := Δ₁.length) (k := cutIdx Δ₁ Δ₂ [A] []) (by simp)
    (by simp [leftNames]) hA
  exact PlainSiteEquivalent.of_equivalent
    (comp_identity hMGU (rootsAt_apart_cut₃ (by idx_nodup)) hF hA' hρ')

/-- **The right unit law, on representatives**: `f ∘_A 1_A` is `f` with its entry `A•` put first,
where the identity's remaining entry is. By (U2): `f` must be admissible at that entry. -/
theorem repComp_unit_right (hf : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) f)
    (hA : AdmissibleAt A.dual ((Ψ₁.length, []) : SequentVertex) f) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ [] [A.dual] f (etaWires A (0, []) (1, [])))
      (named (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos f) := by
  have hL : leftNames A Ψ₁ Ψ₂ [] [A.dual] = [(A, cutIdx [] [A.dual] Ψ₁ Ψ₂), (A.dual, 0)] := by
    simp [leftNames]
  have hpos : (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos =
      Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length) := by
    simp [ListIso.unitRight, ListIso.cast, ListIso.swap]
  have hab : cutIdx [] [A.dual] Ψ₁ Ψ₂ ≠ 0 := by
    unfold cutIdx
    simp only [List.length_cons, List.length_nil]
    omega
  rw [repComp_eq, hL, named_etaWires hab, hpos]
  have hR : rightNames A Ψ₁ Ψ₂ [] [A.dual] =
      Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++
        (A.dual, cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length) := rfl
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := rootsAt (rightNames A Ψ₁ Ψ₂ [] [A.dual]))
    (Θ' := rootsAt (Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)))
    (by simp [map_fst_rootsAt, rightNames]) (rootsAt_apart (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]))
    (rootsAt_apart (by idx_nodup)) [] fun _ _ _ hc => absurd hc List.not_mem_nil
  rw [← relocate_named hf (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual]) (by simp)
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]) (by idx_nodup) hρ]
  have hρ' := moves_cut_front (by
    rw [hR, rootsAt_append, rootsAt_cons] at hρ
    rw [rootsAt_append, rootsAt_cons] at hρ
    exact hρ) (by simp [rootsAt])
  rw [← rootsAt_append] at hρ'
  have hF := (hf.naming (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual])
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual])).perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ [] [A.dual])
  have hA' := admissibleAt_named hf (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual])
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]) (i := Ψ₁.length) (k := cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1)
    (by simp) (by simp [rightNames]) hA
  have e := identity_comp hMGU (A := A.dual) (x := (cutIdx [] [A.dual] Ψ₁ Ψ₂, []))
    (rootsAt_apart_cut₃ (by idx_nodup)) hF hA' hρ'
  rw [Formula.dual_dual] at e
  exact PlainSiteEquivalent.of_equivalent e

end Laws

/-! ## Shulman's Definition 7.2, for `X = {0} × N` -/

section Instance

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Over : Placement → RawConstellation signature → Prop} (K : ClosedClass hMGU Over)

/-- **The arrows of a closed class, up to the equality, satisfy Shulman's Definition 7.2 for
`X = {0} × N`, without the identities**: the action is functorial, the two composites that exist are
equal, and associativity (2.4) to (2.6) and equivariance (2.7) hold, each as an equality of classes
with its permutation written out. -/
theorem ClosedClass.rightStar :
    RightStarPolycategory Formula.dual (Hom hMGU K) (homAct hMGU K) (homComp hMGU K) where
  dual_dual := Formula.dual_dual
  act_refl a := homAct_refl hMGU a
  act_trans σ τ a := homAct_trans hMGU σ τ a
  composites := fun A _ _ _ _ b a => by
    refine K.laws.arrows_ind (fun g hg => K.laws.arrows_ind (fun f hf => ?_) a) b
    exact K.laws.cls_eq _ _ (repComp_composites hMGU (ClosedClass.isArrow hMGU K hg)
      (ClosedClass.isArrow hMGU K hf))
  assoc_after := fun A B _ _ _ _ _ _ _ a b c => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg =>
      K.laws.arrows_ind (fun h hh => ?_) c) b) a
    exact K.laws.cls_eq _ _
      (repComp_assoc_after hMGU (ClosedClass.isArrow hMGU K hf) (ClosedClass.isArrow hMGU K hg)
        (ClosedClass.isArrow hMGU K hh))
  assoc_before := fun A B _ _ _ _ _ _ _ a b c => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg =>
      K.laws.arrows_ind (fun h hh => ?_) c) b) a
    exact K.laws.cls_eq _ _
      (repComp_assoc_before hMGU (ClosedClass.isArrow hMGU K hf) (ClosedClass.isArrow hMGU K hg)
        (ClosedClass.isArrow hMGU K hh))
  parallel_out_ba := fun A B _ _ _ _ _ _ _ a b c => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg =>
      K.laws.arrows_ind (fun h hh => ?_) c) b) a
    exact K.laws.cls_eq _ _
      (repComp_parallel_out_ba hMGU (ClosedClass.isArrow hMGU K hf) (ClosedClass.isArrow hMGU K hg)
        (ClosedClass.isArrow hMGU K hh))
  parallel_out_ab := fun A B _ _ _ _ _ _ _ a b c => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg =>
      K.laws.arrows_ind (fun h hh => ?_) c) b) a
    exact K.laws.cls_eq _ _
      (repComp_parallel_out_ab hMGU (ClosedClass.isArrow hMGU K hf) (ClosedClass.isArrow hMGU K hg)
        (ClosedClass.isArrow hMGU K hh))
  parallel_in_ab := fun A B _ _ _ _ _ _ _ a b c => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg =>
      K.laws.arrows_ind (fun h hh => ?_) c) b) a
    exact K.laws.cls_eq _ _
      (repComp_parallel_in_ab hMGU (ClosedClass.isArrow hMGU K hf) (ClosedClass.isArrow hMGU K hg)
        (ClosedClass.isArrow hMGU K hh))
  parallel_in_ba := fun A B _ _ _ _ _ _ _ a b c => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg =>
      K.laws.arrows_ind (fun h hh => ?_) c) b) a
    exact K.laws.cls_eq _ _
      (repComp_parallel_in_ba hMGU (ClosedClass.isArrow hMGU K hf) (ClosedClass.isArrow hMGU K hg)
        (ClosedClass.isArrow hMGU K hh))
  equivariance := fun A _ _ _ _ _ _ _ _ σ ρ hσ hρ a b => by
    refine K.laws.arrows_ind (fun f hf => K.laws.arrows_ind (fun g hg => ?_) b) a
    exact K.laws.cls_eq _ _
      (repComp_equivariance hMGU σ ρ hσ hρ (ClosedClass.isArrow hMGU K hf)
        (ClosedClass.isArrow hMGU K hg))

/-- **The entry of a cut, at its root.** -/
theorem mem_rootPlacement_cut (Δ₁ Δ₂ : List Formula) (A : Formula) :
    (A, ((Δ₁.length, []) : SequentVertex)) ∈ rootPlacement (Δ₁ ++ A :: Δ₂) 0 := by
  rw [rootPlacement_eq_rootsAt, List.zipIdx_append, rootsAt_append, List.zipIdx_cons]
  simp [rootsAt]

/-- **With the identities**, for a class of admissible arrows that has the canonical identities at
the roots: the unit laws, with their permutations. -/
theorem ClosedClass.rightStarUnits (hadm : ∀ {Θ f}, Over Θ f → IsAdmissibleArrow Θ f)
    (hid : ∀ A : Formula, Over (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, []))) :
    RightStarPolycategoryUnits Formula.dual (Hom hMGU K) (homAct hMGU K) (homComp hMGU K)
      (homIdent hMGU K hid) where
  toRightStarPolycategory := K.rightStar
  unit_left := fun A _ _ a => by
    refine K.laws.arrows_ind (fun f hf => ?_) a
    exact K.laws.cls_eq _ _ (repComp_unit_left hMGU (ClosedClass.isArrow hMGU K hf)
      ((hadm hf).admissible _ (mem_rootPlacement_cut _ _ _)))
  unit_right := fun A _ _ a => by
    refine K.laws.arrows_ind (fun f hf => ?_) a
    exact K.laws.cls_eq _ _ (repComp_unit_right hMGU (ClosedClass.isArrow hMGU K hf)
      ((hadm hf).admissible _ (mem_rootPlacement_cut _ _ _)))

end Instance

/-! ## The instances -/

section Instances

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The canonical identity at the roots is an admissible arrow.** -/
theorem etaWires_roots_admissible (A : Formula) :
    IsAdmissibleArrow (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, [])) := by
  have h := etaWires_isAdmissibleArrow A.dual (x := ((0, []) : SequentVertex)) (y := (1, []))
    (apart_of_index (by decide))
  rw [Formula.dual_dual] at h
  exact h

/-- **All arrows, up to the equality: everything except the identities.** The canonical identities
are arrows, but the unit law for an arrow holds exactly at the entries where the arrow is admissible
(`comp_identity_iff`); the identities are left out here. -/
theorem arrows_rightStar :
    RightStarPolycategory Formula.dual (Hom hMGU (isArrow_closed hMGU))
      (homAct hMGU (isArrow_closed hMGU)) (homComp hMGU (isArrow_closed hMGU)) :=
  (isArrow_closed hMGU).rightStar

/-- **The admissible arrows, up to the equality, are an `X`-ary `∗`-polycategory for
`X = {0} × N`**, in the sense of Shulman's Definition 7.2 (with `i = r` only), with the canonical
identities. -/
theorem admissibleArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual (Hom hMGU (isAdmissibleArrow_closed hMGU))
      (homAct hMGU (isAdmissibleArrow_closed hMGU)) (homComp hMGU (isAdmissibleArrow_closed hMGU))
      (homIdent hMGU (isAdmissibleArrow_closed hMGU) etaWires_roots_admissible) :=
  ClosedClass.rightStarUnits hMGU (isAdmissibleArrow_closed hMGU) (fun h => h)
    etaWires_roots_admissible

end Instances

/-! ## The unary hom-sets and the category at the roots -/

section RootCategory

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {f g : RawConstellation signature}

/-- **The unary arrows are the morphisms at the roots**: an arrow over the root placement of
`A^⊥, B`, an element of Shulman's `P(; A•, B)`, is a morphism `A → B` with `A^⊥` at the root `0` and
`B` at the root `1`, the convention of `LocalisedStellar.AdmissibleCategory`. -/
theorem isArrow_rootPlacement_iff :
    IsArrow (rootPlacement [A.dual, B] 0) f ↔ IsRootMorphism A B f :=
  isMorphism_iff_isArrow.symm

/-- **And the admissible ones are the admissible morphisms at the roots.** -/
theorem isAdmissibleArrow_rootPlacement_iff :
    IsAdmissibleArrow (rootPlacement [A.dual, B] 0) f ↔ IsRootAdmissible A B f :=
  isAdmissible_iff_isAdmissibleArrow.symm

/-- **Shulman's composite of two unary arrows is the composite at the roots**, on the nose: for `f`
over `A^⊥, B` and `g` over `B^⊥, C`, the representative of `g ∘^r_B f` is `rootComp hMGU B f g`. Its
entries `Δ₁, Δ₂, Ψ₁, Ψ₂` are `A^⊥, C`, in the order of the roots, so no permutation is needed, and
its cut entries are at the roots `2` and `3`, as in `rootComp`. -/
theorem repComp_root (hf : IsArrow (rootPlacement [A.dual, B] 0) f)
    (hg : IsArrow (rootPlacement [B.dual, C] 0) g) :
    repComp hMGU B [] [C] [A.dual] [] g f = rootComp hMGU B f g := by
  have hl : leftNames B [] [C] [A.dual] [] = [(A.dual, 0), (B, 2)] := rfl
  have hr : rightNames B [] [C] [A.dual] [] = [(B.dual, 3), (C, 1)] := rfl
  have ef : named [(A.dual, 0), (B, 2)] f = rootOut.relocate f :=
    (named_moves (Q := [(A.dual, 0), (B, 2)]) (by simp)).relocate_eq (rootOut_moves A.dual B)
      hf.mem.1.2
  have eg : named [(B.dual, 3), (C, 1)] g = rootIn.relocate g :=
    (named_moves (Q := [(B.dual, 3), (C, 1)]) (by simp)).relocate_eq (rootIn_moves B.dual C)
      hg.mem.1.2
  rw [repComp_eq, hl, hr, ef, eg]
  rfl

/-- **Shulman's identity, its two entries exchanged, is the identity at the roots**, on the nose:
`1^r_B`, the canonical identity of `P(; B, B•)`, read over `B•, B`, is `rootIdent B`. -/
theorem named_swap_etaWires (B : Formula) :
    named (ListIso.swap [] [B] [B.dual] []).pos (etaWires B (0, []) (1, [])) = rootIdent B := by
  have hp : (ListIso.swap [] [B] [B.dual] []).pos = [(B, 1), (B.dual, 0)] := rfl
  rw [hp, named_etaWires (by decide : (1 : Nat) ≠ 0), rootIdent, etaWires_dual, Formula.dual_dual]

variable {Over : Placement → RawConstellation signature → Prop} (K : ClosedClass hMGU Over)

include K in
/-- **The composite at the roots of two unary arrows of a closed class is in the class.** -/
theorem ClosedClass.rootComp_mem (hf : Over (rootPlacement [A.dual, B] 0) f)
    (hg : Over (rootPlacement [B.dual, C] 0) g) :
    Over (rootPlacement [A.dual, C] 0) (rootComp hMGU B f g) := by
  rw [← repComp_root hMGU (K.arrow hf) (K.arrow hg)]
  exact repComp_mem hMGU K (A := B) (Ψ₁ := []) (Ψ₂ := [C]) (Δ₁ := [A.dual]) (Δ₂ := []) hg hf

include K in
/-- **And so is the identity at the roots**, for a class that has the canonical identities. -/
theorem ClosedClass.rootIdent_mem
    (hid : ∀ A : Formula, Over (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, [])))
    (B : Formula) : Over (rootPlacement [B.dual, B] 0) (rootIdent B) := by
  have h := ClosedClass.act_mem hMGU K (ListIso.swap [] [B] [B.dual] []) (hid B)
  rw [named_swap_etaWires] at h
  exact h

/-- **On classes, Shulman's composition of unary arrows is the composition at the roots**, with no
permutation: the class of `g ∘^r_B f` is that of `rootComp hMGU B f g`. -/
theorem homComp_root (hf : Over (rootPlacement [A.dual, B] 0) f)
    (hg : Over (rootPlacement [B.dual, C] 0) g) :
    homComp hMGU K B (Ψ₁ := []) (Ψ₂ := [C]) (Δ₁ := [A.dual]) (Δ₂ := []) (K.laws.cls hg)
        (K.laws.cls hf) =
      K.laws.cls (ClosedClass.rootComp_mem hMGU K hf hg) := by
  refine K.laws.cls_eq
    (repComp_mem hMGU K (A := B) (Ψ₁ := []) (Ψ₂ := [C]) (Δ₁ := [A.dual]) (Δ₂ := []) hg hf)
    (ClosedClass.rootComp_mem hMGU K hf hg) ?_
  show PlainSiteEquivalent (repComp hMGU B [] [C] [A.dual] [] g f) (rootComp hMGU B f g)
  rw [repComp_root hMGU (K.arrow hf) (K.arrow hg)]
  exact PlainSiteEquivalent.refl _

/-- **On classes, the identity at the roots is Shulman's identity with its entries exchanged**, the
permutation that the order of Shulman's `P(; B, B•)` needs. -/
theorem homAct_swap_homIdent
    (hid : ∀ A : Formula, Over (rootPlacement [A, A.dual] 0) (etaWires A (0, []) (1, [])))
    (B : Formula) :
    homAct hMGU K (ListIso.swap [] [B] [B.dual] []) (homIdent hMGU K hid B) =
      K.laws.cls (ClosedClass.rootIdent_mem hMGU K hid B) := by
  refine K.laws.cls_eq (ClosedClass.act_mem hMGU K _ (hid B))
    (ClosedClass.rootIdent_mem hMGU K hid B) ?_
  show PlainSiteEquivalent
    (named (ListIso.swap [] [B] [B.dual] []).pos (etaWires B (0, []) (1, []))) (rootIdent B)
  rw [named_swap_etaWires]
  exact PlainSiteEquivalent.refl _

end RootCategory

end TranscendentalSyntax.MLL.LocalisedStellar
