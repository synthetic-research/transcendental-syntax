import Experiments.LocalisedStellar.Placements
import Experiments.LocalisedStellar.Representation
import Experiments.LocalisedStellar.SubtreeExchange
import Experiments.LocalisedStellar.Soundness

/-!
# The localised stellar model: relocating a placement

A relocation that moves the subtree below each address of a placement sends its interpretation onto
that of the placement at the new addresses, in the localised stellar model ((V0) in #58, C3). Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *Placements moved* (`MovesPlacement`): the same formulas in the same order, with the subtree below
  each address moved onto that below its new one. Then the sites, the tests and the interpretation
  of the first go onto those of the second (`MovesPlacement.imageSites`,
  `MovesPlacement.image_placedTests`, `MovesPlacement.image_placed`), and a relocated constellation
  is a member at the second exactly when the constellation is one at the first
  (`MovesPlacement.placed_iff`).
- *Two apart addresses are the images of the roots* `(0, [])` and `(1, [])`
  (`exists_movesBelow_pair`), by a shift to two fresh conclusions and two exchanges of subtrees,
  each of which keeps the subtree of the other (`swapReloc_movesBelow_self`, `movesBelow_comp`).
  Addresses of distinct indices are apart (`apart_of_index`).
- *Entry by entry* (`MovesPlacement.head`, `MovesPlacement.tail`), *side by side and in turn*
  (`MovesPlacement.append`, `MovesPlacement.take`, `MovesPlacement.drop`, `MovesPlacement.swapAt`,
  `MovesPlacement.of_fixed`, `MovesPlacement.comp`), and back, when the first parts have the same
  formulas (`MovesPlacement.append_inv`); a moved placement has the same formulas
  (`MovesPlacement.map_fst`). Each new entry comes from an entry of the same formula
  (`MovesPlacement.exists_entry`), and subtrees moved from apart addresses are apart
  (`apart_of_movesBelow`), so a moved apart placement is apart (`MovesPlacement.placedApart`). Two
  relocations that move one placement onto another agree on its sites (`MovesPlacement.map_eq`), so
  they relocate alike a constellation located there (`MovesPlacement.relocate_eq`, and two in turn,
  `MovesPlacement.relocate_comp_eq`), and one that moves a placement onto itself keeps its sites
  (`MovesPlacement.map_fixed`) and such a constellation (`MovesPlacement.relocate_self`).
- *Any two apart placements of the same formulas are moved one onto the other* by some relocation,
  which keeps the subtrees of given addresses apart from both, whatever the overlap of the two
  (`exists_movesPlacement`).
  ```lean
  theorem exists_movesPlacement {Θ Θ' : Placement} (hf : Θ.map Prod.fst = Θ'.map Prod.fst)
      (hΘ : PlacedApart Θ) (hΘ' : PlacedApart Θ') (Ξ : Placement)
      (hΞ : ∀ d ∈ Θ ++ Θ', ∀ c ∈ Ξ, Apart (Below c.2) (Below d.2)) :
      ∃ σ : SiteRelocation, MovesPlacement σ Θ Θ' ∧ ∀ c ∈ Ξ, σ.MovesBelow c.2 c.2
  ```
- *Two fresh root addresses.* When the indices of a placement are below `n` (`IndexLt`; `freshIndex`
  is such a bound, `indexLt_freshIndex`), the root addresses `n` and `n + 1` are apart from each
  other and from it (`placedApart_fresh_two`).

The equalities of images are of pre-behaviours, with the relocation acting by
`SiteRelocation.relocate`.

**The proof.** The naturality of the interpretation of formulas (`interp_reloc`), of relative
negation (`image_neg`) and of the pre-tensor, formula by formula. Two placements apart together are
exchanged by the exchanges of their subtrees, in turn (`exists_movesPlacement_of_apart`), and any
two apart ones through a third, at fresh conclusions.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Items 6–8 [H1, H2]: relative negation and the interpretation of formulas, relocated.
- Item 9: the tests and the interpretation of placements.
The other items are used only through these.

**Changes from the research proofs.** `MovesPlacement` is the `Moves` of the second probe below. The
first has the images for a map of the addresses, where this module has them for `MovesPlacement`;
`exists_movesBelow_pair` is its `exists_reloc_pair`. `exists_movesPlacement` is for any placements,
where the second probe has it for one address and for two, and `MovesPlacement.map_eq` is for two
relocations, where the probe's is for one after another against a third. `apart_of_movesBelow` is
the second probe's `Moves.apart`, and `MovesPlacement.exists_entry` the third's
`exists_entry_of_moves`, with the relocation first among its implicit arguments; so are
`MovesPlacement.map_fst` and `MovesPlacement.append_inv` the third's `map_fst_of_moves` and
`moves_append_inv`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. No most general unifiers (`hMGU`) are used.

**Not here.** What a relocation does to a frozen cut, in `LocalisedStellar.CutRelocation`. Up to
presentation alone the two do not commute, since the frozen rays keep the old sites as plain terms
(`not_frozenContraction_relocate`, in `LocalisedStellar.AddressDependence`). Statements of the
research probes `Probe/CutWiringMembership.lean`, `Probe/FrozenCutRelocation.lean` (its `Moves`),
`Probe/PolycategoryArrows.lean` (`exists_entry_of_moves`) and `Probe/ArrowNormalisation.lean` (its
`IndexLt`, `indexLt_freshIndex` and `placedApart_fresh_two`), of branch
`research/c3-v0-formula-associativity`, unchanged but for the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Placements moved by a relocation -/

section Moves

variable {ρ : SiteRelocation} {Θ Θ' : Placement}

/-- **`ρ` moves the placement `Θ` onto `Θ'`**: the same formulas in the same order, with the subtree
below each address moved onto that below its new one. -/
inductive MovesPlacement (ρ : SiteRelocation) : Placement → Placement → Prop where
  /-- The empty placement. -/
  | nil : MovesPlacement ρ [] []
  /-- One formula more. -/
  | cons (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') {Θ Θ' : Placement}
      (t : MovesPlacement ρ Θ Θ') : MovesPlacement ρ ((C, w) :: Θ) ((C, w') :: Θ')

/-- **The tests of a formula, relocated**, when its subtree is moved. -/
theorem image_tests_movesBelow (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') :
    PreBehaviour.image ρ.relocate (tests C w) = tests C w' := by
  unfold tests
  rw [← image_neg (formulaSites C w) (fun Φ hΦ => (interp_sub C w Φ hΦ).sitePrefixed),
    SiteRelocation.imageSites_formulaSites C h, ← interp_reloc C h]

/-- **The sites of a placement, relocated.** -/
theorem MovesPlacement.imageSites (h : MovesPlacement ρ Θ Θ') :
    ρ.imageSites (placedSites Θ) = placedSites Θ' := by
  induction h with
  | nil =>
      funext ℓ
      exact propext ⟨fun ⟨_, ⟨c, hc, _⟩, _⟩ => absurd hc List.not_mem_nil,
        fun ⟨c, hc, _⟩ => absurd hc List.not_mem_nil⟩
  | cons C hw _ ih =>
      rw [placedSites_cons, placedSites_cons, SiteRelocation.imageSites_sitesUnion,
        SiteRelocation.imageSites_formulaSites C hw, ih]

/-- **The tests of a placement, relocated.** -/
theorem MovesPlacement.image_placedTests (h : MovesPlacement ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (placedTests Θ) = placedTests Θ' := by
  induction h with
  | nil =>
      funext Φ
      refine propext ⟨?_, ?_⟩
      · rintro ⟨Ψ, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨_, rfl, rfl⟩
  | cons C hw _ ih =>
      show PreBehaviour.image ρ.relocate ((tests C _).pretensor (placedTests _)) =
        (tests C _).pretensor (placedTests _)
      rw [PreBehaviour.image_pretensor (SiteRelocation.relocate_disjointUnion ρ),
        image_tests_movesBelow C hw, ih]

/-- **The interpretation of a placement, relocated**: if `ρ` moves `Θ` onto `Θ'`, it sends the
interpretation of `Θ` onto that of `Θ'`. -/
theorem MovesPlacement.image_placed (h : MovesPlacement ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (placed Θ) = placed Θ' := by
  unfold placed
  rw [← image_neg (placedSites Θ) (fun Φ hΦ =>
      SitePrefixed.of_objective (placedTests_located Θ hΦ).objective), h.imageSites,
    h.image_placedTests]

/-- **A relocated member is a member**, at the moved placement, and conversely. -/
theorem MovesPlacement.placed_iff (h : MovesPlacement ρ Θ Θ') {Φ : RawConstellation signature} :
    placed Θ' (ρ.relocate Φ) ↔ placed Θ Φ := by
  rw [← h.image_placed]
  exact ⟨fun ⟨Ψ, hΨ, e⟩ => ρ.relocate_injective e ▸ hΨ, fun hΦ => ⟨Φ, hΦ, rfl⟩⟩

end Moves

/-! ## Two apart addresses as the images of the roots -/

section Pair

/-- **Relocations that move subtrees, in turn.** -/
theorem movesBelow_comp {ρ ρ' : SiteRelocation} {w w' w'' : SequentVertex}
    (h : ρ.MovesBelow w w') (h' : ρ'.MovesBelow w' w'') : (ρ'.comp ρ).MovesBelow w w'' :=
  fun π => by
    show ρ'.map (ρ.map _) = _
    rw [h π, h' π]

/-- **The exchange of two subtrees keeps a subtree apart from both.** -/
theorem swapReloc_movesBelow_self {p q u : SequentVertex} (hp : Apart (Below u) (Below p))
    (hq : Apart (Below u) (Below q)) : (swapReloc p q).MovesBelow u u := fun π => by
  by_cases h : Apart (Below p) (Below q)
  · exact swapReloc_fix h (hp _ (below_address π)) (hq _ (below_address π))
  · exact ite_eq_right h

/-- **Addresses of distinct indices are apart.** -/
theorem apart_of_index {u v : SequentVertex} (h : u.1 ≠ v.1) : Apart (Below u) (Below v) :=
  fun _ h₁ h₂ => h ((index_of_below h₁).symm.trans (index_of_below h₂))

/-- **Two apart addresses are the images of the roots** `(0, [])` and `(1, [])` under a relocation
that moves their subtrees: a shift to two fresh conclusions, then the exchange of each with its
target. -/
theorem exists_movesBelow_pair {v v' : SequentVertex} (hap : Apart (Below v) (Below v')) :
    ∃ ρ : SiteRelocation, ρ.MovesBelow (0, []) v ∧ ρ.MovesBelow (1, []) v' := by
  have ne : ∀ {u u' : SequentVertex}, u.1 ≠ u'.1 → Apart (Below u) (Below u') :=
    fun hne _ h₁ h₂ => hne ((index_of_below h₁).symm.trans (index_of_below h₂))
  let s : SequentVertex := (max v.1 v'.1 + 1, [])
  let s' : SequentVertex := (max v.1 v'.1 + 2, [])
  have hv : Apart (Below s) (Below v) := ne (show max v.1 v'.1 + 1 ≠ v.1 by omega)
  have hv' : Apart (Below s') (Below v') := ne (show max v.1 v'.1 + 2 ≠ v'.1 by omega)
  -- the shift moves the roots to the fresh conclusions, and each exchange keeps the other pair
  have m₀ : (SiteRelocation.shift s.1).MovesBelow (0, []) s := fun π => by
    show StableSite.address (0 + s.1, [] ++ π) = StableSite.address (s.1, [] ++ π)
    rw [Nat.zero_add]
  have m₁ : (SiteRelocation.shift s.1).MovesBelow (1, []) s' := fun π => by
    show StableSite.address (1 + s.1, [] ++ π) = StableSite.address (s'.1, [] ++ π)
    rw [show 1 + s.1 = s'.1 from Nat.add_comm 1 _]
  exact ⟨(swapReloc s' v').comp ((swapReloc s v).comp (SiteRelocation.shift s.1)),
    movesBelow_comp (movesBelow_comp m₀ (swapReloc_movesBelow hv))
      (swapReloc_movesBelow_self (ne (show v.1 ≠ max v.1 v'.1 + 2 by omega)) hap),
    movesBelow_comp (movesBelow_comp m₁ (swapReloc_movesBelow_self
      (ne (show max v.1 v'.1 + 2 ≠ max v.1 v'.1 + 1 by omega))
      (ne (show max v.1 v'.1 + 2 ≠ v.1 by omega)))) (swapReloc_movesBelow hv')⟩

end Pair

/-! ## Moves, composed, and the relocations that they determine -/

section Algebra

variable {ρ ρ' σ : SiteRelocation} {Θ Θ' Θ'' Θ₁ Θ₁' Θ₂ Θ₂' : Placement}

/-- **The first entry's subtree is moved onto the first new one's.** -/
theorem MovesPlacement.head {C C' : Formula} {w w' : SequentVertex}
    (h : MovesPlacement ρ ((C, w) :: Θ) ((C', w') :: Θ')) : ρ.MovesBelow w w' := by
  cases h with
  | cons _ hw _ => exact hw

/-- **And the other entries onto the other new ones.** -/
theorem MovesPlacement.tail {c c' : Formula × SequentVertex}
    (h : MovesPlacement ρ (c :: Θ) (c' :: Θ')) : MovesPlacement ρ Θ Θ' := by
  cases h with
  | cons _ _ t => exact t

/-- **Each new entry comes from an entry of the same formula**, whose subtree is moved onto its. -/
theorem MovesPlacement.exists_entry (h : MovesPlacement ρ Θ Θ') :
    ∀ c ∈ Θ', ∃ v, (c.1, v) ∈ Θ ∧ ρ.MovesBelow v c.2 := by
  induction h with
  | nil => exact fun c hc => absurd hc List.not_mem_nil
  | cons C hw _ ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_, List.mem_cons_self, hw⟩
      · obtain ⟨v, hv, hm⟩ := ih c hc
        exact ⟨v, List.mem_cons_of_mem _ hv, hm⟩

/-- **Subtrees moved from apart addresses are apart.** -/
theorem apart_of_movesBelow {w w' v v' : SequentVertex} (hw : ρ.MovesBelow w w')
    (hv : ρ.MovesBelow v v') (h : Apart (Below w) (Below v)) : Apart (Below w') (Below v') := by
  rintro ℓ ⟨π, rfl⟩ ⟨π', e⟩
  rw [← hw π, ← hv π'] at e
  exact h _ ⟨π, rfl⟩ ⟨π', ρ.injective e⟩

/-- **A moved apart placement is apart.** -/
theorem MovesPlacement.placedApart (h : MovesPlacement ρ Θ Θ') (hΘ : PlacedApart Θ) :
    PlacedApart Θ' := by
  induction h with
  | nil => exact hΘ
  | cons C hw t ih =>
      refine List.pairwise_cons.mpr ⟨fun d hd => ?_, ih hΘ.tail⟩
      obtain ⟨v, hv, hm⟩ := t.exists_entry d hd
      exact apart_of_movesBelow hw hm (hΘ.head _ hv)

/-- **Placements moved side by side.** -/
theorem MovesPlacement.append (h₁ : MovesPlacement ρ Θ₁ Θ₁') (h₂ : MovesPlacement ρ Θ₂ Θ₂') :
    MovesPlacement ρ (Θ₁ ++ Θ₂) (Θ₁' ++ Θ₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons C h _ ih => exact .cons C h ih

/-- **A moved placement has the same formulas.** -/
theorem MovesPlacement.map_fst (h : MovesPlacement ρ Θ Θ') : Θ.map Prod.fst = Θ'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons C _ _ ih => simp only [List.map_cons, ih]

/-- **A relocation that moves an append moves its two parts**, when the first parts have the same
formulas. -/
theorem MovesPlacement.append_inv : ∀ {Θ₁ Θ₁' Θ₂ Θ₂' : Placement},
    MovesPlacement ρ (Θ₁ ++ Θ₂) (Θ₁' ++ Θ₂') → Θ₁.map Prod.fst = Θ₁'.map Prod.fst →
      MovesPlacement ρ Θ₁ Θ₁' ∧ MovesPlacement ρ Θ₂ Θ₂'
  | [], [], _, _, h, _ => ⟨.nil, h⟩
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | (C, w) :: Θ₁, (C', w') :: Θ₁', Θ₂, Θ₂', h, hl => by
      cases h with
      | cons _ hw t =>
          obtain ⟨h₁, h₂⟩ := MovesPlacement.append_inv t (by
            simp only [List.map_cons, List.cons.injEq] at hl
            exact hl.2)
          exact ⟨.cons C hw h₁, h₂⟩

/-- **A relocation that moves a placement moves what is taken from the front.** -/
theorem MovesPlacement.take (h : MovesPlacement ρ Θ Θ') :
    ∀ n, MovesPlacement ρ (Θ.take n) (Θ'.take n) := by
  induction h with
  | nil => exact fun n => by simpa using MovesPlacement.nil
  | cons C hw _ ih =>
      intro n
      cases n with
      | zero => exact .nil
      | succ n => exact .cons C hw (ih n)

/-- **And what is dropped from it.** -/
theorem MovesPlacement.drop (h : MovesPlacement ρ Θ Θ') :
    ∀ n, MovesPlacement ρ (Θ.drop n) (Θ'.drop n) := by
  induction h with
  | nil => exact fun n => by simpa using MovesPlacement.nil
  | cons C hw t ih =>
      intro n
      cases n with
      | zero => exact .cons C hw t
      | succ n => exact ih n

/-- **And its entries exchanged** (`swapAt`), two adjacent ones. -/
theorem MovesPlacement.swapAt (h : MovesPlacement ρ Θ Θ') :
    ∀ n, MovesPlacement ρ (swapAt n Θ) (swapAt n Θ') := by
  induction h with
  | nil => exact fun n => by cases n <;> exact .nil
  | cons C hw t ih =>
      intro n
      cases n with
      | zero =>
          cases t with
          | nil => exact .cons C hw .nil
          | cons D hw' t' => exact .cons D hw' (.cons C hw t')
      | succ n => exact .cons C hw (ih n)

/-- **A placement whose subtrees are kept** is moved onto itself. -/
theorem MovesPlacement.of_fixed : ∀ {Θ : Placement}, (∀ c ∈ Θ, ρ.MovesBelow c.2 c.2) →
    MovesPlacement ρ Θ Θ
  | [], _ => .nil
  | (C, _) :: _, h => .cons C (h _ List.mem_cons_self)
      (of_fixed fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- **One relocation after another** moves a placement by both. -/
theorem MovesPlacement.comp (h : MovesPlacement ρ Θ Θ') (h' : MovesPlacement σ Θ' Θ'') :
    MovesPlacement (σ.comp ρ) Θ Θ'' := by
  induction h generalizing Θ'' with
  | nil => cases h'; exact .nil
  | cons C hw _ ih =>
      cases h' with
      | cons _ hw' t' => exact .cons C (movesBelow_comp hw hw') (ih t')

/-- **Two relocations that move a placement onto one placement agree on its sites.** -/
theorem MovesPlacement.map_eq (h : MovesPlacement ρ Θ Θ') (h' : MovesPlacement ρ' Θ Θ') :
    ∀ ℓ, placedSites Θ ℓ → ρ.map ℓ = ρ'.map ℓ := by
  induction h with
  | nil => exact fun ℓ ⟨c, hc, _⟩ => absurd hc List.not_mem_nil
  | cons C hw _ ih =>
      cases h' with
      | cons _ hw' t' =>
          intro ℓ hℓ
          rw [placedSites_cons] at hℓ
          rcases hℓ with hℓ | hℓ
          · obtain ⟨π, rfl⟩ := formulaSites_below C _ hℓ
            rw [hw π, hw' π]
          · exact ih t' ℓ hℓ

/-- **So they relocate alike** a constellation located at its sites. -/
theorem MovesPlacement.relocate_eq (h : MovesPlacement ρ Θ Θ') (h' : MovesPlacement ρ' Θ Θ')
    {Φ : RawConstellation signature} (hΦ : Located (placedSites Θ) Φ) :
    ρ.relocate Φ = ρ'.relocate Φ :=
  RawConstellation.mapRays_congr fun r => by
    rcases hΦ _ _ _ r.rayRef_eq with ⟨b, ℓ, t, hℓ, -, e⟩ | hp
    · rw [e, relocate_siteRay, relocate_siteRay, h.map_eq h' ℓ hℓ]
    · rw [ρ.ray_plain hp, ρ'.ray_plain hp]

/-- **A relocation that moves a placement onto itself keeps** a constellation located at its
sites. -/
theorem MovesPlacement.relocate_self (h : MovesPlacement σ Θ Θ) {Φ : RawConstellation signature}
    (hΦ : Located (placedSites Θ) Φ) : σ.relocate Φ = Φ :=
  σ.relocate_injective ((SiteRelocation.relocate_comp σ σ Φ).trans ((h.comp h).relocate_eq h hΦ))

/-- **A relocation that moves a placement onto itself keeps its sites.** -/
theorem MovesPlacement.map_fixed (h : MovesPlacement ρ Θ Θ) :
    ∀ ℓ, placedSites Θ ℓ → ρ.map ℓ = ℓ := by
  have key : ∀ {Θ Θ' : Placement}, MovesPlacement ρ Θ Θ' → Θ = Θ' →
      ∀ ℓ, placedSites Θ ℓ → ρ.map ℓ = ℓ := by
    intro Θ Θ' h
    induction h with
    | nil => exact fun _ ℓ ⟨c, hc, _⟩ => absurd hc List.not_mem_nil
    | cons C hw _ ih =>
        intro e ℓ hℓ
        injection e with e₁ e₂
        injection e₁ with _ ew
        subst ew
        rw [placedSites_cons] at hℓ
        rcases hℓ with hℓ | hℓ
        · obtain ⟨π, rfl⟩ := formulaSites_below C _ hℓ
          exact hw π
        · exact ih e₂ ℓ hℓ
  exact key h rfl

/-- **Two relocations, one after the other**, are any relocation that moves the entries as they do,
on the constellations located at the sites of the placement. -/
theorem MovesPlacement.relocate_comp_eq (h : MovesPlacement ρ Θ Θ₁) (h₁ : MovesPlacement σ Θ₁ Θ')
    (h' : MovesPlacement ρ' Θ Θ') {Φ : RawConstellation signature}
    (hΦ : Located (placedSites Θ) Φ) : σ.relocate (ρ.relocate Φ) = ρ'.relocate Φ := by
  rw [SiteRelocation.relocate_comp]
  exact (h.comp h₁).relocate_eq h' hΦ

end Algebra

/-! ## Any two apart placements of the same formulas -/

section Exchange

/-- **Two placements of the same formulas, apart together, are exchanged**: some relocation moves
the one onto the other, and keeps the subtree of every address apart from both. -/
theorem exists_movesPlacement_of_apart : ∀ {Θ Θ' : Placement}, Θ.map Prod.fst = Θ'.map Prod.fst →
    PlacedApart (Θ ++ Θ') → ∃ σ : SiteRelocation, MovesPlacement σ Θ Θ' ∧
      ∀ u, (∀ c ∈ Θ ++ Θ', Apart (Below u) (Below c.2)) → σ.MovesBelow u u
  | [], [], _, _ => ⟨⟨id, id⟩, .nil, fun _ _ _ => rfl⟩
  | (C, w) :: Θ, (C', w') :: Θ', hf, hap => by
      obtain ⟨rfl, hf'⟩ := List.cons.inj hf
      have h₀ : PlacedApart ((C, w) :: (C, w') :: (Θ ++ Θ')) := placedApart_of_addresses hap
      obtain ⟨σ, hσ, hk⟩ := exists_movesPlacement_of_apart hf' h₀.tail.tail
      have hw : ∀ c ∈ Θ ++ Θ', Apart (Below w) (Below c.2) :=
        fun c hc => h₀.head c (List.mem_cons_of_mem _ hc)
      refine ⟨σ.comp (swapReloc w w'), .cons C (movesBelow_comp
        (swapReloc_movesBelow (h₀.head _ List.mem_cons_self)) (hk w' h₀.tail.head))
        ((MovesPlacement.of_fixed fun c hc => ?_).comp hσ), fun u hu => ?_⟩
      · have hc := List.mem_append_left Θ' hc
        exact swapReloc_movesBelow_self (fun ℓ h₁ h₂ => hw c hc ℓ h₂ h₁)
          (fun ℓ h₁ h₂ => h₀.tail.head c hc ℓ h₂ h₁)
      · refine movesBelow_comp (swapReloc_movesBelow_self (hu (C, w) List.mem_cons_self)
          (hu (C, w') (List.mem_append_right _ List.mem_cons_self))) (hk u fun c hc => hu c ?_)
        exact (List.mem_append.mp hc).elim (fun h => List.mem_append_left _
          (List.mem_cons_of_mem _ h)) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **Any two apart placements of the same formulas are moved one onto the other by a relocation**,
which keeps the subtrees of given addresses apart from both: through fresh conclusions, whatever the
overlap of the two. -/
theorem exists_movesPlacement {Θ Θ' : Placement} (hf : Θ.map Prod.fst = Θ'.map Prod.fst)
    (hΘ : PlacedApart Θ) (hΘ' : PlacedApart Θ') (Ξ : Placement)
    (hΞ : ∀ d ∈ Θ ++ Θ', ∀ c ∈ Ξ, Apart (Below c.2) (Below d.2)) :
    ∃ σ : SiteRelocation, MovesPlacement σ Θ Θ' ∧ ∀ c ∈ Ξ, σ.MovesBelow c.2 c.2 := by
  let Λ := rootPlacement (Θ.map Prod.fst) (freshIndex (Θ ++ Θ' ++ Ξ))
  have hΛ : ∀ {c d : Formula × SequentVertex}, c ∈ Θ ++ Θ' ++ Ξ → d ∈ Λ →
      Apart (Below c.2) (Below d.2) := fun hc hd ℓ h₁ h₂ => by
    obtain ⟨j, e, -⟩ := mem_rootPlacement _ _ hd
    have h := (index_of_below h₁).symm.trans (index_of_below h₂)
    have := lt_freshIndex hc
    rw [e] at h
    simp only at h
    omega
  obtain ⟨σ, hσ, kσ⟩ := exists_movesPlacement_of_apart (Θ := Θ) (Θ' := Λ)
    (map_fst_rootPlacement _ _).symm (List.pairwise_append.mpr ⟨hΘ, rootPlacement_apart _ _,
      fun c hc d hd => hΛ (List.mem_append_left _ (List.mem_append_left _ hc)) hd⟩)
  obtain ⟨τ, hτ, kτ⟩ := exists_movesPlacement_of_apart (Θ := Λ) (Θ' := Θ')
    ((map_fst_rootPlacement _ _).trans hf) (List.pairwise_append.mpr ⟨rootPlacement_apart _ _, hΘ',
      fun c hc d hd ℓ h₁ h₂ =>
        hΛ (List.mem_append_left _ (List.mem_append_right _ hd)) hc ℓ h₂ h₁⟩)
  refine ⟨τ.comp σ, hσ.comp hτ, fun c hc => movesBelow_comp (kσ c.2 fun d hd => ?_)
    (kτ c.2 fun d hd => ?_)⟩
  · exact (List.mem_append.mp hd).elim (fun h => hΞ d (List.mem_append_left _ h) c hc)
      fun h => hΛ (List.mem_append_right _ hc) h
  · exact (List.mem_append.mp hd).elim (fun h => hΛ (List.mem_append_right _ hc) h)
      fun h => hΞ d (List.mem_append_right _ h) c hc

end Exchange

/-! ## Fresh root addresses -/

section Fresh

variable {n : Nat} {Θ : Placement}

/-- **The indices of a placement are below `n`**, so that the root addresses `n` and `n + 1` are
fresh for it. -/
def IndexLt (n : Nat) (Θ : Placement) : Prop := ∀ c ∈ Θ, c.2.1 < n

theorem indexLt_freshIndex (Θ : Placement) : IndexLt (freshIndex Θ) Θ := fun _ hc =>
  lt_freshIndex hc

/-- **Two fresh root addresses.** -/
theorem placedApart_fresh_two (D E : Formula) (hn : IndexLt n Θ) (h : PlacedApart Θ) :
    PlacedApart ((D, (n, [])) :: (E, (n + 1, [])) :: Θ) := by
  refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_, h⟩⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index (by show n ≠ n + 1; omega)
    · exact apart_of_index (by
        have := hn d hd
        show n ≠ d.2.1
        omega)
  · exact apart_of_index (by
      have := hn d hd
      show n + 1 ≠ d.2.1
      omega)

end Fresh

end TranscendentalSyntax.MLL.LocalisedStellar
