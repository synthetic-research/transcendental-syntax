import Experiments.LocalisedStellar.Interpretation
import TranscendentalSyntax.DerivationPartitions
import TranscendentalSyntax.LocatedOneClassOrientation

/-!
# The localised stellar model: the order of a placement, and one formula

Two laws of the n-ary interpretation of placements in the localised stellar model ((V0) in #58, C3),
and facts on placements, one or two of them, and on their duals, for the members of sequents and for
the cuts between them. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it proves.** `placed Θ` is the negation, at the placement's sites, of the pre-tensor of the
tests of its formulas (`LocalisedStellar.Interpretation`, item 9).
- *The order does not matter* (`placed_perm`). The tests of a permuted placement are the tests of
  the placement, up to presentation (`placedTests_perm`), and the sites are the same, so the members
  are the same. The formulas keep their addresses: the exchange of two conclusions of a sequent also
  moves them to other roots, which is a relocation, and is not stated here.
- *One formula is its interpretation* (`placed_singleton`): `placed [(C, w)] = interp C w`, at the
  same sites (`placedSites_singleton`). The tests of the placement are those of `C`, each with `∅`
  added, which changes no orthogonality, and `⟦C⟧^⊥⊥ = ⟦C⟧`.
- *Apartness is about the addresses* (`placedApart_of_snd_sublist`): a placement whose addresses
  form a sublist of an apart placement's is apart, whatever the formulas. That apartness does not
  depend on the order is the main library's `PlacedApart.perm`.
- *A nonempty placement has a site* (`exists_placedSites_of_ne_nil`).
- *Two placements, one after the other.* When `Θ₁ ++ Θ₂` is apart, so are `Θ₁` and `Θ₂`
  (`placedApart_append_left`, `placedApart_append_right`), their addresses and their sites are apart
  (`placedApart_append_across`, `placedSites_append_apart`), and its signs agree with those of each
  on its sites (`placedSign_append`, `placedSign_append_left`, `placedSign_append_right`). The tests
  of `Θ₁ ++ Θ₂` are, up to presentation, the unions of a test of `Θ₁` and one of `Θ₂`
  (`exists_placedTests_append`, `placedTests_append_split`). Its sites are the main library's
  `placedSites_append`.
- *The dual of a placement* (`dualPlacement`): the duals of its formulas at the same addresses. It
  has the same sites (`placedSites_dualPlacement`), and, when it is apart, the opposite signs there
  (`placedSign_dualPlacement`; `placedSign_of_dual` for a placement of which it is a part).
- *Parts of a placement, in any order.* A placement whose addresses, counted, are among those of an
  apart placement is apart (`placedApart_of_addresses`), and two such parts have apart sites
  (`placedSites_apart_of_addresses`). The counts are an argument that `omega` fills. This
  generalises `placedApart_of_snd_sublist` and the main library's `PlacedApart.perm`. Apartness of
  two sets of sites is symmetric (`apart_comm`).
- *The children of an address.* The children of apart addresses are apart
  (`apart_children_of_apart`), and an address whose two children are apart from another one is apart
  from it (`apart_of_children`), so an entry may take the place of its two children
  (`placedApart_of_children`). With the main library's `PlacedApart.children`, which puts the two
  children of an entry in its place, and `placedApart_of_addresses`, these give the apartness of the
  premises of the multiplicative rules. The children of three entries, in their places, are apart
  (`placedApart_three_children`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 5 [H3]: orthogonality, which does not see presentations (`Orthogonal.of_equiv`).
- Items 6–8 [H1, H2], in `placed_singleton` only: relative negation and the interpretation of every
  formula, which is closed (`neg_neg_interp`).
- Item 9: the n-ary interpretation of placements, of which that of sequents is the root case.
Items 1–4 and 10 (execution, the rays, the selection, the universe and the vehicles) are used only
through these.

**Changes from the research proofs.** The statements are those of the probes, under the same names.
The probe's `placedApart_perm` is not declared again: it is the main library's `PlacedApart.perm`,
with the permutation in the other direction. The dual of a placement and the parts counted are new,
for the cuts (`LocalisedStellar.CutTrees`), where the probes derive each apartness by hand.
`apart_children_of_apart` is the multiplicative probe's `apart_children_four`, and
`apart_of_children` its lemma of that name.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. `placedTests_perm`, `placed_perm` and
`placed_singleton` are the model's forms of the main library's facts of the same names in
`OneClassBasis`, which are about (c)'s tests, not the model's.

**Not here.** That `placed` is the iterated local par. `LocalisedStellar.Associativity` proves it
for two conclusions (`sequent_two`), and `LocalisedStellar.BlockDecomposition` for every placement
and every bracketing of it, under `hMGU` (`placed_eq_iterPar`). Statements of the research probes
`Probe/PlacedPerm.lean`, `Probe/SequentHoldsSite.lean` (its `exists_placedSites_of_ne_nil`),
`Probe/Bracketing.lean` and `Probe/BlockFacts.lean` (their facts on placements),
`Probe/BlockTrees.lean` (its `placedSites_append_apart`) and `Probe/BlockDecomposition.lean` (its
facts on the tests of two placements), and `Probe/MultiplicativePar.lean` and
`Probe/MultiplicativeTensor.lean` (the children of an address), of branch
`research/c3-v0-formula-associativity`, unchanged but for the names above. The order of a placement
matters to the middle member of two composites (#58 issuecomment-7130371689).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The addresses and the sites of a placement -/

section Addresses

/-- **A placement whose addresses form a sublist of an apart placement's is apart.** The formulas do
not matter. -/
theorem placedApart_of_snd_sublist {Θ Θ' : Placement}
    (s : (Θ'.map Prod.snd).Sublist (Θ.map Prod.snd)) (h : PlacedApart Θ) : PlacedApart Θ' := by
  have h' := (List.pairwise_map (f := Prod.snd)
    (R := fun w v => MLL.Apart (Below w) (Below v)) (l := Θ)).mpr h
  exact (List.pairwise_map (f := Prod.snd)
    (R := fun w v => MLL.Apart (Below w) (Below v)) (l := Θ')).mp (h'.sublist s)

/-- **A nonempty placement has a site.** -/
theorem exists_placedSites_of_ne_nil {Θ : Placement} (hne : Θ ≠ []) : ∃ ℓ, placedSites Θ ℓ := by
  cases Θ with
  | nil => exact absurd rfl hne
  | cons c Θ =>
      obtain ⟨ℓ, hℓ⟩ := SitePartition.formulaSites_nonempty c.1 c.2
      exact ⟨ℓ, c, List.mem_cons_self, hℓ⟩

/-- **The sites of a placement of one formula are the formula's sites.** -/
theorem placedSites_singleton (C : Formula) (w : SequentVertex) :
    placedSites [(C, w)] = formulaSites C w :=
  funext fun _ => propext
    ⟨fun ⟨c, hc, h⟩ => by
      rw [List.mem_singleton] at hc
      subst hc
      exact h,
    fun h => ⟨(C, w), List.mem_singleton_self _, h⟩⟩

end Addresses

/-! ## The children of an address -/

section Children

variable {w u v : SequentVertex}

/-- **The children of apart addresses are apart.** -/
theorem apart_children_of_apart (h : Apart (Below u) (Below v)) (b b' : Branch) :
    Apart (Below (child u b)) (Below (child v b')) :=
  fun ℓ h₁ h₂ => h ℓ (below_of_child h₁) (below_of_child h₂)

/-- **An address whose two children are apart from another one is apart from it.** -/
theorem apart_of_children (hl : Apart (Below (child w .left)) (Below u))
    (hr : Apart (Below (child w .right)) (Below u)) : Apart (Below w) (Below u) := by
  rintro ℓ ⟨π, rfl⟩ ⟨π', e⟩
  obtain ⟨hi, hr'⟩ : w.1 = u.1 ∧ w.2 ++ π = u.2 ++ π' := Prod.mk.inj (StableSite.address.inj e)
  rcases List.append_eq_append_iff.mp hr' with ⟨as, h₁, h₂⟩ | ⟨bs, h₁, h₂⟩
  · -- `u` is at or below `w`
    cases as with
    | nil =>
        -- `u` is `w`
        refine hl (.address ((child w .left).1, (child w .left).2)) ⟨[], by simp⟩
          ⟨[.left], ?_⟩
        simp only [child, hi, h₁, List.append_nil]
    | cons b as =>
        have hb : Below (child w b) (.address u) := ⟨as, by
          simp only [child, List.append_assoc, List.cons_append, List.nil_append, hi]
          exact congrArg StableSite.address (Prod.ext rfl h₁)⟩
        cases b with
        | left => exact hl _ hb (below_self u)
        | right => exact hr _ hb (below_self u)
  · -- `w` is at or below `u`
    refine hl (.address (child w .left)) (below_self _) ⟨bs ++ [.left], ?_⟩
    simp only [child, hi, h₁, List.append_assoc]

/-- **An entry in the place of its two children**: the converse of the main library's
`PlacedApart.children`, for any formulas. -/
theorem placedApart_of_children {C D E : Formula} {Θ : Placement}
    (h : PlacedApart ((C, child w .left) :: (D, child w .right) :: Θ)) :
    PlacedApart ((E, w) :: Θ) :=
  List.pairwise_cons.mpr ⟨fun d hd => apart_of_children (h.head d (List.mem_cons_of_mem _ hd))
    (h.tail.head d hd), h.tail.tail⟩

end Children

/-! ## The order of a placement -/

section Order

/-- **The tests of a permuted placement are the tests of the placement**, up to presentation. -/
theorem placedTests_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') :
    ∀ {T : RawConstellation signature}, placedTests Θ T →
      ∃ T', placedTests Θ' T' ∧ Nonempty (T.PresentationEquiv T') := by
  induction p with
  | nil => exact fun hT => ⟨_, hT, ⟨.refl _⟩⟩
  | cons x _ ih =>
      obtain ⟨C, w⟩ := x
      rintro _ ⟨a, t, ha, ht, rfl⟩
      obtain ⟨t', ht', ⟨e⟩⟩ := ih ht
      exact ⟨_, ⟨a, t', ha, ht', rfl⟩,
        ⟨(RawConstellation.PresentationEquiv.refl a).disjointUnion e⟩⟩
  | swap x y l =>
      obtain ⟨C, w⟩ := x
      obtain ⟨D, v⟩ := y
      rintro _ ⟨b, _, hb, ⟨a, t, ha, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, _, ha, ⟨b, t, hb, ht, rfl⟩, rfl⟩, ⟨unionLeftComm b a t⟩⟩
  | trans _ _ ih₁ ih₂ =>
      intro T hT
      obtain ⟨T₁, h₁, ⟨e₁⟩⟩ := ih₁ hT
      obtain ⟨T₂, h₂, ⟨e₂⟩⟩ := ih₂ h₁
      exact ⟨T₂, h₂, ⟨e₁.trans e₂⟩⟩

/-- **The members of a placement do not depend on the order of its formulas.** -/
theorem placed_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') {Φ : RawConstellation signature}
    (h : placed Θ Φ) : placed Θ' Φ := by
  have hs : placedSites Θ = placedSites Θ' := funext fun ℓ =>
    propext (SitePartition.placedSites_perm p ℓ)
  refine ⟨by rw [← hs]; exact h.1, fun T' hT' => ?_⟩
  obtain ⟨T, hT, ⟨e⟩⟩ := placedTests_perm p.symm hT'
  exact (h.2 T hT).of_equiv (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl Φ))
    fun ℓ hl => by rw [← hs]; exact hl

end Order

/-! ## One formula -/

section Singleton

/-- **The interpretation of a placement of one formula is the formula's interpretation**: its
tests are those of the formula, each with `∅` added, which changes no orthogonality, and
`⟦C⟧^⊥⊥ = ⟦C⟧`. -/
theorem placed_singleton (C : Formula) (w : SequentVertex) : placed [(C, w)] = interp C w := by
  have key : neg (formulaSites C w) (placedTests [(C, w)]) =
      neg (formulaSites C w) (tests C w) := by
    funext Φ
    apply propext
    constructor
    · rintro ⟨hU, h⟩
      refine ⟨hU, fun t ht => ?_⟩
      exact (h _ ⟨t, _, ht, rfl, rfl⟩).of_equiv
        ((RawConstellation.disjointUnion_empty_right t).disjointUnion
          (RawConstellation.PresentationEquiv.refl Φ)) fun _ h => h
    · rintro ⟨hU, h⟩
      refine ⟨hU, ?_⟩
      rintro _ ⟨t, _, ht, rfl, rfl⟩
      exact (h t ht).of_equiv
        ((RawConstellation.disjointUnion_empty_right t).symm.disjointUnion
          (RawConstellation.PresentationEquiv.refl Φ)) fun _ h => h
  unfold placed
  rw [placedSites_singleton, key]
  exact neg_neg_interp C w

end Singleton

/-! ## Two placements, one after the other -/

section Append

variable {Θ₁ Θ₂ : Placement}

/-- **The first part of an apart placement is apart.** -/
theorem placedApart_append_left (h : PlacedApart (Θ₁ ++ Θ₂)) : PlacedApart Θ₁ :=
  (List.pairwise_append.mp h).1

/-- **So is the second.** -/
theorem placedApart_append_right (h : PlacedApart (Θ₁ ++ Θ₂)) : PlacedApart Θ₂ :=
  (List.pairwise_append.mp h).2.1

/-- **The addresses of one are apart from those of the other.** -/
theorem placedApart_append_across (h : PlacedApart (Θ₁ ++ Θ₂)) :
    ∀ c ∈ Θ₁, ∀ d ∈ Θ₂, Apart (Below c.2) (Below d.2) :=
  (List.pairwise_append.mp h).2.2

/-- **The two parts of an apart placement have apart sites.** -/
theorem placedSites_append_apart (h : PlacedApart (Θ₁ ++ Θ₂)) :
    Apart (placedSites Θ₁) (placedSites Θ₂) :=
  placedSites_apart (placedApart_append_across h)

/-- **The signs of a placement split along an append.** -/
theorem placedSign_append (Θ₁ Θ₂ : Placement) (ℓ : StableSite) :
    placedSign (Θ₁ ++ Θ₂) ℓ = (placedSign Θ₁ ℓ && placedSign Θ₂ ℓ) := by
  induction Θ₁ with
  | nil => simp [placedSign]
  | cons c Θ ih =>
      obtain ⟨C, w⟩ := c
      show (leafSign C w ℓ && placedSign (Θ ++ Θ₂) ℓ) = ((leafSign C w ℓ && placedSign Θ ℓ) && _)
      rw [ih, Bool.and_assoc]

/-- **The signs of `Θ₁ ++ Θ₂` agree with those of `Θ₁` on the sites of `Θ₁`**, when it is apart. -/
theorem placedSign_append_left (h : PlacedApart (Θ₁ ++ Θ₂)) {ℓ : StableSite}
    (hℓ : placedSites Θ₁ ℓ) : placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₁ ℓ := by
  rw [placedSign_append, placedSign_of_not_placedSites Θ₂ (placedSites_append_apart h ℓ hℓ),
    Bool.and_true]

/-- **And with those of `Θ₂` on the sites of `Θ₂`.** -/
theorem placedSign_append_right (h : PlacedApart (Θ₁ ++ Θ₂)) {ℓ : StableSite}
    (hℓ : placedSites Θ₂ ℓ) : placedSign (Θ₁ ++ Θ₂) ℓ = placedSign Θ₂ ℓ := by
  rw [placedSign_append,
    placedSign_of_not_placedSites Θ₁ fun h' => placedSites_append_apart h ℓ h' hℓ, Bool.true_and]

/-- **A test of `Θ₁` and one of `Θ₂` make one of `Θ₁ ++ Θ₂`**, up to presentation. -/
theorem exists_placedTests_append : ∀ (Θ₁ Θ₂ : Placement) {T₁ T₂ : RawConstellation signature},
    placedTests Θ₁ T₁ → placedTests Θ₂ T₂ →
      ∃ T, placedTests (Θ₁ ++ Θ₂) T ∧ Nonempty ((T₁.disjointUnion T₂).PresentationEquiv T)
  | [], _, _, T₂, rfl, h₂ => ⟨T₂, h₂, ⟨RawConstellation.disjointUnion_empty_left T₂⟩⟩
  | (C, w) :: Θ₁, Θ₂, _, T₂, ⟨t, T', ht, hT', rfl⟩, h₂ => by
      obtain ⟨T, hT, ⟨e⟩⟩ := exists_placedTests_append Θ₁ Θ₂ hT' h₂
      exact ⟨t.disjointUnion T, ⟨t, T, ht, hT, rfl⟩,
        ⟨(RawConstellation.disjointUnion_assoc t T' T₂).trans
          ((RawConstellation.PresentationEquiv.refl t).disjointUnion e)⟩⟩

/-- **A test of `Θ₁ ++ Θ₂` is, up to presentation, a union of a test of `Θ₁` and one of `Θ₂`.** -/
theorem placedTests_append_split : ∀ (Θ₁ Θ₂ : Placement) {T : RawConstellation signature},
    placedTests (Θ₁ ++ Θ₂) T → ∃ T₁ T₂, placedTests Θ₁ T₁ ∧ placedTests Θ₂ T₂ ∧
      Nonempty ((T₁.disjointUnion T₂).PresentationEquiv T)
  | [], _, T, h => ⟨emptyConstellation signature, T, rfl, h,
      ⟨RawConstellation.disjointUnion_empty_left T⟩⟩
  | (C, w) :: Θ₁, Θ₂, _, ⟨t, T', ht, hT', rfl⟩ => by
      obtain ⟨T₁, T₂, h₁, h₂, ⟨e⟩⟩ := placedTests_append_split Θ₁ Θ₂ hT'
      exact ⟨t.disjointUnion T₁, T₂, ⟨t, T₁, ht, h₁, rfl⟩, h₂,
        ⟨(RawConstellation.disjointUnion_assoc t T₁ T₂).trans
          ((RawConstellation.PresentationEquiv.refl t).disjointUnion e)⟩⟩

end Append

/-! ## The dual of a placement -/

section Dual

/-- **The dual of a placement**: the duals of its formulas, at the same addresses. -/
def dualPlacement (Θ : Placement) : Placement := Θ.map fun c => (c.1.dual, c.2)

theorem dualPlacement_nil : dualPlacement [] = [] := rfl

theorem dualPlacement_cons (C : Formula) (w : SequentVertex) (Θ : Placement) :
    dualPlacement ((C, w) :: Θ) = (C.dual, w) :: dualPlacement Θ := rfl

theorem dualPlacement_append (Θ₁ Θ₂ : Placement) :
    dualPlacement (Θ₁ ++ Θ₂) = dualPlacement Θ₁ ++ dualPlacement Θ₂ :=
  List.map_append

theorem dualPlacement_dualPlacement (Θ : Placement) : dualPlacement (dualPlacement Θ) = Θ := by
  unfold dualPlacement
  rw [List.map_map]
  conv => rhs; rw [← List.map_id Θ]
  exact List.map_congr_left fun c _ => Prod.ext (Formula.dual_dual c.1) rfl

theorem dualPlacement_addresses (Θ : Placement) :
    (dualPlacement Θ).map Prod.snd = Θ.map Prod.snd :=
  List.map_map

/-- **The dual of a placement has the same sites.** -/
theorem placedSites_dualPlacement (Θ : Placement) :
    placedSites (dualPlacement Θ) = placedSites Θ := by
  induction Θ with
  | nil => rfl
  | cons c Θ ih =>
      obtain ⟨C, w⟩ := c
      rw [dualPlacement_cons, placedSites_cons, placedSites_cons, formulaSites_dual, ih]

end Dual

/-! ## Placements by their addresses, in any order -/

section Counted

/-- **A symmetric relation that holds between the entries of a list, pair by pair, holds between
those of every list whose entries are among them, counted.** -/
theorem pairwise_of_count_le {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop}
    (hR : ∀ {x y}, R x y → R y x) {l : List α} (hl : l.Pairwise R) :
    ∀ {l' : List α}, (∀ x, l'.count x ≤ l.count x) → l'.Pairwise R
  | [], _ => .nil
  | x :: t, h => by
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, pairwise_of_count_le hR hl fun z =>
        Nat.le_trans (by rw [List.count_cons]; omega) (h z)⟩
      by_cases e : x = y
      · subst e
        have h₂ : 2 ≤ l.count x := Nat.le_trans (by
          rw [List.count_cons_self]
          exact Nat.succ_le_succ (List.count_pos_iff.mpr hy)) (h x)
        exact (List.pairwise_cons.mp (hl.sublist (List.replicate_sublist_iff.mpr h₂))).1 x
          (List.mem_singleton_self x)
      · have hx : x ∈ l := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by simp) (h x))
        have hy' : y ∈ l := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr
          (List.mem_cons_of_mem x hy)) (h y))
        obtain ⟨s, u, rfl⟩ := List.append_of_mem hx
        rw [List.pairwise_append, List.pairwise_cons] at hl
        rcases List.mem_append.mp hy' with hs | hu
        · exact hR (hl.2.2 y hs x List.mem_cons_self)
        · exact hl.2.1.1 y ((List.mem_cons.mp hu).resolve_left fun h => e h.symm)

/-- **Apart sets of sites are apart in the other order.** -/
theorem apart_comm {L₁ L₂ : StableSite → Prop} (h : Apart L₁ L₂) : Apart L₂ L₁ :=
  fun ℓ h₁ h₂ => h ℓ h₂ h₁

/-- **Apartness sees the addresses only, in any order, and passes to parts**: a placement is apart
when its addresses, counted, are among those of an apart placement. The count is checked by
`omega`. -/
theorem placedApart_of_addresses {Θ Θ' : Placement} (hap : PlacedApart Θ)
    (h : ∀ x, (Θ'.map Prod.snd).count x ≤ (Θ.map Prod.snd).count x := by
      intro x
      simp only [List.map_cons, List.map_append, List.map_nil, dualPlacement_addresses,
        List.count_append, List.count_cons, List.count_nil]
      omega) : PlacedApart Θ' := by
  let R : SequentVertex → SequentVertex → Prop := fun u v => Apart (Below u) (Below v)
  exact (List.pairwise_map (R := R) (f := Prod.snd)).mp (pairwise_of_count_le (R := R)
    (fun hab ℓ h₁ h₂ => hab ℓ h₂ h₁) ((List.pairwise_map (R := R) (f := Prod.snd)).mpr hap) h)

/-- **Two parts of an apart placement, in any order, have apart sites.** -/
theorem placedSites_apart_of_addresses {Θ Θ₁ Θ₂ : Placement} (hap : PlacedApart Θ)
    (h : ∀ x, ((Θ₁ ++ Θ₂).map Prod.snd).count x ≤ (Θ.map Prod.snd).count x := by
      intro x
      simp only [List.map_cons, List.map_append, List.map_nil, dualPlacement_addresses,
        List.count_append, List.count_cons, List.count_nil]
      omega) : Apart (placedSites Θ₁) (placedSites Θ₂) :=
  placedSites_append_apart (placedApart_of_addresses hap h)

/-- **The children of three entries of an apart placement, in their places, are apart**, for any
formulas. -/
theorem placedApart_three_children {C D E : Formula} {u v w : SequentVertex} {Θ : Placement}
    (hap : PlacedApart ((E, u) :: (E, v) :: (E, w) :: Θ)) :
    PlacedApart ((C, child u .left) :: (D, child u .right) :: (C, child v .left) ::
      (D, child v .right) :: (C, child w .left) :: (D, child w .right) :: Θ) := by
  have h₁ : PlacedApart ((C, child u .left) :: (D, child u .right) :: (E, v) :: (E, w) :: Θ) :=
    PlacedApart.children hap
  have h₂ : PlacedApart ((E, v) :: (C, child u .left) :: (D, child u .right) :: (E, w) :: Θ) :=
    placedApart_of_addresses h₁
  have h₃ : PlacedApart ((C, child v .left) :: (D, child v .right) :: (C, child u .left) ::
      (D, child u .right) :: (E, w) :: Θ) := PlacedApart.children h₂
  have h₄ : PlacedApart ((E, w) :: (C, child v .left) :: (D, child v .right) ::
      (C, child u .left) :: (D, child u .right) :: Θ) := placedApart_of_addresses h₃
  have h₅ : PlacedApart ((C, child w .left) :: (D, child w .right) :: (C, child v .left) ::
      (D, child v .right) :: (C, child u .left) :: (D, child u .right) :: Θ) :=
    PlacedApart.children h₄
  exact placedApart_of_addresses h₅

/-- **Where the dual of `Θ'` is a part of `Θ`, the sites of `Θ'` are sites of `Θ`, with the opposite
signs**, for apart placements. -/
theorem placedSign_of_dual {Θ Θ' : Placement} (hΘ : PlacedApart Θ) (hΘ' : PlacedApart Θ')
    (h : ∀ c, (dualPlacement Θ').count c ≤ Θ.count c) {ℓ : StableSite} (hℓ : placedSites Θ' ℓ) :
    placedSites Θ ℓ ∧ placedSign Θ ℓ = !placedSign Θ' ℓ := by
  obtain ⟨c, hc, hcℓ⟩ := hℓ
  have hc' : (c.1.dual, c.2) ∈ dualPlacement Θ' := List.mem_map.mpr ⟨c, hc, rfl⟩
  have hm : (c.1.dual, c.2) ∈ Θ :=
    List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hc') (h (c.1.dual, c.2)))
  have hd : formulaSites c.1.dual c.2 ℓ := by rw [formulaSites_dual]; exact hcℓ
  refine ⟨⟨_, hm, hd⟩, ?_⟩
  rw [placedSign_eq_leafSign hΘ hm hd, placedSign_eq_leafSign hΘ' hc hcℓ, leafSign_dual _ _ hcℓ]

/-- **The dual of an apart placement has the opposite signs, at its sites.** -/
theorem placedSign_dualPlacement {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite}
    (hℓ : placedSites Θ ℓ) : placedSign (dualPlacement Θ) ℓ = !placedSign Θ ℓ :=
  (placedSign_of_dual (placedApart_of_addresses hΘ) hΘ (fun _ => Nat.le_refl _) hℓ).2

end Counted

end TranscendentalSyntax.MLL.LocalisedStellar
