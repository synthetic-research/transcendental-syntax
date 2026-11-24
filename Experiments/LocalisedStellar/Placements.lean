import Experiments.LocalisedStellar.Interpretation
import TranscendentalSyntax.DerivationPartitions
import TranscendentalSyntax.LocatedOneClassOrientation

/-!
# The localised stellar model: the order of a placement, and one formula

Two laws of the n-ary interpretation of placements in the localised stellar model ((V0) in #58, C3),
and facts on placements, one or two of them, for the members of sequents and for the cuts between
them. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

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

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 5 [H3]: orthogonality, which does not see presentations (`Orthogonal.of_equiv`).
- Items 6–8 [H1, H2], in `placed_singleton` only: relative negation and the interpretation of every
  formula, which is closed (`neg_neg_interp`).
- Item 9: the n-ary interpretation of placements, of which that of sequents is the root case.
Items 1–4 and 10 (execution, the rays, the selection, the universe and the vehicles) are used only
through these.

**Changes from the research proofs.** The statements are those of the probes, under the same names.
The probe's `placedApart_perm` is not declared again: it is the main library's `PlacedApart.perm`,
with the permutation in the other direction.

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
facts on the tests of two placements), of branch `research/c3-v0-formula-associativity`, unchanged.
The order of a placement matters to the middle member of two composites (#58
issuecomment-7130371689).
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

end TranscendentalSyntax.MLL.LocalisedStellar
