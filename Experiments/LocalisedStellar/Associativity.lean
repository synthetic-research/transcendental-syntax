import Experiments.LocalisedStellar.Atoms
import TranscendentalSyntax.PartitionOrthogonality

/-!
# The localised stellar model: the associativity boundary

Where associativity stops in the localised stellar model ((V0) in #58, C3). The module proves that
the tensor and the local par are not associative on arbitrary behaviours, that closure at a
formula's sites does not extend locally, and the inclusions that hold with no assumption on
unification. On the interpretations of formulas both connectives are associative, under `hMGU`:
`LocalisedStellar.FormulaAssociativity`. The negative results are part of the model's
characterisation: without them, the theorem package would look more complete than it is. Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

**Its contract here** (the items and hypotheses of `LocalisedStellar.Core`'s header).
- Items 1, 4 and 5 [H3]: one-class counting on the library's ray-injective execution, in `𝒰ᵒ`. A
  component with no correct saturated diagram has no class (`RawConstellation.NoClass`), and the
  linear base admits it: the black hole lies in `𝒰ᵒ` (`hole_universe`).
- Item 2 [H4]: site rays with plain payloads, linked by sign, site and unification of the payloads.
  The black hole is three site rays with the payloads `X`, `l·X` and `X·r` (`leftX`, `xRight`).
- Item 6 [H1]: relative negation, at the location of what is negated, so a test at a larger
  location may have stars at sites that the formula does not have.
- Item 7 [H2]: the shapes of the members and tests of the basis (`member_side_basis`,
  `test_side`).
- Item 8 [H1]: the tensor and the local par (`tensor`, `par`).
- Item 9: the n-ary interpretation of sequents at their root placement (`sequent`), by
  definition.
- Item 3 is not used: the statements are for the site colours.

**The mechanism: the black hole** (`hole`, `hole_noClass`). `hole w k = [+w(X), +k(l·X), −k(X·r)]`
is one star whose two rays at `k` are each other's only partners. At any copy of the star the two
link equations put `X := r` and `X := l`, so no correct saturated diagram has a vertex there
(`no_vertex_at_hole`): the hole has no class, and one-class counting does not see it. It swallows
a test of `Xⱼ`: for a side `n` at `w` with special ray `−w(t)`, `n ⊎ hole w k` has no class either
(`hole_side_noClass`), since a diagram at `n`'s star reaches the hole through `−w(t)` and `+w(X)`.
- *Payloads make such a component possible*: the conflict is between `l·X` and `X·r`, which unify
  with their variables kept apart (`unifiable_leftX_xRight`), while the two links at one copy of
  the star ask its `X` to be both `r` and `l`.
- *Relative orthogonality lets a larger location admit it as a test.* At a location `L` holding
  `v`, `w` and `k`, the hole is a test of `A ⊙ B` (`hole_test`), for `A` whose members are sides at
  `v` with a star and a special `+v` ray, and `B` whose members are sides at `w` with special `−w`
  ray, and `∅` fails it (`empty_not_closure`). At the formula's own sites `{v, w}` no test can do
  this: a test there is orthogonal to the generic member `[+v(X)] ⊎ [−w(X)]` (`genericPair`),
  which links every ray of the other sign at `v` and at `w`, so it is one star with no link inside
  (`test_one_star`).

**Negative: associativity fails on arbitrary behaviours** (`tensor_not_assoc`, `par_not_assoc`).
At pairwise distinct sites `v`, `w` and `k`, take `⟦Xᵢ⟧ = Ωᵒ_i` at `v`, `⟦Xⱼ^⊥⟧` at `w` and
`{∅}^⊥⊥` at `k` (`emptyBehaviour`, whose members have no star, `emptyBehaviour_none`). Then `∅` is
a member of `(⟦Xᵢ⟧ ⊗ ⟦Xⱼ^⊥⟧) ⊗ {∅}^⊥⊥`, as it is of the inner tensor, and not of
`⟦Xᵢ⟧ ⊗ (⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥)`, which the black hole at `k` tests: the members of the inner tensor at
`{w, k}` are tests of `Xⱼ` (`inner_tensor_sides`), since the test `[+w(X), +k(X)] ⊎ [−k(X)]`
(`blockingTest`) leaves no partner to a ray at `k`. For the local par, with `¬⟦Xᵢ⟧`, `⟦Xⱼ⟧` and
`¬{∅}^⊥⊥`, the black hole is a member of the right bracketing and not of the left. Two of the
three operands are formula behaviours. The third, `{∅}^⊥⊥`, is not, and it is the one that leaves
its site free for the hole.

**Negative: closure does not extend locally** (`tensor_closure_not_local`,
`closure_extension_fails`, `hBC_fails`, `not_eliminable`). The general form is
`closure_not_extend`: for `A ∋ [+v(X)]` and `B ∋ [−w(X)]` as above, the closure of `A ⊙ B` at
`{v, w}` contains `∅`, and its closure at any `L ⊇ {v, w, k}` with `k ∉ {v, w}` does not. For the
formula behaviours, `∅` is a member of `⟦Xᵢ ⊗ Xⱼ^⊥⟧` at its sites, and not of the closure of
`⟦Xᵢ⟧ ⊙ ⟦Xⱼ^⊥⟧` at one site more (`tensor_closure_not_local`, and `tensor_closure_not_local_here`
with the tensor's own address). So:
- closure extension, which (c) has (`biorthogonalIn_extend_oneAt`), is false in the model
  (`closure_extension_fails`);
- the model's form of the library's foreign-site elimination (`EliminableSites`, the form of
  `SitesEliminable` with relative orthogonality) would extend closures (`extend_of_eliminable`),
  so it fails (`not_eliminable`);
- the model's form of the hypothesis `hBC` of the library's `tensorAt_assoc`, that an inner tensor
  lies in the closure at the union of all three locations, fails for the sequent par: for every
  sequent `⊢ C₁, Xᵢ^⊥, Xⱼ` at its root placement, the pre-tensor of the tests of `Xᵢ^⊥` and `Xⱼ`,
  closed at their sites, contains `∅`, and closed at the sequent's sites does not (`hBC_fails`).

**Positive** (`sequent_two`, `right_subset_sequent`, `left_subset_sequent`). For two conclusions
the n-ary interpretation is the local par: `⟦⊢ C₁, C₂⟧ᵒ = ⟦C₁⟧ ⅋ ⟦C₂⟧` at the roots, an equality of
pre-behaviours, by `A^⊥⊥⊥ = A^⊥` (`sequent_two`). For three conclusions both bracketings of the
local par are included in it, for all formulas: `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) ⊆ ⟦⊢ C₁, C₂, C₃⟧ᵒ`
(`right_subset_sequent`) and `(⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧ ⊆ ⟦⊢ C₁, C₂, C₃⟧ᵒ` (`left_subset_sequent`).

**On formulas.** Two statements are not proved here, and are in
`LocalisedStellar.FormulaAssociativity`, under `hMGU`:
- *Formula-level associativity*: the tensor and the local par are associative on the interpretations
  of formulas, at any apart addresses (`par_assoc_apart`, `tensor_assoc_apart`).
- *The n-ary interpretation is the iterated par*, for every nonempty sequent and every bracketing of
  its root placement (`sequent_eq_iterPar`): so the inclusions of `right_subset_sequent` and
  `left_subset_sequent` are equalities. Those inclusions need no `hMGU`, nor does `sequent_two`. The
  empty sequent has no bracketing, and nothing is said of it.

The counterexamples above do not contradict these, since their third operand is not a formula
behaviour. What they show is that the library's inputs to associativity, closure extension and an
inner tensor in the larger closure, fail in the model (`closure_extension_fails`, `hBC_fails`,
`not_eliminable`). The proof on formulas uses neither: it executes the members of the
interpretations, by contraction and freezing (`LocalisedStellar.BlockDecomposition`).

**Changes from the research proofs.** The statements are those of the research probes, under the
names here: `sequent_two`, `right_subset_sequent` and `left_subset_sequent` are the probes'
`osequent_two`, `right_subset_osequent` and `left_subset_osequent`. Four helpers of the probes are
not promoted, since the library and the model already prove them, directly or in a general form,
and their uses go there:
- `branch_ne`, `r ≠ l`, to the library's `branchTerm_injective`;
- `supportBelow_union`, bounded support of a union, to the library's
  `RawConstellation.SupportBelow.disjointUnion`;
- `side_negOne` to `side_oneRay false k plainTerm_X`, of `LocalisedStellar.Atoms`;
- `oneg_of_equiv` to `neg_of_equiv`, of `LocalisedStellar.Core`, with the hypotheses in the other
  order.

Elsewhere the proofs call the library's lemmas where the probes call their copies of them
(`noLinks_facts`, `occ_of_rayRef`, `bool_ne_not`). The one-star argument (`test_one_star`, with
`genericPair` and its lemmas) is ported as it is.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`, under its
hypotheses H1–H4: counting classes, on the library's ray-injective execution, #292's linear base
and stable sites, for the site colours; sequents at their root placement. Not ES2022 as printed:
neither Prop 5.17(2), the associativity of the tensor, nor Def 6.2's iterated ⅋. No equivalence
with ES2022's semantics is claimed.

From the research probes `Probe/V0Associativity.lean` and `Probe/V0AxiomRealised.lean` (the
payloads `l·X` and `X·r`) of branch `research/c3-v0-completeness`, unchanged, under the names
here. The probes' copies of declarations of the model and of the library are not promoted.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The black hole -/

section Hole

/-- **`l·X`**, the payload of the black hole's positive ray at `k`. -/
abbrev leftX : Term signature := dot (branchTerm .left) X

/-- **`X·r`**, the payload of its negative ray at `k`. -/
abbrev xRight : Term signature := dot X (branchTerm .right)

theorem plainTerm_leftX : PlainTerm leftX := plainTerm_dot (plainTerm_branchTerm _) plainTerm_X

theorem plainTerm_xRight : PlainTerm xRight := plainTerm_dot plainTerm_X (plainTerm_branchTerm _)

/-- **`l·X` and `X·r` unify**, with their variables kept apart: `X := r` in the first and `X := l`
in the second. -/
theorem unifiable_leftX_xRight : Unifiable leftX xRight :=
  ⟨fun _ => branchTerm .right, fun _ => branchTerm .left, by
    rw [subst_dot, subst_dot, subst_branchTerm, subst_branchTerm]; rfl⟩

/-- **The black hole** `[+w(X), +k(l·X), −k(X·r)]`. -/
def hole (w k : StableSite) : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [siteRay true w X, siteRay true k leftX, siteRay false k xRight]]

/-- **The rays of the black hole**: `+w(X)`, `+k(l·X)` and `−k(X·r)`, at `(0, 0)`, `(0, 1)` and
`(0, 2)`. -/
theorem hole_rayRef {w k : StableSite} {n p : Nat} {x : Term signature}
    (h : (hole w k).rayRef n p = some x) :
    n = 0 ∧ ((p = 0 ∧ x = siteRay true w X) ∨ (p = 1 ∧ x = siteRay true k leftX) ∨
      (p = 2 ∧ x = siteRay false k xRight)) := by
  obtain ⟨rfl, hp, rfl⟩ := RawConstellation.rayRef_ofList_singleton h
  have : p < 3 := hp
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩

theorem rayRef_hole_zero {w k : StableSite} :
    (hole w k).rayRef 0 0 = some (siteRay true w X) := rfl

theorem rayRef_hole_one {w k : StableSite} :
    (hole w k).rayRef 0 1 = some (siteRay true k leftX) := rfl

theorem rayRef_hole_two {w k : StableSite} :
    (hole w k).rayRef 0 2 = some (siteRay false k xRight) := rfl

/-- **The black hole's two rays at `k` are linked.** -/
theorem hole_dual (k : StableSite) :
    Dual selectStable (siteRay true k leftX) (siteRay false k xRight) :=
  (dual_siteRay_iff plainTerm_leftX plainTerm_xRight).mpr ⟨rfl, rfl, unifiable_leftX_xRight⟩

/-- **No correct saturated diagram has a vertex at a star carrying `+k(l·X)` and `−k(X·r)`**,
when every ray linked to either of them is the other one. At such a vertex the first ray is
linked, by saturation, to a copy of `−k(X·r)`, which puts `X := r` there; the second, to a copy of
`+k(l·X)`, which puts `X := l`. -/
theorem no_vertex_at_hole {Ψ : RawConstellation signature} {k : StableSite} {i p q : Nat}
    (hp : Ψ.rayRef i p = some (siteRay true k leftX))
    (hq : Ψ.rayRef i q = some (siteRay false k xRight))
    (hpart : ∀ j p' x, Ψ.rayRef j p' = some x → Dual selectStable (siteRay true k leftX) x ∨
      Dual selectStable x (siteRay true k leftX) → x = siteRay false k xRight)
    (hpart' : ∀ j p' x, Ψ.rayRef j p' = some x → Dual selectStable (siteRay false k xRight) x ∨
      Dual selectStable x (siteRay false k xRight) → x = siteRay true k leftX)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) selectStable)
    (v : Fin D.onRaw.presentation.graph.vertexCount)
    (hv : D.onRaw.presentation.map.vertex v = i) : False := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  rw [← hv] at hp hq
  obtain ⟨r1, -, hr1⟩ := RawConstellation.exists_ray_of_rayRef hp
  obtain ⟨r2, -, hr2⟩ := RawConstellation.exists_ray_of_rayRef hq
  obtain ⟨w, s, hds, eq⟩ := PresentedDiagram.exists_edge_of_portIncident D.onRaw hθ r1
    (PresentedDiagram.portIncident_of_dual D.onRaw hsat r1 r2
      (by rw [hr1, hr2]; exact hole_dual k))
  obtain ⟨w', s', hds', eq'⟩ := PresentedDiagram.exists_edge_of_portIncident D.onRaw hθ r2
    (PresentedDiagram.portIncident_of_dual D.onRaw hsat r2 r1
      (by rw [hr1, hr2]; exact (hole_dual k).symm))
  have hs : s.value = siteRay false k xRight :=
    hpart _ _ _ s.rayRef_eq (by rw [← hr1]; exact hds)
  have hs' : s'.value = siteRay true k leftX :=
    hpart' _ _ _ s'.rayRef_eq (by rw [← hr2]; exact hds')
  have f := (ScopedTerm.forget_subst_fromTerm θ v _).symm.trans
    ((congrArg ScopedTerm.forget eq).trans (ScopedTerm.forget_subst_fromTerm θ w _))
  have f' := (ScopedTerm.forget_subst_fromTerm θ v _).symm.trans
    ((congrArg ScopedTerm.forget eq').trans (ScopedTerm.forget_subst_fromTerm θ w' _))
  rw [hr1, hs, subst_underlying_siteRay _ _ _ plainTerm_leftX,
    subst_underlying_siteRay _ _ _ plainTerm_xRight] at f
  rw [hr2, hs', subst_underlying_siteRay _ _ _ plainTerm_xRight,
    subst_underlying_siteRay _ _ _ plainTerm_leftX] at f'
  have e := app_plain_const_inj (arity_site k) f
  have e' := app_plain_const_inj (arity_site k) f'
  rw [subst_dot, subst_dot, subst_branchTerm, subst_branchTerm] at e e'
  -- `X` at `v` is `r` (from `e`) and `l` (from `e'`)
  exact absurd (branchTerm_injective ((dot_inj e).2.symm.trans (dot_inj e').1)) (by decide)

/-- **The black hole alone has no class.** -/
theorem hole_noClass (w k : StableSite) (hwk : w ≠ k) : (hole w k).NoClass selectStable := by
  intro D
  have hv : D.onRaw.presentation.map.vertex ⟨0, D.onRaw.connected.1⟩ = 0 :=
    eq_zero_of_ofList_singleton_isSome _ (D.onRaw.presentation.map.vertexDefined _)
  refine no_vertex_at_hole rayRef_hole_one rayRef_hole_two (fun j p' x hx hd => ?_)
    (fun j p' x hx hd => ?_) D _ hv
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := hole_rayRef hx
    · rcases hd with hd | hd <;>
        exact absurd ((dual_siteRay_iff (by first | exact plainTerm_leftX | exact plainTerm_X)
          (by first | exact plainTerm_leftX | exact plainTerm_X)).mp hd).1 (by decide)
    · rcases hd with hd | hd <;>
        exact absurd ((dual_siteRay_iff plainTerm_leftX plainTerm_leftX).mp hd).1 (by decide)
    · rfl
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := hole_rayRef hx
    · rcases hd with hd | hd
      · exact absurd ((dual_siteRay_iff plainTerm_xRight plainTerm_X).mp hd).2.1 (Ne.symm hwk)
      · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_xRight).mp hd).2.1 hwk
    · rfl
    · rcases hd with hd | hd <;>
        exact absurd ((dual_siteRay_iff plainTerm_xRight plainTerm_xRight).mp hd).1 (by decide)

end Hole

/-! ## The black hole swallows a test of `Xⱼ` -/

section Swallow

variable {w k : StableSite} {n : RawConstellation signature} {t : Term signature}
  {r : Nat × Nat}

/-- **The rays of `n ⊎ hole w k`**: `n`'s at even indices, the hole's at `1`. -/
theorem rayRef_union_hole {a p : Nat} {x : Term signature}
    (h : (n.disjointUnion (hole w k)).rayRef a p = some x) :
    (a % 2 = 0 ∧ n.rayRef (a / 2) p = some x) ∨
      (a = 1 ∧ ((p = 0 ∧ x = siteRay true w X) ∨ (p = 1 ∧ x = siteRay true k leftX) ∨
        (p = 2 ∧ x = siteRay false k xRight))) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    exact .inl ⟨ha, h⟩
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨h0, hc⟩ := hole_rayRef h
    exact .inr ⟨by omega, hc⟩

theorem rayRef_union_hole_right (p : Nat) :
    (n.disjointUnion (hole w k)).rayRef 1 p = (hole w k).rayRef 0 p := by
  rw [RawConstellation.rayRef_disjointUnion]
  rfl

theorem rayRef_union_hole_left (a p : Nat) :
    (n.disjointUnion (hole w k)).rayRef (2 * a) p = n.rayRef a p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * a % 2 = 0 by omega, show 2 * a / 2 = a by omega, ↓reduceIte]

/-- **The stars of `n ⊎ hole w k`**: `n`'s at even indices, the hole's at `1`. -/
theorem isSome_union_hole {a : Nat} (h : ((n.disjointUnion (hole w k)) a).isSome) :
    (a % 2 = 0 ∧ (n (a / 2)).isSome) ∨ a = 1 := by
  change ((n.disjointUnion (hole w k)) a).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    exact .inl ⟨ha, h⟩
  · simp only [ha, ↓reduceIte] at h
    have := eq_zero_of_ofList_singleton_isSome _ h
    exact .inr (by omega)

/-- **The links of `n ⊎ hole w k`**, for a side `n` at `w` with special ray `−w(t)`: the special
ray with the hole's `+w(X)`, and the hole's two rays at `k` with each other. -/
theorem links_union_hole (hS : Side n w false t r) (hwk : w ≠ k) {a b : Nat × Nat}
    {x y : Term signature} (hx : (n.disjointUnion (hole w k)).rayRef a.1 a.2 = some x)
    (hy : (n.disjointUnion (hole w k)).rayRef b.1 b.2 = some y) (hd : Dual selectStable x y) :
    (a = (2 * r.1, r.2) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (2 * r.1, r.2)) ∨
      (a = (1, 1) ∧ b = (1, 2)) ∨ (a = (1, 2) ∧ b = (1, 1)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases rayRef_union_hole hx with ⟨ha, hx⟩ | ⟨rfl, hx⟩ <;>
    rcases rayRef_union_hole hy with ⟨hb, hy⟩ | ⟨rfl, hy⟩
  · exact absurd hd (hS.not_dual hx hy)
  · rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hq, -, -⟩ := hS.special_of_dual (c := true) plainTerm_X hx hd
      exact .inl ⟨pair_eq_of_div_two hq ha, rfl⟩
    · exact absurd (hS.special_of_dual (c := true) plainTerm_leftX hx hd).2.2 (Ne.symm hwk)
    · exact absurd (hS.site_eq_of_dual plainTerm_xRight hx hd) (Ne.symm hwk)
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hq, -, -⟩ := hS.special_of_dual (c := true) plainTerm_X hy hd.symm
      exact .inr (.inl ⟨rfl, pair_eq_of_div_two hq hb⟩)
    · exact absurd (hS.special_of_dual (c := true) plainTerm_leftX hy hd.symm).2.2 (Ne.symm hwk)
    · exact absurd (hS.site_eq_of_dual plainTerm_xRight hy hd.symm) (Ne.symm hwk)
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      | exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
      | exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_leftX).mp hd).1 (by decide)
      | exact absurd ((dual_siteRay_iff plainTerm_leftX plainTerm_X).mp hd).1 (by decide)
      | exact absurd ((dual_siteRay_iff plainTerm_leftX plainTerm_leftX).mp hd).1 (by decide)
      | exact absurd ((dual_siteRay_iff plainTerm_xRight plainTerm_xRight).mp hd).1 (by decide)
      | exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_xRight).mp hd).2.1 hwk
      | exact absurd ((dual_siteRay_iff plainTerm_xRight plainTerm_X).mp hd).2.1 (Ne.symm hwk)

theorem atMostOnePartner_union_hole (hS : Side n w false t r) (hwk : w ≠ k) :
    (n.disjointUnion (hole w k)).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w' w'' ha hb hc hd hd' => by
    rcases links_union_hole hS hwk ha hb hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases links_union_hole hS hwk ha hc hd' with
        ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega

/-- **The only partner of `+k(l·X)` in `n ⊎ hole w k` is `−k(X·r)`, and conversely.** -/
theorem partners_union_hole (hS : Side n w false t r) (hwk : w ≠ k) :
    (∀ j p' x, (n.disjointUnion (hole w k)).rayRef j p' = some x →
      Dual selectStable (siteRay true k leftX) x ∨ Dual selectStable x (siteRay true k leftX) →
        x = siteRay false k xRight) ∧
    (∀ j p' x, (n.disjointUnion (hole w k)).rayRef j p' = some x →
      Dual selectStable (siteRay false k xRight) x ∨ Dual selectStable x (siteRay false k xRight) →
        x = siteRay true k leftX) := by
  have r1 : (n.disjointUnion (hole w k)).rayRef 1 1 = some (siteRay true k leftX) :=
    (rayRef_union_hole_right 1).trans rayRef_hole_one
  have r2 : (n.disjointUnion (hole w k)).rayRef 1 2 = some (siteRay false k xRight) :=
    (rayRef_union_hole_right 2).trans rayRef_hole_two
  constructor
  · intro j p' x hx hd
    rcases hd with hd | hd
    · rcases links_union_hole (a := (1, 1)) (b := (j, p')) hS hwk r1 hx hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h2; exact Option.some.inj (hx.symm.trans r2))
    · rcases links_union_hole (a := (j, p')) (b := (1, 1)) hS hwk hx r1 hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h1; exact Option.some.inj (hx.symm.trans r2))
  · intro j p' x hx hd
    rcases hd with hd | hd
    · rcases links_union_hole (a := (1, 2)) (b := (j, p')) hS hwk r2 hx hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h2; exact Option.some.inj (hx.symm.trans r1))
    · rcases links_union_hole (a := (j, p')) (b := (1, 2)) hS hwk hx r2 hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h1; exact Option.some.inj (hx.symm.trans r1))

/-- **The black hole swallows a test of `Xⱼ`**: for a side `n` at `w` with special ray `−w(t)`,
`n ⊎ hole w k` has no class. A diagram at `n`'s star reaches the hole through the link of `−w(t)`
with `+w(X)`, and no diagram has a vertex at the hole. -/
theorem hole_side_noClass (hS : Side n w false t r) (hwk : w ≠ k) :
    (n.disjointUnion (hole w k)).NoClass selectStable := by
  intro D
  obtain ⟨hpart, hpart'⟩ := partners_union_hole hS hwk
  have r1 : (n.disjointUnion (hole w k)).rayRef 1 1 = some (siteRay true k leftX) :=
    (rayRef_union_hole_right 1).trans rayRef_hole_one
  have r2 : (n.disjointUnion (hole w k)).rayRef 1 2 = some (siteRay false k xRight) :=
    (rayRef_union_hole_right 2).trans rayRef_hole_two
  have r0 : (n.disjointUnion (hole w k)).rayRef 1 0 = some (siteRay true w X) :=
    (rayRef_union_hole_right 0).trans rayRef_hole_zero
  have v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
  rcases isSome_union_hole (D.onRaw.presentation.map.vertexDefined v₀) with ⟨ha, hn⟩ | hv
  · -- a vertex at `n`'s star: its special ray `−w(t)` is linked to the hole's `+w(X)`
    obtain ⟨θ, hθ⟩ := D.onRaw_correct
    have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
      D.onRaw_saturated
    have hr := hS.occ _ hn
    have hsp := hS.special (by rw [← hr]; exact hn)
    have hv : D.onRaw.presentation.map.vertex v₀ = 2 * r.1 := by omega
    have hx : (n.disjointUnion (hole w k)).rayRef (D.onRaw.presentation.map.vertex v₀) r.2 =
        some (siteRay false w t) := by rw [hv, rayRef_union_hole_left]; exact hsp
    obtain ⟨q0, -, hq0⟩ := RawConstellation.exists_ray_of_rayRef hx
    obtain ⟨g, -, hg⟩ := RawConstellation.exists_ray_of_rayRef r0
    have hd : Dual selectStable (siteRay false w t) (siteRay true w X) :=
      (dual_siteRay_iff hS.plain plainTerm_X).mpr ⟨rfl, rfl, (unifiable_X t).symm⟩
    obtain ⟨u, s, hds, -⟩ := PresentedDiagram.exists_edge_of_portIncident D.onRaw hθ q0
      (PresentedDiagram.portIncident_of_dual D.onRaw hsat q0 g (by rw [hq0, hg]; exact hd))
    have hu : D.onRaw.presentation.map.vertex u = 1 := by
      rw [hq0] at hds
      rcases hds with hds | hds
      · rcases links_union_hole (a := (_, r.2)) (b := (_, s.index.val)) hS hwk hx s.rayRef_eq
            hds with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          obtain ⟨h11, -⟩ := Prod.mk.inj h1 <;> obtain ⟨h21, -⟩ := Prod.mk.inj h2 <;>
          first
            | exact h21
            | (have h' : D.onRaw.presentation.map.vertex v₀ = 1 := h11; omega)
      · rcases links_union_hole (a := (_, s.index.val)) (b := (_, r.2)) hS hwk s.rayRef_eq hx
            hds with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          obtain ⟨h11, -⟩ := Prod.mk.inj h1 <;> obtain ⟨h21, -⟩ := Prod.mk.inj h2 <;>
          first
            | exact h11
            | (have h' : D.onRaw.presentation.map.vertex v₀ = 1 := h21; omega)
    exact no_vertex_at_hole r1 r2 hpart hpart' D u hu
  · -- a vertex at the hole
    exact no_vertex_at_hole r1 r2 hpart hpart' D v₀ hv

end Swallow

/-! ## The black hole is a test at a larger location -/

section Test

variable {v w k : StableSite} {L : StableSite → Prop}

/-- **The empty constellation is a side**, with no star. -/
theorem side_emptyConstellation (w : StableSite) :
    Side (emptyConstellation signature) w false X (0, 0) where
  plain := plainTerm_X
  loc := fun _ _ _ h =>
    absurd (RawConstellation.isSome_of_rayRef h) (by simp [emptyConstellation])
  occ := fun _ h => absurd h (by simp [emptyConstellation])
  special := fun h => absurd h (by simp [emptyConstellation])
  uniq := fun _ _ _ h =>
    absurd (RawConstellation.isSome_of_rayRef h) (by simp [emptyConstellation])
  free := fun _ _ _ h =>
    absurd (RawConstellation.isSome_of_rayRef h) (by simp [emptyConstellation])

theorem located_union_hole {n : RawConstellation signature} {t : Term signature}
    {r : Nat × Nat} (hS : Side n w false t r) :
    Located (fun ℓ => ℓ = w ∨ ℓ = k) (n.disjointUnion (hole w k)) :=
  fun a p x hx => by
    rcases rayRef_union_hole hx with ⟨-, hx⟩ | ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
    · exact (hS.loc _ _ _ hx).mono fun _ h => .inl h
    · exact .inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, .inr rfl, plainTerm_leftX, rfl⟩
    · exact .inl ⟨_, _, _, .inr rfl, plainTerm_xRight, rfl⟩

/-- **`n ⊎ hole w k` lies in `𝒰ᵒ` at `{w, k}`**, with no class. -/
theorem universe_union_hole {n : RawConstellation signature} {t : Term signature}
    {r : Nat × Nat} (hS : Side n w false t r) (hU : Universe (· = w) n) (hwk : w ≠ k) :
    Universe (fun ℓ => ℓ = w ∨ ℓ = k) (n.disjointUnion (hole w k)) := by
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  have hM : (hole w k).SupportBelow 1 := fun a ha => by
    have := eq_zero_of_ofList_singleton_isSome _ ha; omega
  exact ⟨⟨⟨_, hN.disjointUnion hM⟩, atMostOnePartner_union_hole hS hwk,
    ⟨[], fun d => (hole_side_noClass hS hwk d).elim⟩⟩, located_union_hole hS⟩

/-- **The black hole lies in `𝒰ᵒ_L`** when `L` holds `w` and `k`. -/
theorem hole_universe (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = w ∨ ℓ = k → L ℓ) : Universe L (hole w k) :=
  Universe.of_equiv hL ((RawConstellation.disjointUnion_comm _ _).trans
    (RawConstellation.disjointUnion_empty_right _))
    (universe_union_hole (side_emptyConstellation w) (empty_universe _) hwk)

/-- **A side at `v` with a star is one class**: one star, no link inside. -/
theorem Side.singleClass {m : RawConstellation signature} {s : Term signature} {r : Nat × Nat}
    (hS : Side m v true s r) (hne : (m r.1).isSome) (hU : Universe (· = v) m) :
    m.SingleClass selectStable := by
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  exact (RawConstellation.singleClass_iff_of_noLink (fun a b x y hx hy => hS.not_dual hx hy)
    hN).mpr ⟨⟨⟨r.1, hne⟩⟩, fun o o' => (hS.occ _ o.2).trans (hS.occ _ o'.2).symm⟩

/-- **A member of `A` and the black hole after a member of `B`**: one class, the member's. -/
theorem orthogonal_hole {m n : RawConstellation signature} {s t : Term signature}
    {r r' : Nat × Nat} (hSm : Side m v true s r) (hne : (m r.1).isSome)
    (hUm : Universe (· = v) m) (hSn : Side n w false t r') (hUn : Universe (· = w) n)
    (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = v ∨ ℓ = w ∨ ℓ = k → L ℓ) :
    Orthogonal L (m.disjointUnion n) (hole w k) := by
  have hR := universe_union_hole hSn hUn hwk
  have hno : m.NoLinkAcross (n.disjointUnion (hole w k)) selectStable := fun q q' => by
    have hx := hUm.2 _ _ _ q.rayRef_eq
    have hy := hR.2 _ _ _ q'.rayRef_eq
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · obtain ⟨-, ℓ, -, -, h1, h2, -⟩ := dual_located hx hy hd
      subst h1
      exact h2.elim hvw hvk
    · obtain ⟨-, ℓ, -, -, h2, h1, -⟩ := dual_located hy hx hd
      subst h1
      exact h2.elim hvw hvk
  have hsc : (m.disjointUnion (n.disjointUnion (hole w k))).SingleClass selectStable :=
    (singleClass_disjointUnion_iff hno).mpr
      (.inl ⟨hSm.singleClass hne hUm, hole_side_noClass hSn hwk⟩)
  obtain ⟨⟨N, hN⟩, hone, -⟩ := hUm.1
  obtain ⟨⟨N', hN'⟩, hone', -⟩ := hR.1
  have hQ : Orthogonal L m (n.disjointUnion (hole w k)) := by
    refine ⟨⟨⟨⟨_, hN.disjointUnion hN'⟩, hone.disjointUnion hno hone', ?_⟩, fun a p x hx => ?_⟩,
      hsc⟩
    · obtain ⟨d, hd⟩ := hsc
      exact ⟨[d], fun d' => by rw [hd d']; exact List.mem_singleton_self d⟩
    · rw [RawConstellation.rayRef_disjointUnion] at hx
      by_cases ha : a % 2 = 0
      · simp only [ha, ↓reduceIte] at hx
        exact (hUm.2 _ _ _ hx).mono fun ℓ h => hL ℓ (.inl h)
      · simp only [ha, ↓reduceIte] at hx
        exact (hR.2 _ _ _ hx).mono fun ℓ h => hL ℓ (.inr h)
  exact Orthogonal.of_equiv (RawConstellation.disjointUnion_assoc m n (hole w k)).symm
    (fun _ h => h) hQ

/-- **The black hole is a test of `A ⊙ B` at `L`**, for `A` whose members are sides at `v` with a
star and a special `+v` ray, and `B` whose members are sides at `w` with special `−w` ray. -/
theorem hole_test {A B : PreBehaviour signature}
    (hA : ∀ m, A m → Universe (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome)
    (hB : ∀ n, B n → Universe (· = w) n ∧ ∃ t r, Side n w false t r) (hvw : v ≠ w)
    (hvk : v ≠ k) (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = v ∨ ℓ = w ∨ ℓ = k → L ℓ) :
    neg L (A.pretensor B) (hole w k) := by
  refine ⟨hole_universe hwk fun ℓ h => hL ℓ (.inr h), ?_⟩
  rintro _ ⟨m, n, hm, hn, rfl⟩
  obtain ⟨hUm, s, r, hSm, hne⟩ := hA m hm
  obtain ⟨hUn, t, r', hSn⟩ := hB n hn
  exact orthogonal_hole hSm hne hUm hSn hUn hvw hvk hwk hL

/-- **`∅` is not in the closure at `L`**: it fails the black hole. -/
theorem empty_not_closure {A B : PreBehaviour signature}
    (hA : ∀ m, A m → Universe (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome)
    (hB : ∀ n, B n → Universe (· = w) n ∧ ∃ t r, Side n w false t r) (hvw : v ≠ w)
    (hvk : v ≠ k) (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = v ∨ ℓ = w ∨ ℓ = k → L ℓ) :
    ¬ neg L (neg L (A.pretensor B)) (emptyConstellation signature) := fun h => by
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv
    (RawConstellation.disjointUnion_empty_right _) (h.2 _ (hole_test hA hB hvw hvk hwk hL)).2
  exact hole_noClass w k hwk d

end Test

/-! ## At the formula's own sites, every test is one star -/

section OneStar

variable {v w : StableSite} {S : StableSite → Prop} {σ : RawConstellation signature}

/-- **`[+v(X)] ⊎ [−w(X)]`**: the generic member of the pre-tensor of `A ∋ [+v(X)]` and
`B ∋ [−w(X)]`. -/
abbrev genericPair (v w : StableSite) : RawConstellation signature :=
  (oneRay true v X).disjointUnion (oneRay false w X)

/-- **The rays of `[+v(X)] ⊎ [−w(X)] ⊎ σ`**: `+v(X)` at `(0, 0)`, `−w(X)` at `(2, 0)`, and those of
`σ` at odd stars. -/
theorem rayRef_genericPair_union {a p : Nat} {x : Term signature}
    (h : ((genericPair v w).disjointUnion σ).rayRef a p = some x) :
    (a = 0 ∧ p = 0 ∧ x = siteRay true v X) ∨ (a = 2 ∧ p = 0 ∧ x = siteRay false w X) ∨
      (a % 2 = 1 ∧ σ.rayRef (a / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hb : a / 2 % 2 = 0
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨h0, rfl, rfl⟩ := rayRef_ofList_unaryStar h
      exact .inl ⟨by omega, rfl, rfl⟩
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨h0, rfl, rfl⟩ := rayRef_ofList_unaryStar h
      exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [ha, ↓reduceIte] at h
    exact .inr (.inr ⟨by omega, h⟩)

theorem rayRef_genericPair_union_zero :
    ((genericPair v w).disjointUnion σ).rayRef 0 0 = some (siteRay true v X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem rayRef_genericPair_union_two :
    ((genericPair v w).disjointUnion σ).rayRef 2 0 = some (siteRay false w X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem rayRef_genericPair_union_odd (b p : Nat) :
    ((genericPair v w).disjointUnion σ).rayRef (2 * b + 1) p = σ.rayRef b p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
  rfl

theorem isSome_genericPair_union_zero : (((genericPair v w).disjointUnion σ) 0).isSome := rfl

theorem isSome_genericPair_union_two : (((genericPair v w).disjointUnion σ) 2).isSome := rfl

theorem isSome_genericPair_union_odd {b : Nat} (h : (σ b).isSome) :
    (((genericPair v w).disjointUnion σ) (2 * b + 1)).isSome := by
  unfold RawConstellation.disjointUnion
  simp only [show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
  exact h

variable (hS : ∀ ℓ, S ℓ → ℓ = v ∨ ℓ = w) (hvw : v ≠ w) (hσ : Universe S σ)
  (h : Orthogonal S (genericPair v w) σ)
include hS hvw hσ h

/-- **No link inside the test**: a link of `σ` at `v` gives its negative ray a second partner,
the generic `+v(X)`; one at `w`, its positive ray, the generic `−w(X)`. -/
theorem not_dual_of_orthogonal_genericPair {a b : Nat × Nat} {x y : Term signature}
    (hx : σ.rayRef a.1 a.2 = some x) (hy : σ.rayRef b.1 b.2 = some y) :
    ¬ Dual selectStable x y := fun hd => by
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp h.1.1.2.1
  have hx' : ((genericPair v w).disjointUnion σ).rayRef (2 * a.1 + 1) a.2 = some x := by
    rw [rayRef_genericPair_union_odd]; exact hx
  have hy' : ((genericPair v w).disjointUnion σ).rayRef (2 * b.1 + 1) b.2 = some y := by
    rw [rayRef_genericPair_union_odd]; exact hy
  obtain ⟨c, ℓ, t1, t2, hℓ, -, ht1, ht2, rfl, rfl, -⟩ :=
    dual_located (hσ.2 _ _ _ hx) (hσ.2 _ _ _ hy) hd
  have dv : ∀ {t}, PlainTerm t → Dual selectStable (siteRay false v t) (siteRay true v X) :=
    fun ht => (dual_siteRay_iff ht plainTerm_X).mpr ⟨rfl, rfl, (unifiable_X _).symm⟩
  have dw : ∀ {t}, PlainTerm t → Dual selectStable (siteRay true w t) (siteRay false w X) :=
    fun ht => (dual_siteRay_iff ht plainTerm_X).mpr ⟨rfl, rfl, (unifiable_X _).symm⟩
  rcases hS ℓ hℓ with rfl | rfl <;> cases c
  · have := hone (2 * a.1 + 1, a.2) (2 * b.1 + 1, b.2) (0, 0) _ _ _ hx' hy'
      rayRef_genericPair_union_zero hd (dv ht1)
    simp only [Prod.mk.injEq] at this; omega
  · have := hone (2 * b.1 + 1, b.2) (2 * a.1 + 1, a.2) (0, 0) _ _ _ hy' hx'
      rayRef_genericPair_union_zero hd.symm (dv ht2)
    simp only [Prod.mk.injEq] at this; omega
  · have := hone (2 * b.1 + 1, b.2) (2 * a.1 + 1, a.2) (2, 0) _ _ _ hy' hx'
      rayRef_genericPair_union_two hd.symm (dw ht2)
    simp only [Prod.mk.injEq] at this; omega
  · have := hone (2 * a.1 + 1, a.2) (2 * b.1 + 1, b.2) (2, 0) _ _ _ hx' hy'
      rayRef_genericPair_union_two hd (dw ht1)
    simp only [Prod.mk.injEq] at this; omega

/-- **The links of `[+v(X)] ⊎ [−w(X)] ⊎ σ`**: between the generic `+v(X)` and a negative ray of
`σ` at `v`, or the generic `−w(X)` and a positive ray of `σ` at `w`. -/
theorem links_genericPair_union {a b : Nat × Nat} {x y : Term signature}
    (hx : ((genericPair v w).disjointUnion σ).rayRef a.1 a.2 = some x)
    (hy : ((genericPair v w).disjointUnion σ).rayRef b.1 b.2 = some y)
    (hd : Dual selectStable x y) :
    (a = (0, 0) ∧ b.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ y = siteRay false v t) ∨
      (b = (0, 0) ∧ a.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ x = siteRay false v t) ∨
      (a = (2, 0) ∧ b.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ y = siteRay true w t) ∨
      (b = (2, 0) ∧ a.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ x = siteRay true w t) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have obj : ∀ {c p z}, σ.rayRef c p = some z → (∃ (e : Bool) (ℓ : StableSite)
      (t : Term signature), (ℓ = v ∨ ℓ = w) ∧ PlainTerm t ∧ z = siteRay e ℓ t) ∨ PlainTerm z :=
    fun hz => by
      rcases hσ.2 _ _ _ hz with ⟨e, ℓ, t, hℓ, ht, rfl⟩ | hp
      · exact .inl ⟨e, ℓ, t, hS ℓ hℓ, ht, rfl⟩
      · exact .inr hp
  rcases rayRef_genericPair_union hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨ha, hx⟩ <;>
    rcases rayRef_genericPair_union hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hb, hy⟩
  · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).2.1 hvw
  · rcases obj hy with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_siteRay_iff plainTerm_X ht).mp hd
      cases e
      · exact .inl ⟨rfl, hb, t, ht, rfl⟩
      · exact absurd he (by decide)
    · exact absurd hd (not_dual_plain_right hp)
  · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).2.1 (Ne.symm hvw)
  · exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  · rcases obj hy with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_siteRay_iff plainTerm_X ht).mp hd
      cases e
      · exact absurd he (by decide)
      · exact .inr (.inr (.inl ⟨rfl, hb, t, ht, rfl⟩))
    · exact absurd hd (not_dual_plain_right hp)
  · rcases obj hx with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_siteRay_iff ht plainTerm_X).mp hd
      cases e
      · exact .inr (.inl ⟨rfl, ha, t, ht, rfl⟩)
      · exact absurd he (by decide)
    · exact absurd hd (not_dual_plain_left hp)
  · rcases obj hx with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_siteRay_iff ht plainTerm_X).mp hd
      cases e
      · exact absurd he (by decide)
      · exact .inr (.inr (.inr ⟨rfl, ha, t, ht, rfl⟩))
    · exact absurd hd (not_dual_plain_left hp)
  · exact absurd hd (not_dual_of_orthogonal_genericPair hS hvw hσ h (a := (a1 / 2, a2))
      (b := (b1 / 2, b2)) hx hy)

end OneStar

section OneStarClass

variable {v w : StableSite} {S : StableSite → Prop} {σ : RawConstellation signature}

/-- **The payload of a located site ray is plain.** -/
theorem plainTerm_of_locatedRay {L : StableSite → Prop} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (h : LocatedRay L (siteRay b ℓ t)) : PlainTerm t := by
  rcases h with ⟨b', ℓ', t', -, ht', he⟩ | hp
  · rw [(siteRay_inj he).2.2]; exact ht'
  · exact absurd hp siteRay_not_plain

/-- **The payload of a ray `±ℓ(t)` of `σ`** with the given sign and site, if there is one, and `X`
otherwise. -/
noncomputable def payloadAt (σ : RawConstellation signature) (b : Bool) (ℓ : StableSite) :
    Term signature := by
  classical
  exact if h : ∃ a p t, σ.rayRef a p = some (siteRay b ℓ t) then h.choose_spec.choose_spec.choose
    else X

/-- **`σ` has a ray of sign `b` at `ℓ` in its star `a`.** -/
def HasRayAt (σ : RawConstellation signature) (b : Bool) (ℓ : StableSite) (a : Nat) : Prop :=
  ∃ p t, σ.rayRef a p = some (siteRay b ℓ t)

variable (hS : ∀ ℓ, S ℓ → ℓ = v ∨ ℓ = w) (hvw : v ≠ w) (hσ : Universe S σ)
  (h : Orthogonal S (genericPair v w) σ)
include hS hvw hσ h

/-- **The partner of a generic ray is unique**: two negative rays of `σ` at `v`, or two positive
ones at `w`, are one ray. -/
theorem rayRef_unique_of_orthogonal_genericPair {b : Bool} {ℓ : StableSite}
    (hb : (b = false ∧ ℓ = v) ∨ (b = true ∧ ℓ = w)) {a p a' p' : Nat} {t t' : Term signature}
    (ht : σ.rayRef a p = some (siteRay b ℓ t)) (ht' : σ.rayRef a' p' = some (siteRay b ℓ t')) :
    a = a' ∧ p = p' ∧ t = t' := by
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp h.1.1.2.1
  have hx : ((genericPair v w).disjointUnion σ).rayRef (2 * a + 1) p = some (siteRay b ℓ t) := by
    rw [rayRef_genericPair_union_odd]; exact ht
  have hx' : ((genericPair v w).disjointUnion σ).rayRef (2 * a' + 1) p' =
      some (siteRay b ℓ t') := by
    rw [rayRef_genericPair_union_odd]; exact ht'
  have pt := plainTerm_of_locatedRay (hσ.2 _ _ _ ht)
  have pt' := plainTerm_of_locatedRay (hσ.2 _ _ _ ht')
  have e : (2 * a + 1, p) = (2 * a' + 1, p') := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hone (0, 0) _ _ _ _ _ rayRef_genericPair_union_zero hx hx'
        ((dual_siteRay_iff plainTerm_X pt).mpr ⟨rfl, rfl, unifiable_X _⟩)
        ((dual_siteRay_iff plainTerm_X pt').mpr ⟨rfl, rfl, unifiable_X _⟩)
    · exact hone (2, 0) _ _ _ _ _ rayRef_genericPair_union_two hx hx'
        ((dual_siteRay_iff plainTerm_X pt).mpr ⟨rfl, rfl, unifiable_X _⟩)
        ((dual_siteRay_iff plainTerm_X pt').mpr ⟨rfl, rfl, unifiable_X _⟩)
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  obtain rfl : a = a' := by omega
  exact ⟨rfl, rfl, (siteRay_inj (Option.some.inj (ht.symm.trans ht'))).2.2⟩

theorem payloadAt_eq {b : Bool} {ℓ : StableSite} (hb : (b = false ∧ ℓ = v) ∨ (b = true ∧ ℓ = w))
    {a p : Nat} {t : Term signature} (ht : σ.rayRef a p = some (siteRay b ℓ t)) :
    payloadAt σ b ℓ = t := by
  unfold payloadAt
  split
  · next hex =>
    exact (rayRef_unique_of_orthogonal_genericPair hS hvw hσ h hb
      hex.choose_spec.choose_spec.choose_spec ht).2.2
  · next hn => exact absurd ⟨a, p, t, ht⟩ hn

/-- **The links are solved by one substitution per star**: the generic `X` takes the payload of
its partner, `σ`'s stars keep theirs. -/
theorem linksSolvedBySubstitutions_genericPair_union :
    ((genericPair v w).disjointUnion σ).LinksSolvedBySubstitutions selectStable
      (fun n => if n = 0 then fun _ => payloadAt σ false v else
        if n = 2 then fun _ => payloadAt σ true w else Term.var) := by
  intro i j q q' hd
  have toσ : ∀ {j : Nat} (q' : IndexedRay ((genericPair v w).disjointUnion σ) j), j % 2 = 1 →
      σ.rayRef (j / 2) q'.index.val = some q'.value := fun {j} q' hj => by
    rw [← rayRef_genericPair_union_odd (v := v) (w := w), show 2 * (j / 2) + 1 = j by omega]
    exact q'.rayRef_eq
  rcases links_genericPair_union hS hvw hσ h (a := (i, q.index.val)) (b := (j, q'.index.val))
      q.rayRef_eq q'.rayRef_eq hd with
    ⟨ha, hb, t, ht, hy⟩ | ⟨hb, ha, t, ht, hx⟩ | ⟨ha, hb, t, ht, hy⟩ | ⟨hb, ha, t, ht, hx⟩
  · rw [value_of_rayRef q ha rayRef_genericPair_union_zero, hy,
      subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj ha
    simp only [show j ≠ 0 by omega, show j ≠ 2 by omega, ↓reduceIte, Term.subst_var]
    rw [payloadAt_eq hS hvw hσ h (.inl ⟨rfl, rfl⟩) ((toσ q' hb).trans (congrArg some hy))]
    rfl
  · rw [value_of_rayRef q' hb rayRef_genericPair_union_zero, hx,
      subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj hb
    simp only [show i ≠ 0 by omega, show i ≠ 2 by omega, ↓reduceIte, Term.subst_var]
    rw [payloadAt_eq hS hvw hσ h (.inl ⟨rfl, rfl⟩) ((toσ q ha).trans (congrArg some hx))]
    rfl
  · rw [value_of_rayRef q ha rayRef_genericPair_union_two, hy,
      subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj ha
    simp only [show j ≠ 0 by omega, show j ≠ 2 by omega, show (2 : Nat) ≠ 0 by omega,
      ↓reduceIte, Term.subst_var]
    rw [payloadAt_eq hS hvw hσ h (.inr ⟨rfl, rfl⟩) ((toσ q' hb).trans (congrArg some hy))]
    rfl
  · rw [value_of_rayRef q' hb rayRef_genericPair_union_two, hx,
      subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj hb
    simp only [show i ≠ 0 by omega, show i ≠ 2 by omega, show (2 : Nat) ≠ 0 by omega,
      ↓reduceIte, Term.subst_var]
    rw [payloadAt_eq hS hvw hσ h (.inr ⟨rfl, rfl⟩) ((toσ q ha).trans (congrArg some hx))]
    rfl

/-- **The links between stars.** -/
theorem linked_genericPair_union {i j : Nat}
    (hl : ((genericPair v w).disjointUnion σ).Linked selectStable i j) :
    (i = 0 ∧ j % 2 = 1 ∧ HasRayAt σ false v (j / 2)) ∨
      (j = 0 ∧ i % 2 = 1 ∧ HasRayAt σ false v (i / 2)) ∨
      (i = 2 ∧ j % 2 = 1 ∧ HasRayAt σ true w (j / 2)) ∨
      (j = 2 ∧ i % 2 = 1 ∧ HasRayAt σ true w (i / 2)) := by
  obtain ⟨q, q', hd⟩ := hl
  have toσ : ∀ {j : Nat} (q' : IndexedRay ((genericPair v w).disjointUnion σ) j), j % 2 = 1 →
      σ.rayRef (j / 2) q'.index.val = some q'.value := fun {j} q' hj => by
    rw [← rayRef_genericPair_union_odd (v := v) (w := w), show 2 * (j / 2) + 1 = j by omega]
    exact q'.rayRef_eq
  rcases links_genericPair_union hS hvw hσ h (a := (i, q.index.val)) (b := (j, q'.index.val))
      q.rayRef_eq q'.rayRef_eq hd with
    ⟨ha, hb, t, -, hy⟩ | ⟨hb, ha, t, -, hx⟩ | ⟨ha, hb, t, -, hy⟩ | ⟨hb, ha, t, -, hx⟩
  · exact .inl ⟨(Prod.mk.inj ha).1, hb, _, t, (toσ q' hb).trans (congrArg some hy)⟩
  · exact .inr (.inl ⟨(Prod.mk.inj hb).1, ha, _, t, (toσ q ha).trans (congrArg some hx)⟩)
  · exact .inr (.inr (.inl ⟨(Prod.mk.inj ha).1, hb, _, t,
      (toσ q' hb).trans (congrArg some hy)⟩))
  · exact .inr (.inr (.inr ⟨(Prod.mk.inj hb).1, ha, _, t,
      (toσ q ha).trans (congrArg some hx)⟩))

/-- **Every test at the formula's sites is one star with no link inside**, so it has one class
alone. The generic member reaches `σ` only through its two rays, each with one partner; one class
makes everything reachable from `+v(X)`, which forces one star holding both partners. -/
theorem test_one_star : σ.SingleClass selectStable := by
  obtain ⟨⟨⟨N, hN⟩, hone, -⟩, -⟩ := h.1
  have hκ : ((genericPair v w).disjointUnion σ).LinksSolvedBySubstitutions selectStable _ :=
    fun q q' hd => linksSolvedBySubstitutions_genericPair_union hS hvw hσ h q q' hd
  have hsc := h.2
  have hac := hone.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions hN hκ hsc
  have reach := ((hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mp hsc).2
  have uniqV : ∀ {a a'}, HasRayAt σ false v a → HasRayAt σ false v a' → a = a' :=
    fun ⟨_, _, ha⟩ ⟨_, _, ha'⟩ =>
      (rayRef_unique_of_orthogonal_genericPair hS hvw hσ h (.inl ⟨rfl, rfl⟩) ha ha').1
  have uniqW : ∀ {a a'}, HasRayAt σ true w a → HasRayAt σ true w a' → a = a' :=
    fun ⟨_, _, ha⟩ ⟨_, _, ha'⟩ =>
      (rayRef_unique_of_orthogonal_genericPair hS hvw hσ h (.inr ⟨rfl, rfl⟩) ha ha').1
  -- what `+v(X)` reaches
  let J : Nat → Prop := fun n => n = 0 ∨ (n % 2 = 1 ∧ HasRayAt σ false v (n / 2)) ∨
    (n = 2 ∧ ∃ a, HasRayAt σ false v a ∧ HasRayAt σ true w a)
  have closed : ∀ {n}, ((genericPair v w).disjointUnion σ).LinkReach selectStable 0 n → J n := by
    intro n hr
    induction hr with
    | refl => exact .inl rfl
    | @tail j m _ hl ih =>
        rcases ih with rfl | ⟨hj, hv⟩ | ⟨rfl, a, hva, hwa⟩ <;>
          rcases linked_genericPair_union hS hvw hσ h hl with
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        all_goals first
          | omega
          | exact .inl h1
          | exact .inr (.inl ⟨h2, h3⟩)
          | exact .inr (.inr ⟨h1, _, hv, h3⟩)
          | exact .inr (.inl ⟨h2, by rw [uniqW h3 hwa]; exact hva⟩)
  obtain ⟨a, hva, -⟩ : ∃ a, HasRayAt σ false v a ∧ HasRayAt σ true w a := by
    have r2 : ((genericPair v w).disjointUnion σ).LinkReach selectStable 0 2 :=
      reach ⟨0, isSome_genericPair_union_zero⟩ ⟨2, isSome_genericPair_union_two⟩
    rcases closed r2 with h0 | ⟨h0, -⟩ | ⟨-, ha⟩
    · omega
    · omega
    · exact ha
  have only : ∀ b, (σ b).isSome → b = a := fun b hb => by
    have rb : ((genericPair v w).disjointUnion σ).LinkReach selectStable 0 (2 * b + 1) :=
      reach ⟨0, isSome_genericPair_union_zero⟩ ⟨2 * b + 1, isSome_genericPair_union_odd hb⟩
    rcases closed rb with h0 | ⟨-, hv⟩ | ⟨h0, -⟩
    · omega
    · rw [show (2 * b + 1) / 2 = b by omega] at hv
      exact uniqV hv hva
    · omega
  obtain ⟨p, t, hpt⟩ := hva
  obtain ⟨⟨M, hM⟩, -, -⟩ := hσ.1
  exact (RawConstellation.singleClass_iff_of_noLink
    (fun a b x y hx hy => not_dual_of_orthogonal_genericPair hS hvw hσ h hx hy) hM).mpr
    ⟨⟨⟨a, RawConstellation.isSome_of_rayRef hpt⟩⟩,
      fun o o' => (only _ o.2).trans (only _ o'.2).symm⟩

end OneStarClass

/-! ## Closure at a formula's sites does not extend -/

section Extend

/-- **Closure at `S = {v, w}` does not extend to `L ⊇ S ∪ {k}`**: for `A ∋ [+v(X)]` whose members
are sides at `v` with a star and a special `+v` ray, and `B ∋ [−w(X)]` whose members are sides at
`w` with special `−w` ray, `∅` is in the closure of `A ⊙ B` at `S` and not in its closure at
`L`. -/
theorem closure_not_extend {S L : StableSite → Prop} {v w k : StableSite}
    (hS : ∀ ℓ, S ℓ ↔ ℓ = v ∨ ℓ = w) (hvw : v ≠ w) (hk : ¬ S k) (hSL : ∀ ℓ, S ℓ → L ℓ)
    (hLk : L k) {A B : PreBehaviour signature} (hA₀ : A (oneRay true v X))
    (hB₀ : B (oneRay false w X))
    (hA : ∀ m, A m → Universe (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome)
    (hB : ∀ n, B n → Universe (· = w) n ∧ ∃ t r, Side n w false t r) :
    neg S (neg S (A.pretensor B)) (emptyConstellation signature) ∧
      ¬ neg L (neg L (A.pretensor B)) (emptyConstellation signature) := by
  refine ⟨⟨empty_universe S, fun σ hσ => ?_⟩, empty_not_closure hA hB hvw
    (fun e => hk ((hS k).mpr (.inl e.symm))) (fun e => hk ((hS k).mpr (.inr e.symm)))
    fun ℓ hℓ => hℓ.elim (fun e => hSL ℓ ((hS ℓ).mpr (.inl e)))
      fun hℓ => hℓ.elim (fun e => hSL ℓ ((hS ℓ).mpr (.inr e))) fun e => e ▸ hLk⟩
  have hsing := test_one_star (fun ℓ hℓ => (hS ℓ).mp hℓ) hvw hσ.1
    (hσ.2 _ ⟨_, _, hA₀, hB₀, rfl⟩)
  exact ⟨hσ.1.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right σ).symm,
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right σ).symm hsing⟩

end Extend

/-! ## The formula behaviours -/

section Formulas

/-- **A child's address is not its parent's.** -/
theorem child_address_ne (w : SequentVertex) (b : Branch) :
    StableSite.address (child w b) ≠ .address w := fun e => by
  have := congrArg (fun x : SequentVertex => x.2.length) (StableSite.address.inj e)
  simp [child] at this

/-- **`⟦Xᵢ ⊗ Xⱼ^⊥⟧` changes when its closure is taken at a larger location.** At its own sites
`S = {w·l, w·r}` it contains `∅`; the closure of its pre-tensor `⟦Xᵢ⟧ ⊙ ⟦Xⱼ^⊥⟧` at `S` and one
more site `k` does not. -/
theorem tensor_closure_not_local (i j : Nat) (w₀ : SequentVertex) {k : StableSite}
    (hk : ¬ formulaSites (.tensor (.atom i) (.negAtom j)) w₀ k) :
    interp (.tensor (.atom i) (.negAtom j)) w₀ (emptyConstellation signature) ∧
      ¬ neg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
          (neg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
            ((interp (.atom i) (child w₀ .left)).pretensor
              (interp (.negAtom j) (child w₀ .right))))
        (emptyConstellation signature) :=
  closure_not_extend (S := formulaSites (.tensor (.atom i) (.negAtom j)) w₀)
    (L := fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
    (v := .address (child w₀ .left)) (w := .address (child w₀ .right))
    (A := interp (.atom i) (child w₀ .left)) (B := interp (.negAtom j) (child w₀ .right))
    (fun _ => Iff.rfl) (formulaSites_apart (.atom i) (.negAtom j) w₀ _ rfl) hk
    (fun _ h => .inl h) (.inr rfl) (generators_mem _ (.inl rfl))
    (oneRay_test plainTerm_X (unifiable_X _))
    (fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_side_basis hm; ⟨hm.1, s, r, hS, hne⟩)
    (fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩)

/-- **The same with `k` the tensor's own address**, a site of no leaf. -/
theorem tensor_closure_not_local_here (i j : Nat) (w₀ : SequentVertex) :
    interp (.tensor (.atom i) (.negAtom j)) w₀ (emptyConstellation signature) ∧
      ¬ neg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = .address w₀)
          (neg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = .address w₀)
            ((interp (.atom i) (child w₀ .left)).pretensor
              (interp (.negAtom j) (child w₀ .right))))
        (emptyConstellation signature) :=
  tensor_closure_not_local i j w₀ fun h =>
    h.elim (fun e => child_address_ne w₀ .left e.symm) (fun e => child_address_ne w₀ .right e.symm)

/-- **The library's `hBC` fails for the model's sequent par**: for every sequent `⊢ C₁, Xᵢ^⊥, Xⱼ`
at its root placement, `∅` is in the closure of `T₂ ⊙ T₃` (the tests of `Xᵢ^⊥` and `Xⱼ`) at their
sites, which is the tests of `⟦Xᵢ^⊥⟧ ⅋ ⟦Xⱼ⟧`, and not in its closure at the sequent's sites. -/
theorem hBC_fails (C₁ : Formula) (i j : Nat) :
    neg (sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
        (neg (sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
          ((tests (.negAtom i) (1, [])).pretensor (tests (.atom j) (2, []))))
        (emptyConstellation signature) ∧
      ¬ neg (placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
          (neg (placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
            ((tests (.negAtom i) (1, [])).pretensor (tests (.atom j) (2, []))))
        (emptyConstellation signature) := by
  obtain ⟨k, hk⟩ := SitePartition.formulaSites_nonempty C₁ (0, [])
  have hnk : ¬ (k = .address (1, []) ∨ k = .address (2, [])) := fun h =>
    h.elim (fun e => roots_apart C₁ (.negAtom i) (by decide) k hk e)
      (fun e => roots_apart C₁ (.atom j) (by decide) k hk e)
  exact closure_not_extend
    (S := sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
    (L := placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
    (v := .address (1, [])) (w := .address (2, [])) (k := k)
    (A := tests (.negAtom i) (1, [])) (B := tests (.atom j) (2, []))
    (fun _ => Iff.rfl) (by decide) hnk
    (fun ℓ h => h.elim (fun h => ⟨(.negAtom i, (1, [])), by simp [rootPlacement], h⟩)
      (fun h => ⟨(.atom j, (2, [])), by simp [rootPlacement], h⟩))
    ⟨(C₁, (0, [])), by simp [rootPlacement], hk⟩
    (PreBehaviour.subset_biorthogonalIn (fun _ _ => Orthogonal.symm) (fun _ h => h.1) _
      (generators_mem _ (.inl rfl)))
    (oneRay_test plainTerm_X (unifiable_X _))
    (fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_side_neg_neg hm; ⟨hm.1, s, r, hS, hne⟩)
    (fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩)

/-- **Foreign sites eliminable from tests, in the model**: every member `τ` of `𝒰ᵒ_L` has a member
`σ` of `𝒰ᵒ_M` that every member of `𝒰ᵒ_M` meets as it meets `τ`, one class against relative
orthogonality. This is the model's form of the library's `SitesEliminable`. -/
def EliminableSites (M L : StableSite → Prop) : Prop :=
  ∀ τ, Universe L τ → ∃ σ, Universe M σ ∧ ∀ Φ, Universe M Φ → (Orthogonal L Φ τ ↔ Orthogonal M Φ σ)

/-- **It would extend closures**, as the library's `SitesEliminable` does (`biorthogonalIn_extend`).
-/
theorem extend_of_eliminable {M L : StableSite → Prop} (hE : EliminableSites M L)
    (hML : ∀ ℓ, M ℓ → L ℓ) {X : PreBehaviour signature} (hX : ∀ Φ, X Φ → Universe M Φ)
    {Φ : RawConstellation signature} (h : neg M (neg M X) Φ) : neg L (neg L X) Φ := by
  refine ⟨h.1.of_equiv hML (RawConstellation.PresentationEquiv.refl Φ), fun τ hτ => ?_⟩
  obtain ⟨σ, hσ, hiff⟩ := hE τ hτ.1
  have hσX : neg M X σ := ⟨hσ, fun x hx => (hiff x (hX x hx)).mp (hτ.2 x hx)⟩
  exact ((hiff Φ h.1).mpr (h.2 σ hσX).symm).symm

/-- **So foreign sites are not eliminable in the model**: not from a tensor's sites and its own
address to its sites. -/
theorem not_eliminable (i j : Nat) (w₀ : SequentVertex) :
    ¬ EliminableSites (formulaSites (.tensor (.atom i) (.negAtom j)) w₀)
      (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = .address w₀) :=
  fun hE => (tensor_closure_not_local_here i j w₀).2
    (extend_of_eliminable hE (fun _ h => .inl h)
      (fun _ ⟨_, _, hm, hn, e⟩ =>
        e ▸ Universe.union (formulaSites_apart (.atom i) (.negAtom j) w₀) hm.1 hn.1)
      (tensor_closure_not_local_here i j w₀).1)

/-- **Closure extension fails in the model**: the one-class companion of the library's
`biorthogonalIn_extend_oneAt` (for (c)) is false here. -/
theorem closure_extension_fails :
    ¬ ∀ (M L : StableSite → Prop) (X : PreBehaviour signature), (∀ ℓ, M ℓ → L ℓ) →
      (∀ Φ, X Φ → Universe M Φ) → ∀ Φ, neg M (neg M X) Φ → neg L (neg L X) Φ := fun H =>
  (tensor_closure_not_local_here 0 0 (0, [])).2
    (H _ _ _ (fun _ h => .inl h)
      (fun _ ⟨_, _, hm, hn, e⟩ =>
        e ▸ Universe.union (formulaSites_apart (.atom 0) (.negAtom 0) (0, [])) hm.1 hn.1)
      _ (tensor_closure_not_local_here 0 0 (0, [])).1)

end Formulas

/-! ## What holds: the iterated local par lies in the sequent interpretation -/

section Positive

variable (C₁ C₂ C₃ : Formula)

/-- **The right-nested par lies in the sequent interpretation**:
`⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) ⊆ ⟦⊢ C₁, C₂, C₃⟧ᵒ`. Each inner closure holds its pre-tensor, so the
right-nested tests hold `T₁ ⊙ T₂ ⊙ T₃`. -/
theorem right_subset_sequent :
    ∀ Φ, par (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) (interp C₁ (0, []))
        (par (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, []))
          (interp C₃ (2, []))) Φ →
      sequent [C₁, C₂, C₃] Φ := by
  intro Φ hΦ
  have a12 := roots_apart C₁ C₂ (k := 0) (k' := 1) (by decide)
  have a13 := roots_apart C₁ C₃ (k := 0) (k' := 2) (by decide)
  have a23 := roots_apart C₂ C₃ (k := 1) (k' := 2) (by decide)
  have hsites : ∀ ℓ, sitesUnion (formulaSites C₁ (0, []))
      (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) ℓ →
      placedSites (rootPlacement [C₁, C₂, C₃] 0) ℓ := fun ℓ h =>
    h.elim (fun h => ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩) fun h =>
      h.elim (fun h => ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩)
        fun h => ⟨(C₃, (2, [])), by simp [rootPlacement], h⟩
  refine ⟨hΦ.1.of_equiv hsites (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
  rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, ⟨t₃, _, h₃, rfl, rfl⟩, rfl⟩, rfl⟩
  have h23 := Universe.union a23 h₂.1 h₃.1
  have hin : neg (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])))
      (par (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, []))
        (interp C₃ (2, []))) (t₂.disjointUnion t₃) :=
    mem_neg_neg h23 (mem_neg_neg (A := (tests C₂ (1, [])).pretensor (tests C₃ (2, []))) h23
      ⟨t₂, t₃, h₂, h₃, rfl⟩)
  have h123 := Universe.union (fun ℓ h₁' h => h.elim (a12 ℓ h₁') (a13 ℓ h₁')) h₁.1 h23
  exact (hΦ.2 _ (mem_neg_neg h123 ⟨t₁, _, h₁, hin, rfl⟩)).of_equiv
    (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
      ((RawConstellation.PresentationEquiv.refl t₂).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₃).symm)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Φ)) hsites

/-- **The left-nested par lies in the sequent interpretation**:
`(⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧ ⊆ ⟦⊢ C₁, C₂, C₃⟧ᵒ`. -/
theorem left_subset_sequent :
    ∀ Φ, par (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        (formulaSites C₃ (2, []))
        (par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
          (interp C₂ (1, [])))
        (interp C₃ (2, [])) Φ →
      sequent [C₁, C₂, C₃] Φ := by
  intro Φ hΦ
  have a12 := roots_apart C₁ C₂ (k := 0) (k' := 1) (by decide)
  have a13 := roots_apart C₁ C₃ (k := 0) (k' := 2) (by decide)
  have a23 := roots_apart C₂ C₃ (k := 1) (k' := 2) (by decide)
  have hsites : ∀ ℓ, sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
      (formulaSites C₃ (2, [])) ℓ → placedSites (rootPlacement [C₁, C₂, C₃] 0) ℓ := fun ℓ h =>
    h.elim (fun h => h.elim (fun h => ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩)
        fun h => ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩)
      fun h => ⟨(C₃, (2, [])), by simp [rootPlacement], h⟩
  refine ⟨hΦ.1.of_equiv hsites (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
  rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, ⟨t₃, _, h₃, rfl, rfl⟩, rfl⟩, rfl⟩
  have h12 := Universe.union a12 h₁.1 h₂.1
  have hin : neg (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
      (par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
        (interp C₂ (1, []))) (t₁.disjointUnion t₂) :=
    mem_neg_neg h12 (mem_neg_neg (A := (tests C₁ (0, [])).pretensor (tests C₂ (1, []))) h12
      ⟨t₁, t₂, h₁, h₂, rfl⟩)
  have h123 := Universe.union
    (fun ℓ h h₃' => h.elim (fun h₁' => a13 ℓ h₁' h₃') fun h₂' => a23 ℓ h₂' h₃') h12 h₃.1
  exact (hΦ.2 _ (mem_neg_neg h123 ⟨_, t₃, hin, h₃, rfl⟩)).of_equiv
    (((RawConstellation.disjointUnion_assoc t₁ t₂ t₃).trans
      ((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        ((RawConstellation.PresentationEquiv.refl t₂).disjointUnion
          (RawConstellation.disjointUnion_empty_right t₃).symm))).disjointUnion
      (RawConstellation.PresentationEquiv.refl Φ)) hsites

/-- **For two conclusions the sequent interpretation is the local par**:
`⟦⊢ C₁, C₂⟧ᵒ = ⟦C₁⟧ ⅋ ⟦C₂⟧`, an equality of pre-behaviours, by `A^⊥⊥⊥ = A^⊥` in `𝒰ᵒ`
(`PreBehaviour.triorthogonalIn`). -/
theorem sequent_two :
    sequent [C₁, C₂] = par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))
      (interp C₁ (0, [])) (interp C₂ (1, [])) := by
  have a12 := roots_apart C₁ C₂ (k := 0) (k' := 1) (by decide)
  have hY : ∀ Φ, ((tests C₁ (0, [])).pretensor (tests C₂ (1, []))) Φ →
      Universe (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) Φ :=
    fun _ ⟨_, _, h₁, h₂, e⟩ => e ▸ Universe.union a12 h₁.1 h₂.1
  have tri : par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
      (interp C₂ (1, [])) = neg (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        ((tests C₁ (0, [])).pretensor (tests C₂ (1, []))) :=
    PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) hY
  have hsites : ∀ ℓ, placedSites (rootPlacement [C₁, C₂] 0) ℓ ↔
      sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) ℓ := fun ℓ =>
    ⟨fun ⟨c, hc, h⟩ => by
      simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inl h
      · exact .inr h,
    fun h => h.elim (fun h => ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩)
      fun h => ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩⟩
  rw [tri]
  funext Φ
  apply propext
  constructor
  · intro h
    refine ⟨h.1.of_equiv (fun ℓ => (hsites ℓ).mp) (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, t₂, h₁, h₂, rfl⟩
    exact (h.2 _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂)).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mp
  · intro h
    refine ⟨h.1.of_equiv (fun ℓ => (hsites ℓ).mpr) (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩
    exact (h.2 _ ⟨t₁, t₂, h₁, h₂, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mpr

end Positive

/-! ## Associativity fails on behaviours at apart sites -/

section NotAssoc

variable {v w k : StableSite}

/-- **A constellation with no link and a star has a class**: each star is one. -/
theorem not_noClass_of_noLink {Φ : RawConstellation signature} {N : Nat}
    (hN : Φ.SupportBelow N)
    (hnd : ∀ (a b : Nat × Nat) (x y : Term signature), Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y) {i : Nat} (hi : (Φ i).isSome) :
    ¬ Φ.NoClass selectStable := by
  have hnd' : ∀ {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value := fun r s =>
    hnd (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq
  have hone : Φ.AtMostOnePartner selectStable := fun r s _ hd _ => absurd hd (hnd' r s)
  have hκ : Φ.LinksSolvedBySubstitutions selectStable (fun _ => Term.var) :=
    fun r s hd => absurd hd (hnd' r s)
  have hac : DependencyAcyclic Φ selectStable := fun d _ _ _ => by
    obtain ⟨x, y, hx, hy, hd⟩ := d.linkedRefs
    exact hnd _ _ _ _ hx hy hd
  obtain ⟨f, -, -⟩ := hone.classes_components_of_linksSolvedBySubstitutions hN hκ hac
  exact fun h => h (f ⟨i, hi⟩)

/-- **`{∅}^⊥⊥` at `k`**, a behaviour at `k`. -/
def emptyBehaviour (k : StableSite) : PreBehaviour signature :=
  neg (· = k) (neg (· = k) fun Φ => Φ = emptyConstellation signature)

/-- **`[t₁, t₂]`**: one star with the two rays `t₁` and `t₂`. -/
abbrev twoRayStar (t₁ t₂ : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [listStar [t₁, t₂]]

theorem twoRayStar_rayRef {t₁ t₂ : Term signature} {n p : Nat} {x : Term signature}
    (h : (twoRayStar t₁ t₂).rayRef n p = some x) :
    n = 0 ∧ ((p = 0 ∧ x = t₁) ∨ (p = 1 ∧ x = t₂)) := by
  obtain ⟨rfl, hp, rfl⟩ := RawConstellation.rayRef_ofList_singleton h
  have : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- **A star with no link is in `{∅}^⊥`**: one class alone. -/
theorem lone_test {Φ : RawConstellation signature} (hU : Universe (· = k) Φ) (h1 : (Φ 0).isSome)
    (h0 : ∀ i, (Φ i).isSome → i = 0)
    (hnd : ∀ (a b : Nat × Nat) (x y : Term signature), Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y) :
    neg (· = k) (fun Φ => Φ = emptyConstellation signature) Φ := by
  refine ⟨hU, ?_⟩
  rintro _ rfl
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  have hsc : Φ.SingleClass selectStable := (RawConstellation.singleClass_iff_of_noLink hnd hN).mpr
    ⟨⟨⟨0, h1⟩⟩, fun o o' => (h0 _ o.2).trans (h0 _ o'.2).symm⟩
  have e : ((emptyConstellation signature).disjointUnion Φ).PresentationEquiv Φ :=
    (RawConstellation.disjointUnion_comm _ _).trans (RawConstellation.disjointUnion_empty_right _)
  exact ⟨hU.of_equiv (fun _ h => h) e.symm,
    RawConstellation.SingleClass.of_presentationEquiv e.symm hsc⟩

/-- **The members of `{∅}^⊥⊥` at `k` have no star.** The two-ray stars `[±k(X), ±k(X)]` are
tests, so a member has no ray at `k` (its partner there would have two); the padding star `[X]`
is a test, so a member has no class, hence no star. -/
theorem emptyBehaviour_none {y : RawConstellation signature} (hy : emptyBehaviour k y) :
    ∀ i, ¬ (y i).isSome := by
  have occ2 : ∀ {t₁ t₂ : Term signature} i, ((twoRayStar t₁ t₂) i).isSome → i = 0 := fun i h =>
    eq_zero_of_ofList_singleton_isSome _ h
  have hN2 : ∀ {t₁ t₂ : Term signature}, (twoRayStar t₁ t₂).SupportBelow 1 := fun i h => by
    have := eq_zero_of_ofList_singleton_isSome _ h; omega
  -- `[ck(X), ck(X)]` is a test, and a ray of `y` at `k` of the other sign would have two partners
  have nok : ∀ c : Bool, ∀ a p t, y.rayRef a p ≠ some (siteRay (!c) k t) := by
    intro c a p t hr
    have hnd : ∀ (a b : Nat × Nat) (x y : Term signature),
        (twoRayStar (siteRay c k X) (siteRay c k X)).rayRef a.1 a.2 = some x →
        (twoRayStar (siteRay c k X) (siteRay c k X)).rayRef b.1 b.2 = some y →
          ¬ Dual selectStable x y := by
      intro a b x y hx hy hd
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRayStar_rayRef hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRayStar_rayRef hy <;>
        exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1 (by simp)
    have hU : Universe (· = k) (twoRayStar (siteRay c k X) (siteRay c k X)) := by
      refine ⟨RawConstellation.linearConstellations_of_noLink hnd hN2, fun n p' x hx => ?_⟩
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRayStar_rayRef hx <;>
        exact .inl ⟨_, _, _, rfl, plainTerm_X, rfl⟩
    have ht := hy.2 _ (lone_test hU rfl occ2 hnd)
    have hone := RawConstellation.atMostOnePartner_iff_refs.mp ht.1.1.2.1
    have pt := plainTerm_of_locatedRay (hy.1.2 _ _ _ hr)
    have hr' : ((twoRayStar (siteRay c k X) (siteRay c k X)).disjointUnion y).rayRef (2 * a + 1)
        p = some (siteRay (!c) k t) := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]
      exact hr
    have r0 : ((twoRayStar (siteRay c k X) (siteRay c k X)).disjointUnion y).rayRef 0 0 =
        some (siteRay c k X) := by
      rw [RawConstellation.rayRef_disjointUnion]; rfl
    have r1 : ((twoRayStar (siteRay c k X) (siteRay c k X)).disjointUnion y).rayRef 0 1 =
        some (siteRay c k X) := by
      rw [RawConstellation.rayRef_disjointUnion]; rfl
    have hd : Dual selectStable (siteRay (!c) k t) (siteRay c k X) :=
      (dual_siteRay_iff pt plainTerm_X).mpr ⟨by simp, rfl, (unifiable_X t).symm⟩
    have := hone (2 * a + 1, p) (0, 0) (0, 1) _ _ _ hr' r0 r1 hd hd
    simp at this
  -- so every ray of `y` is padding, and `y` has no link
  have pad : ∀ a p x, y.rayRef a p = some x → PlainTerm x := fun a p x hx => by
    rcases hy.1.2 _ _ _ hx with ⟨b, ℓ, t, rfl, -, rfl⟩ | hp
    · cases b
      · exact absurd hx (nok true a p t)
      · exact absurd hx (nok false a p t)
    · exact hp
  have hnd : ∀ (a b : Nat × Nat) (x z : Term signature), y.rayRef a.1 a.2 = some x →
      y.rayRef b.1 b.2 = some z → ¬ Dual selectStable x z := fun a b x z hx _ hd =>
    not_dual_plain_left (pad _ _ _ hx) hd
  -- the padding star `[X]` is a test, alone in the union: `y` has no class
  have hXU : Universe (· = k) (RawConstellation.ofList [unaryStar X]) := by
    have hN1 : (RawConstellation.ofList [unaryStar (X : Term signature)]).SupportBelow 1 :=
      fun i h => by have := eq_zero_of_ofList_singleton_isSome _ h; omega
    refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x z hx _ hd => ?_) hN1,
      fun n p x hx => ?_⟩
    · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx; exact not_dual_plain_left plainTerm_X hd
    · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx; exact .inr plainTerm_X
  have hX := hy.2 _ (lone_test hXU rfl (fun i h => eq_zero_of_ofList_singleton_isSome _ h)
    fun a b x z hx _ hd => by
      obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx; exact not_dual_plain_left plainTerm_X hd)
  have hno : (RawConstellation.ofList [unaryStar X]).NoLinkAcross y selectStable := fun r s => by
    have hr := r.rayRef_eq
    obtain ⟨-, -, he⟩ := rayRef_ofList_unaryStar hr
    rw [he]
    exact ⟨not_dual_plain_left plainTerm_X, not_dual_plain_right plainTerm_X⟩
  have hXone : (RawConstellation.ofList [unaryStar (X : Term signature)]).SingleClass
      selectStable :=
    (RawConstellation.singleClass_iff_of_noLink (N := 1)
      (fun a b x z hx _ hd => by
        obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hx; exact not_dual_plain_left plainTerm_X hd)
      fun i h => by have := eq_zero_of_ofList_singleton_isSome _ h; omega).mpr
      ⟨⟨⟨0, rfl⟩⟩, fun o o' => (eq_zero_of_ofList_singleton_isSome _ o.2).trans
        (eq_zero_of_ofList_singleton_isSome _ o'.2).symm⟩
  have hyno : y.NoClass selectStable := by
    rcases (singleClass_disjointUnion_iff hno).mp hX.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hXone (fun ⟨d, _⟩ => h d)
  obtain ⟨⟨N, hN⟩, -, -⟩ := hy.1.1
  exact fun i hi => not_noClass_of_noLink hN hnd hi hyno

/-- **So `{∅}^⊥⊥` at `k` is `{∅}`**: its members are `∅`. -/
theorem emptyBehaviour_eq_empty {y : RawConstellation signature} (hy : emptyBehaviour k y) :
    y = emptyConstellation signature :=
  funext fun i => Option.not_isSome_iff_eq_none.mp (emptyBehaviour_none hy i)

theorem empty_emptyBehaviour : emptyBehaviour k (emptyConstellation signature) :=
  ⟨empty_universe _, fun _ hσ => (hσ.2 _ rfl).symm⟩

/-- **The test `[+w(X), +k(X)] ⊎ [−k(X)]`**: its internal link at `k` leaves no partner to a ray of
a member at `k`. -/
abbrev blockingTest (w k : StableSite) : RawConstellation signature :=
  (twoRay true w X true k X).disjointUnion (oneRay false k X)

/-- **`blockingTest w k` meets every side at `w` with special `−w(t)` in one class**, by the
gluing theorem (`gluing_universe_singleClass`). -/
theorem orthogonal_blockingTest (hwk : w ≠ k) {n : RawConstellation signature}
    {t : Term signature} {r : Nat × Nat} (hS : Side n w false t r) (hU : Universe (· = w) n) :
    Orthogonal (sitesUnion (· = w) (· = k)) n (blockingTest w k) := by
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  exact gluing_universe_singleClass (c₁ := true) (c₂ := true) hS (side_oneRay false k plainTerm_X)
    rfl hwk plainTerm_X plainTerm_X hN (NB := 1)
    (fun i h => by have := eq_zero_of_ofList_singleton_isSome _ h; omega) (α := Term.var)
    (μ := fun _ => t) (β := fun _ => t) ⟨Term.subst_var t, rfl⟩

/-- **The members of `⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥` at `{w, k}` are tests of `Xⱼ`**: `blockingTest` excludes
every ray at `k`, and then the closure at `{w, k}` restricted to `w` is the closure at `w`. -/
theorem inner_tensor_sides (hwk : w ≠ k) (j : Nat) {y : RawConstellation signature}
    (hy : tensor (· = w) (· = k) (neg (· = w) (basis j w)) (emptyBehaviour k) y) :
    Universe (· = w) y ∧ ∃ t r, Side y w false t r := by
  -- `blockingTest` is a test of the pre-tensor
  have hT : neg (sitesUnion (· = w) (· = k))
      ((neg (· = w) (basis j w)).pretensor (emptyBehaviour k)) (blockingTest w k) := by
    have h0 := orthogonal_blockingTest hwk (side_emptyConstellation w) (empty_universe _)
    refine ⟨h0.1.of_equiv (fun _ h => h) ((RawConstellation.disjointUnion_comm _ _).trans
      (RawConstellation.disjointUnion_empty_right _)), ?_⟩
    rintro _ ⟨n, e, hn, he, rfl⟩
    rw [emptyBehaviour_eq_empty he]
    obtain ⟨t, r, hS, -⟩ := test_side hn
    exact (orthogonal_blockingTest hwk hS hn.1).of_equiv
      (((RawConstellation.disjointUnion_empty_right n).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl _)) (fun _ h => h)
  have hk := hy.2 _ hT
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp hk.1.1.2.1
  have r1 : ((blockingTest w k).disjointUnion y).rayRef 0 1 = some (siteRay true k X) := by
    rw [RawConstellation.rayRef_disjointUnion]; rfl
  have r2 : ((blockingTest w k).disjointUnion y).rayRef 2 0 = some (siteRay false k X) := by
    rw [RawConstellation.rayRef_disjointUnion]; rfl
  have dk : Dual selectStable (siteRay true k X) (siteRay false k X) :=
    (dual_siteRay_iff plainTerm_X plainTerm_X).mpr ⟨rfl, rfl, unifiable_X _⟩
  -- no ray of `y` at `k`
  have loc : Located (· = w) y := fun a p x hx => by
    have hx' : ((blockingTest w k).disjointUnion y).rayRef (2 * a + 1) p = some x := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]
      exact hx
    rcases hy.1.2 _ _ _ hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · rcases hℓ with rfl | rfl
      · exact .inl ⟨b, _, t, rfl, ht, rfl⟩
      · cases b
        · have := hone (0, 1) (2 * a + 1, p) (2, 0) _ _ _ r1 hx' r2
            ((dual_siteRay_iff plainTerm_X ht).mpr ⟨rfl, rfl, unifiable_X _⟩) dk
          simp only [Prod.mk.injEq] at this; omega
        · have := hone (2, 0) (2 * a + 1, p) (0, 1) _ _ _ r2 hx' r1
            ((dual_siteRay_iff plainTerm_X ht).mpr ⟨rfl, rfl, unifiable_X _⟩) dk.symm
          simp only [Prod.mk.injEq] at this; omega
    · exact .inr hp
  have hyU : Universe (· = w) y := ⟨hy.1.1, loc⟩
  -- the closure at `{w, k}` restricted to `w` lies in the closure at `w`, which is `⟦Xⱼ^⊥⟧`
  have hcl : neg (· = w) (neg (· = w) (neg (· = w) (basis j w))) y := by
    refine ⟨hyU, fun σ hσ => ?_⟩
    have hσ' : neg (sitesUnion (· = w) (· = k))
        ((neg (· = w) (basis j w)).pretensor (emptyBehaviour k)) σ := by
      refine ⟨hσ.1.of_equiv (fun _ h => .inl h) (RawConstellation.PresentationEquiv.refl _), ?_⟩
      rintro _ ⟨n, e, hn, he, rfl⟩
      rw [emptyBehaviour_eq_empty he]
      exact (hσ.2 n hn).of_equiv
        (((RawConstellation.disjointUnion_empty_right n).symm).disjointUnion
          (RawConstellation.PresentationEquiv.refl _)) (fun _ h => .inl h)
    have h2 := hy.2 σ hσ'
    refine ⟨⟨h2.1.1, fun a p x hx => ?_⟩, h2.2⟩
    rw [RawConstellation.rayRef_disjointUnion] at hx
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte] at hx; exact hσ.1.2 _ _ _ hx
    · simp only [ha, ↓reduceIte] at hx; exact loc _ _ _ hx
  have tri : neg (· = w) (neg (· = w) (neg (· = w) (basis j w))) = neg (· = w) (basis j w) :=
    PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  rw [tri] at hcl
  obtain ⟨t, r, hS, -⟩ := test_side hcl
  exact ⟨hyU, t, r, hS⟩

/-- **The tensor is not associative on behaviours at apart sites**: for the behaviours
`⟦Xᵢ⟧ = Ωᵒ_i` at `v`, `⟦Xⱼ^⊥⟧` at `w` and `{∅}^⊥⊥` at `k`, the two bracketings differ at `∅`.
It lies in `(⟦Xᵢ⟧ ⊗ ⟦Xⱼ^⊥⟧) ⊗ {∅}^⊥⊥`, as `∅` lies in the inner tensor (`closure_not_extend`);
it is not in `⟦Xᵢ⟧ ⊗ (⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥)`, which the black hole at `k` tests. -/
theorem tensor_not_assoc (i j : Nat) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    tensor (· = v) (sitesUnion (· = w) (· = k)) (basis i v)
        (tensor (· = w) (· = k) (neg (· = w) (basis j w)) (emptyBehaviour k)) ≠
      tensor (sitesUnion (· = v) (· = w)) (· = k)
        (tensor (· = v) (· = w) (basis i v) (neg (· = w) (basis j w))) (emptyBehaviour k) := by
  intro e
  have hA : ∀ m, basis i v m → Universe (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome :=
    fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_side_basis hm; ⟨hm.1, s, r, hS, hne⟩
  have hB : ∀ n, neg (· = w) (basis j w) n → Universe (· = w) n ∧ ∃ t r, Side n w false t r :=
    fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩
  -- `∅` is in the inner tensor at `{v, w}`
  have h12 := (closure_not_extend (S := sitesUnion (· = v) (· = w))
    (L := sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
    (k := k) (fun _ => Iff.rfl) hvw (fun h => h.elim (fun e => hvk e.symm) fun e => hwk e.symm)
    (fun _ h => .inl h) (.inr rfl) (generators_mem _ (.inl rfl))
    (oneRay_test plainTerm_X (unifiable_X _)) hA hB).1
  -- so `∅ ⊎ ∅` is in the right bracketing
  have hU0 : Universe (sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) :=
    (empty_universe _).of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right _).symm
  have hR : tensor (sitesUnion (· = v) (· = w)) (· = k)
      (tensor (· = v) (· = w) (basis i v) (neg (· = w) (basis j w))) (emptyBehaviour k)
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) :=
    mem_neg_neg hU0 ⟨_, _, h12, empty_emptyBehaviour, rfl⟩
  rw [← e] at hR
  -- and not in the left one: the black hole at `k` is a test of `⟦Xᵢ⟧ ⊙ (⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥)`
  exact empty_not_closure (L := sitesUnion (· = v) (sitesUnion (· = w) (· = k))) hA
    (fun y hy => inner_tensor_sides hwk j hy) hvw hvk hwk (fun ℓ h => h)
    (neg_of_equiv hR (RawConstellation.disjointUnion_empty_right _))

/-- **The local par is not associative on behaviours at apart sites**: for `¬⟦Xᵢ⟧` at `v`, `⟦Xⱼ⟧`
at `w` and `¬{∅}^⊥⊥` at `k`, the black hole lies in the right bracketing and not in the left one.
Their tests are the operands of `tensor_not_assoc`. -/
theorem par_not_assoc (i j : Nat) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    par (· = v) (sitesUnion (· = w) (· = k)) (neg (· = v) (basis i v))
        (par (· = w) (· = k) (basis j w) (neg (· = k) (emptyBehaviour k))) ≠
      par (sitesUnion (· = v) (· = w)) (· = k)
        (par (· = v) (· = w) (neg (· = v) (basis i v)) (basis j w))
        (neg (· = k) (emptyBehaviour k)) := by
  intro e
  -- the operands' negations
  have n1 : neg (· = v) (neg (· = v) (basis i v)) = basis i v :=
    PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have n3 : neg (· = k) (neg (· = k) (emptyBehaviour k)) = emptyBehaviour k :=
    PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have inner : neg (sitesUnion (· = w) (· = k)) (par (· = w) (· = k) (basis j w)
      (neg (· = k) (emptyBehaviour k))) =
        tensor (· = w) (· = k) (neg (· = w) (basis j w)) (emptyBehaviour k) := by
    unfold par
    rw [n3]
    exact PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have hA : ∀ m, basis i v m → Universe (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome :=
    fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_side_basis hm; ⟨hm.1, s, r, hS, hne⟩
  have hB : ∀ n, neg (· = w) (basis j w) n → Universe (· = w) n ∧ ∃ t r, Side n w false t r :=
    fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩
  -- the black hole is in the right bracketing
  have hR : par (· = v) (sitesUnion (· = w) (· = k)) (neg (· = v) (basis i v))
      (par (· = w) (· = k) (basis j w) (neg (· = k) (emptyBehaviour k))) (hole w k) := by
    have ht := hole_test (L := sitesUnion (· = v) (sitesUnion (· = w) (· = k))) hA
      (fun y hy => inner_tensor_sides hwk j hy) hvw hvk hwk (fun ℓ h => h)
    show neg (sitesUnion (· = v) (sitesUnion (· = w) (· = k)))
      (tensor (· = v) (sitesUnion (· = w) (· = k)) (neg (· = v) (neg (· = v) (basis i v)))
        (neg (sitesUnion (· = w) (· = k)) (par (· = w) (· = k) (basis j w)
          (neg (· = k) (emptyBehaviour k))))) (hole w k)
    rw [n1, inner]
    exact PreBehaviour.subset_biorthogonalIn (fun _ _ h => h.symm)
      PreBehaviour.orthogonalIn_subset_universe _ ht
  rw [e] at hR
  -- and not in the left one: `∅ ⊎ ∅` is among its tests
  have hS0 := (closure_not_extend (S := sitesUnion (· = v) (· = w))
    (L := sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
    (k := k) (fun _ => Iff.rfl) hvw (fun h => h.elim (fun e => hvk e.symm) fun e => hwk e.symm)
    (fun _ h => .inl h) (.inr rfl) (generators_mem _ (.inl rfl))
    (oneRay_test plainTerm_X (unifiable_X _)) hA hB).1
  have tri12 : neg (sitesUnion (· = v) (· = w)) (par (· = v) (· = w) (neg (· = v) (basis i v))
      (basis j w)) = tensor (· = v) (· = w) (basis i v) (neg (· = w) (basis j w)) := by
    unfold par
    rw [n1]
    exact PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have h0 : (neg (sitesUnion (· = v) (· = w)) (par (· = v) (· = w) (neg (· = v) (basis i v))
      (basis j w))).pretensor (neg (· = k) (neg (· = k) (emptyBehaviour k)))
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) := by
    rw [tri12, n3]
    exact ⟨_, _, hS0, empty_emptyBehaviour, rfl⟩
  have hU0 : Universe (sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) :=
    (empty_universe _).of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right _).symm
  have hm := hR.2 _ (mem_neg_neg hU0 h0)
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv
    ((((RawConstellation.disjointUnion_empty_right _)).disjointUnion
      (RawConstellation.PresentationEquiv.refl _)).trans
      ((RawConstellation.disjointUnion_comm _ _).trans
        (RawConstellation.disjointUnion_empty_right _))) hm.2
  exact hole_noClass w k hwk d

end NotAssoc

end TranscendentalSyntax.MLL.LocalisedStellar
