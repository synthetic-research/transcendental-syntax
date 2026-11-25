import Experiments.LocalisedStellar.ArrowNormalisation
import Experiments.LocalisedStellar.PlainRayErasure

/-!
# The localised stellar model: what `N` does at an entry, without execution

The normalisation `N` of `LocalisedStellar.ArrowNormalisation` cuts an arrow with the canonical
identity at each entry and relocates the entry back. Here it is described with no execution. In the
localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**The structural form at an entry** (`structAt`). For an arrow `Φ` with the entry `(B, w)`:
- every star of `Φ` is kept, with its plain rays, its rays at the other entries, and its rays of the
  member sign at the leaves of `B`;
- each ray of the tests' sign at a leaf of `B` (a *wrong-sign* ray) becomes a plain residual: it is
  frozen in place (`freezeBy (wrongColours B w)`);
- for each leaf of `B` where `Φ` has no ray of the member sign (a *missing* leaf, `Covered`), one
  star is added: the wire of that leaf, from `w` to `w` (`wiring B w w`), its ray of the tests' sign
  frozen. It holds a plain residual and the active designated ray at the leaf, which share the one
  variable `X`.
The residuals are the colour-erased rays at their own sites (`Term.underlying`), which
`PlainSiteEquivalent` does not distinguish from any other choice of plain-site symbol.

**The theorem.** `N` at an entry is the structural form, as a presentation (`normAt_structural`), for
every arrow. So `N` at a list of entries, and `N` itself, are the structural form at each entry in
turn (`normList_structural`, `norm_structural`). The core is the frozen cut of a member with one
wiring, with no admissibility (`frozenCut_wiring_structural`). It generalises
`frozenCut_wiring_equivalent`, the admissible case, where nothing is wrong and nothing is missing.
The argument is that case's (`Attached`), made partial (`Covering`):
- *The links* (`Covering.linked`): a wire attaches to the ray of the member sign at its leaf, when
  there is one. A wrong-sign ray links with nothing, since the wire's ray at the leaf has the same
  sign and the member-sign ray there does not unify with it (`placed_memberSign_free`).
- *The classes*: the stars of `Φ`, each with the wires of the leaves that it holds, and the wires of
  the missing leaves, alone (`Covering.owner`).
- *The stars*: a star of `Φ` contracts to itself with its member-sign rays at `B` moved to the far
  end of their wires (`relocMember`), its other rays, wrong-sign ones included, unchanged
  (`Covering.star_variant`); a wire alone contracts to itself (`Covering.wire_variant`). Payloads
  and variable sharing are those of `Φ` up to a renaming of each star: the principal solution of the
  class and the explicit one (the identity on `Φ`, the payload of the ray on each attached wire)
  factor through each other.
- *Freezing* then turns the wrong-sign rays and the wires' rays at `w` into plain residuals.
- *Two wirings are one wiring* (`frozenCut_wiring_wiring`, with
  `canonicalIdentity_equivalent_wiring`), and the relocation back undoes the move to the far end.

**Corollaries.**
- Up to `PlainSiteEquivalent`, the kernel of `N` is that of the structural form
  (`norm_same_iff_structural`): `N f` and `N g` are `PlainSiteEquivalent` exactly when the
  structural forms of `f` and `g` are. Both sides are compared up to `PlainSiteEquivalent`, not as
  presentations.
- The star occurrences of `N` at an entry correspond to those of `Φ` and one per missing leaf
  there (`occurrence_normAt`), and those of `N Φ` to those of `Φ` and one per missing leaf of each
  entry (`occurrence_norm`). These are bijections of occurrence types: a star of `Φ` corresponds to
  its frozen and relocated form, not to itself as a raw term, and no finite count is stated. The
  structural form at one entry keeps the coverage of the others (`covered_structAt`).

The theorem's equality is a presentation, stronger than `PlainSiteEquivalent`: the residuals that
`N` leaves are the colour-erased rays at the entry's own sites, which is what `structAt` writes.
The kernel corollary is weaker: it compares both sides up to `PlainSiteEquivalent` only.

`hMGU` is an argument wherever `N` or a cut executes: the five theorems above and their lemmas on
the contraction. The structural form itself (`structAt`, `structList`) and the count of missing
leaves (`MissingLeaf`, `MissingList`) take none. They are noncomputable (classical predicates on
coverage and colours): they describe `N` without execution, but they are not an executable
normaliser or a decision procedure for its kernel, and their comparison with `N` takes `hMGU`.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ArrowNormalisation` and `LocalisedStellar.PlainRayErasure`, through their
theorems, with item 1 [H3]: the library's ray-injective execution, under `hMGU`, and the contraction
of solvable forests.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/ResidualStructure.lean`, of branch `research/c3-v0-formula-associativity` at e950331 (the
same file at `research/c3-v0-multiplicative` 97f7640 and `research/c3-v0-profiles` 2a1c06f), are
unchanged but for these:
- the names of the library: `principalSubst` for `theta`, `forestClass` for `classOf`, `freeRayRef`
  for `portRef`, `MovesPlacement` for `Moves`, `isNegativeRoute` for `litNeg`, and the others of the
  rename map;
- in the proofs, `main`'s forms of the probes' relocation and ray lemmas: `exists_movesPlacement`
  (for `exists_moves_head`), `MovesPlacement.map_fixed`, `MovesPlacement.relocate_self` and
  `MovesPlacement.relocate_comp_eq` (for `map_eq_of_moves_self`, `relocate_fixed` and
  `relocate_eq_of_moves`), `PlacedApart.perm`, `SiteRelocation.mapRays_mapRays`,
  `RawConstellation.rayRef_mapRays`, `RawConstellation.rayRef_of_eq`,
  `RawConstellation.mapRays_disjointUnion`, `RawConstellation.disjointUnion_even` and `_odd`, and
  `RawConstellation.linked_of_rayRef`;
- `main`'s `cut_solvableForest`, which takes the apartness of `(B, w) :: (Γ ++ [(B, w')])` as one
  hypothesis where the probe's takes three.

Supporting lemmas, from probes that the earlier packages promoted but did not port these from, are
here: `mapRays_congr_ref`, `mapRays_equiv`, `ofFamily_occurrences`, `placed_memberSign_free`, and
`keepStars` with `raysAmong_keepStars` (`Probe/ResidualDeletion.lean`).

By the role rule, the four index bijections of the count are in the main library's `Indexing`, as
`IndexBijection.sumMap`, `sumAssoc`, `sumEmpty` and `subtypeCongr` (the probe's `bijSum`,
`bijSumAssoc`, `bijSumEmpty` and `bijSubtype`). They use only `IndexBijection`, and that module has
it, so they add no import.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

open Classical

/-! ## Supporting lemmas -/

section Support

/-- **Maps of rays that agree on the rays of a constellation map it alike.** -/
theorem mapRays_congr_ref {f g : Term signature → Term signature} {Φ : RawConstellation signature}
    (h : ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → f x = g x) :
    Φ.mapRays f = Φ.mapRays g :=
  RawConstellation.mapRays_congr fun r => h _ _ _ r.rayRef_eq

/-- **A map of rays that commutes with renamings respects presentations.** -/
noncomputable def mapRays_equiv {g : Term signature → Term signature}
    (hg : ∀ (π : VariablePermutation) (t : Term signature),
      Term.rename π.forward (g t) = g (Term.rename π.forward t))
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') :
    (Φ.mapRays g).PresentationEquiv (Φ'.mapRays g) where
  occurrence :=
    { forward := fun o => ⟨(e.occurrence.forward ⟨o.val, (isSome_mapRays _ Φ _) ▸ o.property⟩).val,
        (isSome_mapRays _ Φ' _).symm ▸ (e.occurrence.forward _).property⟩
      backward := fun o =>
        ⟨(e.occurrence.backward ⟨o.val, (isSome_mapRays _ Φ' _) ▸ o.property⟩).val,
        (isSome_mapRays _ Φ _).symm ▸ (e.occurrence.backward _).property⟩
      leftInv := fun o => by
        apply Subtype.ext
        simp [e.occurrence.leftInv]
      rightInv := fun o => by
        apply Subtype.ext
        simp [e.occurrence.rightInv] }
  star := fun o => by
    have h : (Φ o.val).isSome := (isSome_mapRays _ Φ _) ▸ o.property
    let v := e.star ⟨o.val, h⟩
    have h1 := starAt_mapRays g Φ o h
    have h2 := starAt_mapRays g Φ'
      ⟨(e.occurrence.forward ⟨o.val, h⟩).val, (isSome_mapRays _ Φ' _).symm ▸
        (e.occurrence.forward ⟨o.val, h⟩).property⟩ (e.occurrence.forward ⟨o.val, h⟩).property
    refine (RawStar.VariantMap.ofEq h1).trans
      ((?_ : RawStar.VariantMap _ _).trans (RawStar.VariantMap.ofEq h2.symm))
    exact ⟨v.rays, v.permutation, fun i => by
      show Term.rename v.permutation.forward (g _) = g _
      rw [hg, v.maps i]⟩

/-- **A constellation is the family of its stars**, numbered by their occurrences. -/
theorem ofFamily_occurrences {σ : Signature} (Ψ : RawConstellation σ) :
    RawConstellation.ofFamily (fun o : Ψ.Occurrence => o.val) Ψ.starAt = Ψ := by
  funext k
  by_cases h : (Ψ k).isSome
  · rw [ofFamily_code (code := fun o : Ψ.Occurrence => o.val) (star := Ψ.starAt)
      (fun _ _ e => Subtype.ext e) ⟨k, h⟩]
    exact Option.some_get h
  · rw [ofFamily_eq_none (code := fun o : Ψ.Occurrence => o.val) (k := k)
      fun o (e : o.val = k) => h (e ▸ o.property)]
    exact (Option.not_isSome_iff_eq_none.mp h).symm

/-- **(A2), unfolded**: a ray of a member of `placed Θ` of the member sign at a site unifies with
none of the member's rays of the opposite sign there. -/
theorem placed_memberSign_free {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {ℓ : StableSite} {k p k' p' : Nat}
    {t s : Term signature} (ht : Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ s)) : ¬ Unifiable t s :=
  (placed_testSide hΘ h).free (ℓ := ℓ) (by rw [Bool.not_not]; exact ht) hs

open Classical in
/-- **Keeping the stars that satisfy `K`**, at their indices, and deleting the others: this deletes
stars, or whole components. -/
noncomputable def keepStars (K : Nat → RawStar signature → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  fun k => match Φ k with
    | some s => if K k s then some s else none
    | none => none

/-- **Deleting stars keeps rays among the old ones.** -/
theorem raysAmong_keepStars (K : Nat → RawStar signature → Prop) (Φ : RawConstellation signature) :
    RaysAmong (keepStars K Φ) Φ := by
  intro k p x hx
  refine ⟨k, p, ?_⟩
  unfold RawConstellation.rayRef keepStars at hx
  unfold RawConstellation.rayRef
  cases hk : Φ k with
  | none => simp [hk] at hx
  | some s =>
      simp only [hk] at hx
      by_cases hK : K k s
      · simpa [hK] using hx
      · simp [hK] at hx

end Support

/-! ## Covered leaves, and the rays of a member at the leaves of a formula -/

section Covering

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {S : StableSite → Prop}

/-- **The leaf numbered `q` of `B` at `w` is covered by `Φ`**: `Φ` has a ray of the member sign
there. -/
def Covered (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) (q : Nat) : Prop :=
  ∃ π, B.leafRoutes[q]? = some π ∧ HasSiteRay Φ (!isNegativeRoute B π) (.address (w.1, w.2 ++ π))

/-- **The rays of `Φ` at the leaves of `B`**, with no admissibility: at a covered leaf, the one ray
of the member sign, its star, position and payload; the rays of the member sign are those; and a ray
of the member sign does not unify with a ray of the tests' sign at the same leaf. -/
structure Covering (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) where
  star : Nat → Nat
  pos : Nat → Nat
  val : Nat → Term signature
  ray : ∀ {q : Nat} {π : List Branch}, B.leafRoutes[q]? = some π → Covered B w Φ q →
    Φ.rayRef (star q) (pos q) = some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π))
        (val q))
  only : ∀ {q : Nat} {π : List Branch} {k p : Nat} {t : Term signature},
    B.leafRoutes[q]? = some π →
    Φ.rayRef k p = some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t) →
      Covered B w Φ q ∧ k = star q ∧ p = pos q
  free : ∀ {q : Nat} {π : List Branch} {k p k' p' : Nat} {t t' : Term signature},
    B.leafRoutes[q]? = some π →
    Φ.rayRef k p = some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t) →
    Φ.rayRef k' p' = some (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t') →
      ¬ Unifiable t t'

/-- **Every member has these rays**, at each of its formulas: the uniqueness of the member-sign
ray at a site (`placed_memberSign_unique`), and its freedom from the rays of the other sign there
(`placed_memberSign_free`). -/
theorem exists_covering {Θ : Placement} (hΘ : PlacedApart Θ) (hΦ : placed Θ Φ)
    (hc : (B, w) ∈ Θ) : Nonempty (Covering B w Φ) := by
  classical
  have key : ∀ q : Nat, ∃ r : Nat × Nat × Term signature, ∀ π, B.leafRoutes[q]? = some π →
      Covered B w Φ q →
        Φ.rayRef r.1 r.2.1 =
          some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) r.2.2) := by
    intro q
    by_cases hcov : Covered B w Φ q
    · obtain ⟨π, hπ, k, p, t, ht⟩ := hcov
      refine ⟨(k, p, t), fun π' hπ' _ => ?_⟩
      rw [hπ] at hπ'
      obtain rfl := Option.some.inj hπ'
      exact ht
    · exact ⟨(0, 0, X), fun _ _ h => absurd h hcov⟩
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice key
  have hsign : ∀ {q : Nat} {π : List Branch}, B.leafRoutes[q]? = some π →
      placedSign Θ (.address (w.1, w.2 ++ π)) = !isNegativeRoute B π := fun hq => by
    rw [placedSign_eq_leafSign hΘ hc (formulaSites_of_route B w (List.mem_of_getElem? hq)),
      leafSign_route B w (List.mem_of_getElem? hq)]
  refine ⟨⟨fun q => (r q).1, fun q => (r q).2.1, fun q => (r q).2.2,
    fun hq hcov => hr _ _ hq hcov, ?_, ?_⟩⟩
  · intro q π k p t hq hray
    have hcov : Covered B w Φ q := ⟨π, hq, k, p, t, hray⟩
    have hu := placed_memberSign_unique hΘ hΦ
      (ℓ := .address (w.1, w.2 ++ π)) (by rw [hsign hq]; exact hray)
      (by rw [hsign hq]; exact hr q π hq hcov)
    exact ⟨hcov, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  · intro q π k p k' p' t t' hq hray hwrong
    exact placed_memberSign_free hΘ hΦ (ℓ := .address (w.1, w.2 ++ π))
      (by rw [hsign hq]; exact hray) (by rw [hsign hq, Bool.not_not]; exact hwrong)

/-- **The links of `Φ ⊎ wiring`** at the sites of `B` at `w` join the first ray of the wire of a
covered leaf with the ray of `Φ` of the member sign there, and there are no others. -/
theorem Covering.linked (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) {a b : Nat × Nat} {x y : Term signature}
    (ha : (Φ.disjointUnion (wiring B w w')).rayRef a.1 a.2 = some x)
    (hb : (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some y)
    (hd : Dual (siteColours (formulaSites B w)) x y) :
    ∃ q π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧
      ((a = (2 * D.star q, D.pos q) ∧ b = (2 * q + 1, 0) ∧
          x = siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) ∨
        (b = (2 * D.star q, D.pos q) ∧ a = (2 * q + 1, 0) ∧
          y = siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          x = siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X)) := by
  -- a ray of `Φ` linked with a ray of the wiring
  have main : ∀ {a b : Nat × Nat} {x y : Term signature} {i q : Nat}, a.1 = 2 * i →
      Φ.rayRef i a.2 = some x → b.1 = 2 * q + 1 → (wiring B w w').rayRef q b.2 = some y →
      Dual (siteColours (formulaSites B w)) x y →
      ∃ π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧ a = (2 * D.star q, D.pos q) ∧
          b = (2 * q + 1, 0) ∧
          x = siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X := by
    intro a b x y i q ha₁ hx hb₁ hy hd
    obtain ⟨π, hπ, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
    · obtain ⟨s, ℓ, t, rfl, ht, -, -⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
      obtain ⟨-, rfl, rfl, -⟩ := (dual_siteColours_iff ht plainTerm_X).mp hd
      obtain ⟨hcov, hk, hp'⟩ := D.only hπ hx
      have hv := D.ray hπ hcov
      rw [← hk, ← hp', hx] at hv
      exact ⟨π, hπ, hcov, Prod.ext (by rw [ha₁, hk]) hp', Prod.ext hb₁ hp, Option.some.inj hv,
        rfl⟩
    · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.2.1)
        (not_formulaSites_of_apart hap π)
  rcases rayRef_union_wiring ha with ⟨i, hi, hx⟩ | ⟨q, hq, hx⟩ <;>
    rcases rayRef_union_wiring hb with ⟨j, hj, hy⟩ | ⟨q', hq', hy⟩
  · -- both in `Φ`: one of the member sign, one of the tests' sign, which do not unify
    exfalso
    obtain ⟨s, ℓ, t, rfl, ht, -, hℓ⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
    obtain ⟨s', ℓ', t', rfl, ht', -, -⟩ := siteRay_of_selected (hΦ _ _ _ hy) hd.2.1
    obtain ⟨-, hs, rfl, hu⟩ := (dual_siteColours_iff ht ht').mp hd
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route B w).mp hℓ
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hπ
    by_cases hsd : s = !isNegativeRoute B π
    · rw [hsd] at hs hx
      have hs' : s' = isNegativeRoute B π := (Bool.not_inj hs).symm
      rw [hs'] at hy
      exact D.free hn hx hy hu
    · have hs₁ : s = isNegativeRoute B π :=
        Classical.byContradiction fun h => hsd (Bool.eq_not.mpr h)
      have hs₂ : s' = !isNegativeRoute B π := by
        rw [hs₁] at hs
        rw [hs, Bool.not_not]
      rw [hs₁] at hx
      rw [hs₂] at hy
      exact D.free hn hy hx hu.symm
  · obtain ⟨π, hπ, hcov, h₁, h₂, h₃, h₄⟩ := main hi hx hq' hy hd
    exact ⟨q', π, hπ, hcov, .inl ⟨h₁, h₂, h₃, h₄⟩⟩
  · obtain ⟨π, hπ, hcov, h₁, h₂, h₃, h₄⟩ := main hj hy hq hx hd.symm
    exact ⟨q, π, hπ, hcov, .inr ⟨h₁, h₂, h₃, h₄⟩⟩
  · -- both in the wiring: the two rays have one sign
    exfalso
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
    · obtain ⟨π', hπ', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
      · obtain ⟨-, hs, hℓ, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
        rw [route_eq_of_address hℓ] at hs
        exact Bool.eq_not.mp hs rfl
      · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.2.1)
          (not_formulaSites_of_apart hap π')
    · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1)
        (not_formulaSites_of_apart hap π)

/-- **The link of the wire of a covered leaf**: its first ray with the ray of `Φ` there. -/
theorem Covering.dual (D : Covering B w Φ) (hΦ : Located S Φ) {q : Nat} {π : List Branch}
    (hπ : B.leafRoutes[q]? = some π) (hcov : Covered B w Φ q) :
    (Φ.disjointUnion (wiring B w w')).rayRef (2 * D.star q) (D.pos q) =
        some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q)) ∧
      (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 0 =
        some (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) ∧
      PlainTerm (D.val q) ∧
      Dual (siteColours (formulaSites B w))
        (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q))
        (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) := by
  have hv : PlainTerm (D.val q) := (hΦ.rayRef_siteRay (D.ray hπ hcov)).1
  refine ⟨by rw [rayRef_disjointUnion_even]; exact D.ray hπ hcov, ?_, hv, ?_⟩
  · rw [rayRef_disjointUnion_odd]
    exact rayRef_wiring.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩
  · exact (dual_siteColours_iff hv plainTerm_X).mpr
      ⟨formulaSites_of_route B w (List.mem_of_getElem? hπ), rfl, rfl, (unifiable_X _).symm⟩

/-- **The wire of a missing leaf links with nothing**: neither of its rays has a partner. -/
theorem Covering.wire_unlinked (hΦ : Located S Φ) (hap : MLL.Apart (Below w) (Below w'))
    {q : Nat} (hq : ¬ Covered B w Φ q) {p : Nat} {x : Term signature}
    (hx : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) p = some x) (b : Nat × Nat)
    (y : Term signature) (hy : (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some y) :
    ¬ Dual (siteColours (formulaSites B w)) x y := by
  intro hd
  rw [rayRef_disjointUnion_odd] at hx
  obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
  · rcases rayRef_union_wiring hy with ⟨j, -, hy⟩ | ⟨q', -, hy⟩
    · obtain ⟨s, ℓ, t, rfl, ht, -, -⟩ := siteRay_of_selected (hΦ _ _ _ hy) hd.2.1
      obtain ⟨-, hs, rfl, -⟩ := (dual_siteColours_iff plainTerm_X ht).mp hd
      have hs' : s = !isNegativeRoute B π := by rw [hs, Bool.not_not]
      exact hq ⟨π, hπ, _, _, t, by rw [← hs']; exact hy⟩
    · obtain ⟨π', hπ', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
      · obtain ⟨-, hs, hℓ, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
        rw [route_eq_of_address hℓ] at hs
        exact Bool.eq_not.mp hs rfl
      · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.2.1)
          (not_formulaSites_of_apart hap π')
  · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1)
      (not_formulaSites_of_apart hap π)

end Covering

/-! ## Moving the member-sign rays at the leaves of a formula -/

section Member

/-- **The colours of the member sign at the leaves of `B` at `w`.** -/
def memberColours (B : Formula) (w : SequentVertex) : Bool → Nat → Prop :=
  fun b f => ∃ π, π ∈ B.leafRoutes ∧ b = !isNegativeRoute B π ∧
    f = (StableSite.address (w.1, w.2 ++ π)).colour

/-- **The colours of the tests' sign there**, those of the wrong-sign rays of a member. -/
def wrongColours (B : Formula) (w : SequentVertex) : Bool → Nat → Prop :=
  fun b f => ∃ π, π ∈ B.leafRoutes ∧ b = isNegativeRoute B π ∧
    f = (StableSite.address (w.1, w.2 ++ π)).colour

theorem hasSelectedColour_memberColours {B : Formula} {w : SequentVertex} {s : Bool}
    {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (memberColours B w) (siteRay s ℓ t) ↔
      ∃ π, π ∈ B.leafRoutes ∧ s = !isNegativeRoute B π ∧ ℓ = .address (w.1, w.2 ++ π) := by
  unfold siteRay
  rw [hasSelectedColour_colouredBy_iff ht]
  exact exists_congr fun π => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨StableSite.colour_injective, fun h => by rw [h]⟩)

theorem hasSelectedColour_wrongColours {B : Formula} {w : SequentVertex} {s : Bool}
    {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (wrongColours B w) (siteRay s ℓ t) ↔
      ∃ π, π ∈ B.leafRoutes ∧ s = isNegativeRoute B π ∧ ℓ = .address (w.1, w.2 ++ π) := by
  unfold siteRay
  rw [hasSelectedColour_colouredBy_iff ht]
  exact exists_congr fun π => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨StableSite.colour_injective, fun h => by rw [h]⟩)

open Classical in
/-- **The member-sign rays at the leaves of `B` at `w` moved by `ρ`**, the other rays kept. -/
noncomputable def relocMember (ρ : SiteRelocation) (B : Formula) (w : SequentVertex)
    (t : Term signature) : Term signature :=
  if HasSelectedColour (memberColours B w) t then ρ.ray t else t

theorem relocMember_of_not {ρ : SiteRelocation} {B : Formula} {w : SequentVertex}
    {t : Term signature} (h : ¬ HasSelectedColour (memberColours B w) t) :
    relocMember ρ B w t = t := by
  unfold relocMember
  rw [ite_eq_right h]

theorem relocMember_of_sel {ρ : SiteRelocation} {B : Formula} {w : SequentVertex}
    {t : Term signature} (h : HasSelectedColour (memberColours B w) t) :
    relocMember ρ B w t = ρ.ray t := by
  unfold relocMember
  rw [ite_eq_left h]

end Member

/-! ## The contraction of `Φ ⊎ wiring`, with no admissibility -/

section Contract

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {S : StableSite → Prop} {ρ : SiteRelocation} {N : Nat}

open Classical in
/-- **The explicit solution** of the links of `Φ ⊎ wiring`: the identity on the stars of `Φ` and on
the wires of the missing leaves, and on the wire of a covered leaf the payload of the ray there. -/
noncomputable def Covering.solution (D : Covering B w Φ) (n : Nat) : Nat → Term signature :=
  if n % 2 = 0 then Term.var else if Covered B w Φ (n / 2) then fun _ => D.val (n / 2) else Term.var

theorem Covering.solution_even (D : Covering B w Φ) (i : Nat) : D.solution (2 * i) = Term.var := by
  unfold Covering.solution
  rw [ite_eq_left (by omega)]

theorem Covering.solution_odd_cov (D : Covering B w Φ) {q : Nat} (hq : Covered B w Φ q) :
    D.solution (2 * q + 1) = fun _ => D.val q := by
  unfold Covering.solution
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_left hq]

theorem Covering.solution_odd_miss (D : Covering B w Φ) {q : Nat} (hq : ¬ Covered B w Φ q) :
    D.solution (2 * q + 1) = Term.var := by
  unfold Covering.solution
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_right hq]

theorem Covering.solution_solves (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) :
    (Φ.disjointUnion (wiring B w w')).LinksSolvedBySubstitutions (siteColours (formulaSites B w))
      D.solution :=
  linksSolvedBySubstitutions_of_refs fun a b x y hx hy hd => by
    obtain ⟨q, π, hπ, hcov, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ :=
      D.linked hΦ hap hx hy hd
    all_goals
      have hv := (D.dual (w' := w') hΦ hπ hcov).2.2.1
      simp only [D.solution_even, D.solution_odd_cov hcov]
      rw [subst_underlying_siteRay _ _ _ hv, subst_underlying_siteRay _ _ _ plainTerm_X,
        Term.subst_var]
      rfl

open Classical in
/-- **The star of `Φ ⊎ wiring` that owns a star**: a star of `Φ` owns itself, the wire of a covered
leaf is owned by the star of `Φ` that holds the ray there, and the wire of a missing leaf owns
itself. -/
noncomputable def Covering.owner (D : Covering B w Φ) (n : Nat) : Nat :=
  if n % 2 = 0 then n else if Covered B w Φ (n / 2) then 2 * D.star (n / 2) else n

theorem Covering.owner_even (D : Covering B w Φ) (i : Nat) : D.owner (2 * i) = 2 * i := by
  unfold Covering.owner
  rw [ite_eq_left (by omega)]

theorem Covering.owner_odd_cov (D : Covering B w Φ) {q : Nat} (hq : Covered B w Φ q) :
    D.owner (2 * q + 1) = 2 * D.star q := by
  unfold Covering.owner
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_left hq]

theorem Covering.owner_odd_miss (D : Covering B w Φ) {q : Nat} (hq : ¬ Covered B w Φ q) :
    D.owner (2 * q + 1) = 2 * q + 1 := by
  unfold Covering.owner
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_right hq]

/-- **Linked stars have one owner.** -/
theorem Covering.owner_eq_of_reach (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) {i j : Nat}
    (h : (Φ.disjointUnion (wiring B w w')).LinkReach (siteColours (formulaSites B w)) i j) :
    D.owner i = D.owner j := by
  refine RawConstellation.LinkReach.img_eq (img := D.owner) (fun i j hl => ?_) h
  obtain ⟨r, s, hd⟩ := hl
  obtain ⟨q, π, hπ, hcov, ⟨ha, hb, -, -⟩ | ⟨hb, ha, -, -⟩⟩ := D.linked hΦ hap
    (a := (i, r.index.val)) (b := (j, s.index.val)) r.rayRef_eq s.rayRef_eq hd
  · rw [(Prod.mk.inj ha).1, (Prod.mk.inj hb).1, D.owner_even, D.owner_odd_cov hcov]
  · rw [(Prod.mk.inj ha).1, (Prod.mk.inj hb).1, D.owner_even, D.owner_odd_cov hcov]

/-- **A star is linked to its owner.** -/
theorem Covering.reach_owner (D : Covering B w Φ) (hΦ : Located S Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) :
    (Φ.disjointUnion (wiring B w w')).LinkReach (siteColours (formulaSites B w)) n
      (D.owner n) := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.owner_even]
    exact .refl
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    by_cases hcov : Covered B w Φ q
    · rw [D.owner_odd_cov hcov]
      rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
      obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
      obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ hcov
      exact RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef
          (a := (2 * q + 1, 0))
        (b := (2 * D.star q, D.pos q)) h₂ h₁ hd.symm)
    · rw [D.owner_odd_miss hcov]
      exact .refl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `Φ` contracts to the star, with its member-sign rays at `B` moved to
the far end.** Its free rays are the rays of the star off its member-sign rays at `B`, wrong-sign
rays included, and the second rays of the wires attached to those, at the leaves below `w'`. Under
the principal solution they are the star's rays with the member-sign ones relocated, under one
substitution; and the explicit solution gives a substitution back. -/
theorem Covering.star_variant (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') {i : Nat}
    (hi : ((Φ.disjointUnion (wiring B w w')) (2 * i)).isSome) {st : RawStar signature}
    (hst : Φ.mapRays (relocMember ρ B w) i = some st) :
    (contractedStar hMGU (forestClass H ⟨2 * i, hi⟩)).Variant st := by
  let d := forestClass H ⟨2 * i, hi⟩
  let θ := principalSubst hMGU H (2 * i)
  let g := relocMember ρ B w
  have hrel : ∀ p, (Φ.mapRays g).rayRef i p = (Φ.rayRef i p).map g := fun p =>
    RawConstellation.rayRef_mapRays _ _ _ _
  have hst' : ∀ p, (Φ.mapRays g).rayRef i p =
      if h : p < st.1 then some (st.2 ⟨p, h⟩) else none :=
    RawConstellation.rayRef_of_eq hst
  have hpos : ∀ {p : Nat} {x : Term signature}, Φ.rayRef i p = some x →
      ∃ h : p < st.1, st.2 ⟨p, h⟩ = g x := by
    intro p x hx
    have h := hrel p
    rw [hst', hx] at h
    by_cases hp : p < st.1
    · rw [dite_eq_left hp] at h
      exact ⟨hp, Option.some.inj h⟩
    · rw [dite_eq_right hp] at h
      cases h
  -- a free port is at the star `i`, or at the second ray of the wire of a leaf that it covers
  have hport : ∀ g' : Fin (freePortCount d), (freeRayRef d g').1 = 2 * i ∨
      ∃ q π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧ freeRayRef d g' = (2 * q + 1, 1) ∧
        D.star q = i := by
    intro g'
    have hocc : ((Φ.disjointUnion (wiring B w w')) (freeRayRef d g').1).isSome :=
      d.onRaw.presentation.map.vertexDefined _
    have hcl : forestClass H ⟨(freeRayRef d g').1, hocc⟩ = d :=
      (eq_forestClass H (d := d) (o := ⟨(freeRayRef d g').1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g').val.vertex, rfl⟩).symm
    have hown : D.owner (freeRayRef d g').1 = 2 * i := by
      have := D.owner_eq_of_reach hΦ hap ((forestClass_eq_iff H _ _).mp hcl)
      rwa [D.owner_even] at this
    rcases rayRef_union_wiring (rayRef_freeRayRef d g') with ⟨j, hj, -⟩ | ⟨q, hq, hx⟩
    · rw [hj, D.owner_even] at hown
      exact .inl (by rw [hj, hown])
    · by_cases hcov : Covered B w Φ q
      · rw [hq, D.owner_odd_cov hcov] at hown
        have hsq : D.star q = i := by omega
        obtain ⟨π, hπ, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_wiring.mp hx
        · exfalso
          obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ hcov
          have e : freeRayRef d g' = (2 * q + 1, 0) := Prod.ext hq hp
          exact not_dual_freeRayRef d g' (b := (2 * D.star q, D.pos q)) (by rw [e]; exact h₂) h₁
            hd.symm
        · exact .inr ⟨q, π, hπ, hcov, Prod.ext hq hp, hsq⟩
      · rw [hq, D.owner_odd_miss hcov] at hown
        omega
  -- the position of the star that a free port stands for
  let G : Fin (freePortCount d) → Nat := fun g' =>
    if (freeRayRef d g').1 % 2 = 0 then (freeRayRef d g').2 else D.pos ((freeRayRef d g').1 / 2)
  have hGe : ∀ g', (freeRayRef d g').1 = 2 * i → G g' = (freeRayRef d g').2 := fun g' h => by
    show (if _ then _ else _) = _
    rw [ite_eq_left (by omega)]
  have hGo : ∀ g' q, freeRayRef d g' = (2 * q + 1, 1) → G g' = D.pos q := fun g' q h => by
    show (if _ then _ else _) = _
    rw [h, ite_eq_right (by omega)]
    show D.pos ((2 * q + 1) / 2) = _
    rw [show (2 * q + 1) / 2 = q by omega]
  -- the ray at that position, and the ray of the class there
  have hG : ∀ g', ∃ x, Φ.rayRef i (G g') = some x ∧
      (contractedStar hMGU d).2 g' = Term.subst θ (g x) := by
    intro g'
    rcases hport g' with he | ⟨q, π, hπ, hcov, he, hq⟩
    · have hx := rayRef_freeRayRef d g'
      rw [he, rayRef_disjointUnion_even, ← hGe g' he] at hx
      refine ⟨_, hx, ?_⟩
      have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (freeRayRef d g').1 (freeRayRef d g').2 =
          some _ := rayRef_freeRayRef d g'
      -- a free ray of the star is not a member-sign ray at `B`: those are linked
      have hfixed : g ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d g')) =
          (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d g') := by
        refine relocMember_of_not fun hsel => ?_
        rcases hΦ _ _ _ hx with ⟨s, ℓ, t, -, ht, e⟩ | hp
        · rw [e] at hsel
          obtain ⟨π', hπ', rfl, rfl⟩ := (hasSelectedColour_memberColours ht).mp hsel
          obtain ⟨q', hq'⟩ := List.getElem?_of_mem hπ'
          rw [e] at hx hx'
          obtain ⟨hcov', hk, hp⟩ := D.only hq' hx
          obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hq' hcov'
          have hv := D.ray hq' hcov'
          rw [← hk, ← hp, hx] at hv
          rw [Option.some.inj hv] at hx'
          exact not_dual_freeRayRef d g' hx' (b := (2 * q' + 1, 0)) h₂ hd
        · exact PlainTerm.not_hasSelectedColour hp hsel
      rw [hfixed, contractedStar_freeRayRef hMGU H d g' hx', he]
    · rw [hGo g' q he]
      refine ⟨_, hq ▸ D.ray hπ hcov, ?_⟩
      obtain ⟨h₁, h₂, hv, hd⟩ := D.dual (w' := w') hΦ hπ hcov
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (freeRayRef d g').1 (freeRayRef d g').2 =
          some (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [he, rayRef_disjointUnion_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hθ := subst_underlying_siteRay_inj hv plainTerm_X
        (principalSubst_solves hMGU H (a := (2 * D.star q, D.pos q)) (b := (2 * q + 1, 0)) h₁ h₂ hd)
      have hsel : HasSelectedColour (memberColours B w)
          (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q)) :=
        (hasSelectedColour_memberColours hv).mpr ⟨π, List.mem_of_getElem? hπ, rfl, rfl⟩
      have hg : g (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q)) =
          ρ.ray (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q)) :=
        relocMember_of_sel hsel
      rw [contractedStar_freeRayRef hMGU H d g' hy, he, hg, relocate_siteRay, hmove π]
      show siteRay _ _ (Term.subst (principalSubst hMGU H (2 * q + 1)) X) =
        siteRay _ _ (Term.subst θ (D.val q))
      rw [← hθ]
      show siteRay _ _ (Term.subst (principalSubst hMGU H (2 * D.star q)) (D.val q)) = _
      rw [hq]
  -- the correspondence of the rays
  let F : Fin (freePortCount d) → Fin st.1 := fun g' =>
    ⟨G g', (hpos (Classical.choose_spec (hG g')).1).1⟩
  have hF : ∀ g', (contractedStar hMGU d).2 g' = Term.subst θ (st.2 (F g')) := by
    intro g'
    obtain ⟨hx, hc⟩ := Classical.choose_spec (hG g')
    rw [hc, ← (hpos hx).2]
  have hlink : ∀ g' q π, B.leafRoutes[q]? = some π → Covered B w Φ q →
      freeRayRef d g' ≠ (2 * D.star q, D.pos q) := by
    intro g' q π hπ hcov e
    obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ hcov
    exact not_dual_freeRayRef d g' (b := (2 * q + 1, 0)) (by rw [e]; exact h₁) h₂ hd
  have hinj : Function.Injective F := by
    intro g₁ g₂ e
    have e' : G g₁ = G g₂ := congrArg Fin.val e
    refine Fin.ext (freeRayRef_inj H ?_).2
    rcases hport g₁ with h | ⟨q, π, hπ, hcov, h, hq⟩ <;>
      rcases hport g₂ with h' | ⟨q', π', hπ', hcov', h', hq'⟩
    · rw [hGe g₁ h, hGe g₂ h'] at e'
      exact Prod.ext (h.trans h'.symm) e'
    · rw [hGe g₁ h, hGo g₂ q' h'] at e'
      exact absurd (Prod.ext (by rw [h, hq']) e') (hlink g₁ q' π' hπ' hcov')
    · rw [hGo g₁ q h, hGe g₂ h'] at e'
      exact absurd (Prod.ext (by rw [h', hq]) e'.symm) (hlink g₂ q π hπ hcov)
    · rw [hGo g₁ q h, hGo g₂ q' h'] at e'
      have hr := D.ray hπ hcov
      rw [hq, e', ← hq', D.ray hπ' hcov'] at hr
      have hππ := route_eq_of_address (siteRay_inj (Option.some.inj hr)).2.1
      subst hππ
      have hqq : q' = q :=
        (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hπ').1
          (Formula.leafRoutes_nodup B)).mp (hπ'.trans hπ.symm)
      rw [h, h', hqq]
  have hsurj : ∀ p : Fin st.1, ∃ g', F g' = p := by
    intro p
    have hp := hst' p.val
    rw [dite_eq_left p.isLt, hrel] at hp
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp hp
    by_cases hatt : ∃ q π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧ D.star q = i ∧
        D.pos q = p.val
    · obtain ⟨q, π, hπ, hcov, hq, hqp⟩ := hatt
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 1 =
          some (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [rayRef_disjointUnion_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w))
              (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) z := fun _ _ _ hd =>
        not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1)
      have hocc := RawConstellation.isSome_of_rayRef hy
      have hcl : forestClass H ⟨2 * q + 1, hocc⟩ = d := by
        refine (forestClass_eq_iff H _ _).mpr ?_
        have := D.reach_owner hΦ hocc
        rwa [D.owner_odd_cov hcov, hq] at this
      have hv : d.HasVertexAt (2 * q + 1) := hcl ▸ forestClass_hasVertexAt H ⟨2 * q + 1, hocc⟩
      obtain ⟨g', hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * q + 1, 1)) hy hv hno
      exact ⟨g', Fin.ext ((hGo g' q hg).trans hqp)⟩
    · have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (2 * i) p.val = some x := by
        rw [rayRef_disjointUnion_even]
        exact hx
      have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w)) x z := by
        intro b z hz hd
        obtain ⟨q, π, hπ, hcov, ⟨ha, -, -, -⟩ | ⟨-, ha, -, -⟩⟩ :=
          D.linked hΦ hap (a := (2 * i, p.val)) hx' hz hd
        · have h₁ := (Prod.mk.inj ha).1
          exact hatt ⟨q, π, hπ, hcov, by omega, (Prod.mk.inj ha).2.symm⟩
        · have h₁ := (Prod.mk.inj ha).1
          omega
      obtain ⟨g', hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * i, p.val)) hx'
        (forestClass_hasVertexAt H ⟨2 * i, hi⟩) hno
      refine ⟨g', Fin.ext ?_⟩
      show G g' = p.val
      rw [hGe g' (by rw [hg]), hg]
  let πb : IndexBijection (Fin (freePortCount d)) (Fin st.1) :=
    IndexBijection.ofBijective F hinj hsurj
  -- the two substitutions
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (D.solution_solves hΦ hap) ⟨2 * i, hi⟩
  have h : ∀ g', Term.subst τ ((contractedStar hMGU d).2 g') = st.2 (πb.forward g') := by
    intro g'
    rw [hF g', SourceDualDescent.subst_subst]
    have hid : (fun z => Term.subst τ (θ z)) = Term.var := funext fun z => by
      rw [hτ ⟨2 * i, hi⟩ rfl z, D.solution_even]
    rw [hid, Term.subst_var]
    rfl
  have h' : ∀ p, Term.subst θ (st.2 p) = (contractedStar hMGU d).2 (πb.backward p) := by
    intro p
    rw [hF (πb.backward p)]
    show _ = Term.subst θ (st.2 (πb.forward (πb.backward p)))
    rw [πb.rightInv p]
  exact rawStar_variant_of_mutual_instances (a := fun g' : Fin (freePortCount d) =>
      (contractedStar hMGU d).2 g')
    (b := st.2) πb h h'

/-- **The wire of a missing leaf is a class alone, and contracts to itself.** -/
theorem Covering.wire_variant (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    {q : Nat} (hq : ¬ Covered B w Φ q)
    (hi : ((Φ.disjointUnion (wiring B w w')) (2 * q + 1)).isSome) {st : RawStar signature}
    (hst : wiring B w w' q = some st) :
    (contractedStar hMGU (forestClass H ⟨2 * q + 1, hi⟩)).Variant st := by
  let d := forestClass H ⟨2 * q + 1, hi⟩
  let θ := principalSubst hMGU H (2 * q + 1)
  have hst' : ∀ p, (wiring B w w').rayRef q p =
      if h : p < st.1 then some (st.2 ⟨p, h⟩) else none :=
    RawConstellation.rayRef_of_eq hst
  -- every free port is at the wire
  have hport : ∀ g' : Fin (freePortCount d), (freeRayRef d g').1 = 2 * q + 1 := by
    intro g'
    have hocc : ((Φ.disjointUnion (wiring B w w')) (freeRayRef d g').1).isSome :=
      d.onRaw.presentation.map.vertexDefined _
    have hcl : forestClass H ⟨(freeRayRef d g').1, hocc⟩ = d :=
      (eq_forestClass H (d := d) (o := ⟨(freeRayRef d g').1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g').val.vertex, rfl⟩).symm
    have hown : D.owner (freeRayRef d g').1 = 2 * q + 1 := by
      have := D.owner_eq_of_reach hΦ hap ((forestClass_eq_iff H _ _).mp hcl)
      rwa [D.owner_odd_miss hq] at this
    rcases Nat.mod_two_eq_zero_or_one (freeRayRef d g').1 with e | e
    · obtain ⟨j, hj⟩ : ∃ j, (freeRayRef d g').1 = 2 * j := ⟨(freeRayRef d g').1 / 2, by omega⟩
      rw [hj, D.owner_even] at hown
      omega
    · obtain ⟨q', hq'⟩ : ∃ q', (freeRayRef d g').1 = 2 * q' + 1 :=
        ⟨(freeRayRef d g').1 / 2, by omega⟩
      by_cases hc : Covered B w Φ q'
      · rw [hq', D.owner_odd_cov hc] at hown
        omega
      · rw [hq', D.owner_odd_miss hc] at hown
        rw [hq', hown]
  -- the ray of the wire at each free port
  have hray : ∀ g', ∃ h : (freeRayRef d g').2 < st.1,
      (Φ.disjointUnion (wiring B w w')).rayRef (freeRayRef d g').1 (freeRayRef d g').2 =
        some (st.2 ⟨(freeRayRef d g').2, h⟩) := by
    intro g'
    have hx := rayRef_freeRayRef d g'
    rw [hport g', rayRef_disjointUnion_odd, hst'] at hx
    by_cases hp : (freeRayRef d g').2 < st.1
    · refine ⟨hp, ?_⟩
      rw [hport g', rayRef_disjointUnion_odd, hst', dite_eq_left hp]
    · rw [dite_eq_right hp] at hx
      cases hx
  let F : Fin (freePortCount d) → Fin st.1 := fun g' => ⟨(freeRayRef d g').2, (hray g').1⟩
  have hF : ∀ g', (contractedStar hMGU d).2 g' = Term.subst θ (st.2 (F g')) := by
    intro g'
    rw [contractedStar_freeRayRef hMGU H d g' (hray g').2, hport g']
  have hinj : Function.Injective F := fun g₁ g₂ e =>
    Fin.ext (freeRayRef_inj H (Prod.ext ((hport g₁).trans (hport g₂).symm)
      (congrArg Fin.val e))).2
  have hsurj : ∀ p : Fin st.1, ∃ g', F g' = p := by
    intro p
    have hy : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) p.val = some (st.2 p) := by
      rw [rayRef_disjointUnion_odd, hst', dite_eq_left p.isLt]
    obtain ⟨g', hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * q + 1, p.val)) hy
      (forestClass_hasVertexAt H ⟨2 * q + 1, hi⟩)
      fun b z hz => Covering.wire_unlinked hΦ hap hq hy b z hz
    exact ⟨g', Fin.ext (by show (freeRayRef d g').2 = p.val; rw [hg])⟩
  let πb : IndexBijection (Fin (freePortCount d)) (Fin st.1) :=
    IndexBijection.ofBijective F hinj hsurj
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (D.solution_solves hΦ hap) ⟨2 * q + 1, hi⟩
  have h : ∀ g', Term.subst τ ((contractedStar hMGU d).2 g') = st.2 (πb.forward g') := by
    intro g'
    rw [hF g', SourceDualDescent.subst_subst]
    have hid : (fun z => Term.subst τ (θ z)) = Term.var := funext fun z => by
      rw [hτ ⟨2 * q + 1, hi⟩ rfl z, D.solution_odd_miss hq]
    rw [hid, Term.subst_var]
    rfl
  have h' : ∀ p, Term.subst θ (st.2 p) = (contractedStar hMGU d).2 (πb.backward p) := by
    intro p
    rw [hF (πb.backward p)]
    show _ = Term.subst θ (st.2 (πb.forward (πb.backward p)))
    rw [πb.rightInv p]
  exact rawStar_variant_of_mutual_instances (a := fun g' : Fin (freePortCount d) =>
      (contractedStar hMGU d).2 g')
    (b := st.2) πb h h'

/-- **The presentation of the contraction**: `Φ` with its member-sign rays at `B` moved to the far
end, beside the wires of the missing leaves. -/
noncomputable abbrev contractTarget (ρ : SiteRelocation) (B : Formula) (w w' : SequentVertex)
    (Φ : RawConstellation signature) : RawConstellation signature :=
  (Φ.mapRays (relocMember ρ B w)).disjointUnion
    (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w'))

theorem keepStars_isSome {K : Nat → RawStar signature → Prop} {Ψ : RawConstellation signature}
    {k : Nat} : (keepStars K Ψ k).isSome ↔ ∃ s, Ψ k = some s ∧ K k s := by
  classical
  unfold keepStars
  cases hk : Ψ k with
  | none => simp
  | some s =>
      simp only
      constructor
      · intro h
        by_cases hK : K k s
        · exact ⟨s, rfl, hK⟩
        · rw [ite_eq_right hK] at h
          cases h
      · rintro ⟨s', hs', hK'⟩
        obtain rfl := Option.some.inj hs'
        rw [ite_eq_left hK']
        rfl

theorem keepStars_of_keep {K : Nat → RawStar signature → Prop} {Ψ : RawConstellation signature}
    {k : Nat} {s : RawStar signature} (hk : Ψ k = some s) (hK : K k s) :
    keepStars K Ψ k = some s := by
  classical
  unfold keepStars
  rw [hk]
  simp only
  rw [ite_eq_left hK]

/-- The occurrences of the presentation are occurrences of `Φ ⊎ wiring`. -/
theorem isSome_of_contractTarget {n : Nat} (h : (contractTarget ρ B w w' Φ n).isSome) :
    ((Φ.disjointUnion (wiring B w w')) n).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [isSome_disjointUnion_of_even e] at h ⊢
    rwa [isSome_mapRays] at h
  · rw [isSome_disjointUnion_of_odd e] at h ⊢
    obtain ⟨s, hs, -⟩ := keepStars_isSome.mp h
    rw [hs]
    rfl

/-- **An occurrence of the presentation owns itself.** -/
theorem Covering.owner_of_contractTarget (D : Covering B w Φ) {n : Nat}
    (h : (contractTarget ρ B w w' Φ n).isSome) : D.owner n = n := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    exact D.owner_even i
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at h
    obtain ⟨-, -, hK⟩ := keepStars_isSome.mp h
    exact D.owner_odd_miss hK

/-- **The owner of a star is an occurrence of the presentation.** -/
theorem Covering.contractTarget_owner (D : Covering B w Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) :
    (contractTarget ρ B w w' Φ (D.owner n)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.owner_even, isSome_disjointUnion_of_even (by omega), isSome_mapRays]
    rwa [isSome_disjointUnion_of_even e] at hn
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    by_cases hcov : Covered B w Φ q
    · rw [D.owner_odd_cov hcov, isSome_disjointUnion_of_even (by omega), isSome_mapRays,
        show 2 * D.star q / 2 = D.star q by omega]
      obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
      exact RawConstellation.isSome_of_rayRef (D.ray hπ hcov)
    · rw [D.owner_odd_miss hcov, isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega]
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hn
      rw [keepStars_of_keep hs hcov]
      rfl

/-- **The contraction of `Φ ⊎ wiring`** at the leaves of `B` at `w`, with no admissibility: `Φ`
with its member-sign rays at `B` moved to the far end, beside the wires of the missing leaves. -/
theorem Covering.contracted_equivalent (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') :
    (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (contractTarget ρ B w w' Φ) := by
  let T := contractTarget ρ B w w' Φ
  have hocc : ∀ o : T.Occurrence, ((Φ.disjointUnion (wiring B w w')) o.val).isSome := fun o =>
    isSome_of_contractTarget o.property
  let f : T.Occurrence → RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Φ.disjointUnion (wiring B w w'))) (siteColours (formulaSites B w)) :=
    fun o => forestClass H ⟨o.val, hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have := D.owner_eq_of_reach hΦ hap ((forestClass_eq_iff H _ _).mp e)
    rwa [D.owner_of_contractTarget o.property, D.owner_of_contractTarget o'.property] at this)
  have hsurj : ∀ d, ∃ o, f o = d := by
    intro d
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    have ho : (T (D.owner o.val)).isSome := D.contractTarget_owner o.property
    exact ⟨⟨D.owner o.val, ho⟩,
      ((forestClass_eq_iff H o ⟨D.owner o.val, hocc ⟨D.owner o.val, ho⟩⟩).mpr
        (D.reach_owner hΦ o.property)).symm⟩
  let b := IndexBijection.ofBijective f hinj hsurj
  -- the star of each class
  have hvar : ∀ o : T.Occurrence, (contractedStar hMGU (f o)).Variant (T.starAt o) := by
    intro o
    have hT : T o.val = some (T.starAt o) := (Option.some_get o.property).symm
    rcases Nat.mod_two_eq_zero_or_one o.val with e | e
    · obtain ⟨i, hi⟩ : ∃ i, o.val = 2 * i := ⟨o.val / 2, by omega⟩
      have hi' : ((Φ.disjointUnion (wiring B w w')) (2 * i)).isSome := hi ▸ hocc o
      have hst : Φ.mapRays (relocMember ρ B w) i = some (T.starAt o) := by
        have h : (Φ.mapRays (relocMember ρ B w)).disjointUnion
            (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w')) (2 * i) =
              some (T.starAt o) := by
          rw [← hi]
          exact hT
        rwa [RawConstellation.disjointUnion_even] at h
      have hcl : f o = forestClass H ⟨2 * i, hi'⟩ := congrArg (forestClass H) (Subtype.ext hi)
      rw [hcl]
      exact D.star_variant hMGU hΦ hap H hmove hi' hst
    · obtain ⟨q, hq⟩ : ∃ q, o.val = 2 * q + 1 := ⟨o.val / 2, by omega⟩
      have hq' : ((Φ.disjointUnion (wiring B w w')) (2 * q + 1)).isSome := hq ▸ hocc o
      have hst : keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w') q =
          some (T.starAt o) := by
        have h : (Φ.mapRays (relocMember ρ B w)).disjointUnion
            (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w')) (2 * q + 1) =
              some (T.starAt o) := by
          rw [← hq]
          exact hT
        rwa [RawConstellation.disjointUnion_odd] at h
      have hmiss : ¬ Covered B w Φ q := by
        have h := keepStars_isSome.mp (show (keepStars (fun q _ => ¬ Covered B w Φ q)
          (wiring B w w') q).isSome by rw [hst]; rfl)
        obtain ⟨-, -, hK⟩ := h
        exact hK
      have hW : wiring B w w' q = some (T.starAt o) := by
        classical
        unfold keepStars at hst
        cases hk : wiring B w w' q with
        | none => rw [hk] at hst; cases hst
        | some s =>
            rw [hk] at hst
            simp only at hst
            rw [ite_eq_left hmiss] at hst
            exact hst
      have hcl : f o = forestClass H ⟨2 * q + 1, hq'⟩ := congrArg (forestClass H) (Subtype.ext hq)
      rw [hcl]
      exact D.wire_variant hMGU hΦ hap H hmiss hq' hW
  have e : (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (RawConstellation.ofFamily
        (fun o : T.Occurrence => o.val) T.starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) b.symm fun d => ?_⟩
    have hv := hvar (b.backward d)
    have hd : f (b.backward d) = d := b.rightInv d
    rw [hd] at hv
    exact hv
  rwa [ofFamily_occurrences] at e

end Contract

/-! ## The structural form at an entry, and the frozen cut with one wiring -/

section Structure

open Classical in
/-- **Freezing a ray with a colour of `A`**: colour-erased if it has one, unchanged otherwise. -/
noncomputable def freezeSel (A : Bool → Nat → Prop) (t : Term signature) : Term signature :=
  if HasSelectedColour A t then Term.underlying t else t

theorem freezeSel_of_not {A : Bool → Nat → Prop} {t : Term signature}
    (h : ¬ HasSelectedColour A t) : freezeSel A t = t := by
  unfold freezeSel
  rw [ite_eq_right h]

theorem freezeSel_of_sel {A : Bool → Nat → Prop} {t : Term signature}
    (h : HasSelectedColour A t) : freezeSel A t = Term.underlying t := by
  unfold freezeSel
  rw [ite_eq_left h]

/-- **Freezing the rays with a colour of `A`**, wherever they are. -/
noncomputable def freezeBy (A : Bool → Nat → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  Φ.mapRays (freezeSel A)

/-- **The structural form of `Φ` at the entry `(B, w)`**: `Φ` beside one wire from `w` to `w` for
each leaf of `B` that it misses, and then every ray of the tests' sign at the leaves of `B` frozen:
the wrong-sign rays of `Φ`, and the first ray of each added wire. -/
noncomputable def structAt (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  freezeBy (wrongColours B w)
    (Φ.disjointUnion (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w)))

/-- **Keeping stars by their index commutes with mapping the rays.** -/
theorem keepStars_mapRays {P : Nat → Prop} (f : Term signature → Term signature)
    (Ψ : RawConstellation signature) :
    (keepStars (fun q _ => P q) Ψ).mapRays f = keepStars (fun q _ => P q) (Ψ.mapRays f) := by
  classical
  funext k
  unfold keepStars RawConstellation.mapRays
  rcases hk : Ψ k with _ | s
  · simp [hk]
  · by_cases hP : P k <;> simp [hk, hP]

/-- The two signed sites of the wire of a leaf route. -/
theorem wirePairAt_eq (A : Formula) (w w' : SequentVertex) (π : List Branch) :
    wirePairAt A w w' π =
      ((isNegativeRoute A π, .address (w.1, w.2 ++ π)),
          (!isNegativeRoute A π, .address (w'.1, w'.2 ++ π))) := by
  unfold wirePairAt
  cases isNegativeRoute A π <;> simp

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **The wiring frozen at `w` is the wiring from `w` to `w`, its first rays frozen, relocated.** -/
theorem freeze_wiring (hap : MLL.Apart (Below w) (Below w')) (hmove : ρ.MovesBelow w w') :
    (wiring B w w').mapRays (freezeRay (formulaSites B w)) =
      ((wiring B w w).mapRays (freezeSel (wrongColours B w))).mapRays ρ.ray := by
  show (ofPairs (cutWirePairs B w w')).mapRays _ =
    ((ofPairs (cutWirePairs B w w)).mapRays _).mapRays _
  rw [← cutWirePairs_eq_map,
    ← cutWirePairs_eq_map]
  unfold ofPairs
  rw [RawConstellation.mapRays_ofList, RawConstellation.mapRays_ofList,
    RawConstellation.mapRays_ofList]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun π hπ => ?_
  simp only [Function.comp, wirePairAt_eq, pairStar, mapRays_binaryStar]
  have hπL : formulaSites B w (.address (w.1, w.2 ++ π)) := formulaSites_of_route B w hπ
  have h₁ : HasSelectedColour (siteColours (formulaSites B w))
      (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) :=
    (hasSelectedColour_siteRay_iff plainTerm_X).mpr hπL
  have h₂ : ¬ HasSelectedColour (siteColours (formulaSites B w))
      (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) := fun h =>
    not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay_iff plainTerm_X).mp h)
  have h₃ : HasSelectedColour (wrongColours B w)
      (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) :=
    (hasSelectedColour_wrongColours plainTerm_X).mpr ⟨π, hπ, rfl, rfl⟩
  have h₄ : ¬ HasSelectedColour (wrongColours B w)
      (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) := fun h => by
    obtain ⟨π', -, hs, hℓ⟩ := (hasSelectedColour_wrongColours plainTerm_X).mp h
    rw [← route_eq_of_address hℓ] at hs
    exact Bool.eq_not.mp hs.symm rfl
  show binaryStar (freezeRay _ (siteRay _ _ X)) (freezeRay _ (siteRay _ _ X)) =
    binaryStar (ρ.ray (freezeSel _ (siteRay _ _ X))) (ρ.ray (freezeSel _ (siteRay _ _ X)))
  rw [freezeRay_of_selected h₁, freezeRay_of_not_selected h₂, freezeSel_of_sel h₃,
    freezeSel_of_not h₄, ρ.ray_plain (PlainTerm.underlying_is_plain _), relocate_siteRay, hmove π]

/-- **Freezing the presentation of the contraction is relocating the structural form.** -/
theorem freeze_contractTarget {Γ : Placement} (hΦ : Located (placedSites ((B, w) :: Γ)) Φ)
    (hap : MLL.Apart (Below w) (Below w')) (hmove : ρ.MovesBelow w w')
    (hfix : ∀ ℓ, placedSites Γ ℓ → ρ.map ℓ = ℓ)
    (hBΓ : MLL.Apart (formulaSites B w) (placedSites Γ)) :
    freeze (formulaSites B w) (contractTarget ρ B w w' Φ) = ρ.relocate (structAt B w Φ) := by
  unfold freeze contractTarget structAt freezeBy SiteRelocation.relocate
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_disjointUnion,
    RawConstellation.mapRays_disjointUnion, keepStars_mapRays, keepStars_mapRays, keepStars_mapRays,
    freeze_wiring hap hmove]
  simp only [SiteRelocation.mapRays_mapRays]
  congr 1
  refine mapRays_congr_ref fun k p x hx => ?_
  rcases hΦ k p x hx with ⟨s, ℓ, t, hℓ, ht, rfl⟩ | hp
  · rw [placedSites_cons] at hℓ
    rcases hℓ with hℓ | hℓ
    · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route B w).mp hℓ
      by_cases hs : s = !isNegativeRoute B π
      · -- a member-sign ray: moved to the far end
        subst hs
        have hm : HasSelectedColour (memberColours B w)
            (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t) :=
          (hasSelectedColour_memberColours ht).mpr ⟨π, hπ, rfl, rfl⟩
        have hw : ¬ HasSelectedColour (wrongColours B w)
            (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t) := fun h => by
          obtain ⟨π', -, hs, hℓ'⟩ := (hasSelectedColour_wrongColours ht).mp h
          rw [← route_eq_of_address hℓ'] at hs
          exact Bool.eq_not.mp hs.symm rfl
        rw [relocMember_of_sel hm, freezeSel_of_not hw, relocate_siteRay, hmove π,
          freezeRay_of_not_selected fun h =>
            not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay_iff ht).mp h)]
      · -- a wrong-sign ray: frozen in place
        have hs' : s = isNegativeRoute B π :=
          Classical.byContradiction fun h => hs (Bool.eq_not.mpr h)
        subst hs'
        have hm : ¬ HasSelectedColour (memberColours B w)
            (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t) := fun h => by
          obtain ⟨π', -, hs₁, hℓ'⟩ := (hasSelectedColour_memberColours ht).mp h
          rw [← route_eq_of_address hℓ'] at hs₁
          exact Bool.eq_not.mp hs₁ rfl
        have hw : HasSelectedColour (wrongColours B w)
            (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) t) :=
          (hasSelectedColour_wrongColours ht).mpr ⟨π, hπ, rfl, rfl⟩
        rw [relocMember_of_not hm, freezeSel_of_sel hw,
          freezeRay_of_selected ((hasSelectedColour_siteRay_iff ht).mpr hℓ),
          ρ.ray_plain (PlainTerm.underlying_is_plain _)]
    · -- a ray at another entry: kept
      have hnB : ¬ formulaSites B w ℓ := fun h => hBΓ ℓ h hℓ
      have hm : ¬ HasSelectedColour (memberColours B w) (siteRay s ℓ t) := fun h => by
        obtain ⟨π, hπ, -, rfl⟩ := (hasSelectedColour_memberColours ht).mp h
        exact hnB (formulaSites_of_route B w hπ)
      have hw : ¬ HasSelectedColour (wrongColours B w) (siteRay s ℓ t) := fun h => by
        obtain ⟨π, hπ, -, rfl⟩ := (hasSelectedColour_wrongColours ht).mp h
        exact hnB (formulaSites_of_route B w hπ)
      rw [relocMember_of_not hm, freezeSel_of_not hw, relocate_siteRay, hfix ℓ hℓ,
        freezeRay_of_not_selected fun h => hnB ((hasSelectedColour_siteRay_iff ht).mp h)]
  · -- a plain ray: kept
    rw [relocMember_of_not (PlainTerm.not_hasSelectedColour hp),
      freezeSel_of_not (PlainTerm.not_hasSelectedColour hp),
      freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hp), ρ.ray_plain hp]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen cut of a member with one wiring, with no admissibility.** Let `Φ` be a member of
`⊢ B, Γ`, with `B` at `w`, and `w'` an address apart from `w` and from `Γ`. The frozen cut of `Φ`
with the wiring from `B` at `w` to `B` at `w'` is the structural form of `Φ` at `(B, w)`, relocated
from `w` to `w'`, as a presentation. When `Φ` is admissible at `B` the structural form is `Φ`, and
this is `frozenCut_wiring_equivalent`. -/
theorem frozenCut_wiring_structural {Γ : Placement} (hap : PlacedApart ((B, w) :: (B, w') :: Γ))
    (hΦ : placed ((B, w) :: Γ) Φ) (hρ : MovesPlacement ρ ((B, w) :: Γ) ((B, w') :: Γ)) :
    (frozenCut hMGU (formulaSites B w) Φ (wiring B w w')).PresentationEquivalent
      (ρ.relocate (structAt B w Φ)) := by
  have hΦap : PlacedApart ((B, w) :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact .cons_cons w (.cons w' (List.Sublist.refl _))) hap
  have hww' : MLL.Apart (Below w) (Below w') := hap.head (B, w') List.mem_cons_self
  have hBΓ : MLL.Apart (formulaSites B w) (placedSites Γ) := formulaSites_apart_placed hΦap.head
  obtain ⟨D⟩ := exists_covering hΦap hΦ List.mem_cons_self
  obtain ⟨N, H⟩ := cut_solvableForest hMGU
    (PlacedApart.perm ((List.perm_append_singleton (B, w') Γ).cons (B, w)) hap) hΦ
        (placed_wiring hap)
  cases hρ with
  | cons _ hmove hΓ =>
    obtain ⟨e⟩ := D.contracted_equivalent hMGU hΦ.1.2 hww' H hmove
    have e' := freeze_presentationEquiv (formulaSites B w) e
    rw [freeze_contractTarget hΦ.1.2 hww' hmove (fun ℓ hℓ => hΓ.map_fixed _ hℓ) hBΓ]
      at e'
    exact ⟨e'⟩

end Structure

/-! ## `N` at an entry, at a list of entries, and at all of them -/

section Normalise


/-- **The structural form is located where the arrow is.** -/
theorem located_structAt {C : Formula} {w : SequentVertex} {Γ : Placement}
    {f : RawConstellation signature} (hf : Located (placedSites ((C, w) :: Γ)) f) :
    Located (placedSites ((C, w) :: Γ)) (structAt C w f) := by
  intro k p x hx
  have hx' : ((f.disjointUnion (keepStars (fun q _ => ¬ Covered C w f q) (wiring C w w))).rayRef
      k p).map (freezeSel (wrongColours C w)) = some x := by
    rw [← RawConstellation.rayRef_mapRays]
    exact hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx'
  have hyloc : LocatedRay (placedSites ((C, w) :: Γ)) y := by
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_disjointUnion_of_even e] at hy
      exact hf _ _ _ hy
    · rw [rayRef_disjointUnion_of_odd e] at hy
      obtain ⟨k', p', hw⟩ := raysAmong_keepStars _ _ _ _ _ hy
      obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hw
      all_goals
        exact .inl ⟨_, _, X, by
          rw [placedSites_cons]
          exact .inl (formulaSites_of_route C w (List.mem_of_getElem? hπ)), plainTerm_X, rfl⟩
  by_cases hsel : HasSelectedColour (wrongColours C w) y
  · rw [freezeSel_of_sel hsel]
    exact .inr (PlainTerm.underlying_is_plain y)
  · rw [freezeSel_of_not hsel]
    exact hyloc

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C : Formula} {w : SequentVertex} {Γ Θ : Placement} {f g : RawConstellation signature}

/-- **`N` at an entry is the structural form there**, as a presentation, for every arrow.
The canonical identity is a wiring, two wirings are one, the frozen cut with one wiring is the
structural form relocated (`frozenCut_wiring_structural`), and the relocation back undoes the
move. -/
theorem normAt_structural (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    (normAt hMGU n C w f).PresentationEquivalent (structAt C w f) := by
  have hap₀ := placedApart_normAt hn hf.apart
  obtain ⟨e₁⟩ := canonicalIdentity_equivalent_wiring C (n, []) (n + 1, [])
  obtain ⟨e₂⟩ := frozenContraction_congr hMGU (L := formulaSites C (n, []))
    ⟨(RawConstellation.PresentationEquiv.refl
      (frozenCut hMGU (formulaSites C w) f (wiring C w (n, [])))).disjointUnion e₁⟩
  obtain ⟨e₃⟩ := frozenCut_wiring_wiring hMGU hap₀ hf.mem
  have hap₁ : PlacedApart ((C, w) :: (C, (n + 1, [])) :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact .cons_cons w (.cons _ (.cons_cons _ (List.Sublist.refl _)))) hap₀
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := (C, w) :: Γ) (Θ' := (C, (n + 1, [])) :: Γ) rfl
    (hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₁.tail [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  obtain ⟨e₄⟩ := frozenCut_wiring_structural hMGU hap₁ hf.mem hρ
  have e' := mapRays_equiv
    (g := (swapReloc ((n + 1, []) : SequentVertex) w).ray)
    (fun π t => rename_relocateRay π.forward t) ((e₂.trans e₃).trans e₄)
  have hback : MovesPlacement (swapReloc ((n + 1, []) : SequentVertex) w) ((C, (n + 1, [])) :: Γ)
      ((C, w) :: Γ) := .cons C (moves_back hap₀).2 (moves_back hap₀).1
  have hid : MovesPlacement (SiteRelocation.reindex (fun n => n) fun h => h) ((C, w) :: Γ)
      ((C, w) :: Γ) :=
    MovesPlacement.of_fixed fun _ _ _ => rfl
  have hloc := located_structAt hf.mem.1.2
  have hr : (swapReloc ((n + 1, []) : SequentVertex) w).relocate
      (ρ.relocate (structAt C w f)) = structAt C w f :=
    (MovesPlacement.relocate_comp_eq hρ hback hid hloc).trans
      (MovesPlacement.relocate_self hid hloc)
  have e'' : (normAt hMGU n C w f).PresentationEquiv
      ((swapReloc ((n + 1, []) : SequentVertex) w).relocate (ρ.relocate (structAt C w f))) := e'
  rw [hr] at e''
  exact ⟨e''⟩

/-- **The structural form at a list of entries**, one after the other. -/
noncomputable def structList : Placement → RawConstellation signature → RawConstellation signature
  | [], f => f
  | c :: cs, f => structList cs (structAt c.1 c.2 f)

/-- **`N` at a list of entries is the structural form at them**, as a presentation. -/
theorem normList_structural : ∀ (cs : Placement) {Γ : Placement} {f : RawConstellation signature},
    IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      (normList hMGU n cs f).PresentationEquivalent (structList cs f)
  | [], _, _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | (C, w) :: cs, Γ, f, hn, hf => by
      have p : (cs ++ (C, w) :: Γ).Perm ((C, w) :: (cs ++ Γ)) := List.perm_middle
      obtain ⟨e₁⟩ := normAt_structural hMGU hn hf
      obtain ⟨e₂⟩ := normList_congr_equivalent hMGU cs (n := n) ⟨e₁⟩
      have hS : IsArrow (cs ++ (C, w) :: Γ) (structAt C w f) :=
        (⟨(normAt_isArrow hMGU hn hf).apart, placed_of_equiv (normAt_isArrow hMGU hn hf).mem e₁⟩ :
          IsArrow ((C, w) :: (cs ++ Γ)) (structAt C w f)).perm p.symm
      obtain ⟨e₃⟩ := normList_structural cs (hn.perm p.symm) hS
      exact ⟨e₂.trans e₃⟩

/-- **`N` is the structural form at each entry in turn**, as a presentation, for every
arrow. -/
theorem norm_structural (hf : IsArrow Θ f) :
    (norm hMGU Θ f).PresentationEquivalent (structList Θ f) :=
  normList_structural hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ)) (isArrow_append_nil hf)

/-- **The kernel of `N`, up to `PlainSiteEquivalent`, is that of the structural form**: `N f` and
`N g` are `PlainSiteEquivalent` exactly when the structural forms of `f` and `g` are. -/
theorem norm_same_iff_structural (hf : IsArrow Θ f) (hg : IsArrow Θ g) :
    PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ g) ↔
      PlainSiteEquivalent (structList Θ f) (structList Θ g) := by
  have ef := PlainSiteEquivalent.of_equivalent (norm_structural hMGU hf)
  have eg := PlainSiteEquivalent.of_equivalent (norm_structural hMGU hg)
  exact ⟨fun h => ef.symm.trans (h.trans eg), fun h => ef.trans (h.trans eg.symm)⟩

end Normalise

/-! ## The stars of `N`: those of the arrow, and one per missing leaf -/

section Count


/-- **The leaves of `B` at `w` that `f` misses.** -/
abbrev MissingLeaf (B : Formula) (w : SequentVertex) (f : RawConstellation signature) : Type :=
  {q : Nat // q < B.leafRoutes.length ∧ ¬ Covered B w f q}

theorem isSome_wiring {A : Formula} {w w' : SequentVertex} {q : Nat} :
    ((wiring A w w') q).isSome ↔ q < A.leafRoutes.length := by
  show ((ofPairs (cutWirePairs A w w')) q).isSome ↔ _
  rw [← cutWirePairs_eq_map]
  unfold ofPairs
  rw [RawConstellation.ofList_isSome_iff, List.length_map, List.length_map]

theorem isSome_structAt_even {B : Formula} {w : SequentVertex} {f : RawConstellation signature}
    (i : Nat) : ((structAt B w f) (2 * i)).isSome = (f i).isSome := by
  unfold structAt freezeBy
  rw [isSome_mapRays, RawConstellation.disjointUnion_even]

theorem isSome_structAt_odd {B : Formula} {w : SequentVertex} {f : RawConstellation signature}
    (q : Nat) : ((structAt B w f) (2 * q + 1)).isSome ↔
      q < B.leafRoutes.length ∧ ¬ Covered B w f q := by
  unfold structAt freezeBy
  rw [isSome_mapRays, RawConstellation.disjointUnion_odd, keepStars_isSome]
  constructor
  · rintro ⟨s, hs, hK⟩
    exact ⟨isSome_wiring.mp (by rw [hs]; rfl), hK⟩
  · rintro ⟨hq, hK⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (isSome_wiring (w := w) (w' := w) |>.mpr hq)
    exact ⟨s, hs, hK⟩

/-- **The stars of the structural form at an entry** correspond to those of `f` and one per missing
leaf, as occurrences. -/
noncomputable def occurrence_structAt (B : Formula) (w : SequentVertex)
    (f : RawConstellation signature) :
    IndexBijection (structAt B w f).Occurrence (f.Occurrence ⊕ MissingLeaf B w f) := by
  refine IndexBijection.ofBijective (fun o => if h : o.val % 2 = 0 then
      .inl ⟨o.val / 2, by
        have := o.property
        rwa [show o.val = 2 * (o.val / 2) by omega, isSome_structAt_even] at this⟩
    else .inr ⟨o.val / 2, (isSome_structAt_odd (o.val / 2)).mp (by
        have := o.property
        rwa [show o.val = 2 * (o.val / 2) + 1 by omega] at this)⟩) ?_ ?_
  · intro o o' e
    dsimp only at e
    apply Subtype.ext
    by_cases h : o.val % 2 = 0 <;> by_cases h' : o'.val % 2 = 0
    · rw [dite_eq_left h, dite_eq_left h'] at e
      have := congrArg Subtype.val (Sum.inl.inj e)
      simp only at this
      omega
    · rw [dite_eq_left h, dite_eq_right h'] at e
      cases e
    · rw [dite_eq_right h, dite_eq_left h'] at e
      cases e
    · rw [dite_eq_right h, dite_eq_right h'] at e
      have := congrArg Subtype.val (Sum.inr.inj e)
      simp only at this
      omega
  · rintro (i | q)
    · refine ⟨⟨2 * i.val, by rw [isSome_structAt_even]; exact i.property⟩, ?_⟩
      dsimp only
      rw [dite_eq_left (show 2 * i.val % 2 = 0 by omega)]
      exact congrArg Sum.inl (Subtype.ext (by simp only; omega))
    · refine ⟨⟨2 * q.val + 1, (isSome_structAt_odd q.val).mpr q.property⟩, ?_⟩
      dsimp only
      rw [dite_eq_right (show ¬ (2 * q.val + 1) % 2 = 0 by omega)]
      exact congrArg Sum.inr (Subtype.ext (by simp only; omega))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C : Formula} {w : SequentVertex} {Γ : Placement} {f : RawConstellation signature}

/-- **The stars of `N` at an entry** correspond to those of the arrow and one per missing leaf
there, as occurrences. -/
theorem occurrence_normAt (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    Nonempty (IndexBijection (normAt hMGU n C w f).Occurrence
      (f.Occurrence ⊕ MissingLeaf C w f)) := by
  obtain ⟨e⟩ := normAt_structural hMGU hn hf
  exact ⟨e.occurrence.trans (occurrence_structAt C w f)⟩

/-- **The structural form at an entry keeps the active rays off the entry's leaves.** -/
theorem hasSiteRay_structAt {L : StableSite → Prop} {B : Formula} {w : SequentVertex}
    {f : RawConstellation signature} (hf : Located L f) {s : Bool} {ℓ : StableSite}
    (hℓ : ¬ formulaSites B w ℓ) : HasSiteRay (structAt B w f) s ℓ ↔ HasSiteRay f s ℓ := by
  constructor
  · rintro ⟨k, p, t, hx⟩
    have hx' : ((f.disjointUnion (keepStars (fun q _ => ¬ Covered B w f q)
        (wiring B w w))).rayRef k p).map (freezeSel (wrongColours B w)) =
          some (siteRay s ℓ t) := by
      rw [← RawConstellation.rayRef_mapRays]
      exact hx
    obtain ⟨y, hy, hye⟩ := Option.map_eq_some_iff.mp hx'
    by_cases hsel : HasSelectedColour (wrongColours B w) y
    · rw [freezeSel_of_sel hsel] at hye
      exact absurd (hye ▸ PlainTerm.underlying_is_plain y) siteRay_not_plain
    · rw [freezeSel_of_not hsel] at hye
      subst hye
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · rw [rayRef_disjointUnion_of_even e] at hy
        exact ⟨_, _, t, hy⟩
      · exfalso
        rw [rayRef_disjointUnion_of_odd e] at hy
        obtain ⟨k', p', hw⟩ := raysAmong_keepStars _ _ _ _ _ hy
        obtain ⟨π, hπ, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_wiring.mp hw
        all_goals
          exact hℓ ((siteRay_inj he).2.1 ▸ formulaSites_of_route B w (List.mem_of_getElem? hπ))
  · rintro ⟨k, p, t, hx⟩
    have ht : PlainTerm t := by
      rcases hf _ _ _ hx with ⟨b, ℓ', t', -, ht', e⟩ | hp
      · rw [(siteRay_inj e).2.2]
        exact ht'
      · exact absurd hp siteRay_not_plain
    have hns : ¬ HasSelectedColour (wrongColours B w) (siteRay s ℓ t) := fun h => by
      obtain ⟨π, hπ, -, rfl⟩ := (hasSelectedColour_wrongColours ht).mp h
      exact hℓ (formulaSites_of_route B w hπ)
    refine ⟨2 * k, p, t, ?_⟩
    show ((f.disjointUnion (keepStars (fun q _ => ¬ Covered B w f q) (wiring B w w))).mapRays
      (freezeSel (wrongColours B w))).rayRef (2 * k) p = _
    rw [RawConstellation.rayRef_mapRays, rayRef_disjointUnion_even, hx]
    show some (freezeSel _ _) = _
    rw [freezeSel_of_not hns]

/-- **So it keeps the coverage of the other entries.** -/
theorem covered_structAt {L : StableSite → Prop} {B B' : Formula} {w w' : SequentVertex}
    {f : RawConstellation signature} (hf : Located L f)
    (hap : MLL.Apart (formulaSites B w) (formulaSites B' w')) (q : Nat) :
    Covered B' w' (structAt B w f) q ↔ Covered B' w' f q :=
  exists_congr fun _ => and_congr_right fun hπ => hasSiteRay_structAt hf fun h =>
    hap _ h (formulaSites_of_route B' w' (List.mem_of_getElem? hπ))

/-- **The missing leaves of a list of entries**, entry by entry. -/
def MissingList : Placement → RawConstellation signature → Type
  | [], _ => Empty
  | c :: cs, f => MissingLeaf c.1 c.2 f ⊕ MissingList cs f

/-- **The structural form at an entry keeps the missing leaves of the others.** -/
noncomputable def missingList_structAt {L : StableSite → Prop} {B : Formula} {w : SequentVertex} :
    ∀ (cs : Placement) {f : RawConstellation signature}, Located L f →
      (∀ c ∈ cs, MLL.Apart (formulaSites B w) (formulaSites c.1 c.2)) →
        IndexBijection (MissingList cs (structAt B w f)) (MissingList cs f)
  | [], _, _, _ => IndexBijection.identity _
  | c :: cs, _, hf, hap =>
      IndexBijection.sumMap (IndexBijection.subtypeCongr fun q => and_congr_right fun _ =>
          not_congr (covered_structAt hf (hap c List.mem_cons_self) q))
        (missingList_structAt cs hf fun c' hc' => hap c' (List.mem_cons_of_mem _ hc'))

/-- **The stars of the structural form at a list of entries** correspond to those of `f` and one
per missing leaf of each entry, as occurrences. -/
noncomputable def occurrence_structList : ∀ (cs : Placement) {Γ : Placement}
    {f : RawConstellation signature}, PlacedApart (cs ++ Γ) → Located (placedSites (cs ++ Γ)) f →
      IndexBijection (structList cs f).Occurrence (f.Occurrence ⊕ MissingList cs f)
  | [], _, _, _, _ => IndexBijection.sumEmpty _
  | (C, w) :: cs, Γ, f, hap, hf =>
      have p : (cs ++ (C, w) :: Γ).Perm ((C, w) :: (cs ++ Γ)) := List.perm_middle
      have hS : Located (placedSites (cs ++ (C, w) :: Γ)) (structAt C w f) :=
        (located_structAt hf).mono fun _ ⟨c, hc, hℓ⟩ => ⟨c, p.mem_iff.mpr hc, hℓ⟩
      have hapS : ∀ c ∈ cs, MLL.Apart (formulaSites C w) (formulaSites c.1 c.2) :=
        fun c hc ℓ h h' => hap.head c (List.mem_append_left _ hc) ℓ (formulaSites_below _ _ h)
          (formulaSites_below _ _ h')
      ((occurrence_structList cs (PlacedApart.perm p hap) hS).trans
        (IndexBijection.sumMap (occurrence_structAt C w f) (missingList_structAt cs hf hapS))).trans
        (IndexBijection.sumAssoc _ _ _)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The stars of `N f`** correspond to those of `f` and one per missing leaf of each entry: a
bijection of occurrence types, in which a star of `f` corresponds to its frozen and relocated form.
No finite count is stated. -/
theorem occurrence_norm {Θ : Placement} {f : RawConstellation signature} (hf : IsArrow Θ f) :
    Nonempty (IndexBijection (norm hMGU Θ f).Occurrence (f.Occurrence ⊕ MissingList Θ f)) := by
  obtain ⟨e⟩ := norm_structural hMGU hf
  have hap : PlacedApart (Θ ++ []) := by rw [List.append_nil]; exact hf.apart
  have hloc : Located (placedSites (Θ ++ [])) f := by rw [List.append_nil]; exact hf.mem.1.2
  exact ⟨e.occurrence.trans (occurrence_structList Θ hap hloc)⟩

end Count

end TranscendentalSyntax.MLL.LocalisedStellar
