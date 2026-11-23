import TranscendentalSyntax.ProofStructureAddressColour
import TranscendentalSyntax.SequentTestCorrespondence

/-!
# Locations stable across proof-structures

Gate (a) of #58's C3 programme, set by #293's review: a location that does not depend on how a
structure's vertices are numbered, with colour allocation kept apart from it. #293 colours a
cut-free structure's test and vehicle per vertex (`addressColour v`, `positionColour w`), so two
structures both use vertex `0`, and relabelling the vertices changes the colours. ES2022 Def 6.1
indexes a basis by a formula, an index and an address `t ∈ Addr_X(S)` (Def 4.9's paths), and
Def 5.4 names a sequent's vertices without any proof-structure. This module is a reconstruction
(#58's evidence label 6) from Defs 4.9, 5.4 and 6.1: neither source colours a test per site.

- **The semantic location** (`StableSite`): an address or a position, named by a sequent address
  `(i, π)` (`SequentVertex`): the index `i` of a conclusion and the route `π` from it, as Def 4.9's
  path addresses and Def 5.4's vertices are. A structure's sites come from #216's names
  (`ProofStructure.name?`): an atom with the address `(c, π)` has the address site `(idx c, π)`,
  which is its name (`ProofStructure.addressSiteOf`); a position `w` has the position site of its
  name (`ProofStructure.positionSite`). `ProofStructure.UsesSite` collects them.
- **The colour allocation** (`StableSite.colour`): the cut colour `7 + 4k` of the key `2m + 1` for
  an address and `2m` for a position, `m` the sequent address's code. It is injective
  (`StableSite.colour_injective`) and never `c` or `t` (`StableSite.colour_ne_c`,
  `StableSite.colour_ne_t`). The signature has no spare colours (`colourable_iff`), so these share
  `ProofStructurePerCut`'s pool, as #293's do: the stable colouring is for cut-free structures,
  which have no cut stars, and must not be combined with the per-cut colouring.
- **One system of locations** (`stableLocations`): the pattern of `ℓ` is `ℓ(X)`, its colour over
  the variable. It depends on no structure. It is colour-separated
  (`stableLocations_colourSeparated`); the ray `±ℓ(X)` (`stableRay`) is at `ℓ` (`stableRay_at`),
  and two such rays are linked exactly when at one site with opposite signs
  (`dual_stableRay_iff`); for the site colours, two unary coloured rays of one sign with plain
  arguments are never linked (`not_dual_colouredBy_same_sign`). The site is carried by the colour,
  the argument being the variable alone; Def 4.9 carries the address in the argument `p_c(π·X)`
  under the one colour `t`.
- **The stable test and vehicle** (`ProofStructure.stableTest?`, `ProofStructure.stableVehicle?`):
  the stars of `test?` and `testVehicle?`, in the same order, with `±t.p_c(π·X)`
  becoming `±ℓ(X)` at the atom's address site, `±c.p_w(g·X)` becoming `±ℓ_w(X)` at `w`'s site, and
  the root `p_w(X)` becoming the sequent's root `q_{name w}(X)` (Def 5.4)
  (`ProofStructure.RayStable`). They exist when the originals do
  (`ProofStructure.stableTest?_of_test?`, `ProofStructure.stableVehicle?_of_testVehicle?`).
- **The same links and solutions** (`ProofStructure.RayStable.dual_iff`,
  `ProofStructure.RayStable.solutions`), for `{±c} ∪ {±t}` on the originals and the site colours
  (`selectStable`) on the stable rays, when every live position has a name
  (`ProofStructure.Named`, which well-typedness gives, `ProofStructure.named_of_wellTyped`). Two
  linked `t`-rays are one atom's (`address?_comparable`); one address site is one atom, since
  names are injective (`ProofStructure.eq_of_addressSiteOf`). Linked rays are one term twice, so
  their equations, and the stable ones, say only that the two copies of `X` agree
  (`ScopedEquation.satisfied_fromTerm_self_iff`, `sameLinkSolutions_stableRay`).
- **A recolouring up to the renaming of roots** (`ProofStructure.stable_recolouringUpTo`, #215's
  `RawConstellation.RecolouringUpTo` with #216's `testRenaming`): every address and `c`-ray is
  linked (`test_vehicle_uniquePartners`), and the roots, which are not, are renamed at their heads.
  So the entries of the stable union are the original's renamed by `μ`
  (`ProofStructure.stable_entries`); `⊥^fin` and `⊥^1` on sets of entries are kept
  (`ProofStructure.orthogonalFin_stable_iff`, `ProofStructure.orthogonalOne_stable_iff`); classes
  correspond (`ProofStructure.finiteClasses_stable_iff`, `ProofStructure.singleClass_stable_iff`).
  It is not #205's recolouring, since the roots change: Def 5.4's roots are `q_{(i, ε)}(X)`, and a
  root keyed by a vertex would not be stable. Equivalence of presentations and `⊥^R` are not
  transported here.
- **In #292's universes** (`ProofStructure.stable_linearPair`, `ProofStructure.stable_linearAt`):
  the stable pair is a colour-separated linear pair at the sites the structure uses, and its union
  lies in `𝒰_L` when the switching graph is a forest; so #292's invariance applies
  (`ProofStructure.stable_entries_testFirst`).
- **Invariance under relabelling** (`ProofStructure.stableTest?_relabel`,
  `ProofStructure.stableVehicle?_relabel`): for an injective `τ`, the structure with its positions
  relabelled (`ProofStructure.relabel`) has the same stable test and vehicle, equal as
  constellations. Parents, climbs, addresses and conclusions are relabelled
  (`ProofStructure.parent?_relabel`, `ProofStructure.climb_relabel`,
  `ProofStructure.address?_relabel`, `ProofStructure.conclusions_relabel`), so names are kept
  (`ProofStructure.name?_relabel`).
- **Sites below the conclusions** (`ProofStructure.UsesSite.index_lt`): a site a structure uses
  has an index below its number of conclusions, so another structure shifted past them uses fresh
  sites (`StableRelocation`); this is freshness of sites, not the assembly of a sequent context.

Readings: sets of entries under `hMGU`, and counting classes. Scope: the library's ray-injective
execution, for well-formed cut-free proof-structures whose live positions have names and whose
test and vehicle are constructed. The library's diagrams are ray-injective, which ES2022 Def 2.16
does not ask for, so none of this is an instance of a printed result. Not treated: freezing,
closure of execution in the universe, sites under cut steps, a basis satisfying Def 6.1, and
Thm 6.7. `StableLocationsExamples` (`Calibration`) checks these on `⊢ X⊥ ⅋ X` and a relabelled
copy.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Equations between one-variable terms -/

/-- **A term whose one variable is `0`, placed at two vertices, is unified exactly when the two
copies of `0` are**: whatever the term around it, the equation between its two copies says only
that. -/
theorem ScopedEquation.satisfied_fromTerm_self_iff {ι : Type} {θ : ι → Nat → ScopedTerm σ ι}
    {v w : ι} : ∀ {t : Term σ}, (∀ x, t.HasVar x → x = 0) → t.HasVar 0 →
      (ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v t, ScopedTerm.fromTerm w t⟩ ↔
        θ v 0 = θ w 0)
  | .var x, _, h0 => by
      obtain rfl : x = 0 := h0
      exact Iff.rfl
  | .app hd args, honly, ⟨i, hi⟩ => by
      change ScopedEquation.Satisfied θ ⟨ScopedTerm.app hd (fun k => ScopedTerm.fromTerm v (args k)),
        ScopedTerm.app hd (fun k => ScopedTerm.fromTerm w (args k))⟩ ↔ _
      rw [ScopedEquation.satisfied_app_iff]
      have ih : ∀ k, (args k).HasVar 0 →
          (ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (args k), ScopedTerm.fromTerm w (args k)⟩ ↔
            θ v 0 = θ w 0) := fun k hk =>
        ScopedEquation.satisfied_fromTerm_self_iff (fun x hx => honly x ⟨k, hx⟩) hk
      constructor
      · intro H
        exact (ih i hi).mp (H i)
      · intro H k
        by_cases hk : (args k).HasVar 0
        · exact (ih k hk).mpr H
        · have hno : ∀ x, ¬ (args k).HasVar x := fun x hx => by
            obtain rfl := honly x ⟨k, hx⟩
            exact hk hx
          show ScopedTerm.subst θ (ScopedTerm.fromTerm v (args k)) =
            ScopedTerm.subst θ (ScopedTerm.fromTerm w (args k))
          rw [ScopedTerm.fromTerm_eq_of_noVar v w hno]

/-- **Two pairs of one-variable terms have the same link solutions**: when each pair is a term and
itself, and each term has the one variable `0`, both equations say only that the two copies of `0`
agree. -/
theorem SameLinkSolutions.of_self {r s r' s' : Term σ}
    (hrs : Term.underlying r = Term.underlying s) (hrs' : Term.underlying r' = Term.underlying s')
    (hr : ∀ x, (Term.underlying r).HasVar x → x = 0) (hr0 : (Term.underlying r).HasVar 0)
    (hr' : ∀ x, (Term.underlying r').HasVar x → x = 0) (hr'0 : (Term.underlying r').HasVar 0) :
    SameLinkSolutions r s r' s' := by
  intro V v w θ
  rw [← hrs, ← hrs', ScopedEquation.satisfied_fromTerm_self_iff hr hr0,
    ScopedEquation.satisfied_fromTerm_self_iff hr' hr'0]

/-! ## Constellations related ray by ray -/

section RaysRelated

variable (rel : Term σ → Term σ → Prop)

/-- Two stars **related ray by ray**: the same number of rays, related at each position. -/
def RawStar.RaysRelated (s s' : RawStar σ) : Prop :=
  ∃ (m : Nat) (f f' : Fin m → Term σ), s = ⟨m, f⟩ ∧ s' = ⟨m, f'⟩ ∧ ∀ k, rel (f k) (f' k)

/-- Two lists of stars related star by star. -/
def RaysRelatedList (L L' : List (RawStar σ)) : Prop :=
  ∀ i : Nat, (L[i]? = none ∧ L'[i]? = none) ∨
    ∃ s s', L[i]? = some s ∧ L'[i]? = some s' ∧ RawStar.RaysRelated rel s s'

/-- Two constellations related star by star: absent at the same indices, and related stars where
present. -/
def RawConstellation.RaysRelated (R R' : RawConstellation σ) : Prop :=
  ∀ i : Nat, (R i = none ∧ R' i = none) ∨
    ∃ s s', R i = some s ∧ R' i = some s' ∧ RawStar.RaysRelated rel s s'

variable {rel}

namespace RaysRelatedList

theorem nil : RaysRelatedList rel [] [] := fun _ => Or.inl ⟨rfl, rfl⟩

theorem cons {s s' : RawStar σ} {L L' : List (RawStar σ)} (hs : RawStar.RaysRelated rel s s')
    (h : RaysRelatedList rel L L') : RaysRelatedList rel (s :: L) (s' :: L') := by
  intro i
  cases i with
  | zero => exact Or.inr ⟨s, s', rfl, rfl, hs⟩
  | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact h i

theorem length_eq {L L' : List (RawStar σ)} (h : RaysRelatedList rel L L') :
    L.length = L'.length := by
  have h₁ : ¬ L.length < L'.length := by
    intro hlt
    rcases h L.length with ⟨-, h2⟩ | ⟨s, s', h1, -, -⟩
    · rw [List.getElem?_eq_none_iff] at h2
      omega
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_refl _)] at h1
      cases h1
  have h₂ : ¬ L'.length < L.length := by
    intro hlt
    rcases h L'.length with ⟨h1, -⟩ | ⟨s, s', -, h2, -⟩
    · rw [List.getElem?_eq_none_iff] at h1
      omega
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_refl _)] at h2
      cases h2
  omega

theorem append {L L' M M' : List (RawStar σ)} (h₁ : RaysRelatedList rel L L')
    (h₂ : RaysRelatedList rel M M') : RaysRelatedList rel (L ++ M) (L' ++ M') := by
  intro i
  have hl := h₁.length_eq
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi)]
    exact h₁ i
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← hl]
    exact h₂ _

theorem map {α : Type} {f g : α → RawStar σ} :
    ∀ A : List α, (∀ a ∈ A, RawStar.RaysRelated rel (f a) (g a)) →
      RaysRelatedList rel (A.map f) (A.map g)
  | [], _ => nil
  | a :: A, h =>
      cons (h a (List.mem_cons_self ..)) (map A fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem flatMap {α : Type} {f g : α → List (RawStar σ)} :
    ∀ A : List α, (∀ a ∈ A, RaysRelatedList rel (f a) (g a)) →
      RaysRelatedList rel (A.flatMap f) (A.flatMap g)
  | [], _ => nil
  | a :: A, h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h a (List.mem_cons_self ..)).append
        (flatMap A fun b hb => h b (List.mem_cons_of_mem _ hb))

end RaysRelatedList

namespace RawConstellation.RaysRelated

variable {R R' : RawConstellation σ}

theorem disjointUnion {Φ Φ' Ψ Ψ' : RawConstellation σ} (hΦ : RawConstellation.RaysRelated rel Φ Φ')
    (hΨ : RawConstellation.RaysRelated rel Ψ Ψ') :
    RawConstellation.RaysRelated rel (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  intro k
  unfold RawConstellation.disjointUnion
  by_cases hk : k % 2 = 0
  · simp only [hk, ite_true]
    exact hΦ (k / 2)
  · simp only [hk, ite_false]
    exact hΨ (k / 2)

/-- **The rays at the same position are related.** -/
theorem ray (h : RawConstellation.RaysRelated rel R R') {i : Nat} (r : IndexedRay R i)
    (r' : IndexedRay R' i) (hpos : r.index.val = r'.index.val) : rel r.value r'.value := by
  rcases h i with ⟨hR, -⟩ | ⟨s, s', hR, hR', m, f, f', rfl, rfl, hff⟩
  · exact absurd (hR.symm.trans r.found) (by simp)
  · obtain ⟨k, hk, hkv⟩ := IndexedRay.value_of_found r hR
    obtain ⟨k', hk', hkv'⟩ := IndexedRay.value_of_found r' hR'
    obtain rfl : k = k' := Fin.ext (by omega)
    rw [hk, hk']
    exact hff k

/-- **Every ray of the second is related to one of the first.** -/
theorem exists_left (h : RawConstellation.RaysRelated rel R R') {i : Nat} (r' : IndexedRay R' i) :
    ∃ t, rel t r'.value := by
  rcases h i with ⟨-, hR'⟩ | ⟨s, s', -, hR', m, f, f', rfl, rfl, hff⟩
  · exact absurd (hR'.symm.trans r'.found) (by simp)
  · obtain ⟨k, hk, -⟩ := IndexedRay.value_of_found r' hR'
    exact ⟨f k, hk ▸ hff k⟩

/-- **Every ray of the first is related to one of the second.** -/
theorem exists_right (h : RawConstellation.RaysRelated rel R R') {i : Nat} (r : IndexedRay R i) :
    ∃ t', rel r.value t' := by
  rcases h i with ⟨hR, -⟩ | ⟨s, s', hR, -, m, f, f', rfl, rfl, hff⟩
  · exact absurd (hR.symm.trans r.found) (by simp)
  · obtain ⟨k, hk, -⟩ := IndexedRay.value_of_found r hR
    exact ⟨f' k, hk ▸ hff k⟩

/-- **The same occurrences, with the same number of rays.** -/
theorem shape (h : RawConstellation.RaysRelated rel R R') :
    ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst := by
  intro i
  rcases h i with ⟨hR, hR'⟩ | ⟨s, s', hR, hR', m, f, f', rfl, rfl, -⟩
  · rw [hR, hR']
  · rw [hR, hR']
    rfl

/-- **The same support.** -/
theorem supportBelow_iff (h : RawConstellation.RaysRelated rel R R') {N : Nat} :
    R.SupportBelow N ↔ R'.SupportBelow N := by
  have hs : ∀ i, (R i).isSome = (R' i).isSome := fun i => by
    rcases h i with ⟨hR, hR'⟩ | ⟨s, s', hR, hR', -⟩ <;> simp [hR, hR']
  exact ⟨fun hN i hi => hN i (by rw [hs]; exact hi), fun hN i hi => hN i (by rw [← hs]; exact hi)⟩

/-- **Related ray by ray, with related rays linked alike and keeping their solutions, gives a
link-for-link correspondence** (#205). -/
theorem linkCorrespondence {S S' : Bool → Nat → Prop} (h : RawConstellation.RaysRelated rel R R')
    (hdual : ∀ {r r' s s' : Term σ}, rel r r' → rel s s' → (Dual S r s ↔ Dual S' r' s'))
    (hsol : ∀ {r r' s s' : Term σ}, rel r r' → rel s s' → Dual S r s →
      SameLinkSolutions r s r' s') :
    R.LinkCorrespondence R' S S' where
  shape := h.shape
  dual_iff r s r' s' hr hs := hdual (h.ray r r' hr) (h.ray s s' hs)
  solutions r s r' s' hr hs hd := hsol (h.ray r r' hr) (h.ray s s' hs) hd

end RawConstellation.RaysRelated

end RaysRelated

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Sites of a sequent and their colours -/

/-- **A stable site**: the address of an atom, or a position where `c`-rays meet, named by a
sequent address `(i, π)` (`SequentVertex`): the index `i` of a conclusion among the sequent's
formulas, and the route `π` from that conclusion down (Def 4.9's path, Def 5.4's vertex). No
vertex of a proof-structure occurs in it. -/
inductive StableSite where
  | address (w : SequentVertex)
  | position (w : SequentVertex)
  deriving DecidableEq

namespace StableSite

/-- The key of a site among the cut colours: `2m + 1` for the address `w`, `2m` for the position
`w`, where `m` is `w`'s code (`SequentVertex.code`). -/
def key : StableSite → Nat
  | .address w => 2 * w.code + 1
  | .position w => 2 * w.code

/-- **The colour of a site**: the cut colour of its key, `7 + 4·key`. -/
def colour (ℓ : StableSite) : Nat := cutColour ℓ.key

/-- The conclusion index of a site's sequent address. -/
def index : StableSite → Nat
  | .address w => w.1
  | .position w => w.1

theorem key_injective {ℓ ℓ' : StableSite} (h : ℓ.key = ℓ'.key) : ℓ = ℓ' := by
  cases ℓ with
  | address w =>
      cases ℓ' with
      | address w' =>
          have : w.code = w'.code := by simp only [key] at h; omega
          rw [SequentVertex.code_injective this]
      | position w' => simp only [key] at h; omega
  | position w =>
      cases ℓ' with
      | address w' => simp only [key] at h; omega
      | position w' =>
          have : w.code = w'.code := by simp only [key] at h; omega
          rw [SequentVertex.code_injective this]

/-- **The allocation is injective**: distinct sites have distinct colours. -/
theorem colour_injective {ℓ ℓ' : StableSite} (h : ℓ.colour = ℓ'.colour) : ℓ = ℓ' :=
  key_injective (by unfold colour cutColour at h; omega)

theorem colour_colourable (ℓ : StableSite) : signature.colourable ℓ.colour :=
  cutColour_colourable _

/-- **A site's colour is neither `c` nor `t`.** -/
theorem colour_ne_c (ℓ : StableSite) : ℓ.colour ≠ Colour.c.symbol := by
  show 7 + 4 * ℓ.key ≠ 0
  omega

theorem colour_ne_t (ℓ : StableSite) : ℓ.colour ≠ Colour.t.symbol := by
  show 7 + 4 * ℓ.key ≠ 4
  omega

end StableSite

/-- **The signature has no spare colours**: a colour is `c`, `t` or a cut colour. So the stable
colours come from `ProofStructurePerCut`'s pool, as #293's do. -/
theorem colourable_iff (f : Nat) :
    signature.colourable f ↔
      f = Colour.c.symbol ∨ f = Colour.t.symbol ∨ ∃ k, f = cutColour k := by
  constructor
  · rintro (rfl | rfl | ⟨h₁, h₂⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨(f - 7) / 4, by unfold cutColour; omega⟩)
  · rintro (rfl | rfl | ⟨k, rfl⟩)
    · exact Colour.colourable .c
    · exact Colour.colourable .t
    · exact cutColour_colourable k

/-- **The site colours**, with either polarity. -/
def selectStable : Bool → Nat → Prop := fun _ f => ∃ ℓ : StableSite, f = ℓ.colour

theorem selectStable_opClosed : OpClosed selectStable := fun _ _ h => h

/-- **The ray `±ℓ(X)` at the site `ℓ`**: the variable `X` under the site's colour. The site is
carried by the colour; its argument is the variable alone. -/
def stableRay (b : Bool) (ℓ : StableSite) : Term signature :=
  colouredBy ℓ.colour ℓ.colour_colourable b X

/-- **The system of stable locations** (#290's `Locations`): one location for each site, with the
pattern `ℓ(X)`. Each pattern has the one variable `X`, and distinct sites' patterns have distinct
heads, so no common instance. It depends on no proof-structure. -/
def stableLocations : Locations signature StableSite where
  pattern ℓ := .app (.plain ℓ.colour) (fun _ => X)
  pattern_hasVar_eq ℓ x y hx hy := by
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact (show 0 = x from hx).symm.trans (show 0 = y from hy)
  pattern_apart hne θ θ' h := hne (StableSite.colour_injective (congrArg headSymbol h))

/-- **The ray at a site is at its location.** -/
theorem stableRay_at (b : Bool) (ℓ : StableSite) : stableLocations.At ℓ (stableRay b ℓ) :=
  ⟨VariablePermutation.identity, by
    show Term.app (.plain ℓ.colour) (fun _ => X) = Term.rename id (Term.app (.plain ℓ.colour) _)
    rw [Term.rename_id]⟩

/-- **A ray at a location with a colour name has the location's colour.** -/
theorem colour_of_stableAt {ℓ : StableSite} {r : Term signature} {f : Nat}
    (hr : stableLocations.At ℓ r) (hf : r.colourName = some f) : f = ℓ.colour := by
  obtain ⟨π, hπ⟩ := hr
  match r, hf, hπ with
  | .app (.colour _ g _) _, hf, hπ =>
      obtain rfl : g = f := Option.some.inj hf
      exact congrArg headSymbol hπ

/-- **The stable locations are colour-separated** (#292's `Locations.ColourSeparated`). -/
theorem stableLocations_colourSeparated : stableLocations.ColourSeparated := fun hr hr' hf hf' =>
  StableSite.colour_injective ((colour_of_stableAt hr hf).symm.trans (colour_of_stableAt hr' hf'))

/-- **Two rays at sites are dual exactly when they are at one site with opposite signs**, both
selected. -/
theorem dual_stableRay_iff {A : Bool → Nat → Prop} {b b' : Bool} {ℓ ℓ' : StableSite} :
    Dual A (stableRay b ℓ) (stableRay b' ℓ') ↔
      A b ℓ.colour ∧ A b' ℓ'.colour ∧ b = !b' ∧ ℓ = ℓ' := by
  unfold stableRay
  rw [dual_colouredBy_iff plainTerm_X plainTerm_X]
  constructor
  · rintro ⟨h₁, h₂, hb, hc, -⟩
    exact ⟨h₁, h₂, hb, StableSite.colour_injective hc⟩
  · rintro ⟨h₁, h₂, hb, rfl⟩
    exact ⟨h₁, h₂, hb, rfl, fun _ => X, rfl⟩

/-- **Two unary coloured rays of one sign, with plain arguments, are never dual** for the site
colours: a link joins opposite signs. -/
theorem not_dual_colouredBy_same_sign {f g : Nat} {hf : signature.colourable f}
    {hg : signature.colourable g} {b : Bool} {u u' : Term signature} (hu : PlainTerm u)
    (hu' : PlainTerm u') :
    ¬ Dual selectStable (colouredBy f hf b u) (colouredBy g hg b u') := by
  rw [dual_colouredBy_iff hu hu']
  rintro ⟨-, -, h, -⟩
  cases b <;> simp at h

/-- **A one-variable plain term unifies with a renamed copy of itself.** -/
theorem unify_self {u : Term signature} (hu : PlainTerm u) (honly : OnlyX u) :
    ∃ θ : Nat → Term signature, Term.subst θ (Term.rename (fun x => 2 * x) u) =
      Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) u)) := by
  refine ⟨fun _ => X, ?_⟩
  have key : ∀ {t : Term signature}, PlainTerm t → OnlyX t → ∀ g : Nat → Nat,
      Term.subst (fun _ => X) (Term.opposite (Term.rename g t)) = t := by
    intro t ht
    induction ht with
    | var x =>
        intro hx g
        obtain rfl : x = 0 := (hx x rfl)
        rfl
    | app f args _ ih =>
        intro hx g
        show Term.app (.plain f) _ = Term.app (.plain f) args
        exact congrArg _ (funext fun i => ih i (fun x hx' => hx x ⟨i, hx'⟩) g)
  have hl := key hu honly (fun x => 2 * x)
  have hr := key hu honly (fun x => 2 * x + 1)
  rw [PlainTerm.opposite_eq] at hl
  · rw [hl, hr]
  · exact PlainTerm.rename _ hu

theorem starRaysRelated_unary {rel : Term signature → Term signature → Prop} {t t' : Term signature}
    (ht : rel t t') : RawStar.RaysRelated rel (unaryStar t) (unaryStar t') :=
  ⟨1, _, _, rfl, rfl, fun _ => ht⟩

theorem starRaysRelated_binary {rel : Term signature → Term signature → Prop}
    {t t' u u' : Term signature} (ht : rel t t') (hu : rel u u') :
    RawStar.RaysRelated rel (binaryStar t u) (binaryStar t' u') := by
  refine ⟨2, _, _, rfl, rfl, fun k => ?_⟩
  show rel (if k.val = 0 then t else u) (if k.val = 0 then t' else u')
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    exact ht
  · simp only [hk, ite_false]
    exact hu

theorem starRaysRelated_ternary {rel : Term signature → Term signature → Prop}
    {t t' u u' w w' : Term signature} (ht : rel t t') (hu : rel u u') (hw : rel w w') :
    RawStar.RaysRelated rel (ternaryStar t u w) (ternaryStar t' u' w') := by
  refine ⟨3, _, _, rfl, rfl, fun k => ?_⟩
  show rel (if k.val = 0 then t else if k.val = 1 then u else w)
    (if k.val = 0 then t' else if k.val = 1 then u' else w')
  by_cases h0 : k.val = 0
  · simp only [h0, ite_true]
    exact ht
  · simp only [h0, ite_false]
    by_cases h1 : k.val = 1
    · simp only [h1, ite_true]
      exact hu
    · simp only [h1, ite_false]
      exact hw

/-- **The colour-erased form of a coloured one-variable term has the one variable `X`.** -/
theorem hasVar_underlying_colouredBy {f : Nat} {hf : signature.colourable f} {b : Bool}
    {u : Term signature} (hu : PlainTerm u) (honly : OnlyX u) (h0 : u.HasVar 0) :
    (∀ x, (Term.underlying (colouredBy f hf b u)).HasVar x → x = 0) ∧
      (Term.underlying (colouredBy f hf b u)).HasVar 0 := by
  have e : Term.underlying (colouredBy f hf b u) = .app (.plain f) (fun _ => u) := by
    show Term.app (.plain f) (fun _ => Term.underlying u) = _
    rw [PlainTerm.underlying_eq hu]
  rw [e]
  refine ⟨fun x ⟨_, hx⟩ => honly x hx, ⟨⟨0, ?_⟩, h0⟩⟩
  show 0 < signature.arity f
  rw [arity_of_colourable hf]
  exact Nat.one_pos

/-- **A plain symbol of positive arity, applied to one argument in every place, determines it**:
the colour-erased form of a unary coloured ray determines the ray's argument. -/
theorem app_plain_const_inj {c : Nat} {a b : Term signature} (hc : 0 < signature.arity c)
    (h : (Term.app (.plain c) (fun _ => a) : Term signature) = .app (.plain c) (fun _ => b)) :
    a = b := by
  injection h with _ h2
  exact congrFun h2 ⟨0, hc⟩

theorem hasVar_gX : gX.HasVar 0 := ⟨⟨1, by decide⟩, rfl⟩

theorem hasVar_located (v : Fin n) {t : Term signature} (ht : t.HasVar 0) :
    (located v t).HasVar 0 :=
  ⟨⟨0, by rw [show Head.arity (Head.plain (σ := signature) (6 + 2 * v.val)) = 1 from
    arity_located v]; exact Nat.one_pos⟩, ht⟩

/-- **Two rays at one site, and two rays of one coloured one-variable term, keep the same link
solutions**: both equations say only that the two copies of `X` agree. -/
theorem sameLinkSolutions_stableRay {f : Nat} {hf : signature.colourable f} {b b' c c' : Bool}
    {u : Term signature} (hu : PlainTerm u) (honly : OnlyX u) (h0 : u.HasVar 0) (ℓ : StableSite) :
    SameLinkSolutions (colouredBy f hf b u) (colouredBy f hf b' u) (stableRay c ℓ)
      (stableRay c' ℓ) :=
  have h := hasVar_underlying_colouredBy (hf := hf) (b := b) hu honly h0
  have h' := hasVar_underlying_colouredBy (hf := ℓ.colour_colourable) (b := c) plainTerm_X onlyX_X
    (rfl : X.HasVar 0)
  SameLinkSolutions.of_self rfl rfl h.1 h.2 h'.1 h'.2

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## The sites of a structure, and its stable test and vehicle -/

/-- **The address site of an atom** with the address `(c, π)`: the sequent address `(i, π)`, for
the index `i` of the conclusion `c` among the structure's conclusions. -/
def addressSiteOf (p : ProofStructure n) (c : Fin n) (π : List Branch) : StableSite :=
  .address (p.conclusions.idxOf c, π)

/-- **The position site of a position** `w`: its name (`ProofStructure.name?`, #216). -/
noncomputable def positionSite (p : ProofStructure n) (w : Fin n) : StableSite :=
  .position (p.nameOf w)

/-- **The sites a structure uses**: its atoms' address sites and its live positions' sites. -/
def UsesSite (p : ProofStructure n) (ℓ : StableSite) : Prop :=
  (∃ (v c : Fin n) (π : List Branch), p.address? v = some (c, π) ∧ ℓ = p.addressSiteOf c π) ∨
    ∃ w ∈ p.live, ℓ = p.positionSite w

/-- **The stable star of an atom** `v` with address `(c, π)`:
`[−ℓ_a(X), +ℓ_v(X)]`, for its address site `ℓ_a` and its position site `ℓ_v`. -/
noncomputable def stableAtomStar? (p : ProofStructure n) (v : Fin n) :
    Option (RawStar signature) := do
  let (c, π) ← p.address? v
  pure (binaryStar (stableRay false (p.addressSiteOf c π)) (stableRay true (p.positionSite v)))

/-- **The stable star of a tensor link.** -/
noncomputable def stableTensorStar (p : ProofStructure n) (l : BinaryLink n) : RawStar signature :=
  ternaryStar (stableRay false (p.positionSite l.left)) (stableRay false (p.positionSite l.right))
    (stableRay true (p.positionSite l.principal))

/-- **The stable stars of a par link**, switched as in `parTestStars`. -/
noncomputable def stableParStars (p : ProofStructure n) (l : BinaryLink n) (right : Bool) :
    List (RawStar signature) :=
  if right then
    [unaryStar (stableRay false (p.positionSite l.left)),
      binaryStar (stableRay false (p.positionSite l.right))
        (stableRay true (p.positionSite l.principal))]
  else
    [binaryStar (stableRay false (p.positionSite l.left))
        (stableRay true (p.positionSite l.principal)),
      unaryStar (stableRay false (p.positionSite l.right))]

/-- **The stable star of a conclusion** `v`: `[−ℓ_v(X), q_{name v}(X)]`, its root being the
sequent's (Def 5.4). -/
noncomputable def stableConclusionStar (p : ProofStructure n) (v : Fin n) : RawStar signature :=
  binaryStar (stableRay false (p.positionSite v)) (vertexTerm (p.nameOf v) X)

/-- **The stable test**, for a cut-free structure: the stars of `test?`, in the same order, each
ray at its site. -/
noncomputable def stableTest? (p : ProofStructure n) (choices : List Bool) :
    Option (RawConstellation signature) :=
  if choices.length = p.pars.length then
    (p.axiomEnds.mapM p.stableAtomStar?).map fun atoms =>
      RawConstellation.ofList (atoms ++ p.tensors.map p.stableTensorStar ++
        (p.pars.zip choices).flatMap (fun lc => p.stableParStars lc.1 lc.2) ++
        p.conclusions.map p.stableConclusionStar)
  else none

/-- **The stable star of an axiom**: `[+ℓ₁(X), +ℓ₂(X)]`, for its ends' address sites. -/
noncomputable def stableAxiomStar? (p : ProofStructure n) (e : Edge n) :
    Option (RawStar signature) := do
  let (c₁, π₁) ← p.address? e.1
  let (c₂, π₂) ← p.address? e.2
  pure (binaryStar (stableRay true (p.addressSiteOf c₁ π₁)) (stableRay true (p.addressSiteOf c₂ π₂)))

/-- **The stable vehicle.** -/
noncomputable def stableVehicle? (p : ProofStructure n) : Option (RawConstellation signature) :=
  (p.axioms.mapM p.stableAxiomStar?).map RawConstellation.ofList

/-! ## The original rays and their stable ones -/

/-- **A ray of the test or the vehicle and its stable ray**: an address ray of the atom `v` and
the ray at its address site, with its sign; a `c`-ray at a live position `w` and the ray at `w`'s
site; a live position's root `p_w(X)` and the sequent's root `q_{name w}(X)`. -/
inductive RayStable (p : ProofStructure n) : Term signature → Term signature → Prop
  | address (b : Bool) (v c : Fin n) (π : List Branch) (h : p.address? v = some (c, π)) :
      RayStable p (colouredWith .t b (located c (pathTerm π))) (stableRay b (p.addressSiteOf c π))
  | position (b : Bool) (w : Fin n) (hw : w ∈ p.live) :
      RayStable p (coloured b (located w gX)) (stableRay b (p.positionSite w))
  | root (w : Fin n) (hw : w ∈ p.live) : RayStable p (located w X) (vertexTerm (p.nameOf w) X)

/-- An atom's star and its stable star: both absent, or related. -/
theorem stableAtomStar?_related (hwf : p.WellFormed = true) (v : Fin n) :
    (p.atomTestStar? v = none ∧ p.stableAtomStar? v = none) ∨
      ∃ s s', p.atomTestStar? v = some s ∧ p.stableAtomStar? v = some s' ∧
        RawStar.RaysRelated p.RayStable s s' := by
  cases h : p.address? v with
  | none => exact Or.inl ⟨by simp [atomTestStar?, h], by simp [stableAtomStar?, h]⟩
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      exact Or.inr ⟨_, _, by simp [atomTestStar?, h]; rfl, by simp [stableAtomStar?, h],
        starRaysRelated_binary (.address false v c π h)
          (.position true v (live_of_address hwf h))⟩

/-- An axiom's star and its stable star: both absent, or related. -/
theorem stableAxiomStar?_related (p : ProofStructure n) (e : Edge n) :
    (p.axiomStarWith? .t e = none ∧ p.stableAxiomStar? e = none) ∨
      ∃ s s', p.axiomStarWith? .t e = some s ∧ p.stableAxiomStar? e = some s' ∧
        RawStar.RaysRelated p.RayStable s s' := by
  cases h₁ : p.address? e.1 with
  | none => exact Or.inl ⟨by simp [axiomStarWith?, h₁], by simp [stableAxiomStar?, h₁]⟩
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none =>
          exact Or.inl ⟨by simp [axiomStarWith?, h₁, h₂], by simp [stableAxiomStar?, h₁, h₂]⟩
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          exact Or.inr ⟨_, _, by simp [axiomStarWith?, h₁, h₂],
            by simp [stableAxiomStar?, h₁, h₂],
            starRaysRelated_binary (.address true e.1 c₁ π₁ h₁) (.address true e.2 c₂ π₂ h₂)⟩

theorem parTestStars_stable {l : BinaryLink n} (hl : l.principal ∈ p.live ∧ l.left ∈ p.live ∧
    l.right ∈ p.live) (right : Bool) :
    RaysRelatedList p.RayStable (parTestStars l right) (p.stableParStars l right) := by
  unfold parTestStars stableParStars
  cases right
  · exact .cons (starRaysRelated_binary (.position false _ hl.2.1) (.position true _ hl.1))
      (.cons (starRaysRelated_unary (.position false _ hl.2.2)) .nil)
  · exact .cons (starRaysRelated_unary (.position false _ hl.2.1))
      (.cons (starRaysRelated_binary (.position false _ hl.2.2) (.position true _ hl.1)) .nil)

/-- **The stable test exists when the test does**, for a well-formed cut-free structure, and the
two are related star by star. -/
theorem stableTest?_of_test? (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ Φ', p.stableTest? choices = some Φ' ∧ RawConstellation.RaysRelated p.RayStable Φ Φ' := by
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
  unfold test? at h
  unfold stableTest?
  split at h
  case isFalse => cases h
  case isTrue hlen =>
    rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)]
    rcases List.mapM_related (fun v => p.stableAtomStar?_related hwf v) p.axiomEnds with
      ⟨hL, -⟩ | ⟨M, N, hM, hN, hMN⟩
    · rw [show (p.axioms.flatMap fun e => [e.1, e.2]) = p.axiomEnds from rfl, hL] at h
      cases h
    · rw [show (p.axioms.flatMap fun e => [e.1, e.2]) = p.axiomEnds from rfl, hM] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨_, by rw [hN]; rfl, ?_⟩
      rw [hcut, List.map_nil, List.append_nil]
      exact RaysRelatedList.append (RaysRelatedList.append (RaysRelatedList.append hMN
        (RaysRelatedList.map _ fun l hl =>
          have hl' := hlinks l (List.mem_append_left _ hl)
          starRaysRelated_ternary (.position false _ hl'.2.1) (.position false _ hl'.2.2)
            (.position true _ hl'.1)))
        (RaysRelatedList.flatMap _ fun (lc : BinaryLink n × Bool) hlc =>
          parTestStars_stable (hlinks lc.1 (List.mem_append_right _ (List.of_mem_zip hlc).1))
            lc.2))
        (RaysRelatedList.map _ fun v hv =>
          have hv' := (List.mem_filter.mp hv).1
          starRaysRelated_binary (.position false v hv') (.root v hv'))

/-- **The stable vehicle exists when the vehicle does**, and the two are related star by star. -/
theorem stableVehicle?_of_testVehicle? {Ψ : RawConstellation signature}
    (h : p.testVehicle? = some Ψ) :
    ∃ Ψ', p.stableVehicle? = some Ψ' ∧ RawConstellation.RaysRelated p.RayStable Ψ Ψ' := by
  unfold testVehicle? vehicleWith? at h
  unfold stableVehicle?
  rcases List.mapM_related (fun e => p.stableAxiomStar?_related e) p.axioms with
    ⟨hL, -⟩ | ⟨M, N, hM, hN, hMN⟩
  · rw [hL] at h
    cases h
  · rw [hM] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨_, by rw [hN]; rfl, hMN⟩

/-- **The union of the test and the vehicle, and of the stable ones, are related star by
star**, for a well-formed cut-free structure. -/
theorem stable_union (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
    {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.stableTest? choices = some Φ')
    (hΨ' : p.stableVehicle? = some Ψ') :
    RawConstellation.RaysRelated p.RayStable Φ Φ' ∧ RawConstellation.RaysRelated p.RayStable Ψ Ψ' ∧
      RawConstellation.RaysRelated p.RayStable (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  obtain ⟨Φ₀, h₀, hΦ₀⟩ := stableTest?_of_test? hwf hcut hΦ
  obtain ⟨Ψ₀, h₁, hΨ₀⟩ := stableVehicle?_of_testVehicle? hΨ
  rw [hΦ'] at h₀
  rw [hΨ'] at h₁
  cases h₀
  cases h₁
  exact ⟨hΦ₀, hΨ₀, hΦ₀.disjointUnion hΨ₀⟩

/-! ## The same links -/

/-- **Every live position has a name**: what the stable colouring needs of a structure. A
well-typed structure has it (`ProofStructure.named_of_wellTyped`). -/
def Named (p : ProofStructure n) : Prop := ∀ v ∈ p.live, (p.name? v).isSome

theorem named_of_wellTyped (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) : p.Named := fun _ hv => name?_isSome hwf hty hv

/-- **Two atoms with one address site are one atom**, in a well-formed cut-free structure: the site
is the atom's name (`name?_of_address`), and names are injective (`name?_injective`). -/
theorem eq_of_addressSiteOf (hwf : p.WellFormed = true) (hcut : p.cuts = []) {v v' c c' : Fin n}
    {π π' : List Branch} (hv : p.address? v = some (c, π)) (hv' : p.address? v' = some (c', π'))
    (h : p.addressSiteOf c π = p.addressSiteOf c' π') : v = v' := by
  have hn := name?_of_address hv
  have hn' := name?_of_address hv'
  have he : (p.conclusions.idxOf c, π) = (p.conclusions.idxOf c', π') := StableSite.address.inj h
  rw [← he] at hn'
  exact name?_injective hwf hcut (live_of_address hwf hv) (live_of_address hwf hv') hn hn'

private theorem not_dual_root_left {A : Bool → Nat → Prop} {s : Term signature} (w : Fin n) :
    ¬ Dual A (located w X) s :=
  fun h => PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X) h.1

private theorem not_dual_root_right {A : Bool → Nat → Prop} {r : Term signature} (w : Fin n) :
    ¬ Dual A r (located w X) :=
  fun h => PlainTerm.not_hasSelectedColour (plainTerm_located w plainTerm_X) h.2.1

private theorem plainTerm_vertexTerm_X (w : SequentVertex) : PlainTerm (vertexTerm w X) :=
  .app _ _ fun _ => plainTerm_X

/-- **Rays are linked exactly when their stable rays are**, for `{±c} ∪ {±t}` on the originals
and the site colours on the stable rays, in a well-formed cut-free structure whose live positions
have names. Two linked `t`-rays are one atom's (`address?_comparable`), so at one address site;
conversely one address site is one atom (`eq_of_addressSiteOf`). Two linked `c`-rays are at one
position (`eq_of_located_unify`); conversely one position site is one position
(`eq_of_nameOf_eq`). -/
theorem RayStable.dual_iff (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
    {r r' s s' : Term signature} (hr : p.RayStable r r') (hs : p.RayStable s s') :
    Dual selectCT r s ↔ Dual selectStable r' s' := by
  cases hr with
  | root w hw =>
      exact ⟨fun h => absurd h (not_dual_root_left w),
        fun h => absurd h.1 (PlainTerm.not_hasSelectedColour (plainTerm_vertexTerm_X _))⟩
  | address b v c π hv =>
      cases hs with
      | root w hw =>
          exact ⟨fun h => absurd h (not_dual_root_right w),
            fun h => absurd h.2.1 (PlainTerm.not_hasSelectedColour (plainTerm_vertexTerm_X _))⟩
      | address b' v' c' π' hv' =>
          constructor
          · intro hd
            obtain ⟨hb, rfl, hcmp⟩ := dual_t_cases hd
            obtain ⟨rfl, rfl⟩ := address?_comparable hwf hv hv' hcmp
            exact dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by rw [hb, Bool.not_not], rfl⟩
          · intro hd
            obtain ⟨-, -, hb, hℓ⟩ := dual_stableRay_iff.mp hd
            obtain rfl := eq_of_addressSiteOf hwf hcut hv hv' hℓ
            obtain ⟨rfl, rfl⟩ : c = c' ∧ π = π' := by
              rw [hv] at hv'
              exact Prod.mk.inj (Option.some.inj hv')
            exact (dual_colouredBy_iff (plainTerm_located c (plainTerm_pathTerm π))
              (plainTerm_located c (plainTerm_pathTerm π))).mpr ⟨Or.inr rfl, Or.inr rfl, hb, rfl,
                unify_self (plainTerm_located c (plainTerm_pathTerm π))
                  (onlyX_located c (onlyX_pathTerm π))⟩
      | position b' w hw =>
          exact ⟨fun h => absurd (colouredWith_dual h).2 (by decide),
            fun h => absurd (dual_stableRay_iff.mp h).2.2.2 (by simp [addressSiteOf, positionSite])⟩
  | position b w hw =>
      cases hs with
      | root w' hw' =>
          exact ⟨fun h => absurd h (not_dual_root_right w'),
            fun h => absurd h.2.1 (PlainTerm.not_hasSelectedColour (plainTerm_vertexTerm_X _))⟩
      | address b' v' c' π' hv' =>
          exact ⟨fun h => absurd (colouredWith_dual h).2 (by decide),
            fun h => absurd (dual_stableRay_iff.mp h).2.2.2 (by simp [addressSiteOf, positionSite])⟩
      | position b' w' hw' =>
          constructor
          · intro hd
            obtain ⟨-, -, hb, -, θ, hθ⟩ := (dual_colouredBy_iff (plainTerm_located w plainTerm_gX)
              (plainTerm_located w' plainTerm_gX)).mp hd
            obtain rfl := eq_of_located_unify hθ
            exact dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, hb, rfl⟩
          · intro hd
            obtain ⟨-, -, hb, hℓ⟩ := dual_stableRay_iff.mp hd
            obtain rfl := eq_of_nameOf_eq hwf hcut hw hw' (hnamed w hw) (hnamed w' hw')
              (StableSite.position.inj hℓ)
            exact (dual_colouredBy_iff (plainTerm_located w plainTerm_gX)
              (plainTerm_located w plainTerm_gX)).mpr ⟨Or.inl rfl, Or.inl rfl, hb, rfl,
                unify_self (plainTerm_located w plainTerm_gX) (onlyX_located w onlyX_gX)⟩

/-- **Linked rays keep their solutions**: they are one term with opposite signs, and so are their
stable rays, and both equations say only that the two copies of `X` agree
(`sameLinkSolutions_stableRay`). -/
theorem RayStable.solutions (hwf : p.WellFormed = true) {r r' s s' : Term signature}
    (hr : p.RayStable r r') (hs : p.RayStable s s') (hd : Dual selectCT r s) :
    SameLinkSolutions r s r' s' := by
  cases hr with
  | root w hw => exact absurd hd (not_dual_root_left w)
  | address b v c π hv =>
      cases hs with
      | root w hw => exact absurd hd (not_dual_root_right w)
      | address b' v' c' π' hv' =>
          obtain ⟨-, rfl, hcmp⟩ := dual_t_cases hd
          obtain ⟨rfl, rfl⟩ := address?_comparable hwf hv hv' hcmp
          exact sameLinkSolutions_stableRay (hf := Colour.colourable .t)
            (plainTerm_located c (plainTerm_pathTerm π)) (onlyX_located c (onlyX_pathTerm π))
            (hasVar_located c (hasVar_pathTerm π)) _
      | position b' w hw => exact absurd (colouredWith_dual hd).2 (by decide)
  | position b w hw =>
      cases hs with
      | root w' hw' => exact absurd hd (not_dual_root_right w')
      | address b' v' c' π' hv' => exact absurd (colouredWith_dual hd).2 (by decide)
      | position b' w' hw' =>
          obtain ⟨-, -, -, -, θ, hθ⟩ := (dual_colouredBy_iff (plainTerm_located w plainTerm_gX)
            (plainTerm_located w' plainTerm_gX)).mp hd
          obtain rfl := eq_of_located_unify hθ
          exact sameLinkSolutions_stableRay (hf := Colour.colourable .c)
            (plainTerm_located w plainTerm_gX) (onlyX_located w onlyX_gX)
            (hasVar_located w hasVar_gX) _

/-- **A stable ray is objective.** -/
theorem RayStable.objective {r r' : Term signature} (h : p.RayStable r r') : ObjectiveRay r' := by
  cases h with
  | address b v c π _ =>
      exact Or.inr ⟨b, _, StableSite.colour_colourable _, fun _ => X, rfl, fun _ => plainTerm_X⟩
  | position b w _ =>
      exact Or.inr ⟨b, _, StableSite.colour_colourable _, fun _ => X, rfl, fun _ => plainTerm_X⟩
  | root w _ => exact Or.inl (plainTerm_vertexTerm_X _)

/-- **A stable ray with a site colour is at its site, which the structure uses.** -/
theorem RayStable.at {r r' : Term signature} (h : p.RayStable r r')
    (hsel : HasSelectedColour selectStable r') : ∃ ℓ, p.UsesSite ℓ ∧ stableLocations.At ℓ r' := by
  cases h with
  | address b v c π hv => exact ⟨_, .inl ⟨v, c, π, hv, rfl⟩, stableRay_at _ _⟩
  | position b w hw => exact ⟨_, .inr ⟨w, hw, rfl⟩, stableRay_at _ _⟩
  | root w _ => exact absurd hsel (PlainTerm.not_hasSelectedColour (plainTerm_vertexTerm_X _))

/-- A root, renamed by `μ` (#216's `testRenaming`), is the sequent's root. -/
theorem testRenaming_root (hwf : p.WellFormed = true) (hcut : p.cuts = []) {w : Fin n}
    (hw : w ∈ p.live) (hs : (p.name? w).isSome) :
    (testRenaming hwf hcut).term (located w X) = vertexTerm (p.nameOf w) X := by
  rw [located_eq_unaryApp, HeadRenaming.term_unaryApp, testRenaming_position hwf hcut hw hs]
  rfl

/-! ## The stable test and vehicle against the original ones -/

section Correspondence

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
  {choices : List Bool} {Φ Ψ Φ' Ψ' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
  (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.stableTest? choices = some Φ')
  (hΨ' : p.stableVehicle? = some Ψ')
include hwf hcut hnamed hΦ hΨ hΦ' hΨ'

/-- **The stable union corresponds to the original link for link** (#205), for `{±c} ∪ {±t}` on
the original and the site colours on the stable one. -/
theorem stable_linkCorrespondence :
    (Φ.disjointUnion Ψ).LinkCorrespondence (Φ'.disjointUnion Ψ') selectCT selectStable :=
  (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.linkCorrespondence
    (fun hr hs => hr.dual_iff hwf hcut hnamed hs) (fun hr hs hd => hr.solutions hwf hs hd)

/-- **The stable union is a recolouring of the original up to `μ`** (#215's
`RawConstellation.RecolouringUpTo`, with #216's `testRenaming`): the address and `c`-rays are
linked (`test_vehicle_uniquePartners`), and the only unlinked rays, the roots `p_w(X)`, become
the sequent's roots `q_{name w}(X)`, renamed at their heads. -/
theorem stable_recolouringUpTo :
    (Φ.disjointUnion Ψ).RecolouringUpTo (Φ'.disjointUnion Ψ') selectCT selectStable
      (testRenaming hwf hcut) where
  toLinkCorrespondence := stable_linkCorrespondence hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  unlinkable r r' hpos hnot := by
    have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.ray r r' hpos
    have hpartner : HasSelectedColour selectCT r.value → False := fun hsel =>
      let ⟨j, s, hd, _⟩ := test_vehicle_uniquePartners hwf hcut hΦ hΨ r hsel
      hnot j s hd
    generalize r.value = t at hrel hpartner
    generalize r'.value = t' at hrel
    cases hrel with
    | address b v c π _ => exact absurd (Or.inl (Or.inr rfl)) hpartner
    | position b w _ => exact absurd (Or.inl (Or.inl rfl)) hpartner
    | root w hw => exact (testRenaming_root hwf hcut hw (hnamed w hw)).symm
  unlinkable_app r _ := by
    obtain ⟨t', hrel⟩ := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.exists_right r
    revert hrel
    generalize r.value = t
    intro hrel
    cases hrel <;> exact ⟨_, _, rfl⟩

/-- **Finitely many classes, in one exactly when in the other**: classes correspond
(`RayInjectiveCorrectSaturatedDiagram.acrossBijection`). -/
theorem finiteClasses_stable_iff :
    (Φ.disjointUnion Ψ).FiniteClasses selectCT ↔ (Φ'.disjointUnion Ψ').FiniteClasses selectStable :=
  have h := stable_linkCorrespondence hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  ⟨h.finiteClasses, h.symm.finiteClasses⟩

/-- **One class, in one exactly when in the other.** -/
theorem singleClass_stable_iff :
    (Φ.disjointUnion Ψ).SingleClass selectCT ↔ (Φ'.disjointUnion Ψ').SingleClass selectStable :=
  have h := stable_linkCorrespondence hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  ⟨h.singleClass, h.symm.singleClass⟩

/-- **The stable test and vehicle are a colour-separated linear pair** (#292's
`Locations.LinearPair`) at the sites the structure uses, in the one system `stableLocations`. -/
theorem stable_linearPair :
    stableLocations.LinearPair selectStable p.UsesSite Φ' Ψ' where
  opClosed := selectStable_opClosed
  separated := stableLocations_colourSeparated
  objective_left r' :=
    let ⟨_, ht⟩ := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').1.exists_left r'
    ht.objective
  objective_right r' :=
    let ⟨_, ht⟩ := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.1.exists_left r'
    ht.objective
  support :=
    let ⟨N, hN⟩ := test_vehicle_supportBelow hΦ hΨ
    ⟨N, (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.supportBelow_iff.mp hN⟩
  linear := (stable_linkCorrespondence hwf hcut hnamed hΦ hΨ hΦ' hΨ').atMostOnePartner
    (RawConstellation.UniquePartners.atMostOnePartner (test_vehicle_uniquePartners hwf hcut hΦ hΨ))
  located r' hr' :=
    let ⟨_, ht⟩ := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.exists_left r'
    ht.at hr'

/-- **When the switching graph is a forest, the stable union lies in #292's `𝒰_L`**, for the
sites the structure uses. -/
theorem stable_linearAt (hforest : (p.switching choices).forest = true) :
    stableLocations.LinearAt selectStable p.UsesSite (Φ'.disjointUnion Ψ') :=
  have hpair := stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  ⟨⟨hpair.support, hpair.linear,
      (finiteClasses_stable_iff hwf hcut hnamed hΦ hΨ hΦ' hΨ').mp
        ((test_vehicle_forest_iff_finiteClasses_withCuts hwf hΦ hΨ).mp hforest)⟩,
    hpair.located⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entries of the stable union are those of the original, renamed by `μ`** at the roots
(#215's `rayInjectiveExecutionEntries_recolourUpTo`). -/
theorem stable_entries (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (Φ'.disjointUnion Ψ') selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT t ∧
        UnorderedAlphaStar.mapHeads (testRenaming hwf hcut) t = s :=
  rayInjectiveExecutionEntries_recolourUpTo hMGU
    (stable_recolouringUpTo hwf hcut hnamed hΦ hΨ hΦ' hΨ') s

/-- **`⊥^fin` on sets of entries is kept**: the renaming is injective, so it keeps finiteness. -/
theorem orthogonalFin_stable_iff :
    OrthogonalFin hMGU selectCT Φ Ψ ↔ OrthogonalFin hMGU selectStable Φ' Ψ' :=
  (finiteEntries_recolourUpTo_iff hMGU (stable_recolouringUpTo hwf hcut hnamed hΦ hΨ hΦ' hΨ')).symm

/-- **`⊥^1` on sets of entries is kept.** -/
theorem orthogonalOne_stable_iff :
    OrthogonalOne hMGU selectCT Φ Ψ ↔ OrthogonalOne hMGU selectStable Φ' Ψ' :=
  (singleEntry_recolourUpTo_iff hMGU (stable_recolouringUpTo hwf hcut hnamed hΦ hΨ hΦ' hΨ')).symm

/-- **#292's invariance on the stable pair**: executing the stable test first, then with the
stable vehicle, gives the entries of the stable union (`Locations.LinearPair.entries_eq`). -/
theorem stable_entries_testFirst :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ' selectStable).disjointUnion Ψ') selectStable =
      rayInjectiveExecutionEntries hMGU (Φ'.disjointUnion Ψ') selectStable :=
  (stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ').entries_eq hMGU

end Correspondence

/-! ## The sites a structure uses are below its number of conclusions -/

/-- **A name's index is that of a conclusion**: in a well-formed cut-free structure, a live
position lies above a conclusion, whose index is below the number of conclusions. -/
theorem name?_index_lt (hwf : p.WellFormed = true) (hcut : p.cuts = []) {v : Fin n}
    (hv : v ∈ p.live) {w : SequentVertex} (h : p.name? v = some w) :
    w.1 < p.conclusions.length := by
  unfold name? at h
  cases hc : p.climb n v [] with
  | none => rw [hc] at h; cases h
  | some cρ =>
      obtain ⟨c, ρ⟩ := cρ
      rw [hc] at h
      obtain rfl := (Option.some.inj h).symm
      obtain ⟨-, -, hroot, -⟩ := climb_descend hwf n v [] hc
      exact List.idxOf_lt_length_iff.mpr
        (mem_conclusions_of_root hcut (climb_live hwf n v [] hv hc) hroot)

/-- **Every site a structure uses has an index below its number of conclusions.** So another
structure shifted by that number uses other sites (`SiteRelocation.shift`). -/
theorem UsesSite.index_lt (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
    {ℓ : StableSite} (h : p.UsesSite ℓ) : ℓ.index < p.conclusions.length := by
  rcases h with ⟨v, c, π, hv, rfl⟩ | ⟨w, hw, rfl⟩
  · exact name?_index_lt hwf hcut (live_of_address hwf hv) (name?_of_address hv)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hnamed w hw)
    show (p.nameOf w).1 < _
    rw [nameOf_eq hx]
    exact name?_index_lt hwf hcut hw hx

end ProofStructure

/-! ## Invariance under relabelling the vertices -/

/-- A tensor or par link, its positions relabelled. -/
def BinaryLink.relabel (τ : Fin n → Fin n) (l : BinaryLink n) : BinaryLink n :=
  ⟨τ l.principal, τ l.left, τ l.right⟩

namespace ProofStructure

/-- **A structure with its positions relabelled** by `τ`: every link and live position renamed,
the lists kept in their order. For an injective `τ`, an isomorphic presentation of the same
structure. -/
def relabel (p : ProofStructure n) (τ : Fin n → Fin n) : ProofStructure n where
  live := p.live.map τ
  axioms := p.axioms.map fun e => (τ e.1, τ e.2)
  tensors := p.tensors.map (BinaryLink.relabel τ)
  pars := p.pars.map (BinaryLink.relabel τ)
  cuts := p.cuts.map fun e => (τ e.1, τ e.2)

section Relabel

variable {p : ProofStructure n} {τ : Fin n → Fin n} (hτ : ∀ a b, τ a = τ b → a = b)
include hτ

private theorem eq_relabel_iff (a b : Fin n) : (τ a = τ b) = (a = b) :=
  propext ⟨hτ a b, congrArg τ⟩

private theorem beq_relabel (a b : Fin n) : (τ a == τ b) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · have h' : τ a ≠ τ b := fun e => h (hτ a b e)
    rw [beq_false_of_ne h', beq_false_of_ne h]

/-- **The parent of a relabelled position** is the relabelled parent, on the same side. -/
theorem parent?_relabel (v : Fin n) :
    (p.relabel τ).parent? (τ v) = (p.parent? v).map fun wb => (τ wb.1, wb.2) := by
  unfold parent?
  have e : (p.relabel τ).tensors ++ (p.relabel τ).pars =
      (p.tensors ++ p.pars).map (BinaryLink.relabel τ) := by
    simp [relabel]
  rw [e, List.find?_map]
  have hp : ((fun l : BinaryLink n => l.left == τ v || l.right == τ v) ∘ BinaryLink.relabel τ) =
      fun l => l.left == v || l.right == v := by
    funext l
    simp only [Function.comp, BinaryLink.relabel, beq_relabel hτ]
  rw [hp]
  cases (p.tensors ++ p.pars).find? (fun l => l.left == v || l.right == v) with
  | none => rfl
  | some l =>
      simp only [Option.map_some, BinaryLink.relabel, beq_relabel hτ]

/-- **The climb from a relabelled position** ends at the relabelled conclusion, by the same
route. -/
theorem climb_relabel : ∀ (fuel : Nat) (v : Fin n) (path : List Branch),
    (p.relabel τ).climb fuel (τ v) path = (p.climb fuel v path).map fun cπ => (τ cπ.1, cπ.2)
  | 0, v, path => by
      unfold climb
      rw [parent?_relabel hτ]
      cases p.parent? v <;> rfl
  | fuel + 1, v, path => by
      unfold climb
      rw [parent?_relabel hτ]
      cases p.parent? v with
      | none => rfl
      | some wb => exact climb_relabel fuel wb.1 (wb.2 :: path)

theorem isAtom_relabel (v : Fin n) : (p.relabel τ).IsAtom (τ v) = p.IsAtom v := by
  unfold IsAtom
  rw [show (p.relabel τ).axioms = p.axioms.map (fun e => (τ e.1, τ e.2)) from rfl, List.any_map]
  congr 1
  funext e
  show (τ e.1 == τ v || τ e.2 == τ v) = (e.1 == v || e.2 == v)
  rw [beq_relabel hτ, beq_relabel hτ]

/-- **The address of a relabelled atom** is the relabelled address. -/
theorem address?_relabel (v : Fin n) :
    (p.relabel τ).address? (τ v) = (p.address? v).map fun cπ => (τ cπ.1, cπ.2) := by
  unfold address?
  rw [isAtom_relabel hτ]
  split
  · exact climb_relabel hτ n v []
  · rfl

theorem useCount_relabel (v : Fin n) : (p.relabel τ).useCount (τ v) = p.useCount v := by
  unfold useCount
  simp only [relabel, ← List.map_append, List.foldl_map, BinaryLink.relabel, eq_relabel_iff hτ]

/-- **The conclusions of the relabelled structure** are the relabelled conclusions, in order. -/
theorem conclusions_relabel : (p.relabel τ).conclusions = p.conclusions.map τ := by
  unfold conclusions
  rw [show (p.relabel τ).live = p.live.map τ from rfl, List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp, useCount_relabel hτ]

theorem idxOf_map_relabel (l : List (Fin n)) (a : Fin n) : (l.map τ).idxOf (τ a) = l.idxOf a := by
  unfold List.idxOf
  rw [List.findIdx_map]
  congr 1
  funext x
  simp only [Function.comp, beq_relabel hτ]

/-- **Names are invariant**: a relabelled position has the name it had. -/
theorem name?_relabel (v : Fin n) : (p.relabel τ).name? (τ v) = p.name? v := by
  unfold name?
  rw [climb_relabel hτ, Option.map_map, conclusions_relabel hτ]
  congr 1
  funext cπ
  simp only [Function.comp, idxOf_map_relabel hτ]

theorem nameOf_relabel (v : Fin n) : (p.relabel τ).nameOf (τ v) = p.nameOf v := by
  unfold nameOf
  rw [name?_relabel hτ]

theorem addressSiteOf_relabel (c : Fin n) (π : List Branch) :
    (p.relabel τ).addressSiteOf (τ c) π = p.addressSiteOf c π := by
  unfold addressSiteOf
  rw [conclusions_relabel hτ, idxOf_map_relabel hτ]

theorem positionSite_relabel (v : Fin n) : (p.relabel τ).positionSite (τ v) = p.positionSite v := by
  unfold positionSite
  rw [nameOf_relabel hτ]

theorem stableAtomStar?_relabel (v : Fin n) :
    (p.relabel τ).stableAtomStar? (τ v) = p.stableAtomStar? v := by
  unfold stableAtomStar?
  rw [address?_relabel hτ]
  cases p.address? v with
  | none => rfl
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      show some (binaryStar (stableRay false ((p.relabel τ).addressSiteOf (τ c) π))
          (stableRay true ((p.relabel τ).positionSite (τ v)))) =
        some (binaryStar (stableRay false (p.addressSiteOf c π)) (stableRay true (p.positionSite v)))
      rw [addressSiteOf_relabel hτ, positionSite_relabel hτ]

theorem stableAxiomStar?_relabel (e : Edge n) :
    (p.relabel τ).stableAxiomStar? (τ e.1, τ e.2) = p.stableAxiomStar? e := by
  unfold stableAxiomStar?
  simp only
  rw [address?_relabel hτ, address?_relabel hτ]
  cases p.address? e.1 with
  | none => rfl
  | some cπ₁ =>
      cases p.address? e.2 with
      | none => rfl
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          show some (binaryStar (stableRay true ((p.relabel τ).addressSiteOf (τ c₁) π₁))
              (stableRay true ((p.relabel τ).addressSiteOf (τ c₂) π₂))) =
            some (binaryStar (stableRay true (p.addressSiteOf c₁ π₁))
              (stableRay true (p.addressSiteOf c₂ π₂)))
          rw [addressSiteOf_relabel hτ, addressSiteOf_relabel hτ]

/-- **The stable test is invariant under relabelling**: an isomorphic presentation of a structure
has the same stable test, star for star, whatever the switching. -/
theorem stableTest?_relabel (choices : List Bool) :
    (p.relabel τ).stableTest? choices = p.stableTest? choices := by
  unfold stableTest?
  have hpars : (p.relabel τ).pars.length = p.pars.length := List.length_map _
  have hends : (p.relabel τ).axiomEnds = p.axiomEnds.map τ := by
    simp [axiomEnds, relabel, List.flatMap_map, List.map_flatMap]
  rw [hpars, hends, List.mapM_map]
  have hatoms : ((p.relabel τ).stableAtomStar? ∘ τ) = p.stableAtomStar? :=
    funext fun v => stableAtomStar?_relabel hτ v
  rw [hatoms, conclusions_relabel hτ]
  have htensor : ∀ l : BinaryLink n,
      (p.relabel τ).stableTensorStar (l.relabel τ) = p.stableTensorStar l := fun l => by
    unfold stableTensorStar
    simp only [BinaryLink.relabel]
    rw [positionSite_relabel hτ, positionSite_relabel hτ, positionSite_relabel hτ]
  have hpar : ∀ (l : BinaryLink n) (b : Bool),
      (p.relabel τ).stableParStars (l.relabel τ) b = p.stableParStars l b := fun l b => by
    unfold stableParStars
    simp only [BinaryLink.relabel]
    rw [positionSite_relabel hτ, positionSite_relabel hτ, positionSite_relabel hτ]
  have hconc : ∀ v : Fin n,
      (p.relabel τ).stableConclusionStar (τ v) = p.stableConclusionStar v := fun v => by
    unfold stableConclusionStar
    rw [positionSite_relabel hτ, nameOf_relabel hτ]
  rw [show (p.relabel τ).tensors = p.tensors.map (BinaryLink.relabel τ) from rfl,
    show (p.relabel τ).pars = p.pars.map (BinaryLink.relabel τ) from rfl, List.map_map,
    List.zip_map_left, List.flatMap_map, List.map_map,
    show ((p.relabel τ).stableTensorStar ∘ BinaryLink.relabel τ) = p.stableTensorStar from
      funext htensor,
    show ((p.relabel τ).stableConclusionStar ∘ τ) = p.stableConclusionStar from funext hconc]
  simp only [Prod.map, id, hpar]

/-- **So is the stable vehicle.** -/
theorem stableVehicle?_relabel : (p.relabel τ).stableVehicle? = p.stableVehicle? := by
  unfold stableVehicle?
  rw [show (p.relabel τ).axioms = p.axioms.map fun e => (τ e.1, τ e.2) from rfl, List.mapM_map]
  congr 2
  funext e
  exact stableAxiomStar?_relabel hτ e

end Relabel

end ProofStructure

end TranscendentalSyntax.MLL
