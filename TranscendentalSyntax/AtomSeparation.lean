import TranscendentalSyntax.AxiomRealisation

/-!
# Separating atoms over a located basis: a no-go in the linear base

The gate that #303's review (section 1) set for #58's C3 programme: is there a located basis
(`LocatedBasis`, #302) whose interpretation realises the axiom `⊢ Xᵢ, Xᵢ^⊥` by its vehicle
`ξ = [+s₀(X), +s₁(X)]` (`axiomVehicle`, #303) for every `i`, and rejects the mismatched
`⊢ Xᵢ, Xⱼ^⊥` for some `i ≠ j`? #303's `posBasis` accepts every mismatched axiom
(`AxiomRealisationExamples.posBasis_mismatched`), because it ignores the atom index. This module
shows that **no located basis of the linear base does better, by this criterion**: membership of
the one fixed, atom-blind vehicle `ξ` in two-formula sequents at two fixed sites. Other objects may
still tell different atomic behaviours apart; no equality `Ω i w = Ω j w` is proved. It is a reconstruction (#58's
evidence label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for, at the stable sites (`stableLocations`, `selectStable`), in #292's linear base (`linearBase`:
finite support, at most one partner for each ray, finitely many correct saturated classes, the
counting-classes reading), with #303's connector-adequacy reading of the axiom case. It is not the
sources' semantics, and not an instance or a refutation of a printed result.

**The result** (`LocatedBasis.not_separates`, `not_exists_separatingBasis`). For every located
basis `Ω` of the linear base and all `i`, `j`: if `ξ` lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` and in
`⟦⊢ Xⱼ, Xⱼ^⊥⟧`, it lies in `⟦⊢ Xᵢ, Xⱼ^⊥⟧` (`LocatedBasis.axiomVehicle_mem_mismatched`). The
argument does not use `LocatedBasis`'s adapter field (relocation), equality of the per-atom
behaviours, a description of them by numbers of rays, or invariance under renaming atoms. A
`LocatedBasis` still assumes relocation; a statement for arbitrary families of local behaviours,
without that structure, is not made here. The no-go is for the combination of this pole, stable
sites with variable-only payloads, the atom-independent connector `ξ`, and the local par: not for
atomic discrimination in every semantics of linear logic, and not a refutation of ES2022 Def 6.1 or
Thm 6.11. The mismatched sequent is the
par of `Ω i (0, [])` and the negation of `Ω j (1, [])` (`LocatedBasis.sequent_atoms`), and `ξ`
lies in it exactly when the two are connector-adequate (`LocatedBasis.axiomVehicle_mem_atoms_iff`,
both directions, through #303's `mem_parAt_iff`).

**The proof: adequacy mixes** (`ConnectorAdequate.mix`). If `A, B` and `A', B'` are
connector-adequate, so are `A, B'`. For a test `a` of `A` and a member `b` of `B'`: `(a ⊎ ∅) ⊎ ξ`
is linear (`∅ ∈ B`), and so is `(∅ ⊎ b) ⊎ ξ` (`∅ ∈ A'^⊥`). Then `(a ⊎ b) ⊎ ξ` is linear
(`linearBase_glued`), for `a` located at `s₀` and `b` at `s₁`:
- no link joins `a` to `b` (`glued_not_cross`): their selected rays are at distinct sites
  (`Locations.not_dual_of_ne`);
- **at most one partner** (`glued_atMostOnePartner`): a ray and its partners are all on one side,
  so they are rays of `(a ⊎ ∅) ⊎ ξ` or of `(∅ ⊎ b) ⊎ ξ`, at the same indices (`glued_left`,
  `glued_right`);
- **acyclicity** (`glued_dependencyAcyclic`, from `DependencyAcyclic.of_sides`): every link is on
  one side, and the two sides share one star, the vehicle's (`glued_odd`). A closed walk on one
  side is a closed walk of that side's constellation. A closed walk that changes side goes through
  the vehicle's star, and the stretch from where it first changes side to where it next changes
  side, or to its end, is a closed walk on the other side (`DependencyWalk.split`). Either way one
  side has a cycle. Finitely many classes is acyclicity here
  (`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`).

So adequacy at a pair `(A, B)` asks one thing of `A` (every test of `A` with `ξ` is linear) and one
thing of `B` (every member of `B` with `ξ` is linear), separately, and atomwise adequacy of `i` and
`j` gives the halves that the mismatched pair needs. This is the joining lemma that
`AxiomRealisationExamples` noted the library did not state.

**Payloads cannot carry the atom** (`underlying_of_stableAt`). A selected ray of a located
constellation at a stable site is `±ℓ(x)` with `x` a variable: `stableLocations` has the pattern
`ℓ(X)`, and `Locations.At` allows a renaming of it only. So an atom-specific payload, a ray
`±s(cᵢ)`, is not located, and is in no member of a located universe; and links at a site do not
see payloads (`Locations.At.dual_of_opposite`). The library's duality does see them: `Dual` asks
for a unifier, and `AtomSeparationExamples` (`Calibration`) checks that `+s(l)` and `−s(r)` are
not linked, while `+s(l)` and `−s(l)` are. The variable `X` shared by the vehicle's two rays is not
seen either: linearity is read on links between rays (at most one partner, acyclicity of the
dependency graph), not on the unifications across a star. So in this base no basis can enforce
matching of atom indices through membership of the fixed vehicle `ξ`, whatever its behaviours and
with payloads excluded by the locations: breaking the factorisation would need a pole that observes
a coupled constraint, a connector carrying a relevant typed or unification relation, or locations
and adapters that keep the source's atom and formula information.

**By hand, not in Lean.**
- With #303's by-hand criterion (adequacy is `[+s₀(X)] ∈ Ω₀` and `[+s₁(X)] ∈ Ω₁^⊥`), the result
  is immediate; the Lean proof does not use that criterion, nor the counting-pairs analysis.
- The source: ES2022 Def 6.1 asks `Ω(A, i, t)` and `Ω(B, j, u)` to be disjoint when `i ≠ j`;
  `LocatedBasis` reads that disjointness as apart sites (`LocatedBasis.apart`), whatever the atom
  indices, so it does not separate atoms in this reading. Thm 6.11's proof excludes "wrong
  linking" through Lemma 6.8's switching tests, which test acyclicity and do not see atom names.
  So, in this reconstruction, a mismatched binary star in `⟦⊢ Xᵢ, Xⱼ^⊥⟧` is excluded neither by the
  basis nor, as far as this reading goes, by the tests. What Lemma 6.8's "wrong linking" argument
  can reject at a purely atomic sequent (Def 5.4's tests omit atomic translations) is not checked.
- Three levels stay distinct: `ξ ∈ ⟦⊢ Xᵢ, Xⱼ^⊥⟧` (proved here under the adequacy hypotheses);
  `ξ` proof-like for the mismatched sequent under a precise translation of Def 6.9 (plausible, as
  it links the two addressed leaves, not proved); and no well-typed MLL proof-net with those two
  atom labels (the usual axiom rule; ES2022's Def 4.5 labels vertices by arbitrary formulas, so
  its proof-structures need a careful comparison). No consequence for completeness is drawn.

**What is not claimed.** Nothing about the normalising bases, about sets of entries, about
`⊥^1` or `⊥^R`, about an execution reading of Def 6.1 (thesis §70.9's `Ex`), or about other
systems of locations whose patterns carry atom-specific terms. η-expansion, Lemma 6.8 and Thm 6.7
are not treated. The no-go is about the vehicle `ξ` and the sequents `⊢ Xᵢ, Xⱼ^⊥` at the two
fixed sites `(0, ε)` and `(1, ε)`.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Walks that stay on one side -/

section Sides

variable {σ : Signature} {A : Bool → Nat → Prop} {Φ Φ' : RawConstellation σ}

/-- **Two traversals with the same ends and positions**, in two constellations. -/
def DependencyDart.Same (t : DependencyDart Φ A) (t' : DependencyDart Φ' A) : Prop :=
  t'.tail = t.tail ∧ t'.head = t.head ∧ t'.tailPosition = t.tailPosition ∧
    t'.headPosition = t.headPosition

theorem DependencyDart.Same.reverses_iff {t u : DependencyDart Φ A} {t' u' : DependencyDart Φ' A}
    (ht : t.Same t') (hu : u.Same u') : t'.Reverses u' ↔ t.Reverses u := by
  unfold DependencyDart.Reverses
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

/-- **A traversal reaches a star of `Φ`** (`DependencyDart.tail_isSome`: it leaves one). -/
theorem DependencyDart.head_isSome (t : DependencyDart Φ A) : (Φ t.head).isSome := by
  rcases t with ⟨⟨s, g, l, r, d⟩, rev⟩
  cases rev <;> simp [DependencyDart.head, l.found, r.found]

variable {P : DependencyDart Φ A → Prop}

/-- **A walk of `Φ` from a traversal with `P`, cut where it first leaves `P`**: either every
traversal has `P` and the walk is one of `Φ'`, with the same ends and positions, or a prefix with
`P` is one of `Φ'`, ending at a traversal `v` with `P`, and the rest starts, without `P`, where
`v` ends. -/
theorem DependencyWalk.split (hm : ∀ t, P t → ∃ t' : DependencyDart Φ' A, t.Same t')
    {t l : DependencyDart Φ A} (w : DependencyWalk t l) (ht : P t) :
    (∃ t' l' : DependencyDart Φ' A, t.Same t' ∧ l.Same l' ∧ P l ∧ DependencyWalk t' l') ∨
    (∃ (t' l' : DependencyDart Φ' A) (v u : DependencyDart Φ A), t.Same t' ∧ v.Same l' ∧ P v ∧
      DependencyWalk t' l' ∧ ¬ P u ∧ u.tail = v.head ∧ DependencyWalk u l) := by
  induction w with
  | single t =>
      obtain ⟨t', ht'⟩ := hm t ht
      exact .inl ⟨t', t', ht', ht', ht, .single t'⟩
  | @cons t u l chain forward rest ih =>
      obtain ⟨t', ht'⟩ := hm t ht
      by_cases hu : P u
      · rcases ih hu with ⟨u', l', hu', hl', hl, w'⟩ | ⟨u', l', v, x, hu', hv, hvP, w', hx, hxv, wx⟩
        · exact .inl ⟨t', l', ht', hl', hl, .cons (hu'.1.trans (chain.trans ht'.2.1.symm))
            (fun h => forward ((ht'.reverses_iff hu').mp h)) w'⟩
        · exact .inr ⟨t', l', v, x, ht', hv, hvP, .cons (hu'.1.trans (chain.trans ht'.2.1.symm))
            (fun h => forward ((ht'.reverses_iff hu').mp h)) w', hx, hxv, wx⟩
      · exact .inr ⟨t', t', t, u, ht', ht', ht, .single t', hu, chain, rest⟩

/-- **Acyclicity from two sides.** Every traversal of `Φ` has `P` or `P'`, each kind is a
traversal of an acyclic constellation (`Φ₁` or `Φ₂`) with the same ends and positions, and the
two kinds share at most one star: a star that both reach (`Z`, `Z'`) is one fixed star. Then `Φ`
is acyclic: a closed walk would leave one side and come back to it through that star, and the
part on the other side would be closed. -/
theorem DependencyAcyclic.of_sides {Φ₁ Φ₂ : RawConstellation σ} {P' : DependencyDart Φ A → Prop}
    {Z Z' : Nat → Prop} (hside : ∀ t, P t ∨ P' t)
    (hZ : ∀ t, P t → Z t.tail ∧ Z t.head) (hZ' : ∀ t, P' t → Z' t.tail ∧ Z' t.head)
    (hmeet : ∀ n m, Z n → Z' n → (Φ n).isSome → Z m → Z' m → (Φ m).isSome → n = m)
    (hm₁ : ∀ t, P t → ∃ t' : DependencyDart Φ₁ A, t.Same t')
    (hm₂ : ∀ t, P' t → ∃ t' : DependencyDart Φ₂ A, t.Same t')
    (h₁ : DependencyAcyclic Φ₁ A) (h₂ : DependencyAcyclic Φ₂ A) :
    ∀ t l : DependencyDart Φ A, DependencyWalk t l → P t → l.head ≠ t.tail := by
  intro t l w ht hcl
  have hP' : ∀ u, ¬ P u → P' u := fun u hu => (hside u).resolve_left hu
  rcases w.split hm₁ ht with ⟨t', l', ht', hl', -, w'⟩ |
      ⟨t', l', v, u, ht', hv, hvP, w', hu, huv, wu⟩
  · exact h₁ t' l' w' (by rw [hl'.2.1, ht'.1, hcl])
  · have hu' := hP' u hu
    rcases wu.split hm₂ hu' with ⟨u', l'', hu'', hl'', hlP, w''⟩ |
        ⟨u', l'', v', x, hu'', hv', hvP', w'', hx, hxv, -⟩
    · refine h₂ u' l'' w'' ?_
      rw [hl''.2.1, hu''.1, huv, hcl]
      exact hmeet _ _ (hZ t ht).1 (hcl ▸ (hZ' l hlP).2) t.tail_isSome
        (hZ v hvP).2 (huv ▸ (hZ' u hu').1) v.head_isSome
    · refine h₂ u' l'' w'' ?_
      rw [hv'.2.1, hu''.1, huv]
      have hx' : P x := (hside x).resolve_right hx
      exact hmeet _ _ (hxv ▸ (hZ x hx').1) (hZ' v' hvP').2 v'.head_isSome
        (hZ v hvP).2 (huv ▸ (hZ' u hu').1) v.head_isSome

end Sides

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Joining two sides through the vehicle -/

section Glue

variable {a b : RawConstellation signature}

/-- **`(a ⊎ b) ⊎ ξ`**: a test at `s₀` and a member at `s₁`, joined by the axiom vehicle. -/
abbrev glued (a b : RawConstellation signature) : RawConstellation signature :=
  (a.disjointUnion b).disjointUnion axiomVehicle

/-- Away from `b`'s indices (`4k + 2`), `(a ⊎ b) ⊎ ξ` is `(a ⊎ ∅) ⊎ ξ`. -/
theorem glued_left {n : Nat} (h : n % 4 ≠ 2) :
    glued a b n = glued a (emptyConstellation signature) n := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have h4 : (n / 2) % 2 = 0 := by omega
    simp only [glued, RawConstellation.disjointUnion_of_even _ _ h2,
      RawConstellation.disjointUnion_of_even _ _ h4]
  · simp only [glued, RawConstellation.disjointUnion_of_odd _ _ h2]

/-- Away from `a`'s indices (`4k`), `(a ⊎ b) ⊎ ξ` is `(∅ ⊎ b) ⊎ ξ`. -/
theorem glued_right {n : Nat} (h : n % 4 ≠ 0) :
    glued a b n = glued (emptyConstellation signature) b n := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have h4 : (n / 2) % 2 = 1 := by omega
    simp only [glued, RawConstellation.disjointUnion_of_even _ _ h2,
      RawConstellation.disjointUnion_of_odd _ _ h4]
  · simp only [glued, RawConstellation.disjointUnion_of_odd _ _ h2]

/-- **The only star at an odd index is the vehicle's, at `1`.** -/
theorem glued_odd {n : Nat} (h : n % 2 = 1) (hs : (glued a b n).isSome) : n = 1 := by
  rw [glued, RawConstellation.disjointUnion_of_odd _ _ h] at hs
  rcases Nat.lt_or_ge (n / 2) 1 with hlt | hge
  · omega
  · have : axiomVehicle (n / 2) = none := List.getElem?_eq_none (by simp; omega)
    rw [this] at hs
    exact absurd hs (by simp)

/-- **Where the selected rays of `(a ⊎ b) ⊎ ξ` are**: at `s₀` at `a`'s indices, at `s₁` at `b`'s,
and at one of the two everywhere. -/
theorem glued_at (ha : stableLocations.LocatedAt (addressSite (0, [])) selectStable a)
    (hb : stableLocations.LocatedAt (addressSite (1, [])) selectStable b) {n : Nat}
    (r : IndexedRay (glued a b) n) (hr : HasSelectedColour selectStable r.value) :
    (n % 4 = 0 → stableLocations.At (axiomSite 0) r.value) ∧
    (n % 4 = 2 → stableLocations.At (axiomSite 1) r.value) ∧
    (stableLocations.At (axiomSite 0) r.value ∨ stableLocations.At (axiomSite 1) r.value) := by
  have h0 : n % 4 = 0 → stableLocations.At (axiomSite 0) r.value := fun h => by
    have e : a (n / 4) = glued a b n := by
      rw [glued, RawConstellation.disjointUnion_of_even _ _ (by omega : n % 2 = 0),
        RawConstellation.disjointUnion_of_even _ _ (by omega : (n / 2) % 2 = 0)]
      congr 1
      omega
    obtain ⟨ℓ, hℓ, hat⟩ := ha (r.relabel e) hr
    obtain rfl : ℓ = _ := hℓ
    exact hat
  have h2 : n % 4 = 2 → stableLocations.At (axiomSite 1) r.value := fun h => by
    have e : b (n / 4) = glued a b n := by
      rw [glued, RawConstellation.disjointUnion_of_even _ _ (by omega : n % 2 = 0),
        RawConstellation.disjointUnion_of_odd _ _ (by omega : (n / 2) % 2 = 1)]
      congr 1
      omega
    obtain ⟨ℓ, hℓ, hat⟩ := hb (r.relabel e) hr
    obtain rfl : ℓ = _ := hℓ
    exact hat
  refine ⟨h0, h2, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h2' | h2'
  · rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with h | h
    · exact .inl (h0 h)
    · exact .inr (h2 h)
  · obtain ⟨ℓ, hℓ, hat⟩ := axiomVehicle_locatedAt
      (r.relabel (RawConstellation.disjointUnion_of_odd _ _ h2').symm) hr
    rcases hℓ with rfl | rfl
    · exact .inl hat
    · exact .inr hat

theorem axiomSite_ne : axiomSite 0 ≠ axiomSite 1 := by decide

/-- **No link between a ray at `s₀` and one at `s₁`.** -/
theorem not_dual_of_sides {r s : Term signature} (hr : stableLocations.At (axiomSite 0) r)
    (hs : stableLocations.At (axiomSite 1) s) :
    ¬ Dual selectStable r s ∧ ¬ Dual selectStable s r :=
  ⟨Locations.not_dual_of_ne hr hs axiomSite_ne,
    Locations.not_dual_of_ne hs hr axiomSite_ne.symm⟩

variable (ha : stableLocations.LocatedAt (addressSite (0, [])) selectStable a)
  (hb : stableLocations.LocatedAt (addressSite (1, [])) selectStable b)
include ha hb

/-- **No link of `(a ⊎ b) ⊎ ξ` joins `a` to `b`.** -/
theorem glued_not_cross {i j : Nat} (r : IndexedRay (glued a b) i)
    (s : IndexedRay (glued a b) j) (hd : Dual selectStable r.value s.value) :
    ¬ (i % 4 = 0 ∧ j % 4 = 2) ∧ ¬ (i % 4 = 2 ∧ j % 4 = 0) := by
  refine ⟨fun ⟨hi, hj⟩ => ?_, fun ⟨hi, hj⟩ => ?_⟩
  · exact (not_dual_of_sides ((glued_at ha hb r hd.1).1 hi)
      ((glued_at ha hb s hd.2.1).2.1 hj)).1 hd
  · exact (not_dual_of_sides ((glued_at ha hb s hd.2.1).1 hj)
      ((glued_at ha hb r hd.1).2.1 hi)).2 hd

/-- **At most one partner, from the two sides.** -/
theorem glued_atMostOnePartner
    (hA : (glued a (emptyConstellation signature)).AtMostOnePartner selectStable)
    (hB : (glued (emptyConstellation signature) b).AtMostOnePartner selectStable) :
    (glued a b).AtMostOnePartner selectStable := by
  intro i j j' r s s' hs hs'
  have c₁ := glued_not_cross ha hb r s hs
  have c₂ := glued_not_cross ha hb r s' hs'
  have hside : (i % 4 ≠ 2 ∧ j % 4 ≠ 2 ∧ j' % 4 ≠ 2) ∨ (i % 4 ≠ 0 ∧ j % 4 ≠ 0 ∧ j' % 4 ≠ 0) := by
    rcases (glued_at ha hb r hs.1).2.2 with h0 | h1
    · left
      have hi : i % 4 ≠ 2 := fun h => by
        rcases (glued_at ha hb s hs.2.1).2.2 with hs0 | hs1
        · exact (not_dual_of_sides hs0 ((glued_at ha hb r hs.1).2.1 h)).2 hs
        · exact (not_dual_of_sides h0 hs1).1 hs
      exact ⟨hi, fun h => (not_dual_of_sides h0 ((glued_at ha hb s hs.2.1).2.1 h)).1 hs,
        fun h => (not_dual_of_sides h0 ((glued_at ha hb s' hs'.2.1).2.1 h)).1 hs'⟩
    · right
      have hi : i % 4 ≠ 0 := fun h => by
        rcases (glued_at ha hb s hs.2.1).2.2 with hs0 | hs1
        · exact (not_dual_of_sides hs0 h1).2 hs
        · exact (not_dual_of_sides ((glued_at ha hb r hs.1).1 h) hs1).1 hs
      exact ⟨hi, fun h => (not_dual_of_sides ((glued_at ha hb s hs.2.1).1 h) h1).2 hs,
        fun h => (not_dual_of_sides ((glued_at ha hb s' hs'.2.1).1 h) h1).2 hs'⟩
  rcases hside with ⟨hi, hj, hj'⟩ | ⟨hi, hj, hj'⟩
  · exact hA (r.relabel (glued_left hi).symm) (s.relabel (glued_left hj).symm)
      (s'.relabel (glued_left hj').symm) hs hs'
  · exact hB (r.relabel (glued_right hi).symm) (s.relabel (glued_right hj).symm)
      (s'.relabel (glued_right hj').symm) hs hs'

/-- **Acyclicity, from the two sides**: a closed walk of `(a ⊎ b) ⊎ ξ` that is not one of
`(a ⊎ ∅) ⊎ ξ` or of `(∅ ⊎ b) ⊎ ξ` crosses between them through the vehicle's star, and the part
from that star back to it on one side is closed. -/
theorem glued_dependencyAcyclic
    (hA : DependencyAcyclic (glued a (emptyConstellation signature)) selectStable)
    (hB : DependencyAcyclic (glued (emptyConstellation signature) b) selectStable) :
    DependencyAcyclic (glued a b) selectStable := by
  let P : DependencyDart (glued a b) selectStable → Prop := fun t =>
    t.link.source % 4 ≠ 2 ∧ t.link.target % 4 ≠ 2
  let P' : DependencyDart (glued a b) selectStable → Prop := fun t =>
    t.link.source % 4 ≠ 0 ∧ t.link.target % 4 ≠ 0
  have hside : ∀ t, P t ∨ P' t := fun t => by
    have := glued_not_cross ha hb t.link.left t.link.right t.link.dual
    simp only [P, P']
    omega
  have hends : ∀ (t : DependencyDart (glued a b) selectStable) (c : Nat),
      t.link.source % 4 ≠ c ∧ t.link.target % 4 ≠ c → t.tail % 4 ≠ c ∧ t.head % 4 ≠ c :=
    fun t c h => by
      unfold DependencyDart.tail DependencyDart.head
      cases t.reverse <;> simp [h.1, h.2]
  have hmeet : ∀ n m, n % 4 ≠ 2 → n % 4 ≠ 0 → (glued a b n).isSome → m % 4 ≠ 2 → m % 4 ≠ 0 →
      (glued a b m).isSome → n = m := fun n m h₁ h₂ hn h₃ h₄ hm =>
    (glued_odd (by omega) hn).trans (glued_odd (by omega) hm).symm
  have hm₁ : ∀ t, P t → ∃ t' : DependencyDart (glued a (emptyConstellation signature))
      selectStable, t.Same t' := fun t ht =>
    ⟨⟨⟨t.link.source, t.link.target, t.link.left.relabel (glued_left ht.1).symm,
      t.link.right.relabel (glued_left ht.2).symm, t.link.dual⟩, t.reverse⟩,
      ⟨rfl, rfl, rfl, rfl⟩⟩
  have hm₂ : ∀ t, P' t → ∃ t' : DependencyDart (glued (emptyConstellation signature) b)
      selectStable, t.Same t' := fun t ht =>
    ⟨⟨⟨t.link.source, t.link.target, t.link.left.relabel (glued_right ht.1).symm,
      t.link.right.relabel (glued_right ht.2).symm, t.link.dual⟩, t.reverse⟩,
      ⟨rfl, rfl, rfl, rfl⟩⟩
  intro t l w
  rcases hside t with ht | ht
  · exact DependencyAcyclic.of_sides (Z := fun n => n % 4 ≠ 2) (Z' := fun n => n % 4 ≠ 0) hside
      (fun t h => hends t 2 h) (fun t h => hends t 0 h) hmeet hm₁ hm₂ hA hB t l w ht
  · exact DependencyAcyclic.of_sides (P := P') (P' := P) (Z := fun n => n % 4 ≠ 0)
      (Z' := fun n => n % 4 ≠ 2) (fun t => (hside t).symm) (fun t h => hends t 0 h)
      (fun t h => hends t 2 h) (fun n m h₁ h₂ hn h₃ h₄ hm => hmeet n m h₂ h₁ hn h₄ h₃ hm)
      hm₂ hm₁ hB hA t l w ht

/-- **`(a ⊎ b) ⊎ ξ` is linear when each side with `ξ` is.** -/
theorem linearBase_glued (ha' : linearBase a) (hb' : linearBase b)
    (hA : linearBase (glued a (emptyConstellation signature)))
    (hB : linearBase (glued (emptyConstellation signature) b)) : linearBase (glued a b) := by
  have hl : stableLocations.LocatedAt axiomSites selectStable (glued a b) :=
    Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.disjointUnion (ha.mono fun _ => Or.inl) (hb.mono fun _ => Or.inr))
      axiomVehicle_locatedAt
  have hlA : stableLocations.LocatedAt axiomSites selectStable
      (glued a (emptyConstellation signature)) :=
    Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.disjointUnion (ha.mono fun _ => Or.inl) Locations.locatedAt_empty)
      axiomVehicle_locatedAt
  have hlB : stableLocations.LocatedAt axiomSites selectStable
      (glued (emptyConstellation signature) b) :=
    Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.disjointUnion Locations.locatedAt_empty (hb.mono fun _ => Or.inr))
      axiomVehicle_locatedAt
  obtain ⟨⟨_, hNa⟩, -, -⟩ := ha'
  obtain ⟨⟨_, hNb⟩, -, -⟩ := hb'
  obtain ⟨⟨_, hNA⟩, honeA, hfA⟩ := hA
  obtain ⟨⟨_, hNB⟩, honeB, hfB⟩ := hB
  have hN := (hNa.disjointUnion hNb).disjointUnion axiomVehicle_support
  have hone : (glued a b).AtMostOnePartner selectStable :=
    glued_atMostOnePartner ha hb honeA honeB
  refine ⟨⟨_, hN⟩, hone, ?_⟩
  rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
    hl.renamingLinked]
  exact glued_dependencyAcyclic ha hb
    ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hNA honeA
      hlA.renamingLinked).mp hfA)
    ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hNB honeB
      hlB.renamingLinked).mp hfB)

end Glue

/-! ## Payloads at the stable sites -/

/-- **A ray at a stable site carries a variable**: its colour-erased term is `ℓ(x)`, for one
variable `x`. So a member of a located universe has no ray `±ℓ(t)` with `t` a constant or an
application, and links at a site do not see payloads (`Locations.At.dual_of_opposite`). -/
theorem underlying_of_stableAt {ℓ : StableSite} {r : Term signature}
    (h : stableLocations.At ℓ r) :
    ∃ x, Term.underlying r = .app (.plain ℓ.colour) (fun _ => .var x) := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π.forward 0, hπ⟩

/-! ## Mismatched axioms -/

/-- **Connector adequacy mixes**: if `A, B` and `A', B'` are connector-adequate, so are `A, B'`.
A test `a` of `A` with `ξ` is linear (against `∅ ∈ B`), and so is a member `b` of `B'` with `ξ`
(against `∅ ∈ A'^⊥`); joined through `ξ`, they stay linear (`linearBase_glued`). -/
theorem ConnectorAdequate.mix {A B A' B' : PreBehaviour signature}
    (hB : IsBehaviourAt linearBase (addressSite (1, [])) B)
    (hA' : IsBehaviourAt linearBase (addressSite (0, [])) A')
    (hB' : IsBehaviourAt linearBase (addressSite (1, [])) B')
    (h : ConnectorAdequate A B) (h' : ConnectorAdequate A' B') : ConnectorAdequate A B' := by
  intro a ha b hb
  have e₀ : B (emptyConstellation signature) :=
    IndexedBehaviour.empty_mem baseUniverse_linearBase ⟨addressSite (1, []), B, hB⟩
  have e₁ : negAt linearBase (addressSite (0, [])) A' (emptyConstellation signature) :=
    IndexedBehaviour.empty_mem baseUniverse_linearBase
      ⟨addressSite (0, []), _, isBehaviourAt_negAt hA'.subset⟩
  have hua := ha.1
  have hub := hB'.subset b hb
  exact linearBase_glued hua.2 hub.2 hua.1 hub.1 (h a ha _ e₀) (h' _ e₁ b hb)

/-- **The sequent `⊢ Xᵢ, Xⱼ^⊥`**, for any two atoms: the par of `Ω i (0, [])` and the negation of
`Ω j (1, [])` (`LocatedBasis.sequent_axiom` is `i = j`). -/
theorem LocatedBasis.sequent_atoms (Ω : LocatedBasis linearBase) (i j : Nat) :
    Ω.sequent [.atom i, .negAtom j] =
      (Ω.behaviour i (0, [])).par (Ω.behaviour j (1, [])).neg (Ω.apart (by decide) i j) :=
  (Ω.conclusions_cons (.atom i) 0 [(.negAtom j, 1)]
    (LocatedBasis.nodup_indexed [.atom i, .negAtom j] 0)).trans
    (IndexedBehaviour.par_congr rfl ((Ω.conclusions_cons (.negAtom j) 1 [] _).trans
      (IndexedBehaviour.par_one baseUniverse_linearBase _)) _ _)

/-- **The vehicle in `⟦⊢ Xᵢ, Xⱼ^⊥⟧`** exactly when `Ω i (0, [])` and `Ω j (1, [])` are
connector-adequate (`LocatedBasis.axiomVehicle_mem_iff` is `i = j`). -/
theorem LocatedBasis.axiomVehicle_mem_atoms_iff (Ω : LocatedBasis linearBase) (i j : Nat) :
    (Ω.sequent [.atom i, .negAtom j]).carrier axiomVehicle ↔
      ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour j (1, [])).carrier := by
  rw [Ω.sequent_atoms i j]
  show parAt linearBase (Ω.behaviour i (0, [])).sites (Ω.behaviour j (1, [])).sites _
      (negAt linearBase (Ω.behaviour j (1, [])).sites _) axiomVehicle ↔ _
  have h1 := (Ω.behaviour j (1, [])).isBehaviour
  rw [Ω.sites_eq] at h1
  rw [Ω.sites_eq, Ω.sites_eq]
  exact mem_parAt_iff h1

/-- **Realising two atoms' axioms realises the mismatched one**: if `ξ` lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧`
and in `⟦⊢ Xⱼ, Xⱼ^⊥⟧`, it lies in `⟦⊢ Xᵢ, Xⱼ^⊥⟧`. For every located basis of the linear base. -/
theorem LocatedBasis.axiomVehicle_mem_mismatched (Ω : LocatedBasis linearBase) {i j : Nat}
    (hi : (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle)
    (hj : (Ω.sequent [.atom j, .negAtom j]).carrier axiomVehicle) :
    (Ω.sequent [.atom i, .negAtom j]).carrier axiomVehicle := by
  rw [Ω.axiomVehicle_mem_iff] at hi hj
  rw [Ω.axiomVehicle_mem_atoms_iff]
  have hB := (Ω.behaviour i (1, [])).isBehaviour
  have hA' := (Ω.behaviour j (0, [])).isBehaviour
  have hB' := (Ω.behaviour j (1, [])).isBehaviour
  rw [Ω.sites_eq] at hB hA' hB'
  exact hi.mix hB hA' hB' hj

/-- **No located basis of the linear base separates atoms by the vehicle**: if the fixed vehicle
`ξ` realises every atom's axiom, it realises every mismatched one. Not an equality of atomic
denotations. -/
theorem LocatedBasis.not_separates (Ω : LocatedBasis linearBase)
    (h : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (i j : Nat) :
    (Ω.sequent [.atom i, .negAtom j]).carrier axiomVehicle :=
  Ω.axiomVehicle_mem_mismatched (h i) (h j)

/-- **The same, as a non-existence**: no located basis of the linear base realises every atom's
axiom and rejects some mismatched one. -/
theorem not_exists_separatingBasis :
    ¬ ∃ Ω : LocatedBasis linearBase,
      (∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) ∧
        ∃ i j, i ≠ j ∧ ¬ (Ω.sequent [.atom i, .negAtom j]).carrier axiomVehicle :=
  fun ⟨Ω, h, i, j, _, hn⟩ => hn (Ω.not_separates h i j)

end TranscendentalSyntax.MLL
