import TranscendentalSyntax.AcyclicConstellation
import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.DiagramCodes
import TranscendentalSyntax.ExactConstellations
import TranscendentalSyntax.PresentationActualisation
import TranscendentalSyntax.PresentationSaturation
import TranscendentalSyntax.PresentationTransport

/-!
# Equivalent presentations of a constellation

A calibration of `RawConstellation.PresentationEquiv` (#135, gate 1), on the two
ground stars `a = [+c]` and `b = [−c]`:
- **Occurrences can be reindexed.** `[a] + [b]` and `[b] + [a]` are equivalent
  presentations (`swap_equivalent`) of different constellations (`swap_ne`).
- **Unions.** `[a] + [b]` is the union `[a] ⊎ [b]`, and `[b] + [a]` is
  `[b] ⊎ [a]` (`ab_eq_union`, `ba_eq_union`), so the swap above is an instance
  of the union's commutativity (`union_comm_equivalent`). The union keeps equal
  stars apart: `[a] + [a]` is `[a] ⊎ [a]` (`aa_eq_union`), not equivalent to `[a]`
  (`union_duplicate_not_equivalent`).
- **Duplicates are kept.** `[a] + [a]` is not equivalent to `[a]`
  (`duplicate_not_equivalent`): an equivalence matches occurrences one to one,
  so the multiplicity that thesis §52.3 counts is preserved.
- **Rays can be reindexed.** The one-star constellations `[+c, −c]` and
  `[−c, +c]` are equivalent (`rays_equivalent`) and different (`rays_ne`).
- **One permutation serves the whole star.** `[+p(X), −q(X)]` is a variant of
  `[−q(Z), +p(Z)]` (`sharedVariantMap`), but not of `[−q(Z), +p(W)]`
  (`shared_not_variant_unshared`): the variables shared between rays are kept.
- **The empty star is an occurrence** (`emptyStar_not_equivalent`), and a union
  keeps it (`union_emptyStar_not_equivalent`).
- **Diagrams are transported.** The link `[a] — [b]`, transported along the swap
  of occurrences, exchanges its ends' labels (`link_transport_labels`) and stays
  ray-injective (`link_transport_rayInjective`).
- **All three changes at once.** The diagram
  `[−p(X), +q(Y)] — [+p(X), −q(X)] — [+q(X)]`, whose centre shares `X` between
  its two rays, is transported along `triEquiv`: the occurrences rotate, the
  first two stars' rays swap, and each star's variables are renamed by its own
  permutation. Its vertices carry the rotated occurrences
  (`triangle_transport_labels`), its edge ends sit at the swapped positions
  (`triangle_transport_ports`), its rays are renamed star by star
  (`triangle_transport_values`), its free `+q(Y)` moves from position `1` to `0`
  (`triangle_transport_freePort`), and it stays ray-injective and correct
  (`triangle_transport_rayInjective_correct`).
- **Free rays are renamed, actualisations are not.** Transported, that free
  `+q(Y)` becomes `+q(X)`, but every principal solution, transported, actualises
  it to what the original solution gives `+q(Y)` (`triangle_transport_freeRay`).
  With the explicit principal solution `principal`, which sends each star's `X`
  to the centre's, both give `+q(Y)` itself (`triangle_principal_actualisation`).
- **Classes are transported.** The triangle's class, whatever α-representative
  presents it, is transported along `triEquiv` to the class of the transported
  triangle (`triangle_class_transport`).
- **Codes.** A presented diagram's code lists its graph, its occurrences and its
  ray positions (`link_code`); the triangle's and its transport's differ in the
  rotated occurrences and the swapped positions (`triangle_codes`).
- **Cycles are transported.** The triangle's dependency graph has a closed
  non-backtracking walk, from the centre to the first leaf by `p` and back by
  the leaf's free `+q(Y)` to the centre's `−q(X)`, so it is not acyclic, and
  neither is its transport's (`triangle_not_acyclic`).

Equality of constellations keeps the occurrences and the order of each star's
rays; equivalence of presentations forgets both, but not the multiplicity.
-/

namespace TranscendentalSyntax.SourceStellar.ConstellationPresentations

/-- One colour `c`, with no arguments. -/
private def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0

private def plus : Term σ := .app (.colour true 0 rfl) Fin.elim0
private def minus : Term σ := .app (.colour false 0 rfl) Fin.elim0

private theorem rename_plus (ρ : Nat → Nat) : Term.rename ρ plus = plus :=
  congrArg (Term.app _) (funext fun i => Fin.elim0 i)

private theorem plus_ne_minus : plus ≠ minus := by
  intro h
  injection h with hh
  injection hh with hpol
  exact absurd hpol (by decide)

/-- Two stars whose rays are ground and differ at position `j` are not
α-equivalent. -/
private theorem not_alphaEq {n : Nat} {s t : Star σ n} (j : Fin n) (hs : s j = plus)
    (ht : t j = minus) : ¬ AlphaEq s t := by
  rintro ⟨ρ, h⟩
  have hj := congrFun h j
  change Term.rename ρ.forward (s j) = t j at hj
  rw [hs, ht, rename_plus] at hj
  exact plus_ne_minus hj

/-- Constellations that differ in the α-class at index `0` are different. -/
private theorem quotientOfRaw_ne {Φ Φ' : RawConstellation σ} {n : Nat} {s t : Star σ n}
    (hΦ : Φ 0 = some ⟨n, s⟩) (hΦ' : Φ' 0 = some ⟨n, t⟩) (hst : ¬ AlphaEq s t) :
    quotientOfRaw Φ ≠ quotientOfRaw Φ' := by
  intro h
  have h0 := congrFun h 0
  change (Φ 0).map alphaClassOfRaw = (Φ' 0).map alphaClassOfRaw at h0
  rw [hΦ, hΦ'] at h0
  injection h0 with h1
  injection h1 with _ h2
  exact hst (Quotient.exact h2)

/-- `[+c]`. -/
def a : RawStar σ := ⟨1, fun _ => plus⟩

/-- `[−c]`. -/
def b : RawStar σ := ⟨1, fun _ => minus⟩

/-! ## Reindexing occurrences -/

/-- `[a] + [b]`. -/
def ab : RawConstellation σ := fun i => if i = 0 then some a else if i = 1 then some b else none

/-- `[b] + [a]`. -/
def ba : RawConstellation σ := fun i => if i = 0 then some b else if i = 1 then some a else none

private theorem occurrence_ab {i : Nat} (h : (ab i).isSome) : i = 0 ∨ i = 1 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr h1
    · simp [ab, h0, h1] at h

private theorem occurrence_ba {i : Nat} (h : (ba i).isSome) : i = 0 ∨ i = 1 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr h1
    · simp [ba, h0, h1] at h

private def swapAB (i : ab.Occurrence) : ba.Occurrence :=
  if i.val = 0 then ⟨1, rfl⟩ else ⟨0, rfl⟩

private def swapBA (i : ba.Occurrence) : ab.Occurrence :=
  if i.val = 0 then ⟨1, rfl⟩ else ⟨0, rfl⟩

private theorem starAt_swap (i : ab.Occurrence) : ab.starAt i = ba.starAt (swapAB i) := by
  obtain ⟨i, hi⟩ := i
  rcases occurrence_ab hi with rfl | rfl <;> rfl

/-- **`[a] + [b]` and `[b] + [a]` are equivalent presentations**: the occurrences
swap. -/
def swapEquiv : ab.PresentationEquiv ba where
  occurrence :=
    { forward := swapAB
      backward := swapBA
      leftInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_ab hi with rfl | rfl <;> rfl
      rightInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_ba hi with rfl | rfl <;> rfl }
  star i := RawStar.VariantMap.ofEq (starAt_swap i)

theorem swap_equivalent : ab.PresentationEquivalent ba := ⟨swapEquiv⟩

/-- **But they are different constellations**: at index `0`, `[+c]` is not `[−c]`. -/
theorem swap_ne : quotientOfRaw ab ≠ quotientOfRaw ba :=
  quotientOfRaw_ne (n := 1) (s := fun _ => plus) (t := fun _ => minus) rfl rfl
    (not_alphaEq 0 rfl rfl)

/-! ## Duplicates -/

/-- `[a] + [a]`. -/
def aa : RawConstellation σ := fun i => if i = 0 then some a else if i = 1 then some a else none

/-- `[a]`. -/
def a₀ : RawConstellation σ := fun i => if i = 0 then some a else none

private theorem occurrence_a₀ (i : a₀.Occurrence) : i.val = 0 := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i = 0
  · exact h0
  · simp [a₀, h0] at hi

/-- **`[a] + [a]` is not equivalent to `[a]`**: two occurrences cannot match one. -/
theorem duplicate_not_equivalent : ¬ aa.PresentationEquivalent a₀ := by
  rintro ⟨e⟩
  have h : e.occurrence.forward ⟨0, rfl⟩ = e.occurrence.forward ⟨1, rfl⟩ :=
    Subtype.ext ((occurrence_a₀ _).trans (occurrence_a₀ _).symm)
  have h' := congrArg e.occurrence.backward h
  rw [e.occurrence.leftInv, e.occurrence.leftInv] at h'
  exact absurd (congrArg Subtype.val h') (by decide)

/-! ## Unions -/

/-- `[b]`. -/
def b₀ : RawConstellation σ := fun i => if i = 0 then some b else none

/-- **`[a] + [b]` is the union `[a] ⊎ [b]`**: `[a]` at `0`, `[b]` at `1`. -/
theorem ab_eq_union : ab = a₀.disjointUnion b₀ := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
      by_cases h : (n + 2) % 2 = 0 <;>
        simp [ab, a₀, b₀, RawConstellation.disjointUnion, h]

/-- **`[b] + [a]` is the union `[b] ⊎ [a]`.** -/
theorem ba_eq_union : ba = b₀.disjointUnion a₀ := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
      by_cases h : (n + 2) % 2 = 0 <;>
        simp [ba, a₀, b₀, RawConstellation.disjointUnion, h]

/-- **So the swap is the union's commutativity.** -/
theorem union_comm_equivalent : ab.PresentationEquivalent ba := by
  rw [ab_eq_union, ba_eq_union]
  exact ⟨RawConstellation.disjointUnion_comm a₀ b₀⟩

/-- **`[a] + [a]` is the union `[a] ⊎ [a]`.** -/
theorem aa_eq_union : aa = a₀.disjointUnion a₀ := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
      by_cases h : (n + 2) % 2 = 0 <;>
        simp [aa, a₀, RawConstellation.disjointUnion, h]

/-- **The union keeps equal stars apart**: `[a] ⊎ [a]` is not equivalent to `[a]`. -/
theorem union_duplicate_not_equivalent : ¬ (a₀.disjointUnion a₀).PresentationEquivalent a₀ := by
  rw [← aa_eq_union]
  exact duplicate_not_equivalent

/-! ## Reindexing rays -/

/-- `[+c, −c]`. -/
def r : RawStar σ := ⟨2, fun j => if j.val = 0 then plus else minus⟩

/-- `[−c, +c]`. -/
def r' : RawStar σ := ⟨2, fun j => if j.val = 0 then minus else plus⟩

/-- The one-star constellation `[+c, −c]`. -/
def single : RawConstellation σ := fun i => if i = 0 then some r else none

/-- The one-star constellation `[−c, +c]`. -/
def single' : RawConstellation σ := fun i => if i = 0 then some r' else none

private theorem occurrence_single {i : Nat} (h : (single i).isSome) : i = 0 := by
  by_cases h0 : i = 0
  · exact h0
  · simp [single, h0] at h

private theorem occurrence_single' {i : Nat} (h : (single' i).isSome) : i = 0 := by
  by_cases h0 : i = 0
  · exact h0
  · simp [single', h0] at h

private theorem starAt_single (i : single.Occurrence) : single.starAt i = r := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := occurrence_single hi
  rfl

private theorem starAt_single' (i : single'.Occurrence) : single'.starAt i = r' := by
  obtain ⟨i, hi⟩ := i
  obtain rfl := occurrence_single' hi
  rfl

/-- Swapping the two rays of `[+c, −c]` gives `[−c, +c]`. -/
private def swapRays : r.VariantMap r' where
  rays :=
    { forward := fun j => ⟨1 - j.val, by have : j.val < 2 := j.isLt; change 1 - j.val < 2; omega⟩
      backward := fun j => ⟨1 - j.val, by have : j.val < 2 := j.isLt; change 1 - j.val < 2; omega⟩
      leftInv := fun j => Fin.ext (by
        have : j.val < 2 := j.isLt
        change 1 - (1 - j.val) = j.val
        omega)
      rightInv := fun j => Fin.ext (by
        have : j.val < 2 := j.isLt
        change 1 - (1 - j.val) = j.val
        omega) }
  permutation := VariablePermutation.identity
  maps j := by
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    change Term.rename id (if j.val = 0 then plus else minus) =
      if 1 - j.val = 0 then minus else plus
    rcases hj with h | h <;> simp [h, Term.rename_id]

/-- **`[+c, −c]` and `[−c, +c]` are equivalent presentations**: the rays swap. -/
def raysEquiv : single.PresentationEquiv single' where
  occurrence :=
    { forward := fun i => ⟨i.val, by rw [occurrence_single i.property]; rfl⟩
      backward := fun i => ⟨i.val, by rw [occurrence_single' i.property]; rfl⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  star i := ((RawStar.VariantMap.ofEq (starAt_single i)).trans swapRays).trans
    (RawStar.VariantMap.ofEq (starAt_single' _).symm)

theorem rays_equivalent : single.PresentationEquivalent single' := ⟨raysEquiv⟩

/-- **But they are different constellations**: their first rays differ. -/
theorem rays_ne : quotientOfRaw single ≠ quotientOfRaw single' :=
  quotientOfRaw_ne (n := 2) (s := r.2) (t := r'.2) rfl rfl (not_alphaEq 0 rfl rfl)

/-! ## One permutation for the whole star -/

/-- Two unary colours `p` and `q`. -/
private def τ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0 ∨ f = 1

/-- `+p(x)`. -/
private def pv (x : Nat) : Term τ := .app (.colour true 0 (Or.inl rfl)) (fun _ => .var x)

/-- `−q(x)`. -/
private def qv (x : Nat) : Term τ := .app (.colour false 1 (Or.inr rfl)) (fun _ => .var x)

/-- `[+p(X), −q(X)]`: one variable shared by both rays. -/
def shared : RawStar τ := ⟨2, fun j => if j.val = 0 then pv 0 else qv 0⟩

/-- `[−q(Z), +p(Z)]`: the rays swapped, and `X` renamed to `Z`. -/
def sharedSwapped : RawStar τ := ⟨2, fun j => if j.val = 0 then qv 1 else pv 1⟩

/-- `[−q(Z), +p(W)]`: the rays swapped, but the sharing broken. -/
def unshared : RawStar τ := ⟨2, fun j => if j.val = 0 then qv 1 else pv 2⟩

/-- The transposition of the variables `0` and `1`. -/
private def swap01 : VariablePermutation where
  forward x := if x = 0 then 1 else if x = 1 then 0 else x
  backward x := if x = 0 then 1 else if x = 1 then 0 else x
  leftInv x := by by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp_all
  rightInv x := by by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp_all

/-- **Swapping the rays and renaming `X` to `Z` is one variant map**: a single
permutation of the star's variables, shared by both rays. -/
def sharedVariantMap : shared.VariantMap sharedSwapped where
  rays :=
    { forward := fun j => ⟨1 - j.val, by have : j.val < 2 := j.isLt; change 1 - j.val < 2; omega⟩
      backward := fun j => ⟨1 - j.val, by have : j.val < 2 := j.isLt; change 1 - j.val < 2; omega⟩
      leftInv := fun j => Fin.ext (by
        have : j.val < 2 := j.isLt
        change 1 - (1 - j.val) = j.val
        omega)
      rightInv := fun j => Fin.ext (by
        have : j.val < 2 := j.isLt
        change 1 - (1 - j.val) = j.val
        omega) }
  permutation := swap01
  maps j := by
    have hj : j.val = 0 ∨ j.val = 1 := by have : j.val < 2 := j.isLt; omega
    rcases hj with h | h
    · change Term.rename swap01.forward (if j.val = 0 then pv 0 else qv 0) =
        if 1 - j.val = 0 then qv 1 else pv 1
      simp only [h]
      rfl
    · change Term.rename swap01.forward (if j.val = 0 then pv 0 else qv 0) =
        if 1 - j.val = 0 then qv 1 else pv 1
      simp only [h]
      rfl

private theorem pv_ne_qv (x y : Nat) : pv x ≠ qv y := by
  intro h
  injection h with hh
  injection hh with hpol
  exact absurd hpol (by decide)

private theorem pv_inj {x y : Nat} (h : pv x = pv y) : x = y := by
  injection h with _ hargs
  have h0 := congrFun hargs (⟨0, by decide⟩ : Fin 1)
  injection h0

private theorem qv_inj {x y : Nat} (h : qv x = qv y) : x = y := by
  injection h with _ hargs
  have h0 := congrFun hargs (⟨0, by decide⟩ : Fin 1)
  injection h0

/-- **But breaking the sharing is not a variant**: one permutation cannot send `X`
both to `Z` and to `W`. -/
theorem shared_not_variant_unshared : ¬ shared.Variant unshared := by
  rintro ⟨π, ρ, h⟩
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  change Term.rename ρ.forward (pv 0) = unshared.2 (π.forward ⟨0, by decide⟩) at h0
  change Term.rename ρ.forward (qv 0) = unshared.2 (π.forward ⟨1, by decide⟩) at h1
  have hne : π.forward ⟨0, by decide⟩ ≠ π.forward ⟨1, by decide⟩ := fun heq => by
    have := congrArg π.backward heq
    rw [π.leftInv, π.leftInv] at this
    exact absurd (congrArg Fin.val this) (by decide)
  have b0 : (π.forward ⟨0, by decide⟩).val < 2 := (π.forward ⟨0, by decide⟩).isLt
  have b1 : (π.forward ⟨1, by decide⟩).val < 2 := (π.forward ⟨1, by decide⟩).isLt
  have hv : (π.forward ⟨0, by decide⟩).val ≠ (π.forward ⟨1, by decide⟩).val :=
    fun hval => hne (Fin.ext hval)
  by_cases hz : (π.forward ⟨0, by decide⟩).val = 0
  · change _ = (if (π.forward ⟨0, by decide⟩).val = 0 then qv 1 else pv 2) at h0
    simp only [hz] at h0
    exact pv_ne_qv _ _ h0
  · have hz1 : (π.forward ⟨1, by decide⟩).val = 0 := by omega
    change _ = (if (π.forward ⟨0, by decide⟩).val = 0 then qv 1 else pv 2) at h0
    change _ = (if (π.forward ⟨1, by decide⟩).val = 0 then qv 1 else pv 2) at h1
    simp only [hz, hz1] at h0 h1
    have e0 : ρ.forward 0 = 2 := pv_inj h0
    have e1 : ρ.forward 0 = 1 := qv_inj h1
    exact absurd (e0.symm.trans e1) (by decide)

/-! ## The empty star -/

/-- The empty star at index `0`, and nothing else. -/
def emptyAt0 : RawConstellation σ := fun i => if i = 0 then some ⟨0, Fin.elim0⟩ else none

/-- No star at all. -/
def noStars : RawConstellation σ := fun _ => none

/-- **The empty star is an occurrence**: a constellation holding it is not
equivalent to one holding nothing. -/
theorem emptyStar_not_equivalent : ¬ emptyAt0.PresentationEquivalent noStars := by
  rintro ⟨e⟩
  have h := (e.occurrence.forward ⟨0, rfl⟩).property
  exact absurd h (by simp [noStars])

/-- **A union keeps it**: `[] ⊎ ∅` is equivalent to `[]`, by the unit law, so it is
not equivalent to the constellation with no star. -/
theorem union_emptyStar_not_equivalent :
    ¬ (emptyAt0.disjointUnion noStars).PresentationEquivalent noStars :=
  fun ⟨e⟩ => emptyStar_not_equivalent ⟨(RawConstellation.disjointUnion_empty_right emptyAt0).symm.trans e⟩

/-! ## Transporting a diagram -/

/-- The colour `c` is selected, with either polarity. -/
private def A : Bool → Nat → Prop := fun _ f => f = 0

private theorem plus_minus_dual : Dual A plus minus := by
  refine ⟨Or.inl rfl, Or.inl rfl, (fun x => Term.var x), ?_⟩
  dsimp [plus, minus, Term.rename, Term.subst, Term.opposite, Head.opposite]
  apply congrArg (Term.app (Head.colour true 0 rfl : Head σ))
  funext i
  exact Fin.elim0 i

/-- The link from `[a]`'s `+c` to `[b]`'s `−c`. -/
private def linkEdge : DependencyEdge ab A where
  source := 0
  target := 1
  left := ⟨1, fun _ => plus, rfl, ⟨0, by decide⟩⟩
  right := ⟨1, fun _ => minus, rfl, ⟨0, by decide⟩⟩
  dual := plus_minus_dual

private abbrev linkGraph : FiniteMultigraph :=
  { vertexCount := 2
    edgeCount := 1
    source := fun _ => ⟨0, by decide⟩
    target := fun _ => ⟨1, by decide⟩ }

private def linkMap : GraphHomomorphism ab A linkGraph where
  vertex v := v.val
  vertexDefined v := by
    have hv : v.val < 2 := v.isLt
    rcases (show v.val = 0 ∨ v.val = 1 by omega) with h | h <;> simp [Occurs, ab, h]
  edge _ := linkEdge
  preservesSource _ := rfl
  preservesTarget _ := rfl

private theorem linkConnected : linkGraph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) : w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · left; exact Fin.ext h
      · right; apply Fin.ext; have := w.isLt; omega
    rcases split u with rfl | rfl
    · rcases split v with rfl | rfl
      · exact .refl _
      · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · rcases split v with rfl | rfl
      · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .refl _

private def linkDiagram : PresentedDiagram ab A where
  presentation := { graph := linkGraph, map := linkMap }
  connected := linkConnected
  rayLinksSimple := by
    letI : DecidableEq (RayPort linkGraph) := inferInstance
    unfold SimpleRayLinks
    decide

/-- The diagram `[a] — [b]`, linking `+c` to `−c`. -/
def link : DiagramOver (quotientOfRaw ab) A := presentedDiagramOver linkDiagram

/-- **Transported along the swap of occurrences**, the link's ends exchange their
labels: its first vertex now carries index `1`, and its second index `0`. -/
theorem link_transport_labels :
    (link.transport swapEquiv).diagram.presentation.map.vertex ⟨0, by decide⟩ = 1 ∧
      (link.transport swapEquiv).diagram.presentation.map.vertex ⟨1, by decide⟩ = 0 :=
  ⟨rfl, rfl⟩

/-- **And it stays ray-injective**, as every transported diagram does
(`DiagramOver.transport_rayInjective`). -/
theorem link_transport_rayInjective : DiagramRayInjective (link.transport swapEquiv) :=
  link.transport_rayInjective swapEquiv fun _ f g _ _ => Fin.ext (by
    have hf : f.val < 1 := f.isLt
    have hg : g.val < 1 := g.isLt
    omega)

/-! ## Transporting a diagram along all three changes -/

/-- `−p(x)`. -/
private def pn (x : Nat) : Term τ := .app (.colour false 0 (Or.inl rfl)) (fun _ => .var x)

/-- `+q(x)`. -/
private def qp (x : Nat) : Term τ := .app (.colour true 1 (Or.inr rfl)) (fun _ => .var x)

/-- `[−p(X), +q(Y)]`. -/
def leafP : RawStar τ := ⟨2, fun j => if j.val = 0 then pn 0 else qp 1⟩

/-- `[+q(X)]`. -/
def leafQ : RawStar τ := ⟨1, fun _ => qp 0⟩

/-- `[+q(Y), −p(X)]` renamed by the transposition of `X` and `Y`: `[+q(X), −p(Y)]`. -/
def leafPSwapped : RawStar τ := ⟨2, fun j => if j.val = 0 then qp 0 else pn 1⟩

/-- `[+p(X), −q(X)] + [−p(X), +q(Y)] + [+q(X)]`. -/
def tri : RawConstellation τ :=
  fun i => if i = 0 then some shared else if i = 1 then some leafP
    else if i = 2 then some leafQ else none

/-- `[+q(X)] + [−q(Z), +p(Z)] + [+q(X), −p(Y)]`: the occurrences rotated, the
first two stars' rays swapped, and each star's variables renamed on its own. -/
def tri' : RawConstellation τ :=
  fun i => if i = 0 then some leafQ else if i = 1 then some sharedSwapped
    else if i = 2 then some leafPSwapped else none

private theorem occurrence_tri {i : Nat} (h : (tri i).isSome) : i = 0 ∨ i = 1 ∨ i = 2 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : i = 2
      · exact Or.inr (Or.inr h2)
      · simp [tri, h0, h1, h2] at h

private theorem occurrence_tri' {i : Nat} (h : (tri' i).isSome) : i = 0 ∨ i = 1 ∨ i = 2 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : i = 2
      · exact Or.inr (Or.inr h2)
      · simp [tri', h0, h1, h2] at h

/-- The two rays of a two-ray star, swapped. -/
private def swapTwo : IndexBijection (Fin 2) (Fin 2) where
  forward j := ⟨1 - j.val, by have : j.val < 2 := j.isLt; omega⟩
  backward j := ⟨1 - j.val, by have : j.val < 2 := j.isLt; omega⟩
  leftInv j := Fin.ext (by have : j.val < 2 := j.isLt; change 1 - (1 - j.val) = j.val; omega)
  rightInv j := Fin.ext (by have : j.val < 2 := j.isLt; change 1 - (1 - j.val) = j.val; omega)

/-- `[−p(X), +q(Y)]` to `[+q(X), −p(Y)]`: the rays swap, and `X` and `Y` swap. -/
private def leafVariantMap : leafP.VariantMap leafPSwapped where
  rays := swapTwo
  permutation := swap01
  maps j := by
    have hj : j.val = 0 ∨ j.val = 1 := by have : j.val < 2 := j.isLt; omega
    change Term.rename swap01.forward (if j.val = 0 then pn 0 else qp 1) =
      if 1 - j.val = 0 then qp 0 else pn 1
    rcases hj with h | h <;> simp only [h] <;> rfl

/-- The occurrences rotate: `0 ↦ 1 ↦ 2 ↦ 0`. -/
private def rotate (i : tri.Occurrence) : tri'.Occurrence :=
  if i.val = 0 then ⟨1, rfl⟩ else if i.val = 1 then ⟨2, rfl⟩ else ⟨0, rfl⟩

private def unrotate (i : tri'.Occurrence) : tri.Occurrence :=
  if i.val = 0 then ⟨2, rfl⟩ else if i.val = 1 then ⟨0, rfl⟩ else ⟨1, rfl⟩

private def triStar : (i : tri.Occurrence) → (tri.starAt i).VariantMap (tri'.starAt (rotate i))
  | ⟨0, _⟩ => sharedVariantMap
  | ⟨1, _⟩ => leafVariantMap
  | ⟨2, _⟩ => RawStar.VariantMap.refl leafQ
  | ⟨n + 3, h⟩ => absurd h (by simp [tri])

/-- **The three changes at once**: the occurrences rotate, the rays of the first
two stars swap, and each star's variables are renamed by its own permutation. -/
def triEquiv : tri.PresentationEquiv tri' where
  occurrence :=
    { forward := rotate
      backward := unrotate
      leftInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_tri hi with rfl | rfl | rfl <;> rfl
      rightInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_tri' hi with rfl | rfl | rfl <;> rfl }
  star := triStar

private def B : Bool → Nat → Prop := fun _ _ => True

/-- `+p(X)` at the centre, to `−p(X)` at the first leaf. -/
private def pEdge : DependencyEdge tri B where
  source := 0
  target := 1
  left := ⟨2, shared.2, rfl, ⟨0, by decide⟩⟩
  right := ⟨2, leafP.2, rfl, ⟨0, by decide⟩⟩
  dual := ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), rfl⟩

/-- `+q(X)` at the second leaf, to `−q(X)` at the centre. -/
private def qEdge : DependencyEdge tri B where
  source := 2
  target := 0
  left := ⟨1, leafQ.2, rfl, ⟨0, by decide⟩⟩
  right := ⟨2, shared.2, rfl, ⟨1, by decide⟩⟩
  dual := ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), rfl⟩

/-- The centre, vertex `0`, between the two leaves. -/
private abbrev triGraph : FiniteMultigraph :=
  { vertexCount := 3
    edgeCount := 2
    source := fun f => if f.val = 0 then 0 else 2
    target := fun f => if f.val = 0 then 1 else 0 }

private theorem vertices (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  have : v.val < 3 := v.isLt
  rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 by omega) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem edges (f : Fin 2) : f = 0 ∨ f = 1 := by
  have : f.val < 2 := f.isLt
  rcases (show f.val = 0 ∨ f.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private def triMap : GraphHomomorphism tri B triGraph where
  vertex v := v.val
  vertexDefined v := by rcases vertices v with rfl | rfl | rfl <;> rfl
  edge f := if f.val = 0 then pEdge else qEdge
  preservesSource f := by rcases edges f with rfl | rfl <;> rfl
  preservesTarget f := by rcases edges f with rfl | rfl <;> rfl

private theorem toCentre (v : Fin 3) : triGraph.Walk v 0 := by
  rcases vertices v with rfl | rfl | rfl
  · exact .refl _
  · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  · exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)

private def triDiagram : PresentedDiagram tri B where
  presentation := { graph := triGraph, map := triMap }
  connected := ⟨by decide, fun u v => (toCentre u).trans (toCentre v).symm⟩
  rayLinksSimple := by
    letI : DecidableEq (RayPort triGraph) := inferInstance
    unfold SimpleRayLinks
    decide

/-- The diagram `[−p(X), +q(Y)] — [+p(X), −q(X)] — [+q(X)]`: the centre's two
rays, which share `X`, are linked to the two leaves; the first leaf's `+q(Y)` is
free. -/
def triangle : DiagramOver (quotientOfRaw tri) B := presentedDiagramOver triDiagram

theorem triangle_rayInjective : DiagramRayInjective triangle :=
  triangle.rayInjective_of_incidencePortInjective (by
    rintro ⟨f, side⟩ ⟨g, other⟩ h
    rcases edges f with rfl | rfl <;> rcases edges g with rfl | rfl
    all_goals cases side <;> cases other
    all_goals first
      | rfl
      | (exfalso; revert h; decide))

theorem triangle_correct : triangle.correct2022 :=
  triangle.correct2022_of_skeletons fun f => by rcases edges f with rfl | rfl <;> rfl

/-- The first leaf's `+q(Y)`. -/
def freeQ : RayPort triDiagram.presentation.graph := ⟨⟨1, by decide⟩, 1⟩

theorem freeQ_free : FreePort triangle freeQ := by
  refine ⟨(triangle.portAvailable_iff freeQ).mpr (by decide), ?_⟩
  rintro ⟨f, hf | hf⟩ <;> rcases edges f with rfl | rfl <;>
    exact absurd (congrArg (fun p => (p.vertex.val, p.position)) hf) (by decide)

/-- **The transported vertices carry the rotated occurrences.** -/
theorem triangle_transport_labels :
    (triangle.transport triEquiv).diagram.presentation.map.vertex ⟨0, by decide⟩ = 1 ∧
      (triangle.transport triEquiv).diagram.presentation.map.vertex ⟨1, by decide⟩ = 2 ∧
      (triangle.transport triEquiv).diagram.presentation.map.vertex ⟨2, by decide⟩ = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- **The transported edge ends sit at the swapped positions**: the centre's
`+p` and `−q` exchange positions `0` and `1`, and so do the first leaf's two rays;
the second leaf, with one ray, keeps its position. -/
theorem triangle_transport_ports :
    (triangle.transport triEquiv).diagram.presentation.leftPort ⟨0, by decide⟩ =
        ⟨⟨0, by decide⟩, 1⟩ ∧
      (triangle.transport triEquiv).diagram.presentation.rightPort ⟨0, by decide⟩ =
        ⟨⟨1, by decide⟩, 1⟩ ∧
      (triangle.transport triEquiv).diagram.presentation.leftPort ⟨1, by decide⟩ =
        ⟨⟨2, by decide⟩, 0⟩ ∧
      (triangle.transport triEquiv).diagram.presentation.rightPort ⟨1, by decide⟩ =
        ⟨⟨0, by decide⟩, 0⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The transported rays are renamed star by star**: the centre's `X` becomes
`Z`, while the first leaf's `X` becomes `Y`, so the `p`-link now joins `+p(Z)` to
`−p(Y)`, and the `q`-link joins `+q(X)` to `−q(Z)`. -/
theorem triangle_transport_values :
    ((triangle.transport triEquiv).diagram.presentation.map.edge ⟨0, by decide⟩).left.value =
        pv 1 ∧
      ((triangle.transport triEquiv).diagram.presentation.map.edge ⟨0, by decide⟩).right.value =
        pn 1 ∧
      ((triangle.transport triEquiv).diagram.presentation.map.edge ⟨1, by decide⟩).left.value =
        qp 0 ∧
      ((triangle.transport triEquiv).diagram.presentation.map.edge ⟨1, by decide⟩).right.value =
        qv 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The free ray moves with its star's ray bijection**: the first leaf's
`+q(Y)`, at position `1`, is now at position `0`. -/
theorem triangle_transport_freePort :
    ((triangle.transportFreePortBijection triEquiv).forward ⟨freeQ, freeQ_free⟩).val =
      ⟨⟨1, by decide⟩, 0⟩ :=
  rfl

/-- **Ray-injectivity and correctness are transported.** -/
theorem triangle_transport_rayInjective_correct :
    DiagramRayInjective (triangle.transport triEquiv) ∧
      (triangle.transport triEquiv).correct2022 :=
  ⟨triangle.transport_rayInjective triEquiv triangle_rayInjective,
    (triangle.transport_correct2022_iff triEquiv).mpr triangle_correct⟩

/-- **The free ray is renamed, its actualisation is not**: transported, the
first leaf's free `+q(Y)` becomes `+q(X)`, and every principal solution,
transported, actualises it to what the original solution gives `+q(Y)`. -/
theorem triangle_transport_freeRay :
    triangle.freeRayTerm ⟨freeQ, freeQ_free⟩ = ScopedTerm.fromTerm ⟨1, by decide⟩ (qp 1) ∧
      (triangle.transport triEquiv).freeRayTerm
          ((triangle.transportFreePortBijection triEquiv).forward ⟨freeQ, freeQ_free⟩) =
        ScopedTerm.fromTerm ⟨1, by decide⟩ (qp 0) ∧
      ∀ u : triangle.PrincipalProblemSolution,
        (u.transport triEquiv).actualisation
            ((triangle.transportFreePortBijection triEquiv).forward ⟨freeQ, freeQ_free⟩) =
          u.actualisation ⟨freeQ, freeQ_free⟩ :=
  ⟨triangle.freeRayTerm_eq _, (triangle.transport triEquiv).freeRayTerm_eq _,
    fun u => u.transport_actualisation triEquiv _⟩

/-- The centre of the triangle. -/
private abbrev centreVertex : Fin triangle.diagram.presentation.graph.vertexCount := ⟨0, by decide⟩

/-- **A principal solution of the triangle**: each star's `X` is the centre's,
and every other variable stays. -/
def principal : triangle.PrincipalProblemSolution where
  substitution v x := if x = 0 then .var centreVertex 0 else .var v x
  solves f := by rcases edges f with rfl | rfl <;> rfl
  principal η hη := by
    have e01 : η centreVertex 0 = η ⟨1, by decide⟩ 0 := by
      have h := hη ⟨0, by decide⟩
      change ScopedTerm.app (.plain 0) (fun _ => η centreVertex 0) =
        ScopedTerm.app (.plain 0) (fun _ => η ⟨1, by decide⟩ 0) at h
      injection h with _ hargs
      exact congrFun hargs ⟨0, by decide⟩
    have e20 : η ⟨2, by decide⟩ 0 = η centreVertex 0 := by
      have h := hη ⟨1, by decide⟩
      change ScopedTerm.app (.plain 1) (fun _ => η ⟨2, by decide⟩ 0) =
        ScopedTerm.app (.plain 1) (fun _ => η centreVertex 0) at h
      injection h with _ hargs
      exact congrFun hargs ⟨0, by decide⟩
    refine ⟨η, fun v x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      change η v 0 = η centreVertex 0
      rcases vertices v with rfl | rfl | rfl
      · rfl
      · exact e01.symm
      · exact e20
    · change η v x = ScopedTerm.subst η (if x = 0 then _ else _)
      rw [ite_eq_right hx]
      rfl

/-- **With an explicit principal solution**: the first leaf's `Y` is constrained
by nothing, so the free `+q(Y)` actualises to itself; transported, it is `+q(X)`,
and the transported solution actualises it to the same `+q(Y)`. -/
theorem triangle_principal_actualisation :
    principal.actualisation ⟨freeQ, freeQ_free⟩ = ScopedTerm.fromTerm ⟨1, by decide⟩ (qp 1) ∧
      (principal.transport triEquiv).actualisation
          ((triangle.transportFreePortBijection triEquiv).forward ⟨freeQ, freeQ_free⟩) =
        ScopedTerm.fromTerm ⟨1, by decide⟩ (qp 1) := by
  have h : principal.actualisation ⟨freeQ, freeQ_free⟩ =
      ScopedTerm.fromTerm ⟨1, by decide⟩ (qp 1) := by
    unfold DiagramOver.PrincipalProblemSolution.actualisation
    rw [(triangle_transport_freeRay).1]
    rfl
  exact ⟨h, (principal.transport_actualisation triEquiv _).trans h⟩

/-- **The triangle's class is transported with it**: transporting its class along
`triEquiv` gives the class of the transported triangle, computed above, and so
does transporting the class of any α-renamed presentation of it. -/
theorem triangle_class_transport (ρ : Nat → VariablePermutation) :
    SourceDiagram.transport triEquiv (sourceDiagramOf triangle) =
        sourceDiagramOf (triangle.transport triEquiv) ∧
      SourceDiagram.transport triEquiv
          (sourceDiagramOf ({ raw := renameRawConstellation ρ tri
                              identifies := quotientOfRaw_rename tri ρ
                              diagram := triDiagram.rename tri B ρ } :
            DiagramOver (quotientOfRaw tri) B)) =
        sourceDiagramOf (triangle.transport triEquiv) := by
  have h := SourceDiagram.transport_presented triEquiv triDiagram
  refine ⟨h, ?_⟩
  rw [renamedDiagram_eq B ρ triDiagram]
  exact h

/-! ## Codes -/

/-- **The link's code**: two vertices and one edge, from vertex `0` to vertex `1`,
on the occurrences `0` and `1`, at ray position `0` at both ends. -/
theorem link_code : linkDiagram.code = [2, 1, 0, 1, 0, 1, 0, 0] := rfl

/-- **The triangle's code, and its transport's**: the same graph, the occurrences
rotated, and the swapped ray positions at the centre and the first leaf. -/
theorem triangle_codes :
    triDiagram.code = [3, 2, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 1] ∧
      (triEquiv.presentedDiagram triDiagram).code = [3, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 1, 0] :=
  ⟨rfl, rfl⟩

/-! ## Cycles -/

/-- `+q(Y)` at the first leaf, to `−q(X)` at the centre: a second link between
them, by other rays. -/
private def qBack : DependencyEdge tri B where
  source := 1
  target := 0
  left := ⟨2, leafP.2, rfl, ⟨1, by decide⟩⟩
  right := ⟨2, shared.2, rfl, ⟨1, by decide⟩⟩
  dual := ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 0), rfl⟩

/-- **The triangle's dependency graph has a cycle, and so does its transport's**:
the centre's `+p(X)` to the first leaf's `−p(X)`, then the leaf's `+q(Y)` back to
the centre's `−q(X)`, a closed walk that never traverses a link back
(`DependencyAcyclic.presentationEquiv_iff`). -/
theorem triangle_not_acyclic : ¬ DependencyAcyclic tri B ∧ ¬ DependencyAcyclic tri' B := by
  have h : ¬ DependencyAcyclic tri B := fun hacyclic =>
    hacyclic ⟨pEdge, false⟩ ⟨qBack, false⟩
      (.cons rfl (fun hrev => absurd hrev.2.1 (by decide)) (.single _)) rfl
  exact ⟨h, fun h' => h ((DependencyAcyclic.presentationEquiv_iff triEquiv).mpr h')⟩

end TranscendentalSyntax.SourceStellar.ConstellationPresentations
