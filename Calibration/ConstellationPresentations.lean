import TranscendentalSyntax.PresentationTransport

/-!
# Equivalent presentations of a constellation

A calibration of `RawConstellation.PresentationEquiv` (#135, gate 1), on the two
ground stars `a = [+c]` and `b = [−c]`:
- **Occurrences can be reindexed.** `[a] + [b]` and `[b] + [a]` are equivalent
  presentations (`swap_equivalent`) of different constellations (`swap_ne`).
- **Duplicates are kept.** `[a] + [a]` is not equivalent to `[a]`
  (`duplicate_not_equivalent`): an equivalence matches occurrences one to one,
  so the multiplicity that thesis §52.3 counts is preserved.
- **Rays can be reindexed.** The one-star constellations `[+c, −c]` and
  `[−c, +c]` are equivalent (`rays_equivalent`) and different (`rays_ne`).
- **One permutation serves the whole star.** `[+p(X), −q(X)]` is a variant of
  `[−q(Z), +p(Z)]` (`sharedVariantMap`), but not of `[−q(Z), +p(W)]`
  (`shared_not_variant_unshared`): the variables shared between rays are kept.
- **The empty star is an occurrence** (`emptyStar_not_equivalent`).
- **Diagrams are transported.** The link `[a] — [b]`, transported along the swap
  of occurrences, exchanges its ends' labels (`link_transport_labels`) and stays
  ray-injective (`link_transport_rayInjective`).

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

end TranscendentalSyntax.SourceStellar.ConstellationPresentations
