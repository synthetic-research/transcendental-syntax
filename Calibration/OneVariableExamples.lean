import Calibration.ExecutionMultiplicity
import TranscendentalSyntax.ExecutionOneVariable

/-!
# Entries of classes whose rays share one variable

Calibrations of `ExecutionOneVariable` (#135, the plan for ES2022 Thm 4.19).

- **Thesis §52.3's `[X, +c(X)] + [−c(X)] + [−c(X)]`** (`ExecutionMultiplicity`). Its
  rays `X`, `+c(X)` and `−c(X)` have the one variable `X` (`multiplicity_oneVariable`),
  and its links join `+c(X)` and `−c(X)`, whose colour-erased terms are both `c(X)`
  (`multiplicity_equalLinked`). The free ray of each class is `X`, so each entry is
  `[X]` (`multiplicity_entry_X`), as `ExecutionMultiplicity.rayInjectiveExecution_eq_X`
  proves with its own principal unifier.
- **A path of three stars,** `Φ = [a(X), +d(X)] + [−d(X), −e(X)] + [+e(X), f(X)]`, with
  `B = {±d, ±e}`. Every ray with a colour in `B` has one partner (`path_uniquePartners`)
  with the same colour-erased term (`path_equalLinked`), and every ray has the one
  variable `X` (`path_oneVariable`). The class of the whole path, #202's component
  diagram (`pathClass`), has the free rays `a(X)` and `f(X)`
  (`path_freePort_iff`), so its entry is `[a(X), f(X)]` (`path_entry`): the shape of
  the axiom–cut–axiom class of Lemma 4.18's ax/cut case.
- **Two free rays with one value** (#209's review), `Ψ = [a(X), +d(X)] + [−d(X), a(X)]`.
  Its links are unique and equal, and its rays have the one variable `X`
  (`repeated_uniquePartners`, `repeated_equalLinked`, `repeated_oneVariable`). The
  constructed component class (`repeatedClass`) has two free ports, the two copies of
  `a(X)` (`repeated_freePort_iff`), so its entry is `[a(X), a(X)]` (`repeated_entry`). That
  is not `[a(X)]` (`starAA_ne_single`): the entry keeps the free ports, not their distinct
  values. No census shows that this class is the only one.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`.
-/

namespace TranscendentalSyntax.SourceStellar.OneVariableExamples

/-! ## Thesis §52.3 -/

section Multiplicity

open ExecutionMultiplicity

/-- Every ray of `[X, +c(X)] + [−c(X)] + [−c(X)]` is `X`, `+c(X)` or `−c(X)`. -/
private theorem multiplicity_ray {i : Nat} (r : IndexedRay Φ i) :
    r.value = X ∨ r.value = plus ∨ r.value = minus := by
  by_cases h0 : i = 0
  · subst h0
    have hs : Φ 0 = some ⟨2, centre⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φ 0 :=
      { count := 2, star := centre, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · left
      change centre ⟨r.index.val, hb⟩ = X
      simp [centre, hz]
    · right; left
      change centre ⟨r.index.val, hb⟩ = plus
      simp [centre, hz]
  · by_cases h12 : i = 1 ∨ i = 2
    · have hs : Φ i = some ⟨1, negative⟩ := by simp [Φ, h0, h12]
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hb : r.index.val < 1 := by omega
      let s : IndexedRay Φ i :=
        { count := 1, star := negative, found := hs, index := ⟨r.index.val, hb⟩ }
      rw [IndexedRay.value_eq_of_position r s rfl]
      right; right
      rfl
    · have hn : Φ i = none := by simp [Φ, h0, h12]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- `X`, `+c(X)` and `−c(X)` have the variable `X`, and no other. -/
private theorem multiplicity_vars {t : Term σ} (ht : t = X ∨ t = plus ∨ t = minus) :
    t.HasVar 0 ∧ ∀ x, t.HasVar x → x = 0 := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨rfl, fun x hx => hx.symm⟩
  · exact ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun x ⟨_, hx⟩ => hx.symm⟩
  · exact ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun x ⟨_, hx⟩ => hx.symm⟩

/-- **Every ray has the one variable `X`.** -/
theorem multiplicity_oneVariable : Φ.OneVariable :=
  fun r => multiplicity_vars (multiplicity_ray r)

/-- **Linked rays have the colour-erased term `c(X)`**: the ray `X` has no colour, so a
link joins two of `+c(X)` and `−c(X)`. -/
theorem multiplicity_equalLinked : Φ.EqualLinked C := by
  intro i j s s' hd
  have hund : ∀ {t : Term σ}, (t = X ∨ t = plus ∨ t = minus) → HasSelectedColour C t →
      Term.underlying t = .app (.plain 0) (fun _ => X) := by
    intro t ht hsel
    rcases ht with rfl | rfl | rfl
    · exact hsel.elim
    · rfl
    · rfl
  rw [hund (multiplicity_ray s) hd.1, hund (multiplicity_ray s') hd.2.1]

/-- The one free port of each class's diagram, in order. -/
private def multiplicityOrder (first : Bool) :
    IndexBijection (Fin 1)
      {p : RayPort (diagram first).diagram.presentation.graph // FreePort (diagram first) p} where
  forward _ := ⟨⟨(0 : Fin 2), 0⟩, xFree first⟩
  backward _ := 0
  leftInv i := Fin.ext (by have := i.isLt; omega)
  rightInv p := Subtype.ext (onlyFree first p.val p.property).symm

/-- **Each entry is `[X]`**, from the general lemma: the class's one free ray is `X`. -/
theorem multiplicity_entry_X
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) C) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨1, fun _ => X⟩ := by
  obtain ⟨b, rfl⟩ : ∃ b, correctSaturated b = d := ⟨_, classesBijectionBool.rightInv d⟩
  exact rayInjectiveExecution_oneVariable_eq hMGU (diagram b) rfl multiplicity_oneVariable
    multiplicity_equalLinked (fun _ => X) (multiplicityOrder b)
    (fun _ => (diagram b).freeRayValue_witness (freeRay b))

end Multiplicity

/-! ## A path of three stars -/

section Path

/-- Unary symbols: `a` (`0`) and `f` (`1`) are plain, and `d` (`2`) and `e` (`3`) are
colours. -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 2 ∨ f = 3

/-- The selection `{±d, ±e}`. -/
def Sel : Bool → Nat → Prop := fun _ f => f = 2 ∨ f = 3

/-- The variable `X`. -/
def X : Term σ := .var 0

/-- A plain symbol applied to `X`. -/
def plainX (f : Nat) : Term σ := .app (.plain f) (fun _ => X)

/-- `±d(X)`. -/
def dX (p : Bool) : Term σ := .app (.colour p 2 (Or.inl rfl)) (fun _ => X)

/-- `±e(X)`. -/
def eX (p : Bool) : Term σ := .app (.colour p 3 (Or.inr rfl)) (fun _ => X)

/-- The rays, by star and position: `[a(X), +d(X)]`, `[−d(X), −e(X)]`, `[+e(X), f(X)]`. -/
def ray : Nat → Nat → Term σ
  | 0, 0 => plainX 0
  | 0, _ => dX true
  | 1, 0 => dX false
  | 1, _ => eX false
  | _, 0 => eX true
  | _, _ => plainX 1

/-- `Φ = [a(X), +d(X)] + [−d(X), −e(X)] + [+e(X), f(X)]`. -/
def Φ : RawConstellation σ := fun i => if i < 3 then some ⟨2, fun j => ray i j.val⟩ else none

theorem Φ_of_lt {i : Nat} (hi : i < 3) : Φ i = some ⟨2, fun j => ray i j.val⟩ := by
  simp [Φ, hi]

/-- The ray at a star and a position. -/
def canon (i n : Nat) (hi : i < 3) (hn : n < 2) : IndexedRay Φ i :=
  { count := 2, star := fun j => ray i j.val, found := Φ_of_lt hi, index := ⟨n, hn⟩ }

/-- **Every ray is at a star below 3 and a position below 2.** -/
theorem ray_cases {i : Nat} (r : IndexedRay Φ i) :
    i < 3 ∧ r.index.val < 2 ∧ r.value = ray i r.index.val := by
  have hi : i < 3 := by
    by_cases h : i < 3
    · exact h
    · have hf := r.found
      simp [Φ, h] at hf
  have hc : r.count = 2 :=
    congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (Φ_of_lt hi)))
  have hb : r.index.val < 2 := by omega
  exact ⟨hi, hb, IndexedRay.value_eq_of_position r (canon i r.index.val hi hb) rfl⟩

/-- The six rays. -/
def RayKind (i n : Nat) : Prop := i < 3 ∧ n < 2

/-- The two links, `+d(X)` to `−d(X)` and `−e(X)` to `+e(X)`, in either orientation. -/
def LinkKind (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 1 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 1) ∨
    (i = 1 ∧ n = 1 ∧ j = 2 ∧ m = 0) ∨ (i = 2 ∧ n = 0 ∧ j = 1 ∧ m = 1)

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
private theorem dual_heads {S : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : σ.colourable k} {hk' : σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual S (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- A plain symbol applied to `X` has no selected colour. -/
private theorem not_selected_plainX {S : Bool → Nat → Prop} (f : Nat) :
    ¬ HasSelectedColour S (plainX f) := by
  rintro ⟨_, h⟩
  exact h

/-- **Two rays are dual for `{±d, ±e}` exactly when they form one of the two links.** -/
theorem dual_iff_linkKind {i n j m : Nat} (hl : RayKind i n) (hr : RayKind j m) :
    Dual Sel (ray i n) (ray j m) ↔ LinkKind i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> rcases hm' with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold LinkKind; decide,
        fun _ => ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun _ => by unfold LinkKind; decide,
        fun _ => ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun h => absurd (dual_heads h).1 (by decide),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd (dual_heads h).2 (by decide),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_plainX _),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_plainX _),
        fun h => absurd h (by unfold LinkKind; decide)⟩

/-- Dual rays of `Φ` form a link. -/
theorem linkKind_of_dual {i j : Nat} {r : IndexedRay Φ i} {s : IndexedRay Φ j}
    (hd : Dual Sel r.value s.value) : LinkKind i r.index.val j s.index.val := by
  obtain ⟨hi, hn, hrv⟩ := ray_cases r
  obtain ⟨hj, hm, hsv⟩ := ray_cases s
  rw [hrv, hsv] at hd
  exact (dual_iff_linkKind ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd

/-- **Every ray has the one variable `X`.** -/
theorem path_oneVariable : Φ.OneVariable := by
  intro i r
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [hv]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with h | h <;> rw [h] <;>
    exact ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun x ⟨_, hx⟩ => hx.symm⟩

/-- **Linked rays have one colour-erased term**: `d(X)` for the first link, `e(X)` for
the second. -/
theorem path_equalLinked : Φ.EqualLinked Sel := by
  intro i j s s' hd
  have hk := linkKind_of_dual hd
  rw [(ray_cases s).2.2, (ray_cases s').2.2]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- **Bounded support**: the stars are at `0`, `1` and `2`. -/
theorem path_supportBelow : Φ.SupportBelow 3 := by
  intro i hi
  by_cases h : i < 3
  · exact h
  · simp [Φ, h] at hi

/-- **Every ray with a colour in `{±d, ±e}` has one partner.** -/
theorem path_uniquePartners : Φ.UniquePartners Sel := by
  intro i r hsel
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  -- The partner's star and position, from the link kind.
  have hex : ∃ j m, j < 3 ∧ m < 2 ∧ LinkKind i r.index.val j m := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hn' with h | h
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_plainX 0)
    · exact ⟨1, 0, by decide, by decide, by unfold LinkKind; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold LinkKind; omega⟩
    · exact ⟨2, 0, by decide, by decide, by unfold LinkKind; omega⟩
    · exact ⟨1, 1, by decide, by decide, by unfold LinkKind; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_plainX 1)
  obtain ⟨j, m, hj, hm, hk⟩ := hex
  refine ⟨j, canon j m hj hm, ?_, fun j' s' hd' => ?_⟩
  · rw [hv]
    exact (dual_iff_linkKind ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk
  · have hk' := linkKind_of_dual hd'
    change j' = j ∧ s'.index.val = m
    unfold LinkKind at hk hk'
    omega

/-- The star `0` is present. -/
theorem path_zero : (Φ 0).isSome := rfl

/-- **The class of the whole path**: #202's diagram of the component of `[a(X), +d(X)]`,
correct by equal links. -/
noncomputable def pathClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) Sel :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver
      (Φ.componentDiagram 3 0 path_supportBelow path_uniquePartners path_zero)),
    Φ.componentDiagram_rayInjective path_supportBelow path_uniquePartners path_zero⟩,
    Φ.componentDiagram_saturated path_supportBelow path_uniquePartners path_zero,
    Φ.componentDiagram_correct path_supportBelow path_uniquePartners
      path_equalLinked.renamingLinked path_zero⟩

/-- The diagram of `pathClass`. -/
noncomputable abbrev pathDiagram : DiagramOver (quotientOfRaw Φ) Sel :=
  presentedDiagramOver (Φ.componentDiagram 3 0 path_supportBelow path_uniquePartners path_zero)

theorem zero_mem : 0 ∈ Φ.component Sel 3 0 := Φ.self_mem_component path_supportBelow path_zero

theorem one_mem : 1 ∈ Φ.component Sel 3 0 := by
  have hd : Dual Sel (canon 0 1 (by decide) (by decide)).value
      (canon 1 0 (by decide) (by decide)).value :=
    (dual_iff_linkKind (i := 0) (n := 1) (j := 1) (m := 0) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩).mpr (by unfold LinkKind; decide)
  exact Φ.mem_component_of_linked path_supportBelow zero_mem ⟨_, _, hd⟩

theorem two_mem : 2 ∈ Φ.component Sel 3 0 := by
  have hd : Dual Sel (canon 1 1 (by decide) (by decide)).value
      (canon 2 0 (by decide) (by decide)).value :=
    (dual_iff_linkKind (i := 1) (n := 1) (j := 2) (m := 0) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩).mpr (by unfold LinkKind; decide)
  exact Φ.mem_component_of_linked path_supportBelow one_mem ⟨_, _, hd⟩

/-- The vertices of `[a(X), +d(X)]` and `[+e(X), f(X)]`. -/
noncomputable abbrev v0 : Fin (Φ.component Sel 3 0).length := Φ.componentVertex 3 0 zero_mem
noncomputable abbrev v2 : Fin (Φ.component Sel 3 0).length := Φ.componentVertex 3 0 two_mem

theorem label_v0 : pathDiagram.diagram.presentation.map.vertex v0 = 0 :=
  Φ.componentVertex_label zero_mem

theorem label_v2 : pathDiagram.diagram.presentation.map.vertex v2 = 2 :=
  Φ.componentVertex_label two_mem

theorem v0_ne_v2 : v0 ≠ v2 := by
  intro h
  have h' := congrArg pathDiagram.diagram.presentation.map.vertex h
  rw [label_v0, label_v2] at h'
  exact absurd h' (by decide)

/-- A vertex labelled by the star `0` is `v0`, and one labelled `2` is `v2`. -/
theorem eq_v0 {v : Fin (Φ.component Sel 3 0).length}
    (h : pathDiagram.diagram.presentation.map.vertex v = 0) : v = v0 :=
  Φ.component_vertex_inj (h.trans label_v0.symm)

theorem eq_v2 {v : Fin (Φ.component Sel 3 0).length}
    (h : pathDiagram.diagram.presentation.map.vertex v = 2) : v = v2 :=
  Φ.component_vertex_inj (h.trans label_v2.symm)

/-- A ray at a star, as a ray at a vertex labelled by that star. -/
private def atLabel {i j : Nat} (h : j = i) (r : IndexedRay Φ i) : IndexedRay Φ j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- The rays with no colour in `{±d, ±e}` are `a(X)` and `f(X)`. -/
private theorem unselected_ray {i : Nat} (r : IndexedRay Φ i)
    (h : ¬ HasSelectedColour Sel r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 2 ∧ r.index.val = 1) := by
  obtain ⟨hi, hn, hv⟩ := ray_cases r
  rw [hv] at h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hn' with h' | h' <;> rw [h'] at h
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl (Or.inl rfl)) h
  · exact absurd (Or.inl (Or.inl rfl)) h
  · exact absurd (Or.inl (Or.inr rfl)) h
  · exact absurd (Or.inl (Or.inr rfl)) h
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the path's diagram is free exactly when it is `a(X)` or `f(X)`.** -/
theorem path_freePort_iff (p : RayPort pathDiagram.diagram.presentation.graph) :
    FreePort pathDiagram p ↔
      (p.vertex = v0 ∧ p.position = 0) ∨ (p.vertex = v2 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := pathDiagram.rawRayAtAvailablePort p hp.1
    have hsel := (Φ.componentDiagram_freePort_iff path_supportBelow path_uniquePartners
      path_zero p r hr).mp hp
    rcases unselected_ray r hsel with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · exact .inl ⟨eq_v0 hi, hr ▸ hn⟩
    · exact .inr ⟨eq_v2 hi, hr ▸ hn⟩
  · rintro (⟨hv, hpos⟩ | ⟨hv, hpos⟩)
    · obtain ⟨w, k⟩ := p
      change w = v0 at hv
      change k = 0 at hpos
      subst hv hpos
      exact (Φ.componentDiagram_freePort_iff path_supportBelow path_uniquePartners path_zero
        ⟨v0, 0⟩ (atLabel label_v0 (canon 0 0 (by decide) (by decide))) rfl).mpr
        (not_selected_plainX 0)
    · obtain ⟨w, k⟩ := p
      change w = v2 at hv
      change k = 1 at hpos
      subst hv hpos
      exact (Φ.componentDiagram_freePort_iff path_supportBelow path_uniquePartners path_zero
        ⟨v2, 1⟩ (atLabel label_v2 (canon 2 1 (by decide) (by decide))) rfl).mpr
        (not_selected_plainX 1)

/-- The free port `a(X)`. -/
noncomputable def portA :
    {p : RayPort pathDiagram.diagram.presentation.graph // FreePort pathDiagram p} :=
  ⟨⟨v0, 0⟩, (path_freePort_iff _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `f(X)`. -/
noncomputable def portF :
    {p : RayPort pathDiagram.diagram.presentation.graph // FreePort pathDiagram p} :=
  ⟨⟨v2, 1⟩, (path_freePort_iff _).mpr (.inr ⟨rfl, rfl⟩)⟩

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

open Classical in
/-- The free ports of the path's diagram, `a(X)` first. -/
noncomputable def pathOrder :
    IndexBijection (Fin 2)
      {p : RayPort pathDiagram.diagram.presentation.graph // FreePort pathDiagram p} where
  forward j := if j.val = 0 then portA else portF
  backward p := if p.val.vertex = v0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm v0_ne_v2)
  rightInv p := by
    rcases (path_freePort_iff p.val).mp p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩
    · have hb : (if p.val.vertex = v0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hv h
      show (if (if p.val.vertex = v0 then (0 : Fin 2) else 1).val = 0 then portA else portF) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = v0 at hv
      change k = 0 at hpos
      subst hv hpos
      rfl
    · have hne : p.val.vertex ≠ v0 := hv ▸ Ne.symm v0_ne_v2
      have hb : (if p.val.vertex = v0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = v0 then (0 : Fin 2) else 1).val = 0 then portA else portF) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = v2 at hv
      change k = 1 at hpos
      subst hv hpos
      rfl

/-- The star `[a(X), f(X)]`. -/
def starAF : Star σ 2 := fun j => if j.val = 0 then plainX 0 else plainX 1

/-- **The entry of the whole path is `[a(X), f(X)]`**: its free rays, by the general
lemma. -/
theorem path_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU pathClass = Quotient.mk _ ⟨2, starAF⟩ := by
  refine rayInjectiveExecution_oneVariable_eq hMGU pathDiagram rfl path_oneVariable
    path_equalLinked starAF pathOrder fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · exact pathDiagram.freeRayValue_eq portA
      (atLabel label_v0 (canon 0 0 (by decide) (by decide))) rfl
  · exact pathDiagram.freeRayValue_eq portF
      (atLabel label_v2 (canon 2 1 (by decide) (by decide))) rfl

end Path

/-! ## Two free rays with one value -/

section Repeated

/-- The rays, by star and position: `[a(X), +d(X)]` and `[−d(X), a(X)]`. -/
def repeatedRay : Nat → Nat → Term σ
  | 0, 0 => plainX 0
  | 0, _ => dX true
  | _, 0 => dX false
  | _, _ => plainX 0

/-- `Ψ = [a(X), +d(X)] + [−d(X), a(X)]`, with `{±d, ±e}`: its free rays are two copies of
`a(X)`. -/
def Ψ : RawConstellation σ :=
  fun i => if i < 2 then some ⟨2, fun j => repeatedRay i j.val⟩ else none

theorem Ψ_of_lt {i : Nat} (hi : i < 2) : Ψ i = some ⟨2, fun j => repeatedRay i j.val⟩ := by
  simp [Ψ, hi]

/-- The ray of `Ψ` at a star and a position. -/
def canonΨ (i n : Nat) (hi : i < 2) (hn : n < 2) : IndexedRay Ψ i :=
  { count := 2, star := fun j => repeatedRay i j.val, found := Ψ_of_lt hi, index := ⟨n, hn⟩ }

/-- **Every ray of `Ψ` is at a star below 2 and a position below 2.** -/
theorem repeated_ray_cases {i : Nat} (r : IndexedRay Ψ i) :
    i < 2 ∧ r.index.val < 2 ∧ r.value = repeatedRay i r.index.val := by
  have hi : i < 2 := by
    by_cases h : i < 2
    · exact h
    · have hf := r.found
      simp [Ψ, h] at hf
  have hc : r.count = 2 :=
    congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (Ψ_of_lt hi)))
  have hb : r.index.val < 2 := by omega
  exact ⟨hi, hb, IndexedRay.value_eq_of_position r (canonΨ i r.index.val hi hb) rfl⟩

/-- The one link, `+d(X)` to `−d(X)`, in either orientation. -/
def RepeatedLink (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 1 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 1)

/-- **Two rays of `Ψ` are dual for `{±d, ±e}` exactly when they form the link.** -/
theorem repeated_dual_iff {i n j m : Nat} (hl : i < 2 ∧ n < 2) (hr : j < 2 ∧ m < 2) :
    Dual Sel (repeatedRay i n) (repeatedRay j m) ↔ RepeatedLink i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hn' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;> rcases hm' with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold RepeatedLink; decide,
        fun _ => ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun h => absurd (dual_heads h).1 (by decide),
        fun h => absurd h (by unfold RepeatedLink; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_plainX _),
        fun h => absurd h (by unfold RepeatedLink; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_plainX _),
        fun h => absurd h (by unfold RepeatedLink; decide)⟩

/-- Dual rays of `Ψ` form the link. -/
theorem repeatedLink_of_dual {i j : Nat} {r : IndexedRay Ψ i} {s : IndexedRay Ψ j}
    (hd : Dual Sel r.value s.value) : RepeatedLink i r.index.val j s.index.val := by
  obtain ⟨hi, hn, hrv⟩ := repeated_ray_cases r
  obtain ⟨hj, hm, hsv⟩ := repeated_ray_cases s
  rw [hrv, hsv] at hd
  exact (repeated_dual_iff ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd

/-- **Every ray of `Ψ` has the one variable `X`.** -/
theorem repeated_oneVariable : Ψ.OneVariable := by
  intro i r
  obtain ⟨hi, hn, hv⟩ := repeated_ray_cases r
  rw [hv]
  have hi' : i = 0 ∨ i = 1 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hn' with h | h <;> rw [h] <;>
    exact ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun x ⟨_, hx⟩ => hx.symm⟩

/-- **The link joins two rays with the colour-erased term `d(X)`.** -/
theorem repeated_equalLinked : Ψ.EqualLinked Sel := by
  intro i j s s' hd
  have hk := repeatedLink_of_dual hd
  rw [(repeated_ray_cases s).2.2, (repeated_ray_cases s').2.2]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- **Bounded support**: the stars are at `0` and `1`. -/
theorem repeated_supportBelow : Ψ.SupportBelow 2 := by
  intro i hi
  by_cases h : i < 2
  · exact h
  · simp [Ψ, h] at hi

/-- **Every ray of `Ψ` with a colour in `{±d, ±e}` has one partner.** -/
theorem repeated_uniquePartners : Ψ.UniquePartners Sel := by
  intro i r hsel
  obtain ⟨hi, hn, hv⟩ := repeated_ray_cases r
  have hex : ∃ j m, j < 2 ∧ m < 2 ∧ RepeatedLink i r.index.val j m := by
    have hi' : i = 0 ∨ i = 1 := by omega
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hn' with h | h
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_plainX 0)
    · exact ⟨1, 0, by decide, by decide, by unfold RepeatedLink; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold RepeatedLink; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_plainX 0)
  obtain ⟨j, m, hj, hm, hk⟩ := hex
  refine ⟨j, canonΨ j m hj hm, ?_, fun j' s' hd' => ?_⟩
  · rw [hv]
    exact (repeated_dual_iff ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk
  · have hk' := repeatedLink_of_dual hd'
    change j' = j ∧ s'.index.val = m
    unfold RepeatedLink at hk hk'
    omega

/-- The star `0` of `Ψ` is present. -/
theorem repeated_zero : (Ψ 0).isSome := rfl

/-- **The class of both stars**: #202's diagram of the component of `[a(X), +d(X)]`. -/
noncomputable def repeatedClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) Sel :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver
      (Ψ.componentDiagram 2 0 repeated_supportBelow repeated_uniquePartners repeated_zero)),
    Ψ.componentDiagram_rayInjective repeated_supportBelow repeated_uniquePartners
      repeated_zero⟩,
    Ψ.componentDiagram_saturated repeated_supportBelow repeated_uniquePartners repeated_zero,
    Ψ.componentDiagram_correct repeated_supportBelow repeated_uniquePartners
      repeated_equalLinked.renamingLinked repeated_zero⟩

/-- The diagram of `repeatedClass`. -/
noncomputable abbrev repeatedDiagram : DiagramOver (quotientOfRaw Ψ) Sel :=
  presentedDiagramOver
    (Ψ.componentDiagram 2 0 repeated_supportBelow repeated_uniquePartners repeated_zero)

theorem repeated_zero_mem : 0 ∈ Ψ.component Sel 2 0 :=
  Ψ.self_mem_component repeated_supportBelow repeated_zero

theorem repeated_one_mem : 1 ∈ Ψ.component Sel 2 0 := by
  have hd : Dual Sel (canonΨ 0 1 (by decide) (by decide)).value
      (canonΨ 1 0 (by decide) (by decide)).value :=
    (repeated_dual_iff (i := 0) (n := 1) (j := 1) (m := 0) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩).mpr (by unfold RepeatedLink; decide)
  exact Ψ.mem_component_of_linked repeated_supportBelow repeated_zero_mem ⟨_, _, hd⟩

/-- The vertices of `[a(X), +d(X)]` and `[−d(X), a(X)]`. -/
noncomputable abbrev w0 : Fin (Ψ.component Sel 2 0).length :=
  Ψ.componentVertex 2 0 repeated_zero_mem
noncomputable abbrev w1 : Fin (Ψ.component Sel 2 0).length :=
  Ψ.componentVertex 2 0 repeated_one_mem

theorem label_w0 : repeatedDiagram.diagram.presentation.map.vertex w0 = 0 :=
  Ψ.componentVertex_label repeated_zero_mem

theorem label_w1 : repeatedDiagram.diagram.presentation.map.vertex w1 = 1 :=
  Ψ.componentVertex_label repeated_one_mem

theorem w0_ne_w1 : w0 ≠ w1 := by
  intro h
  have h' := congrArg repeatedDiagram.diagram.presentation.map.vertex h
  rw [label_w0, label_w1] at h'
  exact absurd h' (by decide)

/-- A vertex labelled by the star `0` is `w0`, and one labelled `1` is `w1`. -/
theorem eq_w0 {v : Fin (Ψ.component Sel 2 0).length}
    (h : repeatedDiagram.diagram.presentation.map.vertex v = 0) : v = w0 :=
  Ψ.component_vertex_inj (h.trans label_w0.symm)

theorem eq_w1 {v : Fin (Ψ.component Sel 2 0).length}
    (h : repeatedDiagram.diagram.presentation.map.vertex v = 1) : v = w1 :=
  Ψ.component_vertex_inj (h.trans label_w1.symm)

/-- A ray of `Ψ` at a star, as a ray at a vertex labelled by that star. -/
private def atLabelΨ {i j : Nat} (h : j = i) (r : IndexedRay Ψ i) : IndexedRay Ψ j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- The rays of `Ψ` with no colour in `{±d, ±e}` are its two copies of `a(X)`. -/
private theorem repeated_unselected_ray {i : Nat} (r : IndexedRay Ψ i)
    (h : ¬ HasSelectedColour Sel r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 1 ∧ r.index.val = 1) := by
  obtain ⟨hi, hn, hv⟩ := repeated_ray_cases r
  rw [hv] at h
  have hi' : i = 0 ∨ i = 1 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hn' with h' | h' <;> rw [h'] at h
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl (Or.inl rfl)) h
  · exact absurd (Or.inl (Or.inl rfl)) h
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the diagram is free exactly when it is one of the two copies of `a(X)`.** -/
theorem repeated_freePort_iff (p : RayPort repeatedDiagram.diagram.presentation.graph) :
    FreePort repeatedDiagram p ↔
      (p.vertex = w0 ∧ p.position = 0) ∨ (p.vertex = w1 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := repeatedDiagram.rawRayAtAvailablePort p hp.1
    have hsel := (Ψ.componentDiagram_freePort_iff repeated_supportBelow repeated_uniquePartners
      repeated_zero p r hr).mp hp
    rcases repeated_unselected_ray r hsel with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · exact .inl ⟨eq_w0 hi, hr ▸ hn⟩
    · exact .inr ⟨eq_w1 hi, hr ▸ hn⟩
  · rintro (⟨hv, hpos⟩ | ⟨hv, hpos⟩)
    · obtain ⟨w, k⟩ := p
      change w = w0 at hv
      change k = 0 at hpos
      subst hv hpos
      exact (Ψ.componentDiagram_freePort_iff repeated_supportBelow repeated_uniquePartners
        repeated_zero ⟨w0, 0⟩ (atLabelΨ label_w0 (canonΨ 0 0 (by decide) (by decide)))
        rfl).mpr (not_selected_plainX 0)
    · obtain ⟨w, k⟩ := p
      change w = w1 at hv
      change k = 1 at hpos
      subst hv hpos
      exact (Ψ.componentDiagram_freePort_iff repeated_supportBelow repeated_uniquePartners
        repeated_zero ⟨w1, 1⟩ (atLabelΨ label_w1 (canonΨ 1 1 (by decide) (by decide)))
        rfl).mpr (not_selected_plainX 0)

/-- The free port `a(X)` of the first star. -/
noncomputable def portFirst :
    {p : RayPort repeatedDiagram.diagram.presentation.graph // FreePort repeatedDiagram p} :=
  ⟨⟨w0, 0⟩, (repeated_freePort_iff _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `a(X)` of the second star. -/
noncomputable def portSecond :
    {p : RayPort repeatedDiagram.diagram.presentation.graph // FreePort repeatedDiagram p} :=
  ⟨⟨w1, 1⟩, (repeated_freePort_iff _).mpr (.inr ⟨rfl, rfl⟩)⟩

open Classical in
/-- The two free ports of the diagram, the first star's first: two ports, although their
rays have one value. -/
noncomputable def repeatedOrder :
    IndexBijection (Fin 2)
      {p : RayPort repeatedDiagram.diagram.presentation.graph // FreePort repeatedDiagram p} where
  forward j := if j.val = 0 then portFirst else portSecond
  backward p := if p.val.vertex = w0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm w0_ne_w1)
  rightInv p := by
    rcases (repeated_freePort_iff p.val).mp p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩
    · have hb : (if p.val.vertex = w0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hv h
      show (if (if p.val.vertex = w0 then (0 : Fin 2) else 1).val = 0 then portFirst
        else portSecond) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = w0 at hv
      change k = 0 at hpos
      subst hv hpos
      rfl
    · have hne : p.val.vertex ≠ w0 := hv ▸ Ne.symm w0_ne_w1
      have hb : (if p.val.vertex = w0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = w0 then (0 : Fin 2) else 1).val = 0 then portFirst
        else portSecond) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = w1 at hv
      change k = 1 at hpos
      subst hv hpos
      rfl

/-- The star `[a(X), a(X)]`. -/
def starAA : Star σ 2 := fun _ => plainX 0

/-- **The entry of the class is `[a(X), a(X)]`** (#209's review): its two free rays, kept
as two positions although they have one value, by the general lemma. -/
theorem repeated_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU repeatedClass = Quotient.mk _ ⟨2, starAA⟩ := by
  refine rayInjectiveExecution_oneVariable_eq hMGU repeatedDiagram rfl repeated_oneVariable
    repeated_equalLinked starAA repeatedOrder fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · exact repeatedDiagram.freeRayValue_eq portFirst
      (atLabelΨ label_w0 (canonΨ 0 0 (by decide) (by decide))) rfl
  · exact repeatedDiagram.freeRayValue_eq portSecond
      (atLabelΨ label_w1 (canonΨ 1 1 (by decide) (by decide))) rfl

/-- **`[a(X), a(X)]` is not `[a(X)]`**: a variant keeps the number of rays. -/
theorem starAA_ne_single :
    (Quotient.mk _ ⟨2, starAA⟩ : UnorderedAlphaStar σ) ≠ Quotient.mk _ ⟨1, fun _ => plainX 0⟩ := by
  intro h
  obtain ⟨π, -, -⟩ := Quotient.exact h
  have h0 : (π.forward 0).val < 1 := (π.forward 0).isLt
  have h1 : (π.forward 1).val < 1 := (π.forward 1).isLt
  have h01 : π.forward 0 = π.forward 1 := Fin.ext (by omega)
  have h' := congrArg π.backward h01
  rw [π.leftInv, π.leftInv] at h'
  exact absurd h' (by decide)

end Repeated

end TranscendentalSyntax.SourceStellar.OneVariableExamples
