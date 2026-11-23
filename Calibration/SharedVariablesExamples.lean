import TranscendentalSyntax.SharedVariables

/-!
# Shared variables in two readings, on two pairs of one-ray stars

A calibration of `SharedVariables` (#58, C3): ES2022 Def 3.15's shared variables in their
strictest and weakest readings, which the library formalises without claiming either to be the
published definition, and Def 5.14's disjointness through them, against the library's
`PreBehaviour.Disjoint`. The colours are `c`, with no argument, and `a`, with one, and every
colour is selected, either polarity, as ES2022 does when it omits the selection (p. 45).

- **The library's disjointness is strictly stronger** (`ground_linked`, `ground_not_disjoint`,
  `ground_not_sharedWeak`, `ground_variableDisjoint_weak`, `ground_variableDisjoint_strict`,
  `bridge_no_converse`). `[+c]` and `[−c]` are linked across, so the pre-behaviours `{[+c]}` and
  `{[−c]}` are not disjoint in the library's sense, yet neither ray has a variable, so they share
  none, even in the weakest reading: Def 5.14 holds in both readings. So the bridge
  `PreBehaviour.Disjoint.variableDisjoint_weak` has no converse. These are the variable-free rays
  of `SharedRayCounterexample` and `AssociativityCounterexample`.
- **The two readings differ** (`pair_linked`, `pair_sharedWeak`, `pair_not_sharedStrict`,
  `readings_differ`, `pair_variableDisjoint_strict`, `pair_not_variableDisjoint_weak`).
  `[+a(x)]` and `[−a(y)]` are linked across. In the weakest reading they share the variable `x`
  of `+a(x)`: its star, the first of the union, reaches itself by the empty path, and the star of
  `−a(y)` reaches it by the link. In the strictest they share nothing. A strictly shared variable
  needs a strict access to its ray from each side, in particular from the side of the ray's own
  star; such an access, a nonempty path through distinct stars, starts at another star of that
  side, and each side here has only the one star. So `{[+a(x)]}` and `{[−a(y)]}` are disjoint in
  the strictest reading and not in the weakest: Def 5.14 depends on how Def 3.15 is read.

Scope: the library's raw constellations and duality (ES2022 Def 2.11); no execution. The readings
are the library's (`SharedStrict`, `SharedWeak`), not ES2022 Def 3.15 as printed, which leaves
the choices between them open.
-/

namespace TranscendentalSyntax.SourceStellar.SharedVariablesExamples

/-! ## The rays -/

/-- Two colours: `c` (`0`), with no argument, and `a` (`1`), with one. -/
def σ : Signature where
  arity := fun f => f
  colourable := fun _ => True

/-- `+c` (`true`) and `−c` (`false`), with no variable. -/
def c (p : Bool) : Term σ := .app (.colour p 0 trivial) Fin.elim0

/-- `+a(x)` (`true`) and `−a(x)` (`false`), with the variable `x`. -/
def a (p : Bool) (x : Nat) : Term σ := .app (.colour p 1 trivial) fun _ => .var x

/-- Every colour, either polarity. -/
def S : Bool → Nat → Prop := fun _ _ => True

/-- The constellation of the one-ray star `[r]`. -/
def one (r : Term σ) : RawConstellation σ := RawConstellation.ofList [⟨1, fun _ => r⟩]

/-- The ray of `[r]` as a ray of the constellation. -/
def onlyRay (r : Term σ) : IndexedRay (one r) 0 := ⟨1, fun _ => r, rfl, 0⟩

/-- `[r] ⊎ [s]` has `r` at its star `0`. -/
def unionLeft (r s : Term σ) : IndexedRay ((one r).disjointUnion (one s)) 0 :=
  ⟨1, fun _ => r, rfl, 0⟩

/-- `[r] ⊎ [s]` has `s` at its star `1`. -/
def unionRight (r s : Term σ) : IndexedRay ((one r).disjointUnion (one s)) 1 :=
  ⟨1, fun _ => s, rfl, 0⟩

private theorem rayRef_one {r v : Term σ} {k t : Nat} (h : (one r).rayRef k t = some v) :
    k = 0 ∧ t = 0 ∧ v = r := by
  unfold one RawConstellation.rayRef RawConstellation.ofList at h
  rcases k with _ | k
  · by_cases ht : t < 1
    · simp only [List.getElem?_cons_zero, ht, ↓reduceDIte, Option.some.injEq] at h
      exact ⟨rfl, by omega, h.symm⟩
    · simp [ht] at h
  · simp at h

/-- **The rays of `[r] ⊎ [s]`**: `r` at star `0` and `s` at star `1`, each at position `0`. -/
theorem rayRef_union {r s v : Term σ} {k t : Nat}
    (h : ((one r).disjointUnion (one s)).rayRef k t = some v) :
    (k = 0 ∧ t = 0 ∧ v = r) ∨ (k = 1 ∧ t = 0 ∧ v = s) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · rename_i hk
    obtain ⟨hk', ht, rfl⟩ := rayRef_one h
    exact Or.inl ⟨by omega, ht, rfl⟩
  · rename_i hk
    obtain ⟨hk', ht, rfl⟩ := rayRef_one h
    exact Or.inr ⟨by omega, ht, rfl⟩

/-! ## The library's disjointness is strictly stronger -/

section Ground

/-- `+c` and `−c` have no variable. -/
theorem c_noVar (p : Bool) (x : Nat) : ¬ (c p).HasVar x := by
  rintro ⟨i, -⟩
  exact Fin.elim0 i

/-- `+c` and `−c` are dual. -/
theorem dual_c : Dual S (c true) (c false) :=
  ⟨Or.inl trivial, Or.inl trivial, fun _ => .var 0,
    congrArg (Term.app (.colour true 0 trivial)) (funext fun i => Fin.elim0 i)⟩

/-- **`[+c]` and `[−c]` are linked across.** -/
theorem ground_linked : ¬ (one (c true)).NoLinkAcross (one (c false)) S :=
  fun h => (h (onlyRay (c true)) (onlyRay (c false))).1 dual_c

/-- **So `{[+c]}` and `{[−c]}` are not disjoint in the library's sense.** -/
theorem ground_not_disjoint :
    ¬ PreBehaviour.Disjoint S (· = one (c true)) (· = one (c false)) :=
  fun h => ground_linked (h _ _ rfl rfl)

/-- **Yet they share no variable, even in the weakest reading**: no ray of `[+c] ⊎ [−c]` has one. -/
theorem ground_not_sharedWeak : ¬ SharedWeak (one (c true)) (one (c false)) S := by
  rintro ⟨i, x, ⟨p, r, hr, hx⟩, -, -⟩
  rcases rayRef_union hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact c_noVar true x hx
  · exact c_noVar false x hx

/-- **So Def 5.14 holds of `{[+c]}` and `{[−c]}` in the weakest reading of Def 3.15.** -/
theorem ground_variableDisjoint_weak :
    PreBehaviour.VariableDisjoint SharedWeak S (· = one (c true)) (· = one (c false)) := by
  rintro _ _ rfl rfl
  exact ground_not_sharedWeak

/-- **And in the strictest.** -/
theorem ground_variableDisjoint_strict :
    PreBehaviour.VariableDisjoint SharedStrict S (· = one (c true)) (· = one (c false)) :=
  ground_variableDisjoint_weak.strict

/-- **The bridge has no converse**: Def 5.14, even in the weakest reading of Def 3.15, does not
give the library's disjointness. -/
theorem bridge_no_converse :
    PreBehaviour.VariableDisjoint SharedWeak S (· = one (c true)) (· = one (c false)) ∧
      ¬ PreBehaviour.Disjoint S (· = one (c true)) (· = one (c false)) :=
  ⟨ground_variableDisjoint_weak, ground_not_disjoint⟩

end Ground

/-! ## The two readings differ -/

section Readings

/-- `−a(y)` and `+a(x)` are dual. -/
theorem dual_a : Dual S (a false 1) (a true 0) :=
  ⟨Or.inl trivial, Or.inl trivial, fun _ => .var 0, rfl⟩

/-- **`[+a(x)]` and `[−a(y)]` are linked across**: in their union, the star of `−a(y)` (`1`) is
linked to the star of `+a(x)` (`0`). -/
theorem pair_linked : ((one (a true 0)).disjointUnion (one (a false 1))).Linked S 1 0 :=
  ⟨unionRight _ _, unionLeft _ _, dual_a⟩

/-- **They share `x` in the weakest reading**: the star of `+a(x)` reaches itself by the empty
path, and the star of `−a(y)` reaches it by the link. -/
theorem pair_sharedWeak : SharedWeak (one (a true 0)) (one (a false 1)) S :=
  ⟨0, 0, ⟨0, a true 0, (unionLeft _ _).rayRef_eq, ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩⟩, ⟨0, rfl, .refl⟩,
    ⟨1, rfl, .single pair_linked⟩⟩

/-- In the strictest reading, an access starts at a star with a ray, and not at the star of the
ray it lands on: the path has an edge, and visits no star twice. -/
private theorem accStrict_start {Ψ : RawConstellation σ} {side : Nat → Prop} {e : Nat × Nat}
    (h : AccStrict Ψ S side e) : ∃ s t v, side s ∧ Ψ.rayRef s t = some v ∧ s ≠ e.1 := by
  obtain ⟨s, es, hs, hp, hl, hn⟩ := h
  cases es with
  | nil => simp at hl
  | cons d ds =>
      obtain ⟨hd, ⟨v, w, hv, -, -⟩, -⟩ := hp
      obtain ⟨l, hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      have hmem : l.2.1 ∈ (d :: ds).map fun e => e.2.1 :=
        List.mem_map.mpr ⟨l, List.mem_of_getLast? hl', rfl⟩
      refine ⟨s, d.1.2, v, hs, hd ▸ hv, fun he => ?_⟩
      exact (List.nodup_cons.mp hn).1 (he ▸ hmem)

/-- **They share nothing in the strictest reading.** The rays of the union are `+a(x)`, on the
even side's one star, and `−a(y)`, on the odd side's: a strict access to a ray from the side of
its star would have to start at another star of that side, and there is none. -/
theorem pair_not_sharedStrict : ¬ SharedStrict (one (a true 0)) (one (a false 1)) S := by
  rintro ⟨e, x, r, hr, -, he, ho⟩
  rcases rayRef_union hr with ⟨h0, -, -⟩ | ⟨h1, -, -⟩
  · obtain ⟨s, t, v, hs, hv, hne⟩ := accStrict_start he
    rcases rayRef_union hv with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact hne h0.symm
    · exact absurd hs (by decide)
  · obtain ⟨s, t, v, hs, hv, hne⟩ := accStrict_start ho
    rcases rayRef_union hv with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact absurd hs (by decide)
    · exact hne h1.symm

/-- **The readings differ**: weak sharing does not give strict sharing. -/
theorem readings_differ :
    SharedWeak (one (a true 0)) (one (a false 1)) S ∧
      ¬ SharedStrict (one (a true 0)) (one (a false 1)) S :=
  ⟨pair_sharedWeak, pair_not_sharedStrict⟩

/-- **So Def 5.14 holds of `{[+a(x)]}` and `{[−a(y)]}` in the strictest reading of Def 3.15.** -/
theorem pair_variableDisjoint_strict :
    PreBehaviour.VariableDisjoint SharedStrict S (· = one (a true 0)) (· = one (a false 1)) := by
  rintro _ _ rfl rfl
  exact pair_not_sharedStrict

/-- **But not in the weakest.** -/
theorem pair_not_variableDisjoint_weak :
    ¬ PreBehaviour.VariableDisjoint SharedWeak S (· = one (a true 0)) (· = one (a false 1)) :=
  fun h => h _ _ rfl rfl pair_sharedWeak

end Readings

end TranscendentalSyntax.SourceStellar.SharedVariablesExamples
