import Probe.PolycategoryCharge

/-!
# Probe (research only, #58 C3): every grade of `𝒟` is inhabited (track D)

Track D. Every result is [Lean]. It completes `Probe/PolycategoryCharge.lean`.

**Realisation** (`realisation`). For `(d, q)` in `𝒟` (`InD d q`), the list of literals
`Γ = X₀, X₀^⊥, R`, with `R` the charged literals (`q i` copies of `Xᵢ` or `−q i` of `Xᵢ^⊥`, for `i`
below a bound of the support, `chargeLits`) followed by `m` pairs `X₀, X₀^⊥`, has defect `d` and
charge `q`. Its member is one star (`litStar`) with a ray at every leaf, of the leaf's sign: the
first two share a variable, every other leaf has its own (`litVar`). It is sign-tested
(`litStar_signTested`): (a)–(e) of `VarSide` (the tree by `orth_of_literals`), the variable classes
(only the first two leaves share a variable, on one atom, one positive), and the polar pair, so a
member (`placed_of_varSide_noPlain`) that passes the sign test (`signTest_of_polar`).

**The inhabited grades are exactly `𝒟`** (`inhabited_iff`): a list of defect `d` and charge `q` has
a sign-tested member at its root placement exactly when `InD d q` (with `inD_of_signTested`).

**Generation** (`inD_iff_generated`): `InD d q` holds exactly when some list of literals has length
`d` and charge `q`. A literal `Xᵢ` counts for `(1, eᵢ)` and `Xᵢ^⊥` for `(1, −eᵢ)`, so `𝒟` is the set
of finite sums of the generators `(1, ±eᵢ)`, the submonoid of `ℕ × ℤ^(I)` that they generate. This
is arithmetic on grades only: it is not a decomposition of arrows, or of their stars, into
weakenings or into generators.

No `hMGU`. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL
without units.
-/

namespace TranscendentalSyntax.MLL.ProbeCharge

open SourceStellar LocalisedStellar
open ProbeMultiplicative

/-! ## Lists of literals at their roots -/

section Literals

/-- **A literal**: `Xᵢ` or `Xᵢ^⊥`. -/
def IsLit : Formula → Prop
  | .atom _ => True
  | .negAtom _ => True
  | _ => False

theorem formulaSites_lit {C : Formula} (hC : IsLit C) {w : SequentVertex} {ℓ : StableSite} :
    formulaSites C w ℓ ↔ ℓ = .address w := by
  cases C with
  | atom _ | negAtom _ => exact Iff.rfl
  | tensor _ _ | par _ _ => exact hC.elim

theorem placedLiteral_root {Γ : List Formula} {p : Nat} (hp : p < Γ.length) (hC : IsLit Γ[p]) :
    PlacedLiteral (rootPlacement Γ 0) (rootSite p) Γ[p] := by
  have hm := mem_rootPlacement_of (Γ := Γ) 0 p (List.getElem?_eq_getElem hp)
  rw [Nat.zero_add] at hm
  refine ⟨_, hm, (p, []), ?_⟩
  revert hC
  cases Γ[p] with
  | atom _ | negAtom _ => exact fun _ => ⟨rfl, rfl, rfl⟩
  | tensor _ _ | par _ _ => exact fun hC => hC.elim

theorem sites_root {Γ : List Formula} (hΓ : ∀ C ∈ Γ, IsLit C) {ℓ : StableSite} :
    placedSites (rootPlacement Γ 0) ℓ ↔ ∃ p, p < Γ.length ∧ ℓ = rootSite p := by
  constructor
  · rintro ⟨c, hc, hℓ⟩
    obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
    obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.mp hj
    refine ⟨j, hjl, ?_⟩
    rw [(formulaSites_lit (hΓ _ (List.mem_of_getElem? hj))).mp hℓ, e, Nat.zero_add]
  · rintro ⟨p, hp, rfl⟩
    exact placedSites_of_placedLiteral (placedLiteral_root hp (hΓ _ (List.getElem_mem hp)))

end Literals

/-! ## The one-star member -/

section Star

/-- **The variable of the ray at the root `p`**: `0` at the first two roots, `p` after. -/
def litVar (p : Nat) : Nat := if p ≤ 1 then 0 else p

/-- **The star**: at each root `p`, the site ray of the sign of its literal, with `litVar p`. -/
def litStar (Γ : List Formula) : RawConstellation signature :=
  RawConstellation.ofList
    [⟨Γ.length, fun p => siteRay (literalSign (Γ[p.val]'p.isLt)) (rootSite p) (.var (litVar p))⟩]

theorem litStar_rayRef {Γ : List Formula} {k p : Nat} {x : Term signature} :
    (litStar Γ).rayRef k p = some x ↔ k = 0 ∧ ∃ hp : p < Γ.length,
      x = siteRay (literalSign Γ[p]) (rootSite p) (.var (litVar p)) := by
  unfold litStar RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero] at h
        by_cases hp : p < Γ.length
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          exact ⟨rfl, hp, h.symm⟩
        · simp [hp] at h
    | succ k => simp at h
  · rintro ⟨rfl, hp, rfl⟩
    simp [hp]

/-- **The star is a sign-tested member**, over a list of literals whose first two are `Xₐ, Xₐ^⊥`. -/
theorem litStar_signTested {Γ : List Formula} {a : Nat} (hΓ : ∀ C ∈ Γ, IsLit C)
    (h₀ : Γ[0]? = some (.atom a)) (h₁ : Γ[1]? = some (.negAtom a)) :
    SignTested (rootPlacement Γ 0) (litStar Γ) := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨hlen, e₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨h0l, e₀⟩ := List.getElem?_eq_some_iff.mp h₀
  have hlit : ∀ p (hp : p < Γ.length), PlacedLiteral (rootPlacement Γ 0) (rootSite p) Γ[p] :=
    fun p hp => placedLiteral_root hp (hΓ _ (List.getElem_mem hp))
  have hsign : ∀ p (hp : p < Γ.length),
      placedSign (rootPlacement Γ 0) (rootSite p) = literalSign Γ[p] :=
    fun p hp => placedSign_eq_literalSign hΘ (hlit p hp)
  have hold : ∀ p, p < Γ.length →
      HoldsSite (litStar Γ) (placedSign (rootPlacement Γ 0)) 0 (rootSite p) :=
    fun p hp => ⟨p, _, by rw [hsign p hp]; exact litStar_rayRef.mpr ⟨rfl, hp, rfl⟩⟩
  have hsite : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      (litStar Γ).rayRef k p = some (siteRay b ℓ t) → k = 0 ∧ ∃ hp : p < Γ.length,
        ℓ = rootSite p ∧ b = literalSign Γ[p] ∧ t = .var (litVar p) := fun hx => by
    obtain ⟨rfl, hp, e⟩ := litStar_rayRef.mp hx
    obtain ⟨e₁, e₂, e₃⟩ := siteRay_inj e
    exact ⟨rfl, hp, e₂, e₁, e₃⟩
  have hsupp : (litStar Γ).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simpa using this
  have dom : ∀ {k : Nat} {ℓ : StableSite},
      HoldsSite (litStar Γ) (placedSign (rootPlacement Γ 0)) k ℓ →
        placedSites (rootPlacement Γ 0) ℓ := fun ⟨_, _, h⟩ => by
    obtain ⟨-, hp, e, -⟩ := hsite h
    exact (sites_root hΓ).mpr ⟨_, hp, e⟩
  have vs : VarSide (rootPlacement Γ 0) (litStar Γ) :=
    { support := ⟨1, hsupp⟩
      side := ⟨fun {k p x} hx => by
          obtain ⟨rfl, hp, rfl⟩ := litStar_rayRef.mp hx
          exact ⟨rootSite p, .var (litVar p), (sites_root hΓ).mpr ⟨p, hp, rfl⟩, .var _,
            by rw [hsign p hp]⟩,
        fun {ℓ k p k' p' w w'} hx hx' => by
          obtain ⟨rfl, -, e, -⟩ := hsite hx
          obtain ⟨rfl, -, e', -⟩ := hsite hx'
          rw [rootSite_inj (e.symm.trans e')]⟩
      cover := fun ℓ hℓ => by
        obtain ⟨p, hp, rfl⟩ := (sites_root hΓ).mp hℓ
        exact ⟨0, hold p hp⟩
      vars := fun hx => by
        obtain ⟨-, -, -, -, e⟩ := hsite hx
        exact ⟨_, e⟩
      holds := fun k hk => by
        obtain rfl : k = 0 := by have := hsupp k hk; omega
        exact ⟨rootSite 0, hold 0 (by omega)⟩
      tree := fun N _ => orth_of_literals hΘ
        (fun c hc ℓ ℓ' h h' => by
          obtain ⟨j, -, hj⟩ := mem_rootPlacement Γ 0 hc
          have hl := hΓ _ (List.mem_of_getElem? hj)
          exact ((formulaSites_lit hl).mp h).trans ((formulaSites_lit hl).mp h').symm)
        (fun x y => ⟨fun ⟨_, hx, hy⟩ => ⟨dom hx, dom hy⟩, fun ⟨hx, hy⟩ => by
          obtain ⟨p, hp, rfl⟩ := (sites_root hΓ).mp hx
          obtain ⟨p', hp', rfl⟩ := (sites_root hΓ).mp hy
          exact ⟨0, hold p hp, hold p' hp'⟩⟩)
        ((sites_root hΓ).mpr ⟨0, by omega, rfl⟩) N }
  have hatom : ∀ p (hp : p < Γ.length), ∃ i, PlacedAtom (rootPlacement Γ 0) (rootSite p) i ∧
      (p ≤ 1 → i = a ∧ (literalSign Γ[p] = true → p = 0)) := fun p hp => by
    have hl := hlit p hp
    by_cases h01 : p ≤ 1
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · rw [e₀] at hl
        exact ⟨a, .inl hl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
      · rw [e₁] at hl
        exact ⟨a, .inr hl, fun _ => ⟨rfl, fun hs => by rw [e₁] at hs; cases hs⟩⟩
    · have hC := hΓ _ (List.getElem_mem hp)
      revert hl hC
      cases Γ[p] with
      | atom i => exact fun hl _ => ⟨i, .inl hl, fun h => absurd h h01⟩
      | negAtom i => exact fun hl _ => ⟨i, .inr hl, fun h => absurd h h01⟩
      | tensor _ _ | par _ _ => exact fun _ hC => hC.elim
  have vc : VarClasses (rootPlacement Γ 0) (litStar Γ) := by
    intro k p p' b b' ℓ ℓ' z hx hx'
    obtain ⟨-, hp, rfl, rfl, ez⟩ := hsite hx
    obtain ⟨-, hp', rfl, rfl, ez'⟩ := hsite hx'
    have hz : litVar p = litVar p' := (Term.var.inj ez).symm.trans (Term.var.inj ez')
    obtain ⟨i, hi, hi'⟩ := hatom p hp
    obtain ⟨i', hj, hj'⟩ := hatom p' hp'
    unfold litVar at hz
    by_cases hpp : p = p'
    · subst hpp
      exact ⟨⟨i, hi, hi⟩, fun _ _ => rfl⟩
    · have hp1 : p ≤ 1 := by split at hz <;> split at hz <;> omega
      have hp1' : p' ≤ 1 := by split at hz <;> split at hz <;> omega
      obtain ⟨ei, hs⟩ := hi' hp1
      obtain ⟨ej, hs'⟩ := hj' hp1'
      exact ⟨⟨a, ei ▸ hi, ej ▸ hj⟩, fun hb hb' => (hs hb).trans (hs' hb').symm⟩
  have pc : PolarConflict (litStar Γ) := fun k hk => by
    obtain rfl : k = 0 := by have := hsupp k hk; omega
    refine ⟨0, 1, true, rootSite 0, rootSite 1, 0, litStar_rayRef.mpr ⟨rfl, by omega, ?_⟩,
      litStar_rayRef.mpr ⟨rfl, hlen, ?_⟩⟩
    · rw [e₀]
      rfl
    · rw [e₁]
      rfl
  have hm := placed_of_varSide_noPlain hΘ vs vc
  exact ⟨hm, signTest_of_polar hΘ (vs.isAdmissibleArrow hΘ hm) vs.vars pc⟩

end Star

/-! ## The grades of lists of literals -/

section Grades

theorem lits_counts : ∀ {Γ : List Formula}, (∀ C ∈ Γ, IsLit C) →
    (Γ.map leafCount).sum = Γ.length ∧ (Γ.map tensorCount).sum = 0
  | [], _ => ⟨rfl, rfl⟩
  | C :: Γ, h => by
      have ih := lits_counts fun C' hC' => h C' (List.mem_cons_of_mem _ hC')
      have hC := h C List.mem_cons_self
      cases C with
      | atom _ | negAtom _ =>
          simp only [List.map_cons, List.sum_cons, leafCount, tensorCount, List.length_cons]
          omega
      | tensor _ _ | par _ _ => exact hC.elim

/-- **A list of literals has defect `n − 2`.** -/
theorem listDefect_lits {Γ : List Formula} (h : ∀ C ∈ Γ, IsLit C) :
    listDefect Γ = (Γ.length : Int) - 2 := by
  have := lits_counts h
  unfold listDefect
  omega

theorem charge_append (Γ Δ : List Formula) (i : Nat) :
    charge (Γ ++ Δ) i = charge Γ i + charge Δ i := by
  simp only [charge, pos, neg, List.map_append, List.sum_append]
  omega

/-- **A dual pair in front has no charge.** -/
theorem charge_pair (a : Nat) (l : List Formula) (i : Nat) :
    charge (.atom a :: .negAtom a :: l) i = charge l i := by
  by_cases e : i = a <;> simp [charge, pos, neg, litCount, e]
  omega

/-- **`n` copies of a literal.** -/
def copies (L : Formula) : Nat → List Formula
  | 0 => []
  | n + 1 => L :: copies L n

theorem copies_spec (L : Formula) : ∀ n, (copies L n).length = n ∧ ∀ C ∈ copies L n, C = L
  | 0 => ⟨rfl, fun _ h => by cases h⟩
  | n + 1 => ⟨by simp [copies, (copies_spec L n).1], fun C h => by
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact (copies_spec L n).2 C h⟩

theorem charge_copies (j i : Nat) : ∀ n,
    charge (copies (.atom j) n) i = (if i = j then (n : Int) else 0) ∧
      charge (copies (.negAtom j) n) i = (if i = j then -(n : Int) else 0)
  | 0 => by simp [copies, charge, pos, neg]
  | n + 1 => by
      have ih := charge_copies j i n
      by_cases e : i = j <;> simp [copies, charge, pos, neg, litCount, e] at ih ⊢ <;> omega

/-- **The charged literals below `B`**: `q i` copies of `Xᵢ` or `−q i` copies of `Xᵢ^⊥`. -/
def chargeLits (q : Nat → Int) : Nat → List Formula
  | 0 => []
  | B + 1 => chargeLits q B ++ (copies (.atom B) (q B).toNat ++ copies (.negAtom B) (-q B).toNat)

theorem chargeLits_spec (q : Nat → Int) : ∀ B, (∀ C ∈ chargeLits q B, IsLit C) ∧
    ((chargeLits q B).length : Int) = normB B q ∧
      ∀ i, charge (chargeLits q B) i = if i < B then q i else 0
  | 0 => ⟨(fun _ h => by cases h), rfl, fun _ => rfl⟩
  | B + 1 => by
      obtain ⟨h₁, h₂, h₃⟩ := chargeLits_spec q B
      refine ⟨fun C h => ?_, ?_, fun i => ?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact h₁ C h
        · rcases List.mem_append.mp h with h | h
          · rw [(copies_spec _ _).2 C h]; trivial
          · rw [(copies_spec _ _).2 C h]; trivial
      · show ((chargeLits q B ++ _).length : Int) = normB B q + ((q B).natAbs : Int)
        simp only [List.length_append, (copies_spec _ _).1]
        omega
      · simp only [chargeLits]
        rw [charge_append, charge_append, h₃, (charge_copies B i _).1, (charge_copies B i _).2]
        by_cases hiB : i = B
        · subst hiB
          simp
          omega
        · by_cases hi : i < B <;> simp [hiB, hi] <;> omega

/-- **Every grade of `𝒟` is that of a list of literals.** -/
theorem exists_lits {d : Int} {q : Nat → Int} (h : InD d q) :
    ∃ l : List Formula, (∀ C ∈ l, IsLit C) ∧ (l.length : Int) = d ∧ charge l = q := by
  obtain ⟨B, m, hq, hd⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := chargeLits_spec q B
  refine ⟨chargeLits q B ++ (copies (.atom 0) m ++ copies (.negAtom 0) m), fun C h => ?_, ?_,
    funext fun i => ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact h₁ C h
    · rcases List.mem_append.mp h with h | h
      · rw [(copies_spec _ _).2 C h]; trivial
      · rw [(copies_spec _ _).2 C h]; trivial
  · simp only [List.length_append, (copies_spec _ _).1]
    omega
  · rw [charge_append, charge_append, h₃, (charge_copies 0 i m).1, (charge_copies 0 i m).2]
    by_cases hi : i < B
    · by_cases h0 : i = 0 <;> simp [hi, h0]
      omega
    · rw [hq i (by omega)]
      by_cases h0 : i = 0 <;> simp [hi, h0]
      omega

/-- **Realisation**: every grade of `𝒟` is that of a list of literals whose root placement has a
sign-tested member, the one star. -/
theorem realisation {d : Int} {q : Nat → Int} (h : InD d q) :
    ∃ Γ : List Formula, (∀ C ∈ Γ, IsLit C) ∧ listDefect Γ = d ∧ charge Γ = q ∧
      ∃ Φ, SignTested (rootPlacement Γ 0) Φ := by
  obtain ⟨l, hl, hlen, hq⟩ := exists_lits h
  have hΓ : ∀ C ∈ (Formula.atom 0 :: Formula.negAtom 0 :: l), IsLit C := fun C hC => by
    rcases List.mem_cons.mp hC with rfl | hC
    · trivial
    · rcases List.mem_cons.mp hC with rfl | hC
      · trivial
      · exact hl C hC
  refine ⟨_, hΓ, ?_, funext fun i => by rw [charge_pair, hq], _,
    litStar_signTested hΓ rfl rfl⟩
  rw [listDefect_lits hΓ]
  simp only [List.length_cons]
  omega

/-- **The inhabited grades are exactly `𝒟`**: a list of defect `d` and charge `q` has a
sign-tested member at its root placement exactly when `InD d q`. -/
theorem inhabited_iff (d : Int) (q : Nat → Int) :
    (∃ Γ : List Formula, listDefect Γ = d ∧ charge Γ = q ∧
      ∃ Φ, SignTested (rootPlacement Γ 0) Φ) ↔ InD d q := by
  constructor
  · rintro ⟨Γ, rfl, rfl, Φ, h⟩
    exact inD_of_signTested h
  · intro h
    obtain ⟨Γ, -, hd, hq, hΦ⟩ := realisation h
    exact ⟨Γ, hd, hq, hΦ⟩

/-- **Generation**: `𝒟` is the set of grades of lists of literals, `Xᵢ` counting for `(1, eᵢ)` and
`Xᵢ^⊥` for `(1, −eᵢ)`: the finite sums of these generators. Arithmetic on grades only. -/
theorem inD_iff_generated (d : Int) (q : Nat → Int) :
    InD d q ↔ ∃ l : List Formula, (∀ C ∈ l, IsLit C) ∧ (l.length : Int) = d ∧ charge l = q := by
  constructor
  · exact exists_lits
  · rintro ⟨l, hl, rfl, rfl⟩
    have hΓ : ∀ C ∈ (Formula.atom 0 :: Formula.negAtom 0 :: l), IsLit C := fun C hC => by
      rcases List.mem_cons.mp hC with rfl | hC
      · trivial
      · rcases List.mem_cons.mp hC with rfl | hC
        · trivial
        · exact hl C hC
    have h := inD_of_signTested (litStar_signTested hΓ rfl rfl)
    have e : listDefect (.atom 0 :: .negAtom 0 :: l) = (l.length : Int) := by
      rw [listDefect_lits hΓ]
      simp only [List.length_cons]
      omega
    rwa [e, show charge (.atom 0 :: .negAtom 0 :: l) = charge l from
      funext fun i => charge_pair 0 l i] at h

end Grades

end TranscendentalSyntax.MLL.ProbeCharge
