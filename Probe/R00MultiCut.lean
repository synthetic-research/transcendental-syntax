import Probe.R00MultiCutStatement

/-!
# Research probe (#58, C3): the proof of the multi-link composite

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

**The multi-link composite** (`wiredCut_multi : MultiCutStatement hMGU`, the proposition of
`Probe/R00MultiCutStatement.lean`, proved as stated there). Let `A` be a `⅋` of negative literals,
`X = ⊎ₛ [xs s]` a member of `⊢ A, Γ` with `A` at `w`, and `Y = ⊎_q [ys q]` one of `⊢ A^⊥, Δ` with
`A^⊥` at `w'`, all apart, the stars of `Y` indexed by the leaves of `A`. Let the star `xs (a q)`
hold the cut ray `−w·π_q(u_q)` of the leaf `q` at `c q`, and `ys q` its cut ray `+w'·π_q(X)` at
`d q`; let each star of `X` hold at most one cut ray (`a` injective, `b` its inverse), no other ray
of either side have a colour of the interface, and the variables of the rays of `X` be below `N`.
Then the wired cut presents `⊎ₛ [fusedRays s]`. No hypothesis is added: the payloads `u_q` are
plain because `X` is a member, so its rays are located, and the leaves of `A` at `w` are apart from
those at `w'` because the placement is. Both facts join the hypotheses in `MultiCutData`.

**The proof**: the one-star proof (`Probe/R00OneStarCut.lean`), leaf by leaf.
- *The wires* (`mc_rayRef_wiring`): at a leaf of a `⅋` of negative literals the literal is
  negative (`mc_isNegativeRoute`), so by main's `rayRef_wiring` the star `q` of `wiring A w w'` is
  the wire `[+w·π_q(X), −w'·π_q(X)]` of the leaf `q`, in leaf order.
- *The union* (`MultiCutData.union`, main's `cutUnion`, `(X ⊎ W) ⊎ Y` for the wiring `W`) has the
  star `s` of `X` at `2(2s)`, the wire of `q` at `2(2q + 1)` and the star `ys q` at `2q + 1`
  (`rayRef_x`, `rayRef_w`, `rayRef_y`, `rayRef_cases`, from main's `rayRef_disjointUnion_even` and
  `_odd` and their `_of_` forms). Its rays with a colour of the interface are the cut rays and the
  wires' rays (`selected`), and its links are, for each leaf `q`, the cut ray of `X` with the first
  ray of the wire of `q`, and the second ray of that wire with the cut ray of `Y` (`dual`): two
  leaves at one address are one (`mc_route_inj`, from main's `Formula.leafRoutes_nodup`), and the
  leaves at `w` are apart from those at `w'`.
- *The classes*: links keep `mc_classOf a`, the star of `X` that a star of the union goes with
  (`linked_classOf`, `reach_classOf`), and the star `a q` reaches the wire and the star of `Y` of
  `q` (`reach_w`, `reach_y`). So there is one class per star `s` of `X`: `{s}` if `b s = none`,
  and `s` with the wire and the star of `Y` of `q`, joined by two links, if `b s = some q`.
- *The star of a class* (`star_variant`). For a three-star class (`star_variant_some`) the argument
  is the one-star one, run inside the larger union with the class's own principal substitutions:
  the family `mc_solution u N`, the identity on `X`, `u_q` on the wire of `q` and `cutSubst u_q N`
  on `ys q`, solves every link (`solved`), so it factors through the principal substitutions
  (main's `exists_factor_principalSubst`); back, `μ` is `θ_{a q}` below `N` and `θ_{ys q}` shifted
  by `N` above, since the two links of `q` make `θ_{a q} u_q = θ_{ys q} X`. A free port lies in the
  class (main's `contracted_star_rays`), so by `mc_classOf` it is a ray of `xs (a q)` off `c q` or
  of `ys q` off `d q`; the rays correspond one to one through `mc_erasedPos` (main's
  `freeRayRef_inj` and `exists_freeRayRef_of_hasVertexAt`), and main's
  `rawStar_variant_of_mutual_instances` concludes. A class `{s}` (`star_variant_none`) contracts to
  its star, up to a variant, its principal substitution being the substitution back.
- *The contraction* (`contracted_equivalent`) has one star per class, so an `IndexBijection`
  between the classes and the stars `s` of `X`, as in agent L1's `coR_contracted_equivalent`
  (`Probe/ReusableObjects.lean`), and main's `RawConstellation.ofFamilyEquiv` present it as
  `⊎ₛ [fusedRays s]`.
- *The freeze* (`freeze_fused`): no ray of a fused star has a colour of the interface
  (`fused_not_selected`), `cutSubst u_q N` being plain, so freezing keeps them, and main's
  `freeze_presentationEquiv` carries the contraction over (`frozenContraction_equivalent`).
- *The wired cut*: main's `wiredCut_contraction` gives the solvable forest and presents the wired
  cut by the frozen contraction of the union.

The position lemmas (`mc_erasedPos` and the others of the first section) are those of
`Probe/R00OneStarCut.lean`, restated with the prefix `mc_` so that this file imports only the
statement.

**Scope.** R00 as on main c00059e (`Experiments/LocalisedStellar`): the localised stellar model
((V0) in #58, C3), not ES2022 as printed, under the library's assumption on unification (`hMGU`).
The equality is up to presentation (`PresentationEquivalent`), for the cut at a `⅋` of negative
literals, one link per leaf, of two constellations whose stars hold at most one cut ray each.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-! ## Positions in a list with one entry removed -/

section Positions

/-- **The position of `l[p]` in `l.eraseIdx c`**, for `p ≠ c`. -/
def mc_erasedPos (c p : Nat) : Nat := if p < c then p else p - 1

/-- **Its inverse**: the position in `l` of `(l.eraseIdx c)[k]`. -/
def mc_unerasedPos (c k : Nat) : Nat := if k < c then k else k + 1

theorem mc_erasedPos_lt {c p n : Nat} (hp : p < n) (hc : c < n) (hpc : p ≠ c) :
    mc_erasedPos c p < n - 1 := by
  unfold mc_erasedPos
  split <;> omega

theorem mc_erasedPos_inj {c p q : Nat} (hp : p ≠ c) (hq : q ≠ c)
    (h : mc_erasedPos c p = mc_erasedPos c q) : p = q := by
  unfold mc_erasedPos at h
  split at h <;> split at h <;> omega

theorem mc_unerasedPos_ne (c k : Nat) : mc_unerasedPos c k ≠ c := by
  unfold mc_unerasedPos
  split <;> omega

theorem mc_unerasedPos_lt {c k n : Nat} (hk : k < n - 1) (hc : c < n) :
    mc_unerasedPos c k < n := by
  unfold mc_unerasedPos
  split <;> omega

theorem mc_erasedPos_unerasedPos (c k : Nat) : mc_erasedPos c (mc_unerasedPos c k) = k := by
  unfold mc_erasedPos mc_unerasedPos
  by_cases h : k < c
  · simp [h]
  · have h' : ¬ k + 1 < c := by omega
    simp [h, h']

/-- **The entry of `l.eraseIdx c` at the position of `l[p]`** is `l[p]`. -/
theorem mc_getElem_eraseIdx_erasedPos {α : Type _} {l : List α} {c p : Nat} (hp : p < l.length)
    (hc : c < l.length) (hpc : p ≠ c) :
    (l.eraseIdx c)[mc_erasedPos c p]'(by
      rw [List.length_eraseIdx_of_lt hc]; exact mc_erasedPos_lt hp hc hpc) = l[p] := by
  rw [List.getElem_eraseIdx]
  by_cases h : p < c
  · simp only [mc_erasedPos, h, ↓reduceIte, ↓reduceDIte]
  · have h' : ¬ p - 1 < c := by omega
    simp only [mc_erasedPos, h, ↓reduceIte, h', ↓reduceDIte]
    congr 1
    omega

end Positions

/-! ## The rays of a fused star -/

section Fused

variable {l₁ l₂ : List (Term signature)} {c₁ c₂ : Nat} {u : Term signature} {N : Nat}

/-- **The rays of a fused star**: those of the star of `X` without its cut ray, then those of the
star of `Y` without its cut ray, under `cutSubst u N`. -/
abbrev mc_fused (l₁ l₂ : List (Term signature)) (c₁ c₂ : Nat) (u : Term signature) (N : Nat) :
    List (Term signature) :=
  l₁.eraseIdx c₁ ++ (l₂.eraseIdx c₂).map (Term.subst (cutSubst u N))

theorem mc_length_fused (hc₁ : c₁ < l₁.length) (hc₂ : c₂ < l₂.length) :
    (mc_fused l₁ l₂ c₁ c₂ u N).length = (l₁.length - 1) + (l₂.length - 1) := by
  rw [List.length_append, List.length_map, List.length_eraseIdx_of_lt hc₁,
    List.length_eraseIdx_of_lt hc₂]

/-- **A ray of the star of `X` off its cut ray**, in the fused star. -/
theorem mc_getElem_fused_left (hc₁ : c₁ < l₁.length) {p : Nat} (hp : p < l₁.length)
    (hpc : p ≠ c₁) (h : mc_erasedPos c₁ p < (mc_fused l₁ l₂ c₁ c₂ u N).length) :
    (mc_fused l₁ l₂ c₁ c₂ u N)[mc_erasedPos c₁ p] = l₁[p] := by
  have h₁ : mc_erasedPos c₁ p < (l₁.eraseIdx c₁).length := by
    rw [List.length_eraseIdx_of_lt hc₁]; exact mc_erasedPos_lt hp hc₁ hpc
  rw [List.getElem_append_left h₁]
  exact mc_getElem_eraseIdx_erasedPos hp hc₁ hpc

/-- **A ray of the star of `Y` off its cut ray**, in the fused star, under `cutSubst u N`. -/
theorem mc_getElem_fused_right (hc₁ : c₁ < l₁.length) (hc₂ : c₂ < l₂.length) {p : Nat}
    (hp : p < l₂.length) (hpc : p ≠ c₂)
    (h : l₁.length - 1 + mc_erasedPos c₂ p < (mc_fused l₁ l₂ c₁ c₂ u N).length) :
    (mc_fused l₁ l₂ c₁ c₂ u N)[l₁.length - 1 + mc_erasedPos c₂ p] =
      Term.subst (cutSubst u N) l₂[p] := by
  have h₁ : (l₁.eraseIdx c₁).length ≤ l₁.length - 1 + mc_erasedPos c₂ p := by
    rw [List.length_eraseIdx_of_lt hc₁]; omega
  rw [List.getElem_append_right h₁]
  simp only [List.length_eraseIdx_of_lt hc₁, Nat.add_sub_cancel_left, List.getElem_map]
  rw [mc_getElem_eraseIdx_erasedPos hp hc₂ hpc]

/-- **Every position of the fused star is one of these.** -/
theorem mc_fused_cases (hc₁ : c₁ < l₁.length) (hc₂ : c₂ < l₂.length) {k : Nat}
    (hk : k < (mc_fused l₁ l₂ c₁ c₂ u N).length) :
    (∃ p, p < l₁.length ∧ p ≠ c₁ ∧ mc_erasedPos c₁ p = k) ∨
      ∃ p, p < l₂.length ∧ p ≠ c₂ ∧ l₁.length - 1 + mc_erasedPos c₂ p = k := by
  rw [mc_length_fused hc₁ hc₂] at hk
  by_cases h : k < l₁.length - 1
  · exact .inl ⟨mc_unerasedPos c₁ k, mc_unerasedPos_lt h hc₁, mc_unerasedPos_ne c₁ k,
      mc_erasedPos_unerasedPos c₁ k⟩
  · refine .inr ⟨mc_unerasedPos c₂ (k - (l₁.length - 1)), mc_unerasedPos_lt (by omega) hc₂,
      mc_unerasedPos_ne _ _, ?_⟩
    rw [mc_erasedPos_unerasedPos]
    omega

/-- **The substitution of the star of `Y` is plain** for a plain payload. -/
theorem mc_plainTerm_cutSubst (hu : PlainTerm u) (N z : Nat) : PlainTerm (cutSubst u N z) := by
  unfold cutSubst
  split
  · exact hu
  · exact PlainTerm.var _

end Fused

/-! ## One star per index -/

section Stars

variable {n : Nat} (F : Fin n → List (Term signature))

/-- **The star `i` of `starsOf F`** is `F i`, for `i < n`, and there is none beyond. -/
theorem mc_starsOf_apply (i : Nat) :
    starsOf F i = if h : i < n then some (listStar (F ⟨i, h⟩)) else none := by
  unfold starsOf RawConstellation.ofList
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

/-- **The rays of `starsOf F`**: those of `F i` at the star `i`. -/
theorem mc_rayRef_starsOf (i p : Nat) :
    (starsOf F).rayRef i p = if h : i < n then (F ⟨i, h⟩)[p]? else none := by
  unfold RawConstellation.rayRef
  rw [mc_starsOf_apply]
  by_cases h : i < n
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [listStar]
    by_cases hp : p < (F ⟨i, h⟩).length
    · simp [hp]
    · simp [hp]
  · rw [dite_eq_right h, dite_eq_right h]

/-- **The rays of the star `s`**, for an index `s : Fin n`. -/
theorem mc_rayRef_starsOf_fin (s : Fin n) (p : Nat) : (starsOf F).rayRef s.val p = (F s)[p]? := by
  rw [mc_rayRef_starsOf, dite_eq_left s.isLt]

/-- **The stars of `starsOf F` are below `n`.** -/
theorem mc_lt_of_starsOf {i : Nat} (h : (starsOf F i).isSome) : i < n := by
  rw [mc_starsOf_apply] at h
  split at h
  · assumption
  · cases h

/-- **Every index is a star**, possibly with no ray. -/
theorem mc_isSome_starsOf (s : Fin n) : (starsOf F s.val).isSome := by
  rw [mc_starsOf_apply, dite_eq_left s.isLt]
  rfl

/-- **The star of `starsOf F` at an occurrence `i`** is `F i`. -/
theorem mc_starsOf_starAt (o : (starsOf F).Occurrence) :
    (starsOf F).starAt o = listStar (F ⟨o.val, mc_lt_of_starsOf F o.property⟩) := by
  have e : starsOf F o.val = some (listStar (F ⟨o.val, mc_lt_of_starsOf F o.property⟩)) := by
    rw [mc_starsOf_apply, dite_eq_left (mc_lt_of_starsOf F o.property)]
  exact Option.get_of_eq_some _ e

end Stars

/-! ## The wires of a cut at a `⅋` of negative literals -/

section Wiring

/-- **At a leaf of a `⅋` of negative literals, the literal is negative.** -/
theorem mc_isNegativeRoute : ∀ {A : Formula}, IsNegPar A → ∀ {π : List Branch},
    π ∈ A.leafRoutes → isNegativeRoute A π = true
  | _, .negAtom _, _, _ => rfl
  | _, .par hA hB, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · exact mc_isNegativeRoute hA h'
      · exact mc_isNegativeRoute hB h'

/-- **The rays of the wiring of a `⅋` of negative literals, in leaf order**: its star `q` is the
wire `[+w·π_q(X), −w'·π_q(X)]` of the leaf `q`. -/
theorem mc_rayRef_wiring {A : Formula} (hA : IsNegPar A) {w w' : SequentVertex} {q p : Nat}
    {x : Term signature} :
    (wiring A w w').rayRef q p = some x ↔ ∃ h : q < A.leafRoutes.length,
      (p = 0 ∧ x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
        (p = 1 ∧ x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  rw [rayRef_wiring]
  constructor
  · rintro ⟨π, hπ, hx⟩
    obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.mp hπ
    rw [mc_isNegativeRoute hA (List.getElem_mem hq)] at hx
    exact ⟨hq, hx⟩
  · rintro ⟨hq, hx⟩
    refine ⟨_, List.getElem?_eq_getElem hq, ?_⟩
    rw [mc_isNegativeRoute hA (List.getElem_mem hq)]
    exact hx

/-- **Two leaves at one address of `A` are one leaf.** -/
theorem mc_route_inj {A : Formula} {v : SequentVertex} {q q' : Fin A.leafRoutes.length}
    (h : StableSite.address (v.1, v.2 ++ A.leafRoutes[q]) =
      .address (v.1, v.2 ++ A.leafRoutes[q'])) : q = q' := by
  have e := List.append_cancel_left (Prod.mk.inj (StableSite.address.inj h)).2
  exact Fin.ext ((Formula.leafRoutes_nodup A).getElem_inj.mp e)

/-- **The link at `w'·π_q`**: the second ray of the wire of the leaf `q` and the cut ray of `Y`. -/
theorem mc_link₂ {A : Formula} (w w' : SequentVertex) (q : Fin A.leafRoutes.length) :
    Dual (siteColours (cutSites A w w'))
      (siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
      (siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) :=
  (dual_siteColours_iff plainTerm_X plainTerm_X).mpr
    ⟨.inr (formulaSites_of_route A w' (List.getElem_mem q.isLt)), rfl, rfl, unifiable_X X⟩

end Wiring

/-! ## The solution of the links, and the classes -/

section Solution

variable {n m : Nat}

/-- **The payload of the leaf `i`**, and `X` past the leaves. -/
def mc_payloadAt (u : Fin n → Term signature) (i : Nat) : Term signature :=
  if h : i < n then u ⟨i, h⟩ else X

/-- **The family that solves the links of the union**: the identity on the star `s` of `X` (at
`2(2s)`), `u q` on the wire of the leaf `q` (at `2(2q + 1)`), and `cutSubst (u q) N` on the star of
`Y` of the leaf `q` (at `2q + 1`). -/
def mc_solution (u : Fin n → Term signature) (N k : Nat) : Nat → Term signature :=
  if k % 2 = 1 then cutSubst (mc_payloadAt u (k / 2)) N
  else if k / 2 % 2 = 1 then fun _ => mc_payloadAt u (k / 2 / 2)
  else Term.var

theorem mc_payloadAt_fin (u : Fin n → Term signature) (q : Fin n) :
    mc_payloadAt u q.val = u q := by
  unfold mc_payloadAt
  rw [dite_eq_left q.isLt]

theorem mc_solution_x (u : Fin n → Term signature) (N s : Nat) :
    mc_solution u N (2 * (2 * s)) = Term.var := by
  unfold mc_solution
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem mc_solution_w (u : Fin n → Term signature) (N : Nat) (q : Fin n) :
    mc_solution u N (2 * (2 * q.val + 1)) = fun _ => u q := by
  unfold mc_solution
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * (2 * q.val + 1) / 2 / 2 = q.val by omega, mc_payloadAt_fin]

theorem mc_solution_y (u : Fin n → Term signature) (N : Nat) (q : Fin n) :
    mc_solution u N (2 * q.val + 1) = cutSubst (u q) N := by
  unfold mc_solution
  rw [ite_eq_left (by omega), show (2 * q.val + 1) / 2 = q.val by omega, mc_payloadAt_fin]

/-- **The star of `X` that holds the cut ray of the leaf `i`**, and `0` past the leaves. -/
def mc_ownerAt (a : Fin n → Fin m) (i : Nat) : Nat :=
  if h : i < n then (a ⟨i, h⟩).val else 0

/-- **The star of `X` in the class of a star of the union**: itself, for a star of `X`, and the star
that holds the cut ray of its leaf, for a wire or a star of `Y`. Links keep it. -/
def mc_classOf (a : Fin n → Fin m) (k : Nat) : Nat :=
  if k % 2 = 1 then mc_ownerAt a (k / 2)
  else if k / 2 % 2 = 1 then mc_ownerAt a (k / 2 / 2) else k / 2 / 2

theorem mc_ownerAt_fin (a : Fin n → Fin m) (q : Fin n) : mc_ownerAt a q.val = (a q).val := by
  unfold mc_ownerAt
  rw [dite_eq_left q.isLt]

theorem mc_classOf_x (a : Fin n → Fin m) (s : Nat) : mc_classOf a (2 * (2 * s)) = s := by
  unfold mc_classOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem mc_classOf_w (a : Fin n → Fin m) (q : Fin n) :
    mc_classOf a (2 * (2 * q.val + 1)) = (a q).val := by
  unfold mc_classOf
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * (2 * q.val + 1) / 2 / 2 = q.val by omega, mc_ownerAt_fin]

theorem mc_classOf_y (a : Fin n → Fin m) (q : Fin n) :
    mc_classOf a (2 * q.val + 1) = (a q).val := by
  unfold mc_classOf
  rw [ite_eq_left (by omega), show (2 * q.val + 1) / 2 = q.val by omega, mc_ownerAt_fin]

end Solution

/-! ## The data of a multi-link cut -/

/-- **The data of a multi-link cut**: those of `MultiCutStatement`, with two facts that its proof
derives from the placements, the plain payloads `u q` (`hplain`) and the leaves of `A` at `w` apart
from those at `w'` (`hww`). -/
structure MultiCutData (A : Formula) (w w' : SequentVertex) (m : Nat) where
  hA : IsNegPar A
  xs : Fin m → List (Term signature)
  ys : Fin A.leafRoutes.length → List (Term signature)
  a : Fin A.leafRoutes.length → Fin m
  b : Fin m → Option (Fin A.leafRoutes.length)
  hab : ∀ s q, b s = some q ↔ a q = s
  c : Fin A.leafRoutes.length → Nat
  d : Fin A.leafRoutes.length → Nat
  hc : ∀ q, c q < (xs (a q)).length
  hd : ∀ q, d q < (ys q).length
  u : Fin A.leafRoutes.length → Term signature
  hu : ∀ q, (xs (a q))[c q]'(hc q) =
    siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)
  hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X
  hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
    ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p]
  hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
    ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p]
  hplain : ∀ q, PlainTerm (u q)
  hww : ∀ q q' : Fin A.leafRoutes.length,
    StableSite.address (w.1, w.2 ++ A.leafRoutes[q]) ≠ .address (w'.1, w'.2 ++ A.leafRoutes[q'])

namespace MultiCutData

variable {A : Formula} {w w' : SequentVertex} {m : Nat} (D : MultiCutData A w w' m)

/-! ### The union and its rays -/

/-- **The union that the wired cut contracts**: the star `s` of `X` at `2(2s)`, the wire of the
leaf `q` at `2(2q + 1)`, and the star of `Y` of the leaf `q` at `2q + 1`. -/
noncomputable abbrev union : RawConstellation signature :=
  cutUnion A w w' (starsOf D.xs) (starsOf D.ys)

/-- **The rays of the star `s` of `X`**, at `2(2s)`. -/
theorem rayRef_x (s : Fin m) (p : Nat) : D.union.rayRef (2 * (2 * s.val)) p = (D.xs s)[p]? := by
  rw [rayRef_disjointUnion_even, rayRef_disjointUnion_even, mc_rayRef_starsOf_fin]

/-- **The rays of the wire of the leaf `q`**, at `2(2q + 1)`. -/
theorem rayRef_w (q p : Nat) :
    D.union.rayRef (2 * (2 * q + 1)) p = (wiring A w w').rayRef q p := by
  rw [rayRef_disjointUnion_even, rayRef_disjointUnion_odd]

/-- **The rays of the star of `Y` of the leaf `q`**, at `2q + 1`. -/
theorem rayRef_y (q : Fin A.leafRoutes.length) (p : Nat) :
    D.union.rayRef (2 * q.val + 1) p = (D.ys q)[p]? := by
  rw [rayRef_disjointUnion_odd, mc_rayRef_starsOf_fin]

/-- **The cut ray of the leaf `q` in `X`**, `−w·π_q(u_q)`. -/
theorem rayRef_cutX (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * (D.a q).val)) (D.c q) =
      some (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) := by
  rw [D.rayRef_x, List.getElem?_eq_getElem (D.hc q), D.hu q]

/-- **The cut ray of the leaf `q` in `Y`**, `+w'·π_q(X)`. -/
theorem rayRef_cutY (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * q.val + 1) (D.d q) =
      some (siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  rw [D.rayRef_y, List.getElem?_eq_getElem (D.hd q), D.hv q]

/-- **The first ray of the wire of the leaf `q`**, `+w·π_q(X)`. -/
theorem rayRef_wire₀ (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * q.val + 1)) 0 =
      some (siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) := by
  rw [D.rayRef_w]
  exact (mc_rayRef_wiring D.hA).mpr ⟨q.isLt, .inl ⟨rfl, rfl⟩⟩

/-- **The second ray of the wire of the leaf `q`**, `−w'·π_q(X)`. -/
theorem rayRef_wire₁ (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * q.val + 1)) 1 =
      some (siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  rw [D.rayRef_w]
  exact (mc_rayRef_wiring D.hA).mpr ⟨q.isLt, .inr ⟨rfl, rfl⟩⟩

/-- **Every ray of the union** is a ray of a star of `X`, of a wire, or of a star of `Y`. -/
theorem rayRef_cases {k p : Nat} {x : Term signature} (h : D.union.rayRef k p = some x) :
    (∃ s : Fin m, k = 2 * (2 * s.val) ∧ (D.xs s)[p]? = some x) ∨
      (∃ q : Fin A.leafRoutes.length, k = 2 * (2 * q.val + 1) ∧
        ((p = 0 ∧ x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
          (p = 1 ∧ x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X))) ∨
      ∃ q : Fin A.leafRoutes.length, k = 2 * q.val + 1 ∧ (D.ys q)[p]? = some x := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_disjointUnion_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [rayRef_disjointUnion_of_even e', mc_rayRef_starsOf] at h
      split at h
      · rename_i hlt
        exact .inl ⟨⟨k / 2 / 2, hlt⟩, by show k = 2 * (2 * (k / 2 / 2)); omega, h⟩
      · cases h
    · rw [rayRef_disjointUnion_of_odd e'] at h
      obtain ⟨hlt, hx⟩ := (mc_rayRef_wiring D.hA).mp h
      exact .inr (.inl ⟨⟨k / 2 / 2, hlt⟩, by show k = 2 * (2 * (k / 2 / 2) + 1); omega, hx⟩)
  · rw [rayRef_disjointUnion_of_odd e, mc_rayRef_starsOf] at h
    split at h
    · rename_i hlt
      exact .inr (.inr ⟨⟨k / 2, hlt⟩, by show k = 2 * (k / 2) + 1; omega, h⟩)
    · cases h

/-- **Every star of the union** is a star of `X`, a wire, or a star of `Y`. -/
theorem isSome_cases {k : Nat} (h : (D.union k).isSome) :
    (∃ s : Fin m, k = 2 * (2 * s.val)) ∨
      (∃ q : Fin A.leafRoutes.length, k = 2 * (2 * q.val + 1)) ∨
      ∃ q : Fin A.leafRoutes.length, k = 2 * q.val + 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_disjointUnion_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [isSome_disjointUnion_of_even e'] at h
      exact .inl ⟨⟨k / 2 / 2, mc_lt_of_starsOf D.xs h⟩, by show k = 2 * (2 * (k / 2 / 2)); omega⟩
    · rw [isSome_disjointUnion_of_odd e'] at h
      obtain ⟨π, hπ⟩ := exists_route_of_wiring h
      exact .inr (.inl ⟨⟨k / 2 / 2, (List.getElem?_eq_some_iff.mp hπ).1⟩,
        by show k = 2 * (2 * (k / 2 / 2) + 1); omega⟩)
  · rw [isSome_disjointUnion_of_odd e] at h
    exact .inr (.inr ⟨⟨k / 2, mc_lt_of_starsOf D.ys h⟩, by show k = 2 * (k / 2) + 1; omega⟩)

/-- **The stars of `X` are stars of the union.** -/
theorem isSome_x (s : Fin m) : (D.union (2 * (2 * s.val))).isSome := by
  rw [isSome_disjointUnion_of_even (by omega), show 2 * (2 * s.val) / 2 = 2 * s.val by omega,
    isSome_disjointUnion_of_even (by omega), show 2 * s.val / 2 = s.val by omega]
  exact mc_isSome_starsOf D.xs s

/-- **The leaf whose cut ray a star of `X` holds is unique**: `a` is injective. -/
theorem a_inj {q q' : Fin A.leafRoutes.length} (h : D.a q = D.a q') : q = q' :=
  Option.some.inj (((D.hab (D.a q') q).mpr h).symm.trans ((D.hab (D.a q') q').mpr rfl))

/-! ### The links of the union -/

/-- **The rays of the union with a colour of the interface**: the cut rays of `X` and `Y`, and the
rays of the wires. -/
theorem selected {e : Nat × Nat} {x : Term signature} (hx : D.union.rayRef e.1 e.2 = some x)
    (hs : HasSelectedColour (siteColours (cutSites A w w')) x) :
    (∃ q : Fin A.leafRoutes.length, e = (2 * (2 * (D.a q).val), D.c q) ∧
        x = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) ∨
      (∃ q : Fin A.leafRoutes.length, e = (2 * q.val + 1, D.d q) ∧
        x = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) ∨
      (∃ q : Fin A.leafRoutes.length, e = (2 * (2 * q.val + 1), 0) ∧
        x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
      ∃ q : Fin A.leafRoutes.length, e = (2 * (2 * q.val + 1), 1) ∧
        x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X := by
  obtain ⟨k, p⟩ := e
  rcases D.rayRef_cases hx with ⟨s, rfl, h⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨q, rfl, h⟩
  · obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
    by_cases hq : ∃ q, D.a q = s ∧ p = D.c q
    · obtain ⟨q, rfl, rfl⟩ := hq
      exact .inl ⟨q, rfl, D.hu q⟩
    · exact absurd hs (D.hfreeX s p hp fun q hqs hpq => hq ⟨q, hqs, hpq⟩)
  · exact .inr (.inr (.inl ⟨q, rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨q, rfl, rfl⟩))
  · obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
    by_cases hpd : p = D.d q
    · subst hpd
      exact .inr (.inl ⟨q, rfl, D.hv q⟩)
    · exact absurd hs (D.hfreeY q p hp hpd)

/-- **The links of the union**: for each leaf `q`, the cut ray of `X` with the first ray of the wire
of `q`, and the second ray of that wire with the cut ray of `Y`, each in both orders. -/
theorem dual {e e' : Nat × Nat} {x y : Term signature}
    (hx : D.union.rayRef e.1 e.2 = some x) (hy : D.union.rayRef e'.1 e'.2 = some y)
    (hd : Dual (siteColours (cutSites A w w')) x y) :
    ∃ q : Fin A.leafRoutes.length,
      (e = (2 * (2 * (D.a q).val), D.c q) ∧ e' = (2 * (2 * q.val + 1), 0) ∧
          x = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q) ∧
          y = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
        (e = (2 * (2 * q.val + 1), 0) ∧ e' = (2 * (2 * (D.a q).val), D.c q) ∧
          x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X ∧
          y = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) ∨
        (e = (2 * (2 * q.val + 1), 1) ∧ e' = (2 * q.val + 1, D.d q) ∧
          x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X ∧
          y = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) ∨
        (e = (2 * q.val + 1, D.d q) ∧ e' = (2 * (2 * q.val + 1), 1) ∧
          x = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X ∧
          y = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  have key : ∀ {s s' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}, PlainTerm t →
      PlainTerm t' → Dual (siteColours (cutSites A w w')) (siteRay s ℓ t) (siteRay s' ℓ' t') →
        s = !s' ∧ ℓ = ℓ' := fun ht ht' h => by
    obtain ⟨-, hs, hl, -⟩ := (dual_siteColours_iff ht ht').mp h
    exact ⟨hs, hl⟩
  -- the rays with a colour of the interface: the cut rays of `X` and `Y`, and the wires' rays
  rcases D.selected hx hd.1 with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
  rcases D.selected hy hd.2.1 with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ |
    ⟨q', rfl, rfl⟩
  -- the cut ray of `X` with: a cut ray of `X`, of `Y`, a first ray of a wire, a second one
  · exact absurd (key (D.hplain q) (D.hplain q') hd).1 (by decide)
  · exact absurd (key (D.hplain q) plainTerm_X hd).2 (D.hww q q')
  · obtain rfl := mc_route_inj (key (D.hplain q) plainTerm_X hd).2
    exact ⟨_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact absurd (key (D.hplain q) plainTerm_X hd).1 (by decide)
  -- the cut ray of `Y` with them
  · exact absurd (key plainTerm_X (D.hplain q') hd).2.symm (D.hww q' q)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · obtain rfl := mc_route_inj (key plainTerm_X plainTerm_X hd).2
    exact ⟨_, .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))⟩
  -- the first ray of a wire with them
  · obtain rfl := mc_route_inj (key plainTerm_X (D.hplain q') hd).2
    exact ⟨_, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · exact absurd (key plainTerm_X plainTerm_X hd).2 (D.hww q q')
  -- the second ray of a wire with them
  · exact absurd (key plainTerm_X (D.hplain q') hd).1 (by decide)
  · obtain rfl := mc_route_inj (key plainTerm_X plainTerm_X hd).2
    exact ⟨_, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
  · exact absurd (key plainTerm_X plainTerm_X hd).2.symm (D.hww q' q)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)

/-- **The link at `w·π_q`**: the cut ray of `X` and the first ray of the wire. -/
theorem link₁ (q : Fin A.leafRoutes.length) :
    Dual (siteColours (cutSites A w w'))
      (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q))
      (siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) :=
  (dual_siteColours_iff (D.hplain q) plainTerm_X).mpr
    ⟨.inl (formulaSites_of_route A w (List.getElem_mem q.isLt)), rfl, rfl,
      (unifiable_X (D.u q)).symm⟩

/-- **The family `mc_solution u N` solves the links**: both links of the leaf `q` equate `u q` with
the `X` of the wire, and `cutSubst (u q) N` sends the `X` of the cut ray of `Y` to `u q`. -/
theorem solved (N : Nat) :
    D.union.LinksSolvedBySubstitutions (siteColours (cutSites A w w')) (mc_solution D.u N) := by
  refine linksSolvedBySubstitutions_of_refs fun e e' x y hx hy hd => ?_
  obtain ⟨q, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩⟩ := D.dual hx hy hd
  · dsimp only
    rw [mc_solution_x, mc_solution_w, subst_underlying_siteRay _ _ _ (D.hplain q),
      subst_underlying_siteRay _ _ _ plainTerm_X, Term.subst_var]
    rfl
  · dsimp only
    rw [mc_solution_x, mc_solution_w, subst_underlying_siteRay _ _ _ (D.hplain q),
      subst_underlying_siteRay _ _ _ plainTerm_X, Term.subst_var]
    rfl
  · dsimp only
    rw [mc_solution_w, mc_solution_y, subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]
    rfl
  · dsimp only
    rw [mc_solution_w, mc_solution_y, subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]
    rfl

/-! ### The classes of the union -/

/-- **The star of `X` that holds the cut ray of the leaf `q` reaches the wire of `q`.** -/
theorem reach_w (q : Fin A.leafRoutes.length) :
    D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val))
      (2 * (2 * q.val + 1)) :=
  .single (RawConstellation.linked_of_rayRef (a := (2 * (2 * (D.a q).val), D.c q))
    (b := (2 * (2 * q.val + 1), 0)) (D.rayRef_cutX q) (D.rayRef_wire₀ q) (D.link₁ q))

/-- **And the star of `Y` of the leaf `q`**, through the wire. -/
theorem reach_y (q : Fin A.leafRoutes.length) :
    D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) (2 * q.val + 1) :=
  (D.reach_w q).trans (.single (RawConstellation.linked_of_rayRef
    (a := (2 * (2 * q.val + 1), 1)) (b := (2 * q.val + 1, D.d q)) (D.rayRef_wire₁ q)
    (D.rayRef_cutY q) (mc_link₂ w w' q)))

/-- **Links keep the star of `X` of the class.** -/
theorem linked_classOf {i j : Nat}
    (h : D.union.Linked (siteColours (cutSites A w w')) i j) :
    mc_classOf D.a i = mc_classOf D.a j := by
  obtain ⟨r, r', hd⟩ := h
  obtain ⟨q, ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩⟩ :=
    D.dual (e := (i, r.index.val)) (e' := (j, r'.index.val)) r.rayRef_eq r'.rayRef_eq hd
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, mc_classOf_x, mc_classOf_w]
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, mc_classOf_x, mc_classOf_w]
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, mc_classOf_w, mc_classOf_y]
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, mc_classOf_w, mc_classOf_y]

/-- **And so does reachability**: two stars of one class have one star of `X`. -/
theorem reach_classOf {i j : Nat}
    (h : D.union.LinkReach (siteColours (cutSites A w w')) i j) :
    mc_classOf D.a i = mc_classOf D.a j :=
  RawConstellation.LinkReach.img_eq (fun _ _ hl => D.linked_classOf hl) h

/-! ### The star of a class -/

section Star

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `X` that holds the cut ray of the leaf `q` contracts to its fused
star.** The class is that star, the wire of `q` and the star of `Y` of `q`. Its free rays are those
of the star of `X` off `c q`, under its principal substitution `θ₀`, and those of the star of `Y`
off `d q`, under `θ₁`. The family `mc_solution u N` solves the links, so it factors through the
principal one, which sends the contracted star to the fused one; and back, `μ`, which is `θ₀` below
`N` and `θ₁` shifted by `N` above, since the two links make `θ₀ (u q) = θ₁ X`. -/
theorem star_variant_some {N M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) (q : Fin A.leafRoutes.length)
    (h0 : (D.union (2 * (2 * (D.a q).val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * (D.a q).val), h0⟩)).Variant
      (listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)) := by
  -- the cut rays, the wire's rays, and the two links
  have r₁ := D.rayRef_cutX q
  have r₂ := D.rayRef_cutY q
  have k₀ := D.rayRef_wire₀ q
  have k₁ := D.rayRef_wire₁ q
  have hd₁ := D.link₁ q
  have hd₂ := mc_link₂ w w' q
  have hc := D.hc q
  have hd := D.hd q
  have h1 : (D.union (2 * q.val + 1)).isSome := RawConstellation.isSome_of_rayRef r₂
  have hcl₁ : forestClass H ⟨2 * q.val + 1, h1⟩ = forestClass H ⟨2 * (2 * (D.a q).val), h0⟩ :=
    (forestClass_eq_iff H _ _).mpr (D.reach_y q).symm
  -- the links make `θ₀ (u q) = θ₁ X`
  have hθ : Term.subst (principalSubst hMGU H (2 * (2 * (D.a q).val))) (D.u q) =
      principalSubst hMGU H (2 * q.val + 1) 0 :=
    (subst_underlying_siteRay_inj (D.hplain q) plainTerm_X
      (principalSubst_solves hMGU H (a := (2 * (2 * (D.a q).val), D.c q))
        (b := (2 * (2 * q.val + 1), 0)) r₁ k₀ hd₁)).trans
    (subst_underlying_siteRay_inj plainTerm_X plainTerm_X
      (principalSubst_solves hMGU H (a := (2 * (2 * q.val + 1), 1))
        (b := (2 * q.val + 1, D.d q)) k₁ r₂ hd₂))
  let dc := forestClass H ⟨2 * (2 * (D.a q).val), h0⟩
  -- a free port is a ray of the star of `X` off `c q`, or of the star of `Y` off `d q`
  have hport : ∀ g : Fin (freePortCount dc),
      (∃ p, freeRayRef dc g = (2 * (2 * (D.a q).val), p) ∧ p < (D.xs (D.a q)).length ∧
          p ≠ D.c q) ∨
        (∃ p, freeRayRef dc g = (2 * q.val + 1, p) ∧ p < (D.ys q).length ∧ p ≠ D.d q) := by
    intro g
    have hx := rayRef_freeRayRef dc g
    have himg : mc_classOf D.a (2 * (2 * (D.a q).val)) = mc_classOf D.a (freeRayRef dc g).1 :=
      D.reach_classOf ((contracted_star_rays hMGU H ⟨_, h0⟩).2.2.1 g).1
    rw [mc_classOf_x] at himg
    rcases D.rayRef_cases hx with ⟨s, hk, hp⟩ | ⟨q', hk, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨q', hk, hp⟩
    · rw [hk, mc_classOf_x] at himg
      have hs : s = D.a q := Fin.ext himg.symm
      rw [hs] at hk hp
      refine .inl ⟨_, Prod.ext hk rfl, (List.getElem?_eq_some_iff.mp hp).1, fun hpc => ?_⟩
      exact not_dual_freeRayRef dc g (b := (2 * (2 * q.val + 1), 0))
        (by rw [show freeRayRef dc g = (2 * (2 * (D.a q).val), D.c q) from Prod.ext hk hpc]
            exact r₁)
        k₀ hd₁
    · exact absurd (D.link₁ q').symm (not_dual_freeRayRef dc g
        (b := (2 * (2 * (D.a q').val), D.c q'))
        (by rw [show freeRayRef dc g = (2 * (2 * q'.val + 1), 0) from Prod.ext hk hp]
            exact D.rayRef_wire₀ q')
        (D.rayRef_cutX q'))
    · exact absurd (mc_link₂ w w' q') (not_dual_freeRayRef dc g (b := (2 * q'.val + 1, D.d q'))
        (by rw [show freeRayRef dc g = (2 * (2 * q'.val + 1), 1) from Prod.ext hk hp]
            exact D.rayRef_wire₁ q')
        (D.rayRef_cutY q'))
    · rw [hk, mc_classOf_y] at himg
      have hq' : q' = q := D.a_inj (Fin.ext himg.symm)
      rw [hq'] at hk hp
      refine .inr ⟨_, Prod.ext hk rfl, (List.getElem?_eq_some_iff.mp hp).1, fun hpd => ?_⟩
      exact not_dual_freeRayRef dc g (b := (2 * (2 * q.val + 1), 1))
        (by rw [show freeRayRef dc g = (2 * q.val + 1, D.d q) from Prod.ext hk hpd]
            exact r₂)
        k₁ hd₂.symm
  -- the position of the fused star that a free port stands for
  let G : Fin (freePortCount dc) → Nat := fun g =>
    if (freeRayRef dc g).1 = 2 * (2 * (D.a q).val) then mc_erasedPos (D.c q) (freeRayRef dc g).2
    else (D.xs (D.a q)).length - 1 + mc_erasedPos (D.d q) (freeRayRef dc g).2
  have hG₀ : ∀ g p, freeRayRef dc g = (2 * (2 * (D.a q).val), p) →
      G g = mc_erasedPos (D.c q) p := fun g p h => by
    show (if _ then _ else _) = _
    rw [h]
    exact ite_eq_left rfl
  have hG₁ : ∀ g p, freeRayRef dc g = (2 * q.val + 1, p) →
      G g = (D.xs (D.a q)).length - 1 + mc_erasedPos (D.d q) p := fun g p h => by
    show (if _ then _ else _) = _
    rw [h]
    exact ite_eq_right fun e =>
      absurd (show 2 * q.val + 1 = 2 * (2 * (D.a q).val) from e) (by omega)
  have hlen := mc_length_fused (u := D.u q) (N := N) hc hd
  have hGlt : ∀ g, G g < (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N).length :=
    fun g => by
      rw [hlen]
      rcases hport g with ⟨p, h, hp, hpc⟩ | ⟨p, h, hp, hpc⟩
      · rw [hG₀ g p h]
        have := mc_erasedPos_lt hp hc hpc
        omega
      · rw [hG₁ g p h]
        have := mc_erasedPos_lt hp hd hpc
        omega
  -- the substitution back: `θ₀` below `N`, `θ₁` shifted by `N` above
  let μ : Nat → Term signature := fun z =>
    if z < N then principalSubst hMGU H (2 * (2 * (D.a q).val)) z
    else principalSubst hMGU H (2 * q.val + 1) (z - N)
  have hμ : ∀ t : Term signature, (∀ y, t.HasVar y → y < N) →
      Term.subst μ t = Term.subst (principalSubst hMGU H (2 * (2 * (D.a q).val))) t :=
    fun t ht => Term.subst_congr_hasVar _ _ fun z hz => by
      show (if z < N then _ else _) = _
      rw [ite_eq_left (ht z hz)]
  have huN : ∀ y, (D.u q).HasVar y → y < N := fun y hy =>
    hN (D.a q) _ (List.getElem_mem hc) y (by rw [D.hu q]; exact ⟨⟨0, arity_site _⟩, hy⟩)
  have hμ₁ : ∀ z, Term.subst μ (cutSubst (D.u q) N z) = principalSubst hMGU H (2 * q.val + 1) z :=
    fun z => by
      by_cases hz : z = 0
      · subst hz
        show Term.subst μ (if (0 : Nat) = 0 then D.u q else Term.var (0 + N)) = _
        rw [ite_eq_left rfl, hμ (D.u q) huN, hθ]
      · show Term.subst μ (if z = 0 then D.u q else Term.var (z + N)) = _
        rw [ite_eq_right hz]
        show (if z + N < N then _ else _) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  -- the substitution forth, through the principal one
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (D.solved N)
    ⟨2 * (2 * (D.a q).val), h0⟩
  have hτ₀ : (fun z => Term.subst τ (principalSubst hMGU H (2 * (2 * (D.a q).val)) z)) =
      Term.var :=
    funext fun z => (hτ ⟨_, h0⟩ rfl z).trans (congrFun (mc_solution_x D.u N _) z)
  have hτ₁ : (fun z => Term.subst τ (principalSubst hMGU H (2 * q.val + 1) z)) =
      cutSubst (D.u q) N :=
    funext fun z => (hτ ⟨_, h1⟩ hcl₁ z).trans (congrFun (mc_solution_y D.u N q) z)
  -- the ray of the class at each free port, both ways
  have hray : ∀ g, Term.subst τ ((contractedStar hMGU dc).2 g) =
        (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)[G g]'(hGlt g) ∧
      (contractedStar hMGU dc).2 g =
        Term.subst μ
          ((mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)[G g]'(hGlt g)) := by
    intro g
    rcases hport g with ⟨p, h, hp, hpc⟩ | ⟨p, h, hp, hpc⟩
    · have hx : D.union.rayRef (freeRayRef dc g).1 (freeRayRef dc g).2 =
          some (D.xs (D.a q))[p] := by
        rw [h]
        exact (D.rayRef_x (D.a q) p).trans (List.getElem?_eq_getElem hp)
      have hc' : (contractedStar hMGU dc).2 g =
          Term.subst (principalSubst hMGU H (2 * (2 * (D.a q).val))) (D.xs (D.a q))[p] :=
        (contractedStar_freeRayRef hMGU H dc g hx).trans (by rw [h])
      have hE : (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)[G g]'(hGlt g) =
          (D.xs (D.a q))[p] := by
        rw [getElem_congr_idx (hG₀ g p h)]
        exact mc_getElem_fused_left hc hp hpc _
      rw [hc', hE, SourceDualDescent.subst_subst, hτ₀, Term.subst_var]
      exact ⟨rfl, (hμ _ fun y hy => hN _ _ (List.getElem_mem hp) y hy).symm⟩
    · have hx : D.union.rayRef (freeRayRef dc g).1 (freeRayRef dc g).2 = some (D.ys q)[p] := by
        rw [h]
        exact (D.rayRef_y q p).trans (List.getElem?_eq_getElem hp)
      have hc' : (contractedStar hMGU dc).2 g =
          Term.subst (principalSubst hMGU H (2 * q.val + 1)) (D.ys q)[p] :=
        (contractedStar_freeRayRef hMGU H dc g hx).trans (by rw [h])
      have hE : (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)[G g]'(hGlt g) =
          Term.subst (cutSubst (D.u q) N) (D.ys q)[p] := by
        rw [getElem_congr_idx (hG₁ g p h)]
        exact mc_getElem_fused_right hc hd hp hpc _
      rw [hc', hE, SourceDualDescent.subst_subst, hτ₁, SourceDualDescent.subst_subst]
      exact ⟨rfl, congrArg (fun θ => Term.subst θ (D.ys q)[p]) (funext hμ₁).symm⟩
  -- the correspondence of the rays
  let F : Fin (freePortCount dc) →
      Fin (listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).1 :=
    fun g => ⟨G g, hGlt g⟩
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : G g = G g' := congrArg Fin.val e
    have href : freeRayRef dc g = freeRayRef dc g' := by
      rcases hport g with ⟨p, h, hp, hpc⟩ | ⟨p, h, hp, hpc⟩ <;>
        rcases hport g' with ⟨p', h', hp', hpc'⟩ | ⟨p', h', hp', hpc'⟩
      · rw [hG₀ g p h, hG₀ g' p' h'] at e'
        rw [h, h', mc_erasedPos_inj hpc hpc' e']
      · rw [hG₀ g p h, hG₁ g' p' h'] at e'
        have := mc_erasedPos_lt hp hc hpc
        omega
      · rw [hG₁ g p h, hG₀ g' p' h'] at e'
        have := mc_erasedPos_lt hp' hc hpc'
        omega
      · rw [hG₁ g p h, hG₁ g' p' h'] at e'
        rw [h, h', mc_erasedPos_inj hpc hpc' (by omega)]
    exact Fin.ext (freeRayRef_inj H href).2
  have hv₀ : (forestClass H ⟨2 * (2 * (D.a q).val), h0⟩).HasVertexAt (2 * (2 * (D.a q).val)) :=
    forestClass_hasVertexAt H ⟨_, h0⟩
  have hv₁ : (forestClass H ⟨2 * (2 * (D.a q).val), h0⟩).HasVertexAt (2 * q.val + 1) :=
    hcl₁ ▸ forestClass_hasVertexAt H ⟨_, h1⟩
  have hsurj : ∀ k : Fin (listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).1,
      ∃ g, F g = k := by
    intro ⟨k, hk⟩
    rcases mc_fused_cases hc hd hk with ⟨p, hp, hpc, rfl⟩ | ⟨p, hp, hpc, rfl⟩
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * (2 * (D.a q).val), p))
        ((D.rayRef_x (D.a q) p).trans (List.getElem?_eq_getElem hp)) hv₀
        fun _ _ _ hd' => D.hfreeX (D.a q) p hp
          (fun q' hq' => by rw [D.a_inj hq']; exact hpc) hd'.1
      exact ⟨g, Fin.ext (hG₀ g p hg)⟩
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * q.val + 1, p))
        ((D.rayRef_y q p).trans (List.getElem?_eq_getElem hp)) hv₁
        fun _ _ _ hd' => D.hfreeY q p hp hpc hd'.1
      exact ⟨g, Fin.ext (hG₁ g p hg)⟩
  let πb : IndexBijection (Fin (freePortCount dc))
      (Fin (listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).1) :=
    IndexBijection.ofBijective F hinj hsurj
  have h : ∀ g, Term.subst τ ((contractedStar hMGU dc).2 g) =
      (listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).2 (πb.forward g) :=
    fun g => (hray g).1
  have h' : ∀ k, Term.subst μ
      ((listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).2 k) =
        (contractedStar hMGU dc).2 (πb.backward k) := by
    intro k
    rw [(hray (πb.backward k)).2]
    show _ = Term.subst μ
      ((listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).2
        (πb.forward (πb.backward k)))
    rw [πb.rightInv k]
  exact rawStar_variant_of_mutual_instances
    (a := fun g : Fin (freePortCount dc) => (contractedStar hMGU dc).2 g)
    (b := (listStar (mc_fused (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)).2) πb h h'

/-- **The class of a star of `X` that holds no cut ray is that star alone**, and contracts to it, up
to a variant: no ray of it has a colour of the interface, so all are free; the identity solves the
links, so it factors through the principal substitution, which is the substitution back. -/
theorem star_variant_none {M : Nat} (H : SolvableForest D.union (siteColours (cutSites A w w')) M)
    (s : Fin m) (hs : D.b s = none) (h0 : (D.union (2 * (2 * s.val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * s.val), h0⟩)).Variant (listStar (D.xs s)) := by
  have hnoq : ∀ q, D.a q ≠ s := fun q e => by
    have h := (D.hab s q).mpr e
    rw [hs] at h
    cases h
  have hfree : ∀ (p : Nat) (hp : p < (D.xs s).length),
      ¬ HasSelectedColour (siteColours (cutSites A w w')) (D.xs s)[p] :=
    fun p hp => D.hfreeX s p hp fun q e => absurd e (hnoq q)
  let dc := forestClass H ⟨2 * (2 * s.val), h0⟩
  -- a free port is a ray of the star
  have hport : ∀ g : Fin (freePortCount dc),
      ∃ p, freeRayRef dc g = (2 * (2 * s.val), p) ∧ p < (D.xs s).length := by
    intro g
    have hx := rayRef_freeRayRef dc g
    have himg : mc_classOf D.a (2 * (2 * s.val)) = mc_classOf D.a (freeRayRef dc g).1 :=
      D.reach_classOf ((contracted_star_rays hMGU H ⟨_, h0⟩).2.2.1 g).1
    rw [mc_classOf_x] at himg
    rcases D.rayRef_cases hx with ⟨s', hk, hp⟩ | ⟨q', hk, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨q', hk, -⟩
    · rw [hk, mc_classOf_x] at himg
      have hs' : s' = s := Fin.ext himg.symm
      rw [hs'] at hk hp
      exact ⟨_, Prod.ext hk rfl, (List.getElem?_eq_some_iff.mp hp).1⟩
    · exact absurd (D.link₁ q').symm (not_dual_freeRayRef dc g
        (b := (2 * (2 * (D.a q').val), D.c q'))
        (by rw [show freeRayRef dc g = (2 * (2 * q'.val + 1), 0) from Prod.ext hk hp]
            exact D.rayRef_wire₀ q')
        (D.rayRef_cutX q'))
    · exact absurd (mc_link₂ w w' q') (not_dual_freeRayRef dc g (b := (2 * q'.val + 1, D.d q'))
        (by rw [show freeRayRef dc g = (2 * (2 * q'.val + 1), 1) from Prod.ext hk hp]
            exact D.rayRef_wire₁ q')
        (D.rayRef_cutY q'))
    · rw [hk, mc_classOf_y] at himg
      exact absurd (Fin.ext himg.symm) (hnoq q')
  -- the position in the star that a free port stands for
  let G : Fin (freePortCount dc) → Nat := fun g => (freeRayRef dc g).2
  have hG : ∀ g p, freeRayRef dc g = (2 * (2 * s.val), p) → G g = p := fun g p h =>
    congrArg Prod.snd h
  have hGlt : ∀ g, G g < (D.xs s).length := fun g => by
    obtain ⟨p, h, hp⟩ := hport g
    rw [hG g p h]
    exact hp
  -- the substitution forth, through the principal one
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (D.solved 0) ⟨2 * (2 * s.val), h0⟩
  have hτ₀ : (fun z => Term.subst τ (principalSubst hMGU H (2 * (2 * s.val)) z)) = Term.var :=
    funext fun z => (hτ ⟨_, h0⟩ rfl z).trans (congrFun (mc_solution_x D.u 0 _) z)
  -- the ray of the class at each free port, both ways
  have hray : ∀ g, Term.subst τ ((contractedStar hMGU dc).2 g) = (D.xs s)[G g]'(hGlt g) ∧
      (contractedStar hMGU dc).2 g =
        Term.subst (principalSubst hMGU H (2 * (2 * s.val))) ((D.xs s)[G g]'(hGlt g)) := by
    intro g
    obtain ⟨p, h, hp⟩ := hport g
    have hx : D.union.rayRef (freeRayRef dc g).1 (freeRayRef dc g).2 = some (D.xs s)[p] := by
      rw [h]
      exact (D.rayRef_x s p).trans (List.getElem?_eq_getElem hp)
    have hc : (contractedStar hMGU dc).2 g =
        Term.subst (principalSubst hMGU H (2 * (2 * s.val))) (D.xs s)[p] :=
      (contractedStar_freeRayRef hMGU H dc g hx).trans (by rw [h])
    have hE : (D.xs s)[G g]'(hGlt g) = (D.xs s)[p] := getElem_congr_idx (hG g p h)
    rw [hc, hE, SourceDualDescent.subst_subst, hτ₀, Term.subst_var]
    exact ⟨rfl, rfl⟩
  -- the correspondence of the rays
  let F : Fin (freePortCount dc) → Fin (listStar (D.xs s)).1 := fun g => ⟨G g, hGlt g⟩
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : G g = G g' := congrArg Fin.val e
    obtain ⟨p, h, -⟩ := hport g
    obtain ⟨p', h', -⟩ := hport g'
    rw [hG g p h, hG g' p' h'] at e'
    subst e'
    exact Fin.ext (freeRayRef_inj H (h.trans h'.symm)).2
  have hv₀ : (forestClass H ⟨2 * (2 * s.val), h0⟩).HasVertexAt (2 * (2 * s.val)) :=
    forestClass_hasVertexAt H ⟨_, h0⟩
  have hsurj : ∀ k : Fin (listStar (D.xs s)).1, ∃ g, F g = k := by
    intro ⟨k, hk⟩
    obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * (2 * s.val), k))
      ((D.rayRef_x s k).trans (List.getElem?_eq_getElem hk)) hv₀
      fun _ _ _ hd => hfree k hk hd.1
    exact ⟨g, Fin.ext (hG g k hg)⟩
  let πb : IndexBijection (Fin (freePortCount dc)) (Fin (listStar (D.xs s)).1) :=
    IndexBijection.ofBijective F hinj hsurj
  have h : ∀ g, Term.subst τ ((contractedStar hMGU dc).2 g) =
      (listStar (D.xs s)).2 (πb.forward g) := fun g => (hray g).1
  have h' : ∀ k, Term.subst (principalSubst hMGU H (2 * (2 * s.val))) ((listStar (D.xs s)).2 k) =
      (contractedStar hMGU dc).2 (πb.backward k) := by
    intro k
    rw [(hray (πb.backward k)).2]
    show _ = Term.subst _ ((listStar (D.xs s)).2 (πb.forward (πb.backward k)))
    rw [πb.rightInv k]
  exact rawStar_variant_of_mutual_instances
    (a := fun g : Fin (freePortCount dc) => (contractedStar hMGU dc).2 g)
    (b := (listStar (D.xs s)).2) πb h h'

/-- **Every class contracts to the fused star of its star of `X`.** -/
theorem star_variant {N M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) (s : Fin m)
    (h0 : (D.union (2 * (2 * s.val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * s.val), h0⟩)).Variant
      (listStar (fusedRays D.xs D.ys D.b D.c D.d D.u N s)) := by
  cases hb : D.b s with
  | none =>
      have e : fusedRays D.xs D.ys D.b D.c D.d D.u N s = D.xs s := by
        simp only [fusedRays, hb]
      rw [e]
      exact D.star_variant_none hMGU H s hb h0
  | some q =>
      have e : fusedRays D.xs D.ys D.b D.c D.d D.u N s =
          mc_fused (D.xs s) (D.ys q) (D.c q) (D.d q) (D.u q) N := by
        simp only [fusedRays, hb, mc_fused]
      have hq : D.a q = s := (D.hab s q).mp hb
      subst hq
      rw [e]
      exact D.star_variant_some hMGU hN H q h0

/-- **The contraction of the union is the constellation of the fused stars**, up to presentation:
its classes are the stars of `X`, each with the wires and the stars of `Y` of the leaves whose cut
rays it holds. -/
theorem contracted_equivalent {N M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) :
    (contracted hMGU D.union (siteColours (cutSites A w w'))).PresentationEquivalent
      (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)) := by
  have hocc : ∀ o : (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)).Occurrence,
      (D.union (2 * (2 * o.val))).isSome := fun o =>
    D.isSome_x ⟨o.val, mc_lt_of_starsOf _ o.property⟩
  let f : (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)).Occurrence →
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw D.union)
        (siteColours (cutSites A w w')) :=
    fun o => forestClass H ⟨2 * (2 * o.val), hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have h := D.reach_classOf ((forestClass_eq_iff H _ _).mp e)
    rw [mc_classOf_x, mc_classOf_x] at h
    exact h)
  have hsurj : ∀ dc, ∃ o, f o = dc := by
    intro dc
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H dc
    rcases D.isSome_cases o.property with ⟨s, hs⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨⟨s.val, mc_isSome_starsOf _ s⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
      show D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * s.val)) o.val
      rw [hs]
      exact .refl
    · refine ⟨⟨(D.a q).val, mc_isSome_starsOf _ (D.a q)⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
      show D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) o.val
      rw [hq]
      exact D.reach_w q
    · refine ⟨⟨(D.a q).val, mc_isSome_starsOf _ (D.a q)⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
      show D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) o.val
      rw [hq]
      exact D.reach_y q
  let bij := IndexBijection.ofBijective f hinj hsurj
  have e : (contracted hMGU D.union (siteColours (cutSites A w w'))).PresentationEquivalent
      (RawConstellation.ofFamily
        (fun o : (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)).Occurrence => o.val)
        (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)).starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) bij.symm fun dc => ?_⟩
    have hdc : forestClass H ⟨2 * (2 * (bij.backward dc).val), hocc (bij.backward dc)⟩ = dc :=
      bij.rightInv dc
    have hv := D.star_variant hMGU hN H
      ⟨(bij.backward dc).val, mc_lt_of_starsOf _ (bij.backward dc).property⟩
      (hocc (bij.backward dc))
    rw [hdc] at hv
    show (contractedStar hMGU dc).Variant
      ((starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)).starAt (bij.symm.forward dc))
    rw [show bij.symm.forward dc = bij.backward dc from rfl, mc_starsOf_starAt]
    exact hv
  obtain ⟨e⟩ := e
  exact ⟨e.trans (RawConstellation.ofFamilyStarAt _)⟩

end Star

/-! ### The freeze -/

/-- **No ray of a fused star has a colour of the interface**: the rays of `X` and `Y` off the cut
rays have none, and `cutSubst (u q) N` is plain. -/
theorem fused_not_selected (N : Nat) (s : Fin m) :
    ∀ x ∈ fusedRays D.xs D.ys D.b D.c D.d D.u N s,
      ¬ HasSelectedColour (siteColours (cutSites A w w')) x := by
  intro x hx
  cases hb : D.b s with
  | none =>
      have e : fusedRays D.xs D.ys D.b D.c D.d D.u N s = D.xs s := by
        simp only [fusedRays, hb]
      rw [e] at hx
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
      exact D.hfreeX s p hp fun q e' => by
        have h := (D.hab s q).mpr e'
        rw [hb] at h
        cases h
  | some q =>
      have hq : D.a q = s := (D.hab s q).mp hb
      have e : fusedRays D.xs D.ys D.b D.c D.d D.u N s =
          mc_fused (D.xs s) (D.ys q) (D.c q) (D.d q) (D.u q) N := by
        simp only [fusedRays, hb, mc_fused]
      rw [e] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, hpc, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hx
        exact D.hfreeX s p hp fun q' hq' => by
          rw [D.a_inj (hq'.trans hq.symm)]
          exact hpc
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp, hpd, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hy
        exact fun hs => D.hfreeY q p hp hpd
          (HasSelectedColour.of_subst_plain (mc_plainTerm_cutSubst (D.hplain q) N) hs)

/-- **Freezing keeps the fused stars.** -/
theorem freeze_fused (N : Nat) :
    freeze (cutSites A w w') (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)) =
      starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N) := by
  refine RawConstellation.mapRays_eq_self fun r => freezeRay_of_not_selected ?_
  have h := r.rayRef_eq
  rw [mc_rayRef_starsOf] at h
  split at h
  · obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h
    rw [← hv]
    exact D.fused_not_selected N _ _ (List.getElem_mem hk)
  · cases h

/-- **The frozen contraction of the union is the constellation of the fused stars**, up to
presentation. -/
theorem frozenContraction_equivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {N M : Nat}
    (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) :
    (frozenContraction hMGU (cutSites A w w') D.union).PresentationEquivalent
      (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)) := by
  obtain ⟨e⟩ := D.contracted_equivalent hMGU hN H
  have e' := freeze_presentationEquiv (cutSites A w w') e
  rw [D.freeze_fused N] at e'
  exact ⟨e'⟩

end MultiCutData

/-! ## The multi-link composite -/

/-- **The multi-link composite**: the wired cut at a `⅋` of negative literals `A`, one link per
leaf, of two constellations whose stars hold at most one cut ray each, is the constellation of the
fused stars. The payloads are plain since the rays of `X` are located, and the leaves of `A` at `w`
are apart from those at `w'` since the placement is. -/
theorem wiredCut_multi
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    MultiCutStatement hMGU := by
  intro A hA w w' Γ Δ m hap xs ys hX hY a b hab c d hc hd u hu hv hfreeX hfreeY N hN
  have hww : ∀ q q' : Fin A.leafRoutes.length,
      StableSite.address (w.1, w.2 ++ A.leafRoutes[q]) ≠
        .address (w'.1, w'.2 ++ A.leafRoutes[q']) :=
    fun q q' e => hap.head (A, w') List.mem_cons_self _ ⟨_, rfl⟩ ⟨_, e⟩
  have hplain : ∀ q, PlainTerm (u q) := fun q => by
    have hx : (starsOf xs).rayRef (a q).val (c q) =
        some (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)) := by
      rw [mc_rayRef_starsOf_fin, List.getElem?_eq_getElem (hc q), hu q]
    exact (hX.1.2.rayRef_siteRay hx).1
  let D : MultiCutData A w w' m :=
    ⟨hA, xs, ys, a, b, hab, c, d, hc, hd, u, hu, hv, hfreeX, hfreeY, hplain, hww⟩
  obtain ⟨⟨M, H⟩, ⟨e₁⟩⟩ := wiredCut_contraction hMGU hap hX hY
  obtain ⟨e₂⟩ := D.frozenContraction_equivalent hMGU hN H
  exact ⟨e₁.trans e₂⟩

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
