import TranscendentalSyntax.SwitchedSyntaxGraph

/-!
# Sequentialisation of `CorrectMIX` linkings, for formulas whose ⅋s lie below their ⊗s

The gate that #321's review (section 1) set in #58's C3 programme: derivation linkings onto the
eligible `CorrectMIX` structures, up to presentation. What is proved is about syntax: #321's
cut-free MLL+MIX calculus (`Derivation`: axiom, ⅋, ⊗, MIX, adjacent exchange) against the
library's Danos–Regnier criterion `ProofStructure.CorrectMIX` on #315's structures
(`structureOf Γ L`, `Γ`'s syntax trees with one axiom per pair of `L`). It is proved in full for
one class of formulas here, and reduced in general to one splitting step, proved since in #327
(`SplittingTensor.splittingProperty_all`, through Kotzig's theorem in `UniqueMatchingBridge`).

**The statement.** For a nonempty `⊢ Γ`, a linking `L` of its leaves (`IsLinking`) joining dual
atoms (`JoinsDual`) with `structureOf Γ L` `CorrectMIX`, some `d : Derivation Γ` has
`d.linking` equal to `L` up to the orientation and the order of its pairs (`LinkEquiv`), so
`linkingVehicle d.linking` and `linkingVehicle L` are equivalent presentations
(`linkingVehicle_presentationEquivalent`). `Γ ≠ []` is needed: the empty structure is `CorrectMIX`
and no derivation has an empty conclusion.

**The proof.** By #216's names, `CorrectMIX` gives acyclicity of `L` at the root placement
(`SwitchedSyntaxGraph`). The induction is on the size of a placement (`weight`), with #321's
placements, so that no address is ever relocated: a placement `Θ` at pairwise apart addresses,
`L` a linking of its leaves (`LinkingAt`) joining dual atoms (`TypedAt`), acyclic (`Acyclic`).
- **A ⅋ entry** `A ⅋ B` at `w`: replace it by `A` at `w·l` and `B` at `w·r`; the leaves and `L` are
  unchanged and the switched forests lose one edge, so acyclicity is kept; the par rule, after
  exchanges (`Derivation.exists_links_perm`).
- **Only atoms:** one pair of `L` is an axiom, on two dual atoms; the rest, if any, by MIX.
- **No ⅋ entry, some ⊗ entry:** a MIX split (`MixSplit`) or a splitting tensor (`TensorSplit`),
  each part of the placement taking the pairs of `L` on its leaves (`split_parts`). Whether one
  exists is the **splitting property** (`SplittingProperty`). `sequentialisable_of_splitting` and
  `exists_derivation_of_splitting` prove sequentialisation for every hereditary class of formulas
  with the splitting property.

**The class proved** (`Formula.ParsBelowTensors`): no ⅋ occurs under a ⊗; equivalently an outer
iterated ⅋ of ⅋-free formulas. The restriction is material: a correct linking of a sequent with a
⅋ inside a ⊗ is outside this theorem. The class includes both formulas of Example 6.10's `Γ₆`. With no ⅋ entry,
such a placement is ⅋-free, and every ⊗ entry splits (`tensorSplit_of_parFree`): the leaves joined
to `w·l` by the edges not at `w` make one side, and `w·r` is not among them, since otherwise the
two premise edges of `w` close a cycle. So `exists_derivation` holds for every such `Γ`.

**Which direction uses semantics.** `CorrectMIX ⇒ ∃ derivation` is basis-free. The converse in
`LocatedBasis.correctMIX_iff_exists_derivation` goes through #321's soundness and #315's bridge,
so it assumes a basis with atomic adequacy and the atomic test condition; a syntax-only proof that
every derivation's linking is `CorrectMIX` is not in this file; it is #325's
`Derivation.correctMIX`.

**What blocked the general case here** (closed by #327). `SplittingProperty (fun _ => True)`: with ⅋s inside the
entries, a path from `w·l` to `w·r` avoiding `w` may cross a ⅋ through both premises, so it is in
no switching graph, and acyclicity no longer excludes it. The classical splitting lemma
(Danos–Regnier's, or Girard's through empires) shows that some ⊗ entry still splits; it is not
formalised here; it is proved in #327 (`SplittingTensor.splittingProperty_all`). Given it, `exists_derivation_of_splitting` gives sequentialisation for all of
MLL+MIX with no further work.

**Corollaries in the located linear semantics** (a reconstruction, #58's evidence label 6: at the
stable sites, in #292's linear base, counting classes, on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, over #302's located bases), for formulas whose ⅋s lie below
their ⊗s:
- **soundness for typed correct axiom-only structures** (`LocatedBasis.linkingVehicle_mem`): over
  a basis realising every atomic axiom, the vehicle of a `CorrectMIX` linking joining dual atoms
  lies in `⟦⊢ Γ⟧`, by #321's soundness;
- **membership is correctness** (`LocatedBasis.linkingVehicle_mem_iff`): over a basis that also
  meets #307's atomic test condition (`oneRayBasis` in the calibration), with #315's bridge;
- **typed correct linkings are the derivable ones** (`LocatedBasis.correctMIX_iff_exists_derivation`),
  over such a basis.

**What is not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability, Def 4.24), which ES2022 cites
from Fleury–Retoré and Danos–Regnier; Figure 24's translation (`structureOf Γ d.linking` is #315's
structure, not shown to be the figure's); sequentialisation outside the class; MLL without MIX
(connectedness); cut; ES2022 Thm 6.7 as printed.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Linkings up to the orientation and the order of their pairs -/

/-- **The pairs of `L'` are those of `L`, in order, each in either orientation.** -/
inductive Reorient : Links → Links → Prop
  | nil : Reorient [] []
  | cons {e f : SequentVertex × SequentVertex} {L L' : Links} (h : f = e ∨ f = (e.2, e.1))
      (rest : Reorient L L') : Reorient (e :: L) (f :: L')

theorem Reorient.refl : ∀ L : Links, Reorient L L
  | [] => .nil
  | _ :: L => .cons (.inl rfl) (Reorient.refl L)

theorem Reorient.append {L₁ L₂ L₁' L₂' : Links} (h₁ : Reorient L₁ L₁') (h₂ : Reorient L₂ L₂') :
    Reorient (L₁ ++ L₂) (L₁' ++ L₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

/-- **`L` and `L'` are the same linking up to the orientation and the order of their pairs.** -/
def LinkEquiv (L L' : Links) : Prop :=
  ∃ L₀, Reorient L L₀ ∧ L₀.Perm L'

namespace LinkEquiv

theorem refl (L : Links) : LinkEquiv L L :=
  ⟨L, Reorient.refl L, .refl _⟩

theorem perm {L L' L'' : Links} (h : LinkEquiv L L') (p : L'.Perm L'') : LinkEquiv L L'' :=
  let ⟨L₀, hf, hp⟩ := h
  ⟨L₀, hf, hp.trans p⟩

theorem append {L₁ L₂ L₁' L₂' : Links} (h₁ : LinkEquiv L₁ L₁') (h₂ : LinkEquiv L₂ L₂') :
    LinkEquiv (L₁ ++ L₂) (L₁' ++ L₂') :=
  let ⟨M₁, f₁, p₁⟩ := h₁
  let ⟨M₂, f₂, p₂⟩ := h₂
  ⟨M₁ ++ M₂, f₁.append f₂, p₁.append p₂⟩

theorem swap (u v : SequentVertex) : LinkEquiv [(u, v)] [(v, u)] :=
  ⟨[(v, u)], .cons (.inr rfl) .nil, .refl _⟩

end LinkEquiv

/-! ## Building derivations along equalities of sequents -/

namespace Derivation

private theorem exists_links_perm_aux {Θ Θ' : Placement} (hp : Θ.Perm Θ') :
    ∀ (P : Placement) {Γ' : List Formula} (d : Derivation Γ'),
      (P ++ Θ').map Prod.fst = Γ' → ∀ {Γ : List Formula}, (P ++ Θ).map Prod.fst = Γ →
        ∃ d' : Derivation Γ, d'.links (P ++ Θ) = d.links (P ++ Θ') := by
  induction hp with
  | nil => intro P Γ' d hΓ' Γ hΓ; subst hΓ' hΓ; exact ⟨d, rfl⟩
  | cons x _ ih =>
      intro P Γ' d hΓ' Γ hΓ
      have := ih (P ++ [x]) d (by simpa using hΓ') (Γ := Γ) (by simpa using hΓ)
      simpa using this
  | swap x y l =>
      intro P Γ' d hΓ' Γ hΓ
      have e₁ : Γ' = P.map Prod.fst ++ x.1 :: y.1 :: l.map Prod.fst := by rw [← hΓ']; simp
      have e₂ : Γ = P.map Prod.fst ++ y.1 :: x.1 :: l.map Prod.fst := by rw [← hΓ]; simp
      subst e₁ e₂
      refine ⟨.exch (P.map Prod.fst) d, ?_⟩
      show d.links (swapAt (P.map Prod.fst).length (P ++ y :: x :: l)) = _
      rw [List.length_map, swapAt_append]
  | trans _ _ ih₁ ih₂ =>
      intro P Γ' d hΓ' Γ hΓ
      obtain ⟨d₁, h₁⟩ := ih₂ P d hΓ' rfl
      obtain ⟨d₂, h₂⟩ := ih₁ P d₁ rfl hΓ
      exact ⟨d₂, h₂.trans h₁⟩

/-- **A derivation of a permuted placement**: if `Θ` is a permutation of `Θ'`, a derivation of
the formulas of `Θ'` gives, by exchanges, one of the formulas of `Θ` with the same links. -/
theorem exists_links_perm {Θ Θ' : Placement} (hp : Θ.Perm Θ') {Γ' : List Formula}
    (d : Derivation Γ') (hΓ' : Θ'.map Prod.fst = Γ') {Γ : List Formula}
    (hΓ : Θ.map Prod.fst = Γ) : ∃ d' : Derivation Γ, d'.links Θ = d.links Θ' :=
  exists_links_perm_aux hp [] d hΓ' hΓ

end Derivation

/-! ## Addresses above an address, and the leaves of a placement -/

/-- **`x` is at or above `w`**: the same index, and `w`'s route extended. -/
def Ext (w x : SequentVertex) : Prop := ∃ ρ : List Branch, x = (w.1, w.2 ++ ρ)

theorem Ext.refl (w : SequentVertex) : Ext w w := ⟨[], by simp⟩

theorem Ext.of_child {w x : SequentVertex} {b : Branch} (h : Ext (child w b) x) : Ext w x := by
  obtain ⟨ρ, rfl⟩ := h
  exact ⟨b :: ρ, by simp [child]⟩

theorem Ext.ne_of_child {w x : SequentVertex} {b : Branch} (h : Ext (child w b) x) : x ≠ w := by
  obtain ⟨ρ, rfl⟩ := h
  intro e
  have := congrArg (fun x => x.2.length) e
  simp [child] at this

/-- Two apart addresses have no common address above them. -/
theorem Ext.apart {w w' x : SequentVertex} (h : MLL.Apart (Below w) (Below w')) (hx : Ext w x)
    (hx' : Ext w' x) : False := by
  obtain ⟨ρ, rfl⟩ := hx
  obtain ⟨ρ', e⟩ := hx'
  exact h (.address (w.1, w.2 ++ ρ)) ⟨ρ, rfl⟩ ⟨ρ', by rw [e]⟩

/-- **In a placement at pairwise apart addresses, an address is above one entry at most.** -/
theorem PlacedApart.eq_of_ext : ∀ {Θ : Placement}, PlacedApart Θ →
    ∀ {c d : Formula × SequentVertex} {x : SequentVertex}, c ∈ Θ → d ∈ Θ → Ext c.2 x →
      Ext d.2 x → c = d
  | [], _, _, _, _, hc, _, _, _ => absurd hc List.not_mem_nil
  | a :: Θ, h, c, d, x, hc, hd, hcx, hdx => by
      rcases List.mem_cons.mp hc with hca | hc' <;> rcases List.mem_cons.mp hd with hda | hd'
      · rw [hca, hda]
      · subst hca; exact (Ext.apart (h.head d hd') hcx hdx).elim
      · subst hda; exact (Ext.apart (h.head c hc') hdx hcx).elim
      · exact PlacedApart.eq_of_ext h.tail hc' hd' hcx hdx

theorem mem_placedLeaves {Θ : Placement} {x : SequentVertex} :
    x ∈ placedLeaves Θ ↔ ∃ c ∈ Θ, ∃ π ∈ routes c.1, x = (c.2.1, c.2.2 ++ π) := by
  simp only [placedLeaves, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, π, hπ, rfl⟩
    exact ⟨c, hc, π, hπ, rfl⟩
  · rintro ⟨c, hc, π, hπ, rfl⟩
    exact ⟨c, hc, π, hπ, rfl⟩

theorem ext_of_mem_placedLeaves {c : Formula × SequentVertex} {x : SequentVertex}
    (h : x ∈ placedLeaves [c]) : Ext c.2 x := by
  obtain ⟨c', hc', π, -, rfl⟩ := mem_placedLeaves.mp h
  rw [List.mem_singleton.mp hc']
  exact ⟨π, rfl⟩

theorem placedLeaves_append (Θ Θ' : Placement) :
    placedLeaves (Θ ++ Θ') = placedLeaves Θ ++ placedLeaves Θ' :=
  List.flatMap_append

theorem placedLeaves_cons (c : Formula × SequentVertex) (Θ : Placement) :
    placedLeaves (c :: Θ) = placedLeaves [c] ++ placedLeaves Θ := by
  simp [placedLeaves]

theorem placedLeaves_perm {Θ Θ' : Placement} (h : Θ.Perm Θ') :
    (placedLeaves Θ).Perm (placedLeaves Θ') :=
  h.flatMap_right _

/-- **The leaves of a placement at pairwise apart addresses are distinct.** -/
theorem PlacedApart.nodup_leaves : ∀ {Θ : Placement}, PlacedApart Θ → (placedLeaves Θ).Nodup
  | [], _ => List.nodup_nil
  | c :: Θ, h => by
      rw [placedLeaves_cons, List.nodup_append]
      refine ⟨?_, PlacedApart.nodup_leaves h.tail, ?_⟩
      · simp only [placedLeaves, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact nodup_map_of_inj (fun π π' e => by simpa using e) (routes_nodup c.1)
      · intro x hx y hy e
        subst e
        obtain ⟨d, hd, π, -, rfl⟩ := mem_placedLeaves.mp hy
        exact Ext.apart (h.head d hd) (ext_of_mem_placedLeaves hx) ⟨π, rfl⟩

/-- **The leaves of a compound formula are above its children.** -/
theorem placedLeaves_unfold (A B C : Formula) (w : SequentVertex) (Θ : Placement)
    (hC : C = .par A B ∨ C = .tensor A B) :
    placedLeaves ((C, w) :: Θ) =
      placedLeaves ((A, child w .left) :: (B, child w .right) :: Θ) := by
  rw [placedLeaves_children A B w Θ C hC]
  simp [placedLeaves]

/-! ## Formulas at the vertices of a placement -/

/-- **The formula at the address of an entry is its formula.** -/
theorem PlacedVertex.eq_of_mem {Θ : Placement} (h : PlacedApart Θ) {c : Formula × SequentVertex}
    (hc : c ∈ Θ) {C : Formula} (hv : PlacedVertex Θ c.2 C) :
    C = c.1 := by
  obtain ⟨c', hc', π, e, hπ⟩ := hv
  have := h.eq_of_ext hc hc' (Ext.refl _) ⟨π, e⟩
  subst this
  have hπ' : π = [] := by
    have := congrArg (fun x => x.2.length) e
    simp only [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hπ'
  simp only [Formula.at?, Option.some.injEq] at hπ
  exact hπ.symm

/-- **A formula at a vertex of a part of a placement**, when the vertex is a leaf of the part. -/
theorem PlacedVertex.restrict {Θ Θa Θb : Placement} (h : PlacedApart Θ) (hp : Θ.Perm (Θa ++ Θb))
    {x : SequentVertex} {C : Formula} (hv : PlacedVertex Θ x C) (hx : x ∈ placedLeaves Θa) :
    PlacedVertex Θa x C := by
  obtain ⟨c, hc, π, e, hπ⟩ := hv
  obtain ⟨c', hc', π', -, e'⟩ := mem_placedLeaves.mp hx
  have hc'Θ : c' ∈ Θ := hp.mem_iff.mpr (List.mem_append_left _ hc')
  have := h.eq_of_ext hc hc'Θ ⟨π, e⟩ ⟨π', e'⟩
  subst this
  exact ⟨c, hc', π, e, hπ⟩

theorem PlacedVertex.perm {Θ Θ' : Placement} (hp : Θ.Perm Θ') {x : SequentVertex} {C : Formula}
    (hv : PlacedVertex Θ x C) : PlacedVertex Θ' x C :=
  hv.mono fun _ h => hp.mem_iff.mp h

/-- **An atomic formula at a vertex of a compound entry is at a vertex of its children.** -/
theorem PlacedVertex.unfold {A B C : Formula} {w : SequentVertex} {Θ : Placement}
    (hC : C = .par A B ∨ C = .tensor A B) {x : SequentVertex} {D : Formula}
    (hv : PlacedVertex ((C, w) :: Θ) x D) (hD : D.IsAtomic = true) :
    PlacedVertex ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ) x D := by
  obtain ⟨c, hc, π, e, hπ⟩ := hv
  rcases List.mem_cons.mp hc with rfl | hc
  · match π, hπ with
    | [], hπ =>
        simp only [Formula.at?, Option.some.injEq] at hπ
        subst hπ
        rcases hC with rfl | rfl <;> cases hD
    | .left :: π, hπ =>
        refine ⟨(A, MLL.child w .left), List.mem_cons_self, π, by rw [e]; simp [MLL.child], ?_⟩
        rcases hC with rfl | rfl <;> exact hπ
    | .right :: π, hπ =>
        refine ⟨(B, MLL.child w .right), List.mem_cons_of_mem _ List.mem_cons_self, π,
          by rw [e]; simp [MLL.child], ?_⟩
        rcases hC with rfl | rfl <;> exact hπ
  · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), π, e, hπ⟩

/-! ## The edges of the children -/

theorem treeEdges_children_subset (ϕ : Switching) {A B C : Formula} {w : SequentVertex}
    (hC : C = .par A B ∨ C = .tensor A B) {f : SequentVertex × SequentVertex}
    (hf : f ∈ treeEdges ϕ A (child w .left) ++ treeEdges ϕ B (child w .right)) :
    f ∈ treeEdges ϕ C w := by
  rcases hC with rfl | rfl <;> simp only [treeEdges, List.mem_cons] <;> simp_all

/-- **Unfolding a compound entry keeps acyclicity.** -/
theorem Acyclic.unfold {A B C : Formula} {w : SequentVertex} {Θ : Placement} {L : Links}
    (hC : C = .par A B ∨ C = .tensor A B) (h : Acyclic ((C, w) :: Θ) L) :
    Acyclic ((A, child w .left) :: (B, child w .right) :: Θ) L := fun ϕ =>
  (h ϕ).mono fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ hf
    · refine List.mem_append_right _ ?_
      obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
      rcases List.mem_cons.mp hc with rfl | hc
      · exact mem_placedEdges.mpr ⟨_, List.mem_cons_self,
          treeEdges_children_subset ϕ hC (List.mem_append_left _ hf)⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact mem_placedEdges.mpr ⟨_, List.mem_cons_self,
          treeEdges_children_subset ϕ hC (List.mem_append_right _ hf)⟩
      · exact mem_placedEdges.mpr ⟨c, List.mem_cons_of_mem _ hc, hf⟩

theorem Acyclic.perm {Θ Θ' : Placement} {L : Links} (hp : Θ.Perm Θ') (h : Acyclic Θ L) :
    Acyclic Θ' L :=
  h.mono (fun _ hc => hp.mem_iff.mpr hc) fun _ he => he

/-! ## Linkings at a placement -/

/-- **`L` is a linking of the leaves of `Θ`**: its ends are a permutation of them. -/
def LinkingAt (Θ : Placement) (L : Links) : Prop := (linkEnds L).Perm (placedLeaves Θ)

/-- **`L` joins dual atoms at `Θ`**: the first end of each pair carries an atomic formula `C`,
the second `C^⊥`. -/
def TypedAt (Θ : Placement) (L : Links) : Prop :=
  ∀ e ∈ L, ∃ C, PlacedVertex Θ e.1 C ∧ C.IsAtomic = true ∧ PlacedVertex Θ e.2 C.dual

/-- The first parts of two permuted splits of a list without duplicates are permuted, when each
part lies in its counterpart. -/
theorem perm_left_of_append {α : Type} {A B C D : List α} (h : (A ++ B).Perm (C ++ D))
    (hn : (C ++ D).Nodup) (hA : ∀ x ∈ A, x ∈ C) (hB : ∀ x ∈ B, x ∈ D) : A.Perm C := by
  have hn' := h.nodup_iff.mpr hn
  obtain ⟨hnA, -, -⟩ := List.nodup_append.mp hn'
  obtain ⟨hnC, -, hdisj⟩ := List.nodup_append.mp hn
  refine (List.perm_ext_iff_of_nodup hnA hnC).mpr fun x => ⟨hA x, fun hx => ?_⟩
  rcases List.mem_append.mp (h.mem_iff.mpr (List.mem_append_left _ hx)) with hx' | hx'
  · exact hx'
  · exact absurd rfl (hdisj x hx x (hB x hx'))

/-- **A split of a placement and of a linking that respects it** gives, on each part, a linking at
pairwise apart addresses, joining dual atoms, acyclic. -/
theorem split_parts {Θ Θ₁ Θ₂ : Placement} {L L₁ L₂ : Links} (hp : Θ.Perm (Θ₁ ++ Θ₂))
    (hL : L.Perm (L₁ ++ L₂)) (h₁ : ∀ e ∈ L₁, e.1 ∈ placedLeaves Θ₁ ∧ e.2 ∈ placedLeaves Θ₁)
    (h₂ : ∀ e ∈ L₂, e.1 ∈ placedLeaves Θ₂ ∧ e.2 ∈ placedLeaves Θ₂) (ha : PlacedApart Θ)
    (hl : LinkingAt Θ L) (ht : TypedAt Θ L) (hc : Acyclic Θ L) :
    (PlacedApart Θ₁ ∧ LinkingAt Θ₁ L₁ ∧ TypedAt Θ₁ L₁ ∧ Acyclic Θ₁ L₁) ∧
      (PlacedApart Θ₂ ∧ LinkingAt Θ₂ L₂ ∧ TypedAt Θ₂ L₂ ∧ Acyclic Θ₂ L₂) := by
  have ha' : PlacedApart (Θ₁ ++ Θ₂) := ha.perm hp.symm
  have hp' : Θ.Perm (Θ₂ ++ Θ₁) := hp.trans List.perm_append_comm
  have hn : (placedLeaves Θ₁ ++ placedLeaves Θ₂).Nodup := by
    rw [← placedLeaves_append]; exact ha'.nodup_leaves
  have hends : (linkEnds L₁ ++ linkEnds L₂).Perm (placedLeaves Θ₁ ++ placedLeaves Θ₂) := by
    rw [← linkEnds_append, ← placedLeaves_append]
    exact ((hL.flatMap_right _).symm.trans hl).trans (placedLeaves_perm hp)
  have sub₁ : ∀ x ∈ linkEnds L₁, x ∈ placedLeaves Θ₁ := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (h₁ e he).1
    · rw [List.mem_singleton.mp hx]; exact (h₁ e he).2
  have sub₂ : ∀ x ∈ linkEnds L₂, x ∈ placedLeaves Θ₂ := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (h₂ e he).1
    · rw [List.mem_singleton.mp hx]; exact (h₂ e he).2
  have mL₁ : ∀ e ∈ L₁, e ∈ L := fun e he => hL.mem_iff.mpr (List.mem_append_left _ he)
  have mL₂ : ∀ e ∈ L₂, e ∈ L := fun e he => hL.mem_iff.mpr (List.mem_append_right _ he)
  refine ⟨⟨ha'.sublist (List.sublist_append_left _ _),
      perm_left_of_append hends hn sub₁ sub₂, fun e he => ?_,
      hc.mono (fun c hc => hp.mem_iff.mpr (List.mem_append_left _ hc)) mL₁⟩,
    ⟨ha'.sublist (List.sublist_append_right _ _),
      perm_left_of_append (List.perm_append_comm.trans (hends.trans List.perm_append_comm))
        (List.perm_append_comm.nodup_iff.mp hn) sub₂ sub₁, fun e he => ?_,
      hc.mono (fun c hc => hp.mem_iff.mpr (List.mem_append_right _ hc)) mL₂⟩⟩
  · obtain ⟨C, v₁, hC, v₂⟩ := ht e (mL₁ e he)
    exact ⟨C, v₁.restrict ha hp (h₁ e he).1, hC, v₂.restrict ha hp (h₁ e he).2⟩
  · obtain ⟨C, v₁, hC, v₂⟩ := ht e (mL₂ e he)
    exact ⟨C, v₁.restrict ha hp' (h₂ e he).1, hC, v₂.restrict ha hp' (h₂ e he).2⟩

/-! ## The size of a placement -/

/-- **The size of a placement**: the sum of the sizes of its formulas. -/
def weight : Placement → Nat
  | [] => 0
  | c :: Θ => c.1.size + weight Θ

theorem weight_append : ∀ Θ Θ' : Placement, weight (Θ ++ Θ') = weight Θ + weight Θ'
  | [], _ => by simp [weight]
  | c :: Θ, Θ' => by simp only [List.cons_append, weight, weight_append Θ Θ']; omega

theorem weight_perm {Θ Θ' : Placement} (hp : Θ.Perm Θ') : weight Θ = weight Θ' := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [weight, ih]
  | swap => simp only [weight]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem weight_pos : ∀ {Θ : Placement}, Θ ≠ [] → 0 < weight Θ
  | [], h => absurd rfl h
  | c :: _, _ => by have := EtaStructure.size_pos c.1; simp only [weight]; omega

/-! ## Splits, and the rules that use them -/

/-- **A placement whose formulas have a cut-free derivation with the linking `L`**, up to the
orientation and order of its pairs. -/
def Sequentialisable (Θ : Placement) (L : Links) : Prop :=
  ∃ d : Derivation (Θ.map Prod.fst), LinkEquiv (d.links Θ) L

/-- **A MIX split** of `Θ` and `L`: two nonempty parts of `Θ`, and a split of `L` into pairs of
leaves of each part. -/
def MixSplit (Θ : Placement) (L : Links) : Prop :=
  ∃ Θ₁ Θ₂ L₁ L₂, Θ.Perm (Θ₁ ++ Θ₂) ∧ Θ₁ ≠ [] ∧ Θ₂ ≠ [] ∧ L.Perm (L₁ ++ L₂) ∧
    (∀ e ∈ L₁, e.1 ∈ placedLeaves Θ₁ ∧ e.2 ∈ placedLeaves Θ₁) ∧
    (∀ e ∈ L₂, e.1 ∈ placedLeaves Θ₂ ∧ e.2 ∈ placedLeaves Θ₂)

/-- **A splitting tensor** of `Θ` and `L`: an entry `A ⊗ B` at `w`, and a split of the other
entries and of `L`, the pairs of each part joining leaves of `A` at `w·l` and the first part, or
of `B` at `w·r` and the second. -/
def TensorSplit (Θ : Placement) (L : Links) : Prop :=
  ∃ A B w Θ₁ Θ₂ L₁ L₂, Θ.Perm ((.tensor A B, w) :: (Θ₁ ++ Θ₂)) ∧ L.Perm (L₁ ++ L₂) ∧
    (∀ e ∈ L₁, e.1 ∈ placedLeaves ((A, child w .left) :: Θ₁) ∧
      e.2 ∈ placedLeaves ((A, child w .left) :: Θ₁)) ∧
    (∀ e ∈ L₂, e.1 ∈ placedLeaves ((B, child w .right) :: Θ₂) ∧
      e.2 ∈ placedLeaves ((B, child w .right) :: Θ₂))

theorem Sequentialisable.perm {Θ Θ' : Placement} {L L' : Links} (hp : Θ.Perm Θ')
    (hL : L'.Perm L) (h : Sequentialisable Θ' L') : Sequentialisable Θ L := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := Derivation.exists_links_perm hp d rfl rfl
  exact ⟨d', hd' ▸ hd.perm hL⟩

/-- **The MIX rule.** -/
theorem Sequentialisable.mix {Θ₁ Θ₂ : Placement} {L₁ L₂ : Links} (h₁ : Sequentialisable Θ₁ L₁)
    (h₂ : Sequentialisable Θ₂ L₂) : Sequentialisable (Θ₁ ++ Θ₂) (L₁ ++ L₂) := by
  obtain ⟨d₁, e₁⟩ := h₁
  obtain ⟨d₂, e₂⟩ := h₂
  obtain ⟨d, hd⟩ := Derivation.exists_links_perm (List.Perm.refl (Θ₁ ++ Θ₂)) (.mix d₁ d₂)
    List.map_append rfl
  refine ⟨d, ?_⟩
  rw [hd]
  show LinkEquiv (d₁.links ((Θ₁ ++ Θ₂).take (Θ₁.map Prod.fst).length) ++
    d₂.links ((Θ₁ ++ Θ₂).drop (Θ₁.map Prod.fst).length)) _
  rw [List.length_map, List.take_left' rfl, List.drop_left' rfl]
  exact e₁.append e₂

/-- **The tensor rule.** -/
theorem Sequentialisable.tensor {A B : Formula} {w : SequentVertex} {Θ₁ Θ₂ : Placement}
    {L₁ L₂ : Links} (h₁ : Sequentialisable ((A, child w .left) :: Θ₁) L₁)
    (h₂ : Sequentialisable ((B, child w .right) :: Θ₂) L₂) :
    Sequentialisable ((.tensor A B, w) :: (Θ₁ ++ Θ₂)) (L₁ ++ L₂) := by
  obtain ⟨d₁, e₁⟩ := h₁
  obtain ⟨d₂, e₂⟩ := h₂
  obtain ⟨d, hd⟩ := Derivation.exists_links_perm
    (List.Perm.refl ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂))) (Derivation.tensor d₁ d₂)
    (by simp) rfl
  refine ⟨d, ?_⟩
  rw [hd]
  show LinkEquiv (d₁.links ((A, child w .left) :: (Θ₁ ++ Θ₂).take (Θ₁.map Prod.fst).length) ++
    d₂.links ((B, child w .right) :: (Θ₁ ++ Θ₂).drop (Θ₁.map Prod.fst).length)) _
  rw [List.length_map, List.take_left' rfl, List.drop_left' rfl]
  exact e₁.append e₂

/-- **The par rule.** -/
theorem Sequentialisable.par {A B : Formula} {w : SequentVertex} {Θ : Placement} {L : Links}
    (h : Sequentialisable ((A, child w .left) :: (B, child w .right) :: Θ) L) :
    Sequentialisable ((.par A B, w) :: Θ) L := by
  obtain ⟨d, e⟩ := h
  exact ⟨.par d, e⟩

/-- **The axiom**, with an atom `C` at `u` and `C^⊥` at `v`, in either order. -/
theorem Sequentialisable.ax {C : Formula} (hC : C.IsAtomic = true) (u v : SequentVertex) :
    Sequentialisable [(C, u), (C.dual, v)] [(u, v)] := by
  cases C with
  | atom i => exact ⟨.ax i, LinkEquiv.refl _⟩
  | negAtom i =>
      refine ⟨.exch [] (.ax i), ?_⟩
      show LinkEquiv [(v, u)] [(u, v)]
      exact LinkEquiv.swap v u
  | tensor => cases hC
  | par => cases hC

/-! ## A placement of atoms -/

theorem routes_atomic {C : Formula} (hC : C.IsAtomic = true) : routes C = [[]] := by
  cases C <;> first | rfl | cases hC

theorem placedLeaves_atomic {c : Formula × SequentVertex} (hc : c.1.IsAtomic = true) :
    placedLeaves [c] = [c.2] := by
  simp [placedLeaves, routes_atomic hc]

/-- **The pairs of a linking of atoms**: an axiom `(u, v)` with an atom `C` at `u` and `C^⊥` at
`v`, and the other pairs on the other atoms. -/
theorem atoms_case {Θ : Placement} {L : Links} (hne : Θ ≠ [])
    (hat : ∀ c ∈ Θ, c.1.IsAtomic = true) (ha : PlacedApart Θ) (hl : LinkingAt Θ L)
    (ht : TypedAt Θ L) :
    ∃ C u v Θ₂ L₂, C.IsAtomic = true ∧ Θ.Perm ((C, u) :: (C.dual, v) :: Θ₂) ∧
      L = (u, v) :: L₂ ∧ ∀ f ∈ L₂, f.1 ∈ placedLeaves Θ₂ ∧ f.2 ∈ placedLeaves Θ₂ := by
  have leaf : ∀ {x}, x ∈ placedLeaves Θ → ∃ c ∈ Θ, c.2 = x := fun {x} hx => by
    obtain ⟨c, hc, π, hπ, rfl⟩ := mem_placedLeaves.mp hx
    rw [routes_atomic (hat c hc), List.mem_singleton] at hπ
    subst hπ
    exact ⟨c, hc, by simp⟩
  have leaf' : ∀ {c Θ'}, c ∈ Θ' → c.1.IsAtomic = true → c.2 ∈ placedLeaves Θ' := fun hc hc' =>
    mem_placedLeaves.mpr ⟨_, hc, [], by rw [routes_atomic hc']; simp, by simp⟩
  have hnd : (linkEnds L).Nodup := hl.nodup_iff.mpr ha.nodup_leaves
  match L, hl, ht, hnd with
  | [], hl, _, _ =>
      obtain ⟨c, Θ', rfl⟩ := List.exists_cons_of_ne_nil hne
      have := hl.symm.subset (leaf' List.mem_cons_self (hat c List.mem_cons_self))
      simp [linkEnds] at this
  | e :: L₂, hl, ht, hnd =>
      have he₁ : e.1 ∈ placedLeaves Θ := hl.subset (by simp [linkEnds])
      have he₂ : e.2 ∈ placedLeaves Θ := hl.subset (by simp [linkEnds])
      obtain ⟨c₁, hc₁, h₁⟩ := leaf he₁
      obtain ⟨c₂, hc₂, h₂⟩ := leaf he₂
      obtain ⟨C, v₁, hC, v₂⟩ := ht e List.mem_cons_self
      rw [← h₁] at v₁
      rw [← h₂] at v₂
      have e₁ := v₁.eq_of_mem ha hc₁
      have e₂ := v₂.eq_of_mem ha hc₂
      simp only [linkEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or] at hnd
      have hne₁₂ : c₁ ≠ c₂ := fun e => hnd.1.1 (by rw [← h₁, ← h₂, e])
      have hp : Θ.Perm (c₁ :: c₂ :: (Θ.erase c₁).erase c₂) :=
        (List.perm_cons_erase hc₁).trans
          ((List.perm_cons_erase (List.mem_erase_of_ne hne₁₂.symm |>.mpr hc₂)).cons c₁)
      refine ⟨C, e.1, e.2, (Θ.erase c₁).erase c₂, L₂, hC, ?_, rfl, ?_⟩
      · have hc₁' : c₁ = (C, e.1) := by rw [← h₁, e₁]
        have hc₂' : c₂ = (C.dual, e.2) := by rw [← h₂, e₂]
        rw [← hc₁', ← hc₂']
        exact hp
      · have side : ∀ x, x ∈ linkEnds L₂ → x ∈ placedLeaves ((Θ.erase c₁).erase c₂) := by
          intro x hx
          have hx' : x ∈ linkEnds (e :: L₂) := by
            rw [linkEnds, List.flatMap_cons]; exact List.mem_append_right _ hx
          obtain ⟨f', hf', hxf⟩ := List.mem_flatMap.mp hx
          have hxf' : x = f'.1 ∨ x = f'.2 := by simpa using hxf
          obtain ⟨c, hc, rfl⟩ := leaf (hl.subset hx')
          have hx₁ : c.2 ≠ e.1 := fun h => hnd.1.2 ⟨f', hf', by
            rcases hxf' with h' | h' <;> rw [← h, h'] <;> simp⟩
          have hx₂ : c.2 ≠ e.2 := fun h => hnd.2.1 ⟨f', hf', by
            rcases hxf' with h' | h' <;> rw [← h, h'] <;> simp⟩
          have hm := hp.mem_iff.mp hc
          simp only [List.mem_cons] at hm
          rcases hm with rfl | rfl | hm
          · exact absurd h₁ hx₁
          · exact absurd h₂ hx₂
          · exact leaf' hm (hat c hc)
        intro f hf
        exact ⟨side _ (List.mem_flatMap.mpr ⟨f, hf, by simp⟩),
          side _ (List.mem_flatMap.mpr ⟨f, hf, by simp⟩)⟩

/-! ## Sequentialisation, from a splitting property -/

theorem isAtomic_dual {C : Formula} (h : C.IsAtomic = true) : C.dual.IsAtomic = true := by
  cases C <;> first | rfl | cases h

/-- **A class of formulas closed under taking premises.** -/
def Hereditary (F : Formula → Prop) : Prop :=
  ∀ A B, (F (.tensor A B) → F A ∧ F B) ∧ (F (.par A B) → F A ∧ F B)

/-- **The splitting property for a class of formulas**: every acyclic linking of dual atoms at a
placement of formulas of the class, at pairwise apart addresses, with no ⅋ entry and some ⊗ entry,
has a MIX split or a splitting tensor. -/
def SplittingProperty (F : Formula → Prop) : Prop :=
  ∀ (Θ : Placement) (L : Links), (∀ c ∈ Θ, F c.1) → PlacedApart Θ → LinkingAt Θ L →
    TypedAt Θ L → Acyclic Θ L → (∀ c ∈ Θ, ∀ A B, c.1 ≠ .par A B) →
      (∃ c ∈ Θ, ∃ A B, c.1 = .tensor A B) → MixSplit Θ L ∨ TensorSplit Θ L

theorem linkEnds_eq_nil {L : Links} (h : linkEnds L = []) : L = [] := by
  cases L with
  | nil => rfl
  | cons e L => simp [linkEnds] at h

/-- **Sequentialisation from a splitting property**, by induction on the size of the placement: a
⅋ entry is the par rule's conclusion; otherwise a ⊗ entry gives, by the splitting property, a MIX
or a tensor rule; otherwise the entries are atoms, one axiom and a MIX for the rest. -/
theorem sequentialisable_of_splitting {F : Formula → Prop} (hF : Hereditary F)
    (hs : SplittingProperty F) :
    ∀ (N : Nat) (Θ : Placement) (L : Links), weight Θ ≤ N → Θ ≠ [] → (∀ c ∈ Θ, F c.1) →
      PlacedApart Θ → LinkingAt Θ L → TypedAt Θ L → Acyclic Θ L → Sequentialisable Θ L
  | 0, _, _, hw, hne, _, _, _, _, _ => absurd (weight_pos hne) (by omega)
  | N + 1, Θ, L, hw, hne, hFΘ, ha, hl, ht, hc => by
    have ih := sequentialisable_of_splitting hF hs N
    by_cases hp : ∃ c ∈ Θ, ∃ A B, c.1 = .par A B
    · obtain ⟨⟨C, w⟩, hcΘ, A, B, hcAB⟩ := hp
      simp only at hcAB
      subst hcAB
      have hperm := List.perm_cons_erase hcΘ
      have ha₀ : PlacedApart ((.par A B, w) :: Θ.erase (.par A B, w)) := ha.perm hperm.symm
      have hw' := weight_perm hperm
      simp only [weight, Formula.size] at hw'
      have hFAB := (hF A B).2 (hFΘ _ hcΘ)
      refine Sequentialisable.perm hperm (.refl L) (Sequentialisable.par
        (ih _ L ?_ (List.cons_ne_nil _ _) ?_ ha₀.children ?_ ?_ ?_))
      · simp only [weight]; omega
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact hFAB.1
        · exact hFAB.2
        · exact hFΘ c (List.mem_of_mem_erase hc)
      · rw [LinkingAt, ← placedLeaves_unfold A B _ w _ (.inl rfl)]
        exact hl.trans (placedLeaves_perm hperm)
      · intro e he
        obtain ⟨C, v₁, hC, v₂⟩ := ht e he
        exact ⟨C, (v₁.perm hperm).unfold (.inl rfl) hC, hC,
          (v₂.perm hperm).unfold (.inl rfl) (isAtomic_dual hC)⟩
      · exact (hc.perm hperm).unfold (.inl rfl)
    by_cases ht' : ∃ c ∈ Θ, ∃ A B, c.1 = .tensor A B
    · have hnp : ∀ c ∈ Θ, ∀ A B, c.1 ≠ .par A B := fun c hc A B e => hp ⟨c, hc, A, B, e⟩
      rcases hs Θ L hFΘ ha hl ht hc hnp ht' with hm | hts
      · obtain ⟨Θ₁, Θ₂, L₁, L₂, hp₁, hn₁, hn₂, hL, h₁, h₂⟩ := hm
        obtain ⟨⟨a₁, l₁, t₁, c₁⟩, ⟨a₂, l₂, t₂, c₂⟩⟩ := split_parts hp₁ hL h₁ h₂ ha hl ht hc
        have hw' := weight_perm hp₁
        rw [weight_append] at hw'
        have := weight_pos hn₁
        have := weight_pos hn₂
        have hm : ∀ c, c ∈ Θ₁ ∨ c ∈ Θ₂ → c ∈ Θ := fun c hc =>
          hp₁.mem_iff.mpr (List.mem_append.mpr hc)
        exact (Sequentialisable.mix
          (ih Θ₁ L₁ (by omega) hn₁ (fun c hc => hFΘ c (hm c (.inl hc))) a₁ l₁ t₁ c₁)
          (ih Θ₂ L₂ (by omega) hn₂ (fun c hc => hFΘ c (hm c (.inr hc))) a₂ l₂ t₂ c₂)).perm
          hp₁ hL.symm
      · obtain ⟨A, B, w, Θ₁, Θ₂, L₁, L₂, hp₁, hL, h₁, h₂⟩ := hts
        have ha₀ : PlacedApart ((.tensor A B, w) :: (Θ₁ ++ Θ₂)) := ha.perm hp₁.symm
        have hlu : LinkingAt ((A, child w .left) :: (B, child w .right) :: (Θ₁ ++ Θ₂)) L := by
          rw [LinkingAt, ← placedLeaves_unfold A B _ w _ (.inr rfl)]
          exact hl.trans (placedLeaves_perm hp₁)
        have htu : TypedAt ((A, child w .left) :: (B, child w .right) :: (Θ₁ ++ Θ₂)) L := by
          intro e he
          obtain ⟨C, v₁, hC, v₂⟩ := ht e he
          exact ⟨C, (v₁.perm hp₁).unfold (.inr rfl) hC, hC,
            (v₂.perm hp₁).unfold (.inr rfl) (isAtomic_dual hC)⟩
        have hpu : ((A, child w .left) :: (B, child w .right) :: (Θ₁ ++ Θ₂)).Perm
            (((A, child w .left) :: Θ₁) ++ ((B, child w .right) :: Θ₂)) := by
          rw [List.cons_append]
          exact List.Perm.cons _ List.perm_middle.symm
        obtain ⟨⟨a₁, l₁, t₁, c₁⟩, ⟨a₂, l₂, t₂, c₂⟩⟩ := split_parts hpu hL h₁ h₂ ha₀.children hlu
          htu ((hc.perm hp₁).unfold (.inr rfl))
        have hw' := weight_perm hp₁
        simp only [weight, weight_append, Formula.size] at hw'
        have hFAB := (hF A B).1 (hFΘ _ (hp₁.mem_iff.mpr List.mem_cons_self))
        have hm : ∀ c, c ∈ Θ₁ ∨ c ∈ Θ₂ → c ∈ Θ := fun c hc =>
          hp₁.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append.mpr hc))
        have hA := EtaStructure.size_pos A
        have hB := EtaStructure.size_pos B
        refine (Sequentialisable.tensor (ih _ L₁ ?_ (List.cons_ne_nil _ _) ?_ a₁ l₁ t₁ c₁)
          (ih _ L₂ ?_ (List.cons_ne_nil _ _) ?_ a₂ l₂ t₂ c₂)).perm hp₁ hL.symm
        · simp only [weight]; omega
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hFAB.1
          · exact hFΘ c (hm c (.inl hc))
        · simp only [weight]; omega
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hFAB.2
          · exact hFΘ c (hm c (.inr hc))
    · have hat : ∀ c ∈ Θ, c.1.IsAtomic = true := by
        intro c hc
        cases h : c.1 with
        | atom => rfl
        | negAtom => rfl
        | tensor A B => exact absurd ⟨c, hc, A, B, h⟩ ht'
        | par A B => exact absurd ⟨c, hc, A, B, h⟩ hp
      obtain ⟨C, u, v, Θ₂, L₂, hC, hp₁, rfl, h₂⟩ := atoms_case hne hat ha hl ht
      have hl₁ : ∀ e ∈ [(u, v)], e.1 ∈ placedLeaves [(C, u), (C.dual, v)] ∧
          e.2 ∈ placedLeaves [(C, u), (C.dual, v)] := by
        intro e he
        rw [List.mem_singleton.mp he]
        simp [placedLeaves, routes_atomic hC, routes_atomic (isAtomic_dual hC)]
      obtain ⟨-, ⟨a₂, l₂, t₂, c₂⟩⟩ := split_parts (Θ₁ := [(C, u), (C.dual, v)]) (L₁ := [(u, v)])
        hp₁ (.refl _) hl₁ h₂ ha hl ht hc
      by_cases hΘ₂ : Θ₂ = []
      · subst hΘ₂
        have hL₂ : L₂ = [] := linkEnds_eq_nil (List.Perm.eq_nil l₂)
        subst hL₂
        exact (Sequentialisable.ax hC u v).perm hp₁ (.refl _)
      · have hw' := weight_perm hp₁
        simp only [weight] at hw'
        have := EtaStructure.size_pos C
        have := EtaStructure.size_pos C.dual
        exact (Sequentialisable.mix (Θ₁ := [(C, u), (C.dual, v)]) (L₁ := [(u, v)])
          (Sequentialisable.ax hC u v)
          (ih Θ₂ L₂ (by omega) hΘ₂ (fun c hc => hFΘ c (hp₁.mem_iff.mpr (by simp [hc])))
            a₂ l₂ t₂ c₂)).perm hp₁ (.refl _)

/-! ## The splitting tensor without ⅋ -/

/-- **A formula with no ⅋.** -/
def Formula.ParFree : Formula → Prop
  | .atom _ => True
  | .negAtom _ => True
  | .tensor A B => A.ParFree ∧ B.ParFree
  | .par _ _ => False

/-- **A formula whose ⅋s all lie below its ⊗s**: a ⅋ of ⅋-free formulas, iterated. -/
def Formula.ParsBelowTensors : Formula → Prop
  | .atom _ => True
  | .negAtom _ => True
  | .tensor A B => A.ParFree ∧ B.ParFree
  | .par A B => A.ParsBelowTensors ∧ B.ParsBelowTensors

theorem Formula.ParFree.parsBelowTensors : ∀ {A : Formula}, A.ParFree → A.ParsBelowTensors
  | .atom _, _ => trivial
  | .negAtom _, _ => trivial
  | .tensor _ _, h => h
  | .par _ _, h => h.elim

theorem hereditary_parsBelowTensors : Hereditary Formula.ParsBelowTensors := fun _ _ =>
  ⟨fun h => ⟨h.1.parsBelowTensors, h.2.parsBelowTensors⟩, fun h => h⟩

/-- **Without ⅋, the switched syntax tree is connected**: each leaf is joined to the root. -/
theorem conn_routes (ϕ : Switching) : ∀ {C : Formula}, C.ParFree → ∀ (v : SequentVertex),
    ∀ π ∈ routes C, Conn (fun x y => (x, y) ∈ treeEdges ϕ C v) v (v.1, v.2 ++ π)
  | .atom _, _, v, π, hπ => by
      simp only [routes, List.mem_singleton] at hπ
      subst hπ
      simpa using Conn.refl v
  | .negAtom _, _, v, π, hπ => by
      simp only [routes, List.mem_singleton] at hπ
      subst hπ
      simpa using Conn.refl v
  | .tensor A B, h, v, π, hπ => by
      simp only [routes, List.mem_append, List.mem_map] at hπ
      rcases hπ with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
      · have ih := conn_routes ϕ h.1 (child v .left) π' hπ'
        refine Conn.fwd (y := child v .left) (by simp [treeEdges]) (?_ : Conn _ _ _)
        have e : ((child v .left).1, (child v .left).2 ++ π') = (v.1, v.2 ++ .left :: π') := by
          simp [child]
        rw [← e]
        exact ih.mono fun x y hxy => by simp [treeEdges, hxy]
      · have ih := conn_routes ϕ h.2 (child v .right) π' hπ'
        refine Conn.fwd (y := child v .right) (by simp [treeEdges]) (?_ : Conn _ _ _)
        have e : ((child v .right).1, (child v .right).2 ++ π') = (v.1, v.2 ++ .right :: π') := by
          simp [child]
        rw [← e]
        exact ih.mono fun x y hxy => by simp [treeEdges, hxy]
  | .par _ _, h, _, _, _ => h.elim

/-- **The edges of a syntax tree lie above its root.** -/
theorem ext_of_mem_treeEdges (ϕ : Switching) : ∀ (C : Formula) (v : SequentVertex)
    {f : SequentVertex × SequentVertex}, f ∈ treeEdges ϕ C v → Ext v f.1 ∧ Ext v f.2
  | .atom _, _, _, hf => by simp [treeEdges] at hf
  | .negAtom _, _, _, hf => by simp [treeEdges] at hf
  | .tensor A B, v, f, hf => by
      simp only [treeEdges, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | rfl | hf | hf
      · exact ⟨Ext.refl v, ⟨[.left], rfl⟩⟩
      · exact ⟨Ext.refl v, ⟨[.right], rfl⟩⟩
      · have := ext_of_mem_treeEdges ϕ A _ hf; exact ⟨this.1.of_child, this.2.of_child⟩
      · have := ext_of_mem_treeEdges ϕ B _ hf; exact ⟨this.1.of_child, this.2.of_child⟩
  | .par A B, v, f, hf => by
      simp only [treeEdges, List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hf | hf
      · exact ⟨Ext.refl v, ⟨[kept ϕ v], rfl⟩⟩
      · have := ext_of_mem_treeEdges ϕ A _ hf; exact ⟨this.1.of_child, this.2.of_child⟩
      · have := ext_of_mem_treeEdges ϕ B _ hf; exact ⟨this.1.of_child, this.2.of_child⟩

theorem ne_nil_of_mem_routes_tensor {A B : Formula} {π : List Branch}
    (h : π ∈ routes (.tensor A B)) : π ≠ [] := by
  simp only [routes, List.mem_append, List.mem_map] at h
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

/-- **Without ⅋, every ⊗ entry splits.** Removing the ⊗ vertex `w`, the leaves joined to `w·l`
by the other edges, and the entries whose roots are, make the first part; `w·r` is not among
them, as the switching graph is a forest. -/
theorem tensorSplit_of_parFree {Θ : Placement} {L : Links} (hpf : ∀ c ∈ Θ, c.1.ParFree)
    (ha : PlacedApart Θ) (hl : LinkingAt Θ L) (hc : Acyclic Θ L) {A B : Formula}
    {w : SequentVertex} (ht : (.tensor A B, w) ∈ Θ) : TensorSplit Θ L := by
  classical
  let ϕ₀ : Switching := fun _ => false
  let E := L ++ placedEdges ϕ₀ Θ
  let R : SequentVertex → SequentVertex → Prop := fun x y => (x, y) ∈ E ∧ x ≠ w ∧ y ≠ w
  let S : SequentVertex → Prop := fun x => Conn R (child w .left) x
  have hperm := List.perm_cons_erase ht
  have ha' : PlacedApart ((.tensor A B, w) :: Θ.erase (.tensor A B, w)) := ha.perm hperm.symm
  -- The edges of a tree inside `R`.
  have inR : ∀ (C : Formula) (v : SequentVertex), (∀ x, Ext v x → x ≠ w) →
      (∀ f ∈ treeEdges ϕ₀ C v, f ∈ placedEdges ϕ₀ Θ) →
      ∀ x y, (x, y) ∈ treeEdges ϕ₀ C v → R x y := fun C v hv hsub x y hxy =>
    ⟨List.mem_append_right _ (hsub _ hxy), hv x (ext_of_mem_treeEdges ϕ₀ C v hxy).1,
      hv y (ext_of_mem_treeEdges ϕ₀ C v hxy).2⟩
  have tree : ∀ (C : Formula) (v : SequentVertex), C.ParFree → (∀ x, Ext v x → x ≠ w) →
      (∀ f ∈ treeEdges ϕ₀ C v, f ∈ placedEdges ϕ₀ Θ) →
      ∀ x ∈ placedLeaves [(C, v)], Conn R v x := fun C v hC hv hsub x hx => by
    obtain ⟨c, hc', π, hπ, rfl⟩ := mem_placedLeaves.mp hx
    rw [List.mem_singleton.mp hc'] at hπ ⊢
    exact (conn_routes ϕ₀ hC v π hπ).mono (inR C v hv hsub)
  have hsubT : ∀ f ∈ treeEdges ϕ₀ (.tensor A B) w, f ∈ placedEdges ϕ₀ Θ := fun f hf =>
    mem_placedEdges.mpr ⟨_, ht, hf⟩
  have hpfAB := hpf _ ht
  have treeA : ∀ x ∈ placedLeaves [(A, child w .left)], Conn R (child w .left) x :=
    tree A _ hpfAB.1 (fun x hx => hx.ne_of_child) fun f hf =>
      hsubT f (by simp [treeEdges, hf])
  have treeB : ∀ x ∈ placedLeaves [(B, child w .right)], Conn R (child w .right) x :=
    tree B _ hpfAB.2 (fun x hx => hx.ne_of_child) fun f hf =>
      hsubT f (by simp [treeEdges, hf])
  have treeΘ : ∀ c ∈ Θ.erase (.tensor A B, w), ∀ x ∈ placedLeaves [c], Conn R c.2 x :=
    fun c hc' => tree c.1 c.2 (hpf c (List.mem_of_mem_erase hc'))
      (fun x hx e => by
        subst e
        exact Ext.apart (ha'.head c hc') (Ext.refl _) hx)
      fun f hf => mem_placedEdges.mpr ⟨c, List.mem_of_mem_erase hc', hf⟩
  -- `w·r` is not joined to `w·l`.
  have hr : ¬ S (child w .right) := by
    intro hS
    refine hc ϕ₀ (w, child w .left) (List.mem_append_right _ (hsubT _ (by simp [treeEdges]))) ?_
    have hrw : child w .right ≠ w := (Ext.refl _).ne_of_child
    refine Conn.fwd (y := child w .right) ⟨List.mem_append_right _ (hsubT _ (by simp [treeEdges])),
      fun e => by simp [child] at e, fun e => hrw (congrArg Prod.fst e)⟩ ?_
    exact hS.symm.mono fun x y ⟨m, hx, hy⟩ =>
      ⟨m, fun e => hx (congrArg Prod.fst e), fun e => hy (congrArg Prod.fst e)⟩
  -- Leaves are not `w`, so each pair of `L` is an edge of `R`.
  have hleaf : ∀ x ∈ placedLeaves Θ, x ≠ w := fun x hx e => by
    subst e
    obtain ⟨c, hc', π, hπ, ex⟩ := mem_placedLeaves.mp hx
    have := ha.eq_of_ext hc' ht ⟨π, ex⟩ (Ext.refl _)
    subst this
    have := congrArg (fun x => x.2.length) ex
    simp only [List.length_append] at this
    exact ne_nil_of_mem_routes_tensor hπ (List.eq_nil_of_length_eq_zero (by omega))
  have hends : ∀ f ∈ L, f.1 ∈ placedLeaves Θ ∧ f.2 ∈ placedLeaves Θ := fun f hf =>
    ⟨hl.subset (List.mem_flatMap.mpr ⟨f, hf, by simp⟩),
      hl.subset (List.mem_flatMap.mpr ⟨f, hf, by simp⟩)⟩
  have hpair : ∀ f ∈ L, (S f.1 ↔ S f.2) := fun f hf =>
    have hr' : R f.1 f.2 := ⟨List.mem_append_left _ hf, hleaf _ (hends f hf).1,
      hleaf _ (hends f hf).2⟩
    ⟨fun h => h.trans (.single hr'), fun h => h.trans (.single' hr')⟩
  -- Where the leaves go.
  have hlv : ∀ x ∈ placedLeaves Θ, x ∈ placedLeaves [(A, child w .left)] ∨
      x ∈ placedLeaves [(B, child w .right)] ∨
        ∃ c ∈ Θ.erase (.tensor A B, w), x ∈ placedLeaves [c] := fun x hx => by
    have hx' := (placedLeaves_perm hperm).subset hx
    rw [placedLeaves_children A B w _ _ (.inr rfl)] at hx'
    simp only [List.mem_append] at hx'
    rcases hx' with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨c, hc', π, hπ, rfl⟩ := mem_placedLeaves.mp h
      exact .inr (.inr ⟨c, hc', mem_placedLeaves.mpr ⟨c, List.mem_singleton_self _, π, hπ, rfl⟩⟩)
  have sub : ∀ (c : Formula × SequentVertex) (Θ' : Placement) x, c ∈ Θ' → x ∈ placedLeaves [c] →
      x ∈ placedLeaves Θ' := fun c Θ' x hc' hx => by
    obtain ⟨d, hd, π, hπ, rfl⟩ := mem_placedLeaves.mp hx
    rw [List.mem_singleton.mp hd] at hπ ⊢
    exact mem_placedLeaves.mpr ⟨c, hc', π, hπ, rfl⟩
  let Θ₁ := (Θ.erase (.tensor A B, w)).filter fun c => decide (S c.2)
  let Θ₂ := (Θ.erase (.tensor A B, w)).filter fun c => !decide (S c.2)
  have side₁ : ∀ x ∈ placedLeaves Θ, S x → x ∈ placedLeaves ((A, child w .left) :: Θ₁) := by
    intro x hx hS
    rw [placedLeaves_cons]
    rcases hlv x hx with h | h | ⟨c, hc', h⟩
    · exact List.mem_append_left _ h
    · exact absurd (hS.trans (treeB x h).symm) hr
    · refine List.mem_append_right _ (sub c _ x (List.mem_filter.mpr ⟨hc', ?_⟩) h)
      exact decide_eq_true (hS.trans (treeΘ c hc' x h).symm)
  have side₂ : ∀ x ∈ placedLeaves Θ, ¬ S x → x ∈ placedLeaves ((B, child w .right) :: Θ₂) := by
    intro x hx hS
    rw [placedLeaves_cons]
    rcases hlv x hx with h | h | ⟨c, hc', h⟩
    · exact absurd (treeA x h) hS
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ (sub c _ x (List.mem_filter.mpr ⟨hc', ?_⟩) h)
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun h' => hS (h'.trans (treeΘ c hc' x h))
  refine ⟨A, B, w, Θ₁, Θ₂, L.filter fun f => decide (S f.1), L.filter fun f => !decide (S f.1),
    hperm.trans ((List.filter_append_perm _ _).symm.cons _),
    (List.filter_append_perm _ _).symm, ?_, ?_⟩
  · intro f hf
    obtain ⟨hf, hS⟩ := List.mem_filter.mp hf
    have hS : S f.1 := of_decide_eq_true hS
    exact ⟨side₁ _ (hends f hf).1 hS, side₁ _ (hends f hf).2 ((hpair f hf).mp hS)⟩
  · intro f hf
    obtain ⟨hf, hS⟩ := List.mem_filter.mp hf
    have hS : ¬ S f.1 := by simpa using hS
    exact ⟨side₂ _ (hends f hf).1 hS, side₂ _ (hends f hf).2 (fun h => hS ((hpair f hf).mpr h))⟩

/-- **The splitting property for formulas whose ⅋s lie below their ⊗s.** With no ⅋ entry, the
entries are ⅋-free, and every ⊗ entry splits (`tensorSplit_of_parFree`). -/
theorem splittingProperty_parsBelowTensors : SplittingProperty Formula.ParsBelowTensors := by
  intro Θ L hF ha hl _ hc hnp ⟨c, hc', A, B, hcAB⟩
  refine .inr (tensorSplit_of_parFree (fun d hd => ?_) ha hl hc (w := c.2) (by
    rw [← hcAB]; exact hc'))
  have hFd := hF d hd
  cases h : d.1 with
  | atom => trivial
  | negAtom => trivial
  | tensor A' B' => rw [h] at hFd; exact hFd
  | par A' B' => exact absurd h (hnp d hd A' B')

/-! ## At the roots: the derivations of a linking -/

theorem mem_rootPlacement_of : ∀ {Γ : List Formula} (k j : Nat) {B : Formula}, Γ[j]? = some B →
    (B, (k + j, [])) ∈ rootPlacement Γ k
  | [], _, _, _, h => by simp at h
  | A :: Γ, k, 0, B, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [rootPlacement]
  | A :: Γ, k, j + 1, B, h => by
      simp only [List.getElem?_cons_succ] at h
      have := mem_rootPlacement_of (k + 1) j h
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact List.mem_cons_of_mem _ this

theorem placedVertex_of_isVertex {Γ : List Formula} {x : SequentVertex} {C : Formula}
    (h : IsVertex Γ x C) : PlacedVertex (rootPlacement Γ 0) x C := by
  obtain ⟨B, hB, hat⟩ := h
  exact ⟨(B, (0 + x.1, [])), mem_rootPlacement_of 0 x.1 hB, x.2, by simp, hat⟩

/-- **Sequentialisation of `CorrectMIX` linkings, from a splitting property** (the general
statement, conditional on its splitting step): for a nonempty sequent `⊢ Γ` of formulas of a
hereditary class with the splitting property, and a linking `L` of its leaves joining dual atoms
whose structure `structureOf Γ L` is `CorrectMIX`, some cut-free MLL+MIX derivation of `⊢ Γ` has
the linking `L`, up to the orientation and order of its pairs. -/
theorem exists_derivation_of_splitting {F : Formula → Prop} (hF : Hereditary F)
    (hs : SplittingProperty F) {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hΓ : ∀ A ∈ Γ, F A) (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) : ∃ d : Derivation Γ, LinkEquiv d.linking L := by
  have hΘ := map_fst_rootPlacement Γ 0
  obtain ⟨d, hdL⟩ := sequentialisable_of_splitting hF hs _ (rootPlacement Γ 0) L (Nat.le_refl _)
    (fun h => hne (by rw [← hΘ, h]; rfl))
    (fun c hc => hΓ c.1 (by rw [← hΘ]; exact List.mem_map_of_mem hc))
    (rootPlacement_apart Γ 0)
    (by rw [LinkingAt, placedLeaves_rootPlacement]; exact hL)
    (fun e he =>
      let ⟨C, h₁, hC, h₂⟩ := hd e he
      ⟨C, placedVertex_of_isVertex h₁, hC, placedVertex_of_isVertex h₂⟩)
    (acyclic_of_correctMIX hL hd hc)
  obtain ⟨d', hd'⟩ := Derivation.exists_links_perm (List.Perm.refl _) d rfl hΘ
  exact ⟨d', by rw [Derivation.linking, hd']; exact hdL⟩

/-- **Sequentialisation for formulas whose ⅋s lie below their ⊗s**: for a nonempty sequent
`⊢ Γ` of such formulas and a linking `L` of its leaves joining dual atoms whose structure
`structureOf Γ L` is `CorrectMIX`, some cut-free MLL+MIX derivation of `⊢ Γ` has the linking `L`,
up to the orientation and order of its pairs. -/
theorem exists_derivation {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors) (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) : ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  exists_derivation_of_splitting hereditary_parsBelowTensors splittingProperty_parsBelowTensors
    hne hΓ hL hd hc

/-! ## The vehicles -/

theorem Reorient.presentationEquivalent {L L₀ : Links} (hr : Reorient L L₀) :
    (linkingVehicle L).PresentationEquivalent (linkingVehicle L₀) := by
  induction hr with
  | nil => exact ⟨.refl _⟩
  | @cons e f L L' hf _ ih =>
      obtain ⟨ih⟩ := ih
      have hs : (RawConstellation.ofList [linkStar e.1 e.2]).PresentationEquivalent
          (RawConstellation.ofList [linkStar f.1 f.2]) := by
        rcases hf with rfl | rfl
        · exact ⟨.refl _⟩
        · exact ⟨ofList_moveToEnd [] [] (binaryStar_swap _ _)⟩
      obtain ⟨hs⟩ := hs
      exact ⟨(RawConstellation.ofListAppend [linkStar e.1 e.2] _).trans
        ((hs.disjointUnion ih).trans
          (RawConstellation.ofListAppend [linkStar f.1 f.2] _).symm)⟩

/-- **Linkings equal up to the orientation and order of their pairs have equivalent vehicles.** -/
theorem linkingVehicle_presentationEquivalent {L L' : Links} (h : LinkEquiv L L') :
    (linkingVehicle L).PresentationEquivalent (linkingVehicle L') := by
  obtain ⟨L₀, hr, hp⟩ := h
  obtain ⟨e₁⟩ := hr.presentationEquivalent
  obtain ⟨e₂⟩ := RawConstellation.ofList_perm (hp.map fun e => linkStar e.1 e.2)
  exact ⟨e₁.trans e₂⟩

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **Soundness for correct typed axiom-only structures**, for formulas whose ⅋s lie below their
⊗s: over a located basis of the linear base that realises every atomic axiom, the vehicle of a
`CorrectMIX` linking of dual atoms of a nonempty `⊢ Γ` lies in `⟦⊢ Γ⟧`. By sequentialisation
(`exists_derivation`) and #321's soundness (`LocatedBasis.vehicle_mem`). -/
theorem linkingVehicle_mem (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle)
    {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors)
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (hc : (structureOf Γ L).CorrectMIX = true) :
    (Ω.sequent Γ).carrier (linkingVehicle L) := by
  obtain ⟨d, hdL⟩ := exists_derivation hne hΓ hL hd hc
  obtain ⟨e⟩ := linkingVehicle_presentationEquivalent hdL
  exact (EtaStructure.carrier_congr baseUniverse_linearBase _ e).mp (Ω.vehicle_mem hax d)

/-- **Membership is correctness**, for formulas whose ⅋s lie below their ⊗s: over a located basis
of the linear base that realises every atomic axiom and meets #307's atomic test condition, the
vehicle of a linking of dual atoms of a nonempty `⊢ Γ` lies in `⟦⊢ Γ⟧` exactly when its structure
is `CorrectMIX` (#315's bridge for one direction). -/
theorem linkingVehicle_mem_iff (hΩ : Ω.AtomicTestCondition)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    {L : Links} (hne : Γ ≠ []) (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors) (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) :
    (Ω.sequent Γ).carrier (linkingVehicle L) ↔ (structureOf Γ L).CorrectMIX = true :=
  ⟨Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl ⟨.refl _⟩,
    Ω.linkingVehicle_mem hax hne hΓ hL hd⟩

/-- **The linking of a derivation, up to orientation and order, is `CorrectMIX`**, through the
semantics: over a basis as in `LocatedBasis.correctMIX_of_derivation`. -/
theorem correctMIX_of_linkEquiv (hΩ : Ω.AtomicTestCondition)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    {L : Links} (hL : IsLinking Γ L) (d : Derivation Γ) (hdL : LinkEquiv d.linking L) :
    (structureOf Γ L).CorrectMIX = true :=
  Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl (linkingVehicle_presentationEquivalent hdL)
    (Ω.vehicle_mem hax d)

/-- **The typed correct linkings are exactly the derivable ones**, for formulas whose ⅋s lie
below their ⊗s, given a basis as in `LocatedBasis.correctMIX_of_derivation` (the one-ray basis
is one): a linking of dual atoms of a nonempty `⊢ Γ` is `CorrectMIX` exactly when it is the
linking of a cut-free MLL+MIX derivation of `⊢ Γ`, up to the orientation and order of its
pairs. -/
theorem correctMIX_iff_exists_derivation (hΩ : Ω.AtomicTestCondition)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    {L : Links} (hne : Γ ≠ []) (hΓ : ∀ A ∈ Γ, A.ParsBelowTensors) (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMIX = true ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  ⟨exists_derivation hne hΓ hL hd, fun ⟨d, hdL⟩ => Ω.correctMIX_of_linkEquiv hΩ hax hL d hdL⟩

end LocatedBasis

end TranscendentalSyntax.MLL
