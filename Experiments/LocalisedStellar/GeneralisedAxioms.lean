import Experiments.LocalisedStellar.RawCut
import Experiments.LocalisedStellar.VariableMembers

/-!
# The localised stellar model: the calculus G of generalised axioms, and its stellar interpretation

**The calculus G** (`GDeriv`). Sequents are lists of formulas, as in the library's `Derivation`.
The rules are the library's, with the generalised axiom in place of the axiom, and cut in place of
MIX.
- **Generalised axiom** (`GAxiom`). A list of entries (`GEntry`): a sign `s`, an atom index `i`
  and a variable `z`. Each entry is the literal `Xᵢ` when `s` is `+`, `Xᵢ^⊥` when it is `−`
  (`lit`). The axiom concludes its literals (`GAxiom.sequent`) and carries its variables. Its
  conditions are that
  - the entries of one variable have one atom index (`GAxiom.index`);
  - at most one of them is positive (`GAxiom.positive`);
  - some variable has a positive and a negative entry (`GAxiom.polar`).
- **⅋, ⊗ and adjacent exchange**, as in `Derivation`; and **cut**. A cut-free derivation is
  `GDeriv.CutFree`.
- **The degree of a derivation** (`GDeriv.degree`) is the sum of `|axiom| − 2` over its axioms. It
  is the defect of its conclusion (`GDeriv.degree_eq`, with `listDefect_gSequent`).
- **MLL embeds** (`GDeriv.ofDerivation`): a MIX-free derivation of the library is a cut-free
  G-derivation of degree `0`, with binary axioms of one variable (`binaryAxiom`,
  `GDeriv.degree_ofDerivation`).

All of this is syntax: no constellation and no execution. What G proves is compared with MLL in
`LocalisedStellar.GeneralisedAxiomProvability`.

**Stellar interpretation.**
- **The star of a generalised axiom** (`gStar`): the ray of each entry at its root, with the sign
  of its literal and its variable. It is a sign-tested arrow over the root placement of the
  conclusion (`gStar_isSignTestedArrow`): by sufficiency (`placed_of_variableSide_noPlain`), with
  the tree of `orth_of_literals`, and `signTest_of_polar`. The axiom's conditions are the variable
  conditions of the sign test: one atom index and at most one positive ray per variable
  (`VariableClasses`), and a polar variable (`PolarConflict`).
- **The interpretation** (`GDeriv.interp`) takes values in Shulman's hom-set
  `Hom hMGU (isSignTestedArrow_closed hMGU) Γ`, the sign-tested arrows over the root placement of
  `Γ` up to `PlainSiteEquivalent` (`~ps`). So it is defined up to `~ps`, and every representative
  is a sign-tested arrow.
  - An axiom is the class of its star.
  - **⅋** relocates the premise's first two formulas to the children of the root `0`, and reads
    the same constellation at the par (`par_mem`, `isSignTestedArrow_par`, from
    `isAdmissibleArrow_par_iff` and the polar form of the sign test). No arrow of degree `0` does
    it by composition: `⊢ C ⅋ D, C^⊥, D^⊥` has degree `2`.
  - **⊗** composes with the tensor's arrow `tensorArrow`, which is definable, so sign-tested of
    degree `0` (`tensorArrow_isSignTestedArrow`); then exchanges (`tensorHom`).
  - **Cut** is Shulman's composition (`homComp`, `cutHom`), and exchange its action (`homAct`).
- **Soundness** (`GDeriv.sound`): the interpretation of every derivation is the class of a
  sign-tested arrow over the root placement of its conclusion, of degree the derivation's degree.

`hMGU` is an argument only where the cut executes: the interpretation, its operations and
soundness. It is the first explicit argument. In `isSignTestedArrow_par`, `par_mem` and
`tensorArrow_isSignTestedArrow` it is used only in the proofs, through the model's semantic ⅋
(`isAdmissibleArrow_par_iff`) and `IsTensor`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. The calculus G is not in the sources: its axioms
are read off the model's sign test.

**The proof** (#58 issuecomment-7160169605). An axiom's star satisfies the conditions of
`LocalisedStellar.VariableMembers`, from the conditions of the axiom; each rule is an operation of
the sign-tested hom-sets; the degree adds up as the defect does (`listDefect_par`,
`listDefect_tensor`, `listDefect_exch`, `listDefect_homComp`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.VariableMembers`, `LocalisedStellar.GradedStarPolycategory`,
`LocalisedStellar.ArrowStarPolycategory`, `LocalisedStellar.ArrowTensor`,
`LocalisedStellar.DefinableArrows` and `LocalisedStellar.RawCut`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGenAxioms.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, unchanged
but for these:
- the names: `SignTestedOver` is `IsSignTestedArrow` (so `gStar_signTestedOver`,
  `signTestedOver_par` and `tensorArrow_signTestedOver` are `gStar_isSignTestedArrow`,
  `isSignTestedArrow_par` and `tensorArrow_isSignTestedArrow`), and `VarSide` and `VarClasses` are
  `VariableSide` and `VariableClasses` (so `gStar_varSide` and `gStar_varClasses` are
  `gStar_variableSide` and `gStar_variableClasses`);
- `main`'s `Hom`, `homAct` and `homComp` take `hMGU` as their first explicit argument, where the
  probe's have it implicit;
- the probe's `sum_map_zero` is `main`'s `MLL.sum_map_zero`, with the same statement, and is not
  ported; the proofs use `main`'s `PlacedApart.children` and `exists_movesPlacement_apart` for the
  probe's `placedApart_children` and `exists_moves`;
- the order: G's syntax first, then the star of a generalised axiom, then the interpretation.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The
interpretation is an equality of `~ps`-classes in Shulman's hom-set. Not stated here: completeness
of G for the sign-tested arrows (by hand in #58 issuecomment-7160169605), and cut elimination for
G.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Generalised axioms -/

section Axioms

/-- **A literal**: `Xᵢ` for `+`, `Xᵢ^⊥` for `−`. -/
def lit : Bool → Nat → Formula
  | true, i => .atom i
  | false, i => .negAtom i

theorem leafCount_lit (s : Bool) (i : Nat) : leafCount (lit s i) = 1 := by cases s <;> rfl

theorem tensorCount_lit (s : Bool) (i : Nat) : tensorCount (lit s i) = 0 := by cases s <;> rfl

/-- **An entry of a generalised axiom**: the sign of its literal, its atom index, its variable. -/
abbrev GEntry : Type := Bool × Nat × Nat

/-- **A generalised axiom**: entries whose variables have one atom index each, are positive at most
once each, and of which one is both positive and negative. -/
structure GAxiom (e : List GEntry) : Prop where
  index : ∀ c ∈ e, ∀ c' ∈ e, c.2.2 = c'.2.2 → c.2.1 = c'.2.1
  positive : e.Pairwise fun c c' => c.2.2 = c'.2.2 → c.1 = true → c'.1 = true → False
  polar : ∃ i z, (true, i, z) ∈ e ∧ (false, i, z) ∈ e

/-- **The conclusion of a generalised axiom**: the literals of its entries. -/
def GAxiom.sequent (e : List GEntry) : List Formula := e.map fun c => lit c.1 c.2.1

variable {e : List GEntry}

theorem gSequent_length : (GAxiom.sequent e).length = e.length := List.length_map _

theorem sum_map_one {α : Type} (l : List α) : (l.map fun _ => (1 : Nat)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

/-- **The defect of its conclusion is `|axiom| − 2`.** -/
theorem listDefect_gSequent (e : List GEntry) :
    listDefect (GAxiom.sequent e) = (e.length : Int) - 2 := by
  have h₁ : ((GAxiom.sequent e).map leafCount).sum = e.length := by
    simp only [GAxiom.sequent, List.map_map, Function.comp_def, leafCount_lit, sum_map_one]
  have h₂ : ((GAxiom.sequent e).map tensorCount).sum = 0 := by
    simp only [GAxiom.sequent, List.map_map, Function.comp_def, tensorCount_lit, sum_map_zero]
  unfold listDefect
  rw [h₁, h₂]
  omega

end Axioms

/-! ## The calculus -/

section Calculus

/-- **The derivations with generalised axioms**: the library's rules (`Derivation`), with the
generalised axiom in place of the axiom and cut in place of MIX. -/
inductive GDeriv : List Formula → Type where
  | ax (e : List GEntry) : GAxiom e → GDeriv (GAxiom.sequent e)
  | par {A B : Formula} {Γ : List Formula} : GDeriv (A :: B :: Γ) → GDeriv (.par A B :: Γ)
  | tensor {A B : Formula} {Γ Δ : List Formula} :
      GDeriv (A :: Γ) → GDeriv (B :: Δ) → GDeriv (.tensor A B :: (Γ ++ Δ))
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} :
      GDeriv (Γ ++ A :: B :: Δ) → GDeriv (Γ ++ B :: A :: Δ)
  | cut {A : Formula} {Γ Δ : List Formula} :
      GDeriv (A :: Γ) → GDeriv (A.dual :: Δ) → GDeriv (Γ ++ Δ)

/-- **The degree of a derivation**: the sum of `|axiom| − 2` over its axioms. -/
def GDeriv.degree : {Γ : List Formula} → GDeriv Γ → Int
  | _, .ax e _ => (e.length : Int) - 2
  | _, .par d => d.degree
  | _, .tensor d d' => d.degree + d'.degree
  | _, .exch _ d => d.degree
  | _, .cut d d' => d.degree + d'.degree

/-- **A cut-free derivation.** -/
def GDeriv.CutFree : {Γ : List Formula} → GDeriv Γ → Prop
  | _, .ax _ _ => True
  | _, .par d => d.CutFree
  | _, .tensor d d' => d.CutFree ∧ d'.CutFree
  | _, .exch _ d => d.CutFree
  | _, .cut _ _ => False

/-- **The degree of a derivation is the defect of its conclusion.** -/
theorem GDeriv.degree_eq : ∀ {Γ : List Formula} (d : GDeriv Γ), d.degree = listDefect Γ
  | _, .ax e _ => (listDefect_gSequent e).symm
  | _, .par d => by rw [listDefect_par]; exact d.degree_eq
  | _, .tensor d d' => by
      rw [listDefect_tensor, ← d.degree_eq, ← d'.degree_eq]
      rfl
  | _, .exch Γ d => by rw [listDefect_exch]; exact d.degree_eq
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d d' => by
      have h := listDefect_homComp A [] Δ [] Γ
      simp only [List.nil_append, List.append_nil] at h
      rw [h, ← d.degree_eq, ← d'.degree_eq]
      rfl

/-- **The axiom `⊢ Xᵢ, Xᵢ^⊥`**, with one variable. -/
def binaryAxiom (i : Nat) : List GEntry := [(true, i, 0), (false, i, 0)]

theorem binaryAxiom_gAxiom (i : Nat) : GAxiom (binaryAxiom i) where
  index := by
    intro c hc c' hc' _
    simp only [binaryAxiom, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> rfl
  positive := by simp [binaryAxiom]
  polar := ⟨i, 0, by simp [binaryAxiom], by simp [binaryAxiom]⟩

/-- **MLL embeds**: a MIX-free derivation of the library, with binary axioms. -/
def GDeriv.ofDerivation : {Γ : List Formula} → (d : Derivation Γ) → d.MixFree → GDeriv Γ
  | _, .ax i, _ => .ax (binaryAxiom i) (binaryAxiom_gAxiom i)
  | _, .par d, h => .par (ofDerivation d h)
  | _, .tensor d d', h => .tensor (ofDerivation d h.1) (ofDerivation d' h.2)
  | _, .mix _ _, h => h.elim
  | _, .exch Γ d, h => .exch Γ (ofDerivation d h)

/-- **Of degree `0`, and cut-free.** -/
theorem GDeriv.degree_ofDerivation : ∀ {Γ : List Formula} (d : Derivation Γ) (h : d.MixFree),
    (ofDerivation d h).degree = 0 ∧ (ofDerivation d h).CutFree
  | _, .ax _, _ => ⟨rfl, trivial⟩
  | _, .par d, h => degree_ofDerivation d h
  | _, .tensor d d', h => by
      obtain ⟨e₁, c₁⟩ := degree_ofDerivation d h.1
      obtain ⟨e₂, c₂⟩ := degree_ofDerivation d' h.2
      exact ⟨show _ + _ = (0 : Int) by rw [e₁, e₂]; rfl, c₁, c₂⟩
  | _, .mix _ _, h => h.elim
  | _, .exch _ d, h => degree_ofDerivation d h

end Calculus

/-! ## The star of a generalised axiom -/

section Star

variable {e : List GEntry}

theorem literalSign_lit (s : Bool) (i : Nat) : literalSign (lit s i) = s := by cases s <;> rfl

theorem formulaSites_lit (s : Bool) (i : Nat) (w : SequentVertex) (ℓ : StableSite) :
    formulaSites (lit s i) w ℓ ↔ ℓ = .address w := by
  cases s <;> exact Iff.rfl

theorem literalAt_lit (s : Bool) (i : Nat) (w : SequentVertex) :
    LiteralAt (lit s i) w (.address w) (lit s i) w := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

theorem placedAtom_of_lit {Θ : Placement} {ℓ : StableSite} {s : Bool} {i : Nat}
    (h : PlacedLiteral Θ ℓ (lit s i)) : PlacedAtom Θ ℓ i := by
  cases s
  · exact .inr h
  · exact .inl h

/-- **The star of a generalised axiom**: the ray of the entry `p` at the root `p`, with the sign of
its literal and its variable. -/
def gStar (e : List GEntry) : RawConstellation signature :=
  RawConstellation.ofList
    [⟨e.length, fun p => siteRay (e.get p).1 (rootSite p.val) (.var (e.get p).2.2)⟩]

theorem gStar_rayRef {k p : Nat} {x : Term signature} :
    (gStar e).rayRef k p = some x ↔
      k = 0 ∧ ∃ h : p < e.length, x = siteRay (e[p]'h).1 (rootSite p) (.var (e[p]'h).2.2) := by
  unfold gStar RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero] at h
        by_cases hp : p < e.length
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          exact ⟨rfl, hp, h.symm⟩
        · simp [hp] at h
    | succ k => simp at h
  · rintro ⟨rfl, hp, rfl⟩
    simp [hp]

/-- The entry `p` of a list sits at the root `k + p` of its root placement. -/
theorem mem_rootPlacement_getElem : ∀ (Γ : List Formula) (k p : Nat) (hp : p < Γ.length),
    (Γ[p], ((k + p, []) : SequentVertex)) ∈ rootPlacement Γ k
  | [], _, _, hp => absurd hp (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => List.mem_cons_self
  | _ :: Γ, k, p + 1, hp => by
      have := mem_rootPlacement_getElem Γ (k + 1) p (by simpa using hp)
      rw [show k + 1 + p = k + (p + 1) by omega] at this
      exact List.mem_cons_of_mem _ this

/-- **The literal at each root.** -/
theorem gLiteral {p : Nat} (hp : p < e.length) :
    PlacedLiteral (rootPlacement (GAxiom.sequent e) 0) (rootSite p) (lit e[p].1 e[p].2.1) := by
  have hm := mem_rootPlacement_getElem (GAxiom.sequent e) 0 p (by rw [gSequent_length]; exact hp)
  simp only [GAxiom.sequent, List.getElem_map, Nat.zero_add] at hm
  exact ⟨_, hm, _, literalAt_lit _ _ _⟩

theorem gSign {p : Nat} (hp : p < e.length) :
    placedSign (rootPlacement (GAxiom.sequent e) 0) (rootSite p) = e[p].1 := by
  rw [placedSign_eq_literalSign (rootPlacement_apart _ 0) (gLiteral hp), literalSign_lit]

/-- **The sites are the roots of the entries.** -/
theorem gSites_iff {ℓ : StableSite} : placedSites (rootPlacement (GAxiom.sequent e) 0) ℓ ↔
    ∃ p, p < e.length ∧ ℓ = rootSite p := by
  constructor
  · rintro ⟨c, hc, hℓ⟩
    obtain ⟨j, hj, hjΓ⟩ := mem_rootPlacement _ 0 hc
    have hjl : j < e.length := by
      rw [← gSequent_length]
      exact (List.getElem?_eq_some_iff.mp hjΓ).1
    simp only [GAxiom.sequent, List.getElem?_map, List.getElem?_eq_getElem hjl,
      Option.map_some, Option.some.injEq] at hjΓ
    rw [← hjΓ, hj, formulaSites_lit, Nat.zero_add] at hℓ
    exact ⟨j, hjl, hℓ⟩
  · rintro ⟨p, hp, rfl⟩
    exact placedSites_of_placedLiteral (gLiteral hp)

theorem gStar_holdsSite {ℓ : StableSite}
    (hℓ : placedSites (rootPlacement (GAxiom.sequent e) 0) ℓ) :
    HoldsSite (gStar e) (placedSign (rootPlacement (GAxiom.sequent e) 0)) 0 ℓ := by
  obtain ⟨p, hp, rfl⟩ := gSites_iff.mp hℓ
  exact ⟨p, .var e[p].2.2, by rw [gSign hp]; exact gStar_rayRef.mpr ⟨rfl, hp, rfl⟩⟩

/-- **The star partition is one block**, every root. -/
theorem gStar_starPartition {x y : StableSite} :
    starPartition (gStar e) (placedSign (rootPlacement (GAxiom.sequent e) 0)) x y ↔
      placedSites (rootPlacement (GAxiom.sequent e) 0) x ∧
        placedSites (rootPlacement (GAxiom.sequent e) 0) y := by
  have dom : ∀ {k : Nat} {ℓ : StableSite},
      HoldsSite (gStar e) (placedSign (rootPlacement (GAxiom.sequent e) 0)) k ℓ →
        placedSites (rootPlacement (GAxiom.sequent e) 0) ℓ := fun {k ℓ} hℓ => by
    obtain ⟨p, t, h⟩ := hℓ
    obtain ⟨-, hp, e₁⟩ := gStar_rayRef.mp h
    exact gSites_iff.mpr ⟨p, hp, (siteRay_inj e₁).2.1⟩
  exact ⟨fun ⟨_, hx, hy⟩ => ⟨dom hx, dom hy⟩,
    fun ⟨hx, hy⟩ => ⟨0, gStar_holdsSite hx, gStar_holdsSite hy⟩⟩

/-- **(a), (b), (d) and (e) for the star of a generalised axiom.** -/
theorem gStar_variableSide (h : GAxiom e) :
    VariableSide (rootPlacement (GAxiom.sequent e) 0) (gStar e) where
  support := ⟨1, fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simpa using this⟩
  side := by
    refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} hx hx' => ?_⟩
    · obtain ⟨rfl, hp, rfl⟩ := gStar_rayRef.mp hx
      exact ⟨rootSite p, .var _, gSites_iff.mpr ⟨p, hp, rfl⟩, .var _, by rw [gSign hp]⟩
    · obtain ⟨rfl, hp, e₁⟩ := gStar_rayRef.mp hx
      obtain ⟨rfl, hp', e₂⟩ := gStar_rayRef.mp hx'
      rw [rootSite_inj ((siteRay_inj e₁).2.1.symm.trans (siteRay_inj e₂).2.1)]
  cover := fun _ hℓ => ⟨0, gStar_holdsSite hℓ⟩
  vars := by
    intro k p b ℓ t hx
    obtain ⟨-, hp, e₁⟩ := gStar_rayRef.mp hx
    exact ⟨_, (siteRay_inj e₁).2.2⟩
  holds := fun k hk => by
    obtain rfl : k = 0 := by
      have := RawConstellation.ofList_isSome_iff.mp hk
      simp at this
      omega
    obtain ⟨i, z, h₁, -⟩ := h.polar
    obtain ⟨p, hp, -⟩ := List.mem_iff_getElem.mp h₁
    exact ⟨rootSite p, gStar_holdsSite (gSites_iff.mpr ⟨p, hp, rfl⟩)⟩
  tree := fun N _ => by
    obtain ⟨i, z, h₁, -⟩ := h.polar
    obtain ⟨p, hp, -⟩ := List.mem_iff_getElem.mp h₁
    refine orth_of_literals (rootPlacement_apart _ 0) (fun c hc ℓ ℓ' h₁ h₂ => ?_)
      (fun _ _ => gStar_starPartition) (gSites_iff.mpr ⟨p, hp, rfl⟩) N
    obtain ⟨j, -, hjΓ⟩ := mem_rootPlacement _ 0 hc
    have hjl : j < e.length := by
      rw [← gSequent_length]
      exact (List.getElem?_eq_some_iff.mp hjΓ).1
    simp only [GAxiom.sequent, List.getElem?_map, List.getElem?_eq_getElem hjl,
      Option.map_some, Option.some.injEq] at hjΓ
    rw [← hjΓ, formulaSites_lit] at h₁ h₂
    exact h₁.trans h₂.symm

/-- **(c) for the star of a generalised axiom**: its variables are its entries'. -/
theorem gStar_variableClasses (h : GAxiom e) :
    VariableClasses (rootPlacement (GAxiom.sequent e) 0) (gStar e) := by
  intro k p p' b b' ℓ ℓ' z hx hx'
  obtain ⟨-, hp, e₁⟩ := gStar_rayRef.mp hx
  obtain ⟨-, hp', e₂⟩ := gStar_rayRef.mp hx'
  obtain ⟨rfl, rfl, hz⟩ := siteRay_inj e₁
  obtain ⟨rfl, rfl, hz'⟩ := siteRay_inj e₂
  have hv : e[p].2.2 = e[p'].2.2 := (Term.var.inj hz).symm.trans (Term.var.inj hz')
  refine ⟨⟨e[p].2.1, placedAtom_of_lit (gLiteral hp), ?_⟩, fun hb hb' => ?_⟩
  · rw [h.index _ (List.getElem_mem hp) _ (List.getElem_mem hp') hv]
    exact placedAtom_of_lit (gLiteral hp')
  · refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_getElem.mp h.positive p p' hp hp' hlt hv hb hb'
    · exact List.pairwise_iff_getElem.mp h.positive p' p hp' hp hlt hv.symm hb' hb

/-- **The star of a generalised axiom is a polar conflict**: its polar variable. -/
theorem gStar_polar (h : GAxiom e) : PolarConflict (gStar e) := fun k hk => by
  obtain rfl : k = 0 := by
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp at this
    omega
  obtain ⟨i, z, h₁, h₂⟩ := h.polar
  obtain ⟨p, hp, hp₁⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨p', hp', hp₂⟩ := List.mem_iff_getElem.mp h₂
  exact ⟨p, p', true, rootSite p, rootSite p', z, gStar_rayRef.mpr ⟨rfl, hp, by rw [hp₁]⟩,
    gStar_rayRef.mpr ⟨rfl, hp', by rw [hp₂]; rfl⟩⟩

/-- **The star of a generalised axiom is a sign-tested arrow** over the root placement of its
conclusion. -/
theorem gStar_isSignTestedArrow (h : GAxiom e) :
    IsSignTestedArrow (rootPlacement (GAxiom.sequent e) 0) (gStar e) := by
  have hΘ := rootPlacement_apart (GAxiom.sequent e) 0
  have hs := gStar_variableSide h
  have hm := placed_of_variableSide_noPlain hΘ hs (gStar_variableClasses h)
  exact ⟨hΘ, hm, signTest_of_polar hΘ (hs.isAdmissibleArrow hΘ hm) hs.vars (gStar_polar h)⟩

end Star

/-! ## The interpretation -/

section Interpretation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ : List Formula}

include hMGU in
/-- **The par rule keeps the sign-tested arrows**: the same constellation, at the par of the two
children. -/
theorem isSignTestedArrow_par {C D : Formula} {w : SequentVertex} {Θ : Placement}
    {Φ : RawConstellation signature}
    (h : IsSignTestedArrow ((C, child w .left) :: (D, child w .right) :: Θ) Φ) :
    IsSignTestedArrow ((.par C D, w) :: Θ) Φ := by
  obtain ⟨ha, hv, hp⟩ := (signTest_iff_polar h.1 h.2.1).mp h.2.2
  have ha' := (isAdmissibleArrow_par_iff hMGU).mp ha
  exact ⟨ha'.arrow.apart, ha'.arrow.mem,
    (signTest_iff_polar ha'.arrow.apart ha'.arrow.mem).mpr ⟨ha', hv, hp⟩⟩

/-- The premise of the par rule, its first two formulas at the children of the root `0`. -/
abbrev parPlacement (A B : Formula) (Γ : List Formula) : Placement :=
  (A, child (0, []) .left) :: (B, child (0, []) .right) :: rootPlacement Γ 1

include hMGU in
/-- **An arrow of the premise, relocated to the children of the root `0`, is one of the
conclusion.** -/
theorem par_mem {Φ : RawConstellation signature}
    (h : IsSignTestedArrow (rootPlacement (A :: B :: Γ) 0) Φ) :
    IsSignTestedArrow (rootPlacement (.par A B :: Γ) 0)
      ((moveRel (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ)).relocate Φ) := by
  have hc : PlacedApart (parPlacement A B Γ) :=
    (rootPlacement_apart (.par A B :: Γ) 0).children
  have hρ := moveRel_moves (exists_movesPlacement_apart (Θ := rootPlacement (A :: B :: Γ) 0)
    (Θ' := parPlacement A B Γ) (by simp [map_fst_rootPlacement]) (rootPlacement_apart _ 0) hc)
  exact isSignTestedArrow_par hMGU ((isSignTestedArrow_closed hMGU).relocate hρ h)

/-- **The par rule on hom-sets.** -/
noncomputable def parHom :
    Hom hMGU (isSignTestedArrow_closed hMGU) (A :: B :: Γ) →
      Hom hMGU (isSignTestedArrow_closed hMGU) (.par A B :: Γ) :=
  Quotient.lift (fun f => (isSignTestedArrow_closed hMGU).laws.cls (par_mem hMGU f.2))
    fun _ _ e => (isSignTestedArrow_closed hMGU).laws.cls_eq _ _ (PlainSiteEquivalent.relocate _ e)

include hMGU in
/-- **The tensor's arrow is sign-tested**, at the roots: it is definable. -/
theorem tensorArrow_isSignTestedArrow (A B : Formula) :
    IsSignTestedArrow (rootPlacement [.tensor A B, A.dual, B.dual] 0)
      (tensorArrow A B (1, []) (2, []) (0, [])) :=
  isSignTestedArrow_of_definable (tensorArrow_isTensor_definable hMGU (C := A) (D := B)
    (a := (1, [])) (b := (2, [])) (p := (0, []))
    (rootPlacement_apart [.tensor A B, A.dual, B.dual] 0)).over

/-- The permutation that brings the tensor first. -/
def tensorIso (A B : Formula) (Γ Δ : List Formula) :
    ListIso ([] ++ Δ ++ (Γ ++ [.tensor A B]) ++ []) (.tensor A B :: (Γ ++ Δ)) :=
  (ListIso.swap [] Δ (Γ ++ [.tensor A B]) []).trans
    ((ListIso.swap [] Γ [.tensor A B] Δ).cast (by simp) (by simp))

/-- **The tensor rule on hom-sets**: the tensor's arrow composed with the two premises, then the
tensor brought first. -/
noncomputable def tensorHom (f : Hom hMGU (isSignTestedArrow_closed hMGU) (A :: Γ))
    (g : Hom hMGU (isSignTestedArrow_closed hMGU) (B :: Δ)) :
    Hom hMGU (isSignTestedArrow_closed hMGU) (.tensor A B :: (Γ ++ Δ)) :=
  homAct hMGU _ (tensorIso A B Γ Δ)
    (homComp hMGU _ B (Ψ₁ := Γ ++ [.tensor A B]) (Ψ₂ := []) (Δ₁ := []) (Δ₂ := Δ)
      (homAct hMGU _ (ListIso.ofEq (by simp))
        (homComp hMGU _ A (Ψ₁ := [.tensor A B]) (Ψ₂ := [B.dual]) (Δ₁ := []) (Δ₂ := Γ)
          ((isSignTestedArrow_closed hMGU).laws.cls (tensorArrow_isSignTestedArrow hMGU A B)) f)) g)

/-- **Cut on hom-sets**: Shulman's composition. -/
noncomputable def cutHom (f : Hom hMGU (isSignTestedArrow_closed hMGU) (A :: Γ))
    (g : Hom hMGU (isSignTestedArrow_closed hMGU) (A.dual :: Δ)) :
    Hom hMGU (isSignTestedArrow_closed hMGU) (Γ ++ Δ) :=
  homAct hMGU _ (ListIso.ofEq (by simp))
    (homComp hMGU _ A (Ψ₁ := []) (Ψ₂ := Δ) (Δ₁ := []) (Δ₂ := Γ) g f)

/-- The adjacent exchange. -/
def exchIso (Γ : List Formula) (A B : Formula) (Δ : List Formula) :
    ListIso (Γ ++ A :: B :: Δ) (Γ ++ B :: A :: Δ) :=
  (ListIso.swap Γ [A] [B] Δ).cast (by simp) (by simp)

/-- **The interpretation of a derivation**: a class of sign-tested arrows over the root placement of
its conclusion, up to `PlainSiteEquivalent`. -/
noncomputable def GDeriv.interp : {Γ : List Formula} → GDeriv Γ →
    Hom hMGU (isSignTestedArrow_closed hMGU) Γ
  | _, .ax _ h => (isSignTestedArrow_closed hMGU).laws.cls (gStar_isSignTestedArrow h)
  | _, .par d => parHom hMGU (GDeriv.interp d)
  | _, .tensor d d' => tensorHom hMGU (GDeriv.interp d) (GDeriv.interp d')
  | _, .exch Γ d => homAct hMGU _ (exchIso Γ _ _ _) (GDeriv.interp d)
  | _, .cut d d' => cutHom hMGU (GDeriv.interp d) (GDeriv.interp d')

/-- **Soundness**: the interpretation of every derivation is the class of a sign-tested arrow over
the root placement of its conclusion, whose degree, the defect of the conclusion, is the
derivation's degree. -/
theorem GDeriv.sound (d : GDeriv Γ) :
    ∃ (Φ : RawConstellation signature) (h : IsSignTestedArrow (rootPlacement Γ 0) Φ),
      (isSignTestedArrow_closed hMGU).laws.cls h = d.interp hMGU ∧
        defect (rootPlacement Γ 0) = d.degree := by
  obtain ⟨⟨Φ, h⟩, e⟩ := Quotient.exists_rep (d.interp hMGU)
  exact ⟨Φ, h, e, by rw [defect_eq_listDefect, map_fst_rootPlacement, d.degree_eq]⟩

end Interpretation

end TranscendentalSyntax.MLL.LocalisedStellar
