import TranscendentalSyntax.PartialExecutionClasses
import TranscendentalSyntax.PartialExecutionEntries
import TranscendentalSyntax.PartialExecutionSets

/-!
# Lemma 3.17 fails with multiplicities, under separation and normalisation

ES2022 Lemma 3.17 (p. 28) with `Φ′ = ∅` states `Ex_{A∪B}(Ex_B(Φ)) = Ex_{A∪B}(Φ)`, and
thesis Lemma 64.9 states it again. `PreExecutionCounterexample` (#180) refutes it inside
the head-coloured fragment, for a constellation that is not separated. The repair
proposed on #135 adds separation (H1) and normalisation for `B` (H2) (#184), and under
them a class over `Ex_B(Φ)` expands to a class over `Φ` with the same entry (#186, #188,
#189). This module shows that the lemma still fails under them when the execution counts
classes, as the library's does (thesis §52.3, `ExecutionMultiplicity`): two classes over
`Ex_B(Φ)` expand to one class over `Φ`. It is the hand example recorded on #135 and in
`PartialExecutionClasses`, with the census of both sides.

The constellation is `Φ = [+b(x), −b(x), +a(y)] + [−a(z), d(z)] + [−a(z), e(z)]`, with
`A = {a}` and `B = {b}`, both polarities of each, and `d`, `e` uncoloured:
- **The hypotheses hold.** `Φ` is objective (`objective`); the selections are colour
  names, closed under `op` and disjoint (`SA_opClosed`, `SB_opClosed`, `SA_SB_disjoint`);
  `Φ` is separated (H1, `separated`), as `x` and `y` are different variables, so it
  meets H1′, which the theorems of #191 use (`renamesSelected`); and it is
  normalising for `B` (H2, `normalising`): `[+b(x), −b(x), +a(y)]` lies in the 2-cycle
  `C`, two copies with each `+b(x)` linked to the other's `−b(x)` (`cycleClass`), and
  the other two stars are classes on their own (`singleClass`). Under `hMGU` it is
  normalising for `A` too (`normalising_SA`), through the class of `D` below, which
  has a vertex at every star; so H2 holds for both selections, as #191's
  `rayInjectiveExecutionEntries_confluence` asks.
- **The stars of `Ex_B(Φ)`.** The star at an occurrence is a variant of its class's
  output, so its positions are the free ports of a representative and each ray is a
  renamed plain instance of the free ray there (`posOf`, `posOf_ray`, from #186's
  `execPort`), only renamed under H1 for a ray with a colour in `A`
  (`posOf_ray_selected`, #184). At `C`'s class the star has two positions, `C`'s two
  free ports, and each ray is `+a` of a variable (`posC`, `posC_cases`, `posC_ne`,
  `occC_ray`). At the other two classes it has a ray `−a` of a variable and an
  uncoloured ray headed `d` or `e` (`posA_ray`, `posPlain_ray`).
- **Two classes over `Ex_B(Φ)`.** `Δ₁` links the ray at `C`'s first free port to the
  `−a` of the star at `[−a(z), d(z)]` and the other one to that at `[−a(z), e(z)]`, and
  `Δ₂` the other way round (`delta`). Both are ray-injective, correct and saturated for
  `A ∪ B` (`deltaOne`, `deltaTwo`), and not isomorphic, since isomorphisms keep
  occurrences and ray positions (`delta_not_iso`, `deltaOne_ne_deltaTwo`). The output of
  each has one `d`-ray and one `e`-ray (`DEStar`, `delta_heads`), so two occurrences of
  `Ex_{A∪B}(Ex_B(Φ))` have such a star (`two_occurrences`). Their entries are equal
  (`deltaOne_deltaTwo_entry`).
- **One class over `Φ`.** A ray-injective diagram over `Φ` for `A ∪ B` whose free rays
  are one `d(z)` and one `e(z)` uses every coloured ray, so it has one star
  `[−a(z), d(z)]` and one `[−a(z), e(z)]`, each linked to a copy of
  `[+b(x), −b(x), +a(y)]`, and the copies' `b`-rays are linked to each other: with a
  `b`-ray linked within its own copy, that copy and the star linked to it would be a
  component of their own (`census_shape`). That is `D`, `C` with its `+a(y)`s linked to
  the two stars (`cycleDE`, `census_iso`), so every correct saturated class with such an
  output is `D`'s (`class_eq_cycleDE`), and `Ex_{A∪B}(Φ)` has exactly one occurrence
  with one `d`-ray and one `e`-ray (`occurrence_eq_of_deStar`, `one_occurrence`).
- Hence `Ex_{A∪B}(Ex_B(Φ))` is not an equivalent presentation of `Ex_{A∪B}(Φ)`
  (`lemma3_17_fails`), nor the same constellation (`lemma3_17_fails_constellation`).
  Nor is `Ex_A(Ex_B(Φ))`, an equivalent presentation of `Ex_{A∪B}(Ex_B(Φ))` by #191's
  step (`rayInjectiveExecutionRaw_after`), so Thm 3.18's
  `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)` fails too (`theorem3_18_fails`).
  The expansion on classes (#189) maps `Δ₁` and `Δ₂` to `D`'s class
  (`expansionClass_not_injective`): they differ only in which free port of `C` each link
  leaves from, and swapping the copies of `C` relates their expansions.

Scope: ES2022's execution (Def 2.27) on ray-injective diagrams (ES2020 Def 18), as a
family indexed by correct saturated classes (thesis §52.3), placed in a constellation by
`rayInjectiveExecutionRaw` (#135, gate 4), for every `hMGU`. So ES2022 Lemma 3.17 with
`Φ′ = ∅` and thesis Lemma 64.9 fail in this reading even in the fragment and under H1
and H2 for both selections, and so do ES2022 Thm 3.18's and thesis Thm 64.10's
`Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)`. The reading with equal entries counted once, ES2022 Def 2.27's
`{⇓δ | δ ∈ CSatDiags_A(Φ)}` and #135's target, is not refuted here: both sides have an
occurrence with one `d`-ray and one `e`-ray. Counted: at least two such occurrences of
`Ex_{A∪B}(Ex_B(Φ))` and exactly one of `Ex_{A∪B}(Φ)`. Not counted: whether
`Ex_{A∪B}(Ex_B(Φ))` has a third, and the other entries of either side. A calibration for
#135's gate 5.
-/

namespace TranscendentalSyntax.SourceStellar.MultiplicityCounterexample

/-! ## The constellation -/

/-- Four unary symbols: the colours `a` (`0`) and `b` (`1`), and the plain `d`
(`2`) and `e` (`3`). -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0 ∨ f = 1

/-- `±a(t)`. -/
def colA (p : Bool) (t : Term σ) : Term σ := .app (.colour p 0 (Or.inl rfl)) (fun _ => t)

/-- `±b(t)`. -/
def colB (p : Bool) (t : Term σ) : Term σ := .app (.colour p 1 (Or.inr rfl)) (fun _ => t)

/-- `d(t)`. -/
def plainD (t : Term σ) : Term σ := .app (.plain 2) (fun _ => t)

/-- `e(t)`. -/
def plainE (t : Term σ) : Term σ := .app (.plain 3) (fun _ => t)

/-- The ray of star `i` at position `k`: `[+b(x), −b(x), +a(y)]` at `0`,
`[−a(z), d(z)]` at `1` and `[−a(z), e(z)]` at `2`, with `x` and `z` the variable
`0` and `y` the variable `1`. -/
def baseRay : Nat → Nat → Term σ
  | 0, 0 => colB true (.var 0)
  | 0, 1 => colB false (.var 0)
  | 0, _ => colA true (.var 1)
  | 1, 0 => colA false (.var 0)
  | 1, _ => plainD (.var 0)
  | _, 0 => colA false (.var 0)
  | _, _ => plainE (.var 0)

/-- The number of rays of star `i`. -/
def size : Nat → Nat
  | 0 => 3
  | _ => 2

/-- `Φ = [+b(x), −b(x), +a(y)] + [−a(z), d(z)] + [−a(z), e(z)]`. -/
def Φ : RawConstellation σ := fun i =>
  if i < 3 then some ⟨size i, fun j => baseRay i j.val⟩ else none

/-- The colour `a`, with either polarity. -/
def SA : Bool → Nat → Prop := fun _ f => f = 0

/-- The colour `b`, with either polarity. -/
def SB : Bool → Nat → Prop := fun _ f => f = 1

/-- `A ∪ B`. -/
abbrev SAB : Bool → Nat → Prop := fun p f => SA p f ∨ SB p f

/-! ## The rays of every representative -/

/-- The seven rays. -/
def RayKind (i k : Nat) : Prop := i < 3 ∧ k < size i

private theorem rayKind_cases {i k : Nat} (h : RayKind i k) :
    (i = 0 ∧ k = 0) ∨ (i = 0 ∧ k = 1) ∨ (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 0) ∨
      (i = 1 ∧ k = 1) ∨ (i = 2 ∧ k = 0) ∨ (i = 2 ∧ k = 1) := by
  obtain ⟨hi, hk⟩ := h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl
  · change k < 3 at hk
    omega
  · change k < 2 at hk
    omega
  · change k < 2 at hk
    omega

private theorem raw_renaming {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S) :
    ∃ ρ : Nat → VariablePermutation, renameRawConstellation ρ Φ = ε.raw :=
  (quotientOfRaw_eq_iff_renaming Φ ε.raw).mp ε.identifies.symm

/-- Every ray of a representative is one of the seven, renamed. -/
private theorem ray_cases {R : RawConstellation σ} {ρ : Nat → VariablePermutation}
    (hρ : renameRawConstellation ρ Φ = R) {i : Nat} (r : IndexedRay R i) :
    RayKind i r.index.val ∧ r.value = Term.rename (ρ i).forward (baseRay i r.index.val) := by
  by_cases hi : i < 3
  · have hs : R i = some ⟨size i, renameStar (ρ i).forward fun j => baseRay i j.val⟩ := by
      rw [← hρ]
      simp [renameRawConstellation, renameRawStar, Φ, hi]
    have hc : r.count = size i := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < size i := hc ▸ r.index.isLt
    let s : IndexedRay R i :=
      { count := size i, star := renameStar (ρ i).forward fun j => baseRay i j.val, found := hs,
        index := ⟨r.index.val, hb⟩ }
    exact ⟨⟨hi, hb⟩, IndexedRay.value_eq_of_position r s rfl⟩
  · have hn : R i = none := by
      rw [← hρ]
      simp [renameRawConstellation, Φ, hi]
    have hf := r.found
    rw [hn] at hf
    cases hf

/-- A representative has a star at the same indices as `Φ`. -/
private theorem occurs_iff {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (i : Nat) : Occurs ε.raw i ↔ i < 3 := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  rw [← hρ]
  unfold Occurs renameRawConstellation
  by_cases hi : i < 3 <;> simp [Φ, hi]

/-- Every vertex carries one of the three stars. -/
private theorem label_lt {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (v : Fin ε.diagram.presentation.graph.vertexCount) :
    ε.diagram.presentation.map.vertex v < 3 :=
  (occurs_iff ε _).mp (ε.diagram.presentation.map.vertexDefined v)

/-! ## Which rays can link -/

/-- The head of a term, if any. -/
def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

private theorem headOf_rename (ρ : Nat → Nat) (t : Term σ) :
    headOf (Term.rename ρ t) = headOf t := by
  cases t <;> rfl

/-- **Dual rays have opposite polarities of one colour at their heads.** -/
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

private theorem plainD_not_selected {S : Bool → Nat → Prop} (t : Term σ) (ht : PlainTerm t) :
    ¬ HasSelectedColour S (plainD t) :=
  PlainTerm.not_hasSelectedColour (.app 2 _ fun _ => ht)

private theorem plainE_not_selected {S : Bool → Nat → Prop} (t : Term σ) (ht : PlainTerm t) :
    ¬ HasSelectedColour S (plainE t) :=
  PlainTerm.not_hasSelectedColour (.app 3 _ fun _ => ht)

/-- The six kinds of link: `+b(x)` to `−b(x)`, and `+a(y)` to the `−a(z)` of
`[−a(z), d(z)]` or `[−a(z), e(z)]`, in either orientation. -/
def LinkKind (i a j b : Nat) : Prop :=
  (i = 0 ∧ a = 0 ∧ j = 0 ∧ b = 1) ∨ (i = 0 ∧ a = 1 ∧ j = 0 ∧ b = 0) ∨
  (i = 0 ∧ a = 2 ∧ (j = 1 ∨ j = 2) ∧ b = 0) ∨ ((i = 1 ∨ i = 2) ∧ a = 0 ∧ j = 0 ∧ b = 2)

private theorem linkKind_symm {i a j b : Nat} (h : LinkKind i a j b) : LinkKind j b i a := by
  unfold LinkKind at h ⊢
  omega

/-- Whatever the selection, only rays of these kinds can be dual. -/
private theorem link_kind_of_dual {S : Bool → Nat → Prop} {i a j b : Nat} (hl : RayKind i a)
    (hr : RayKind j b) (h : Dual S (baseRay i a) (baseRay j b)) : LinkKind i a j b := by
  rcases rayKind_cases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases rayKind_cases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | (unfold LinkKind; decide)
    | exact absurd (dual_heads h) (by decide)
    | exact absurd h.1 (plainD_not_selected _ (.var 0))
    | exact absurd h.1 (plainE_not_selected _ (.var 0))
    | exact absurd h.2.1 (plainD_not_selected _ (.var 0))

/-- Every link of every representative is of one of the six kinds. -/
private theorem link_kind {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    LinkKind (ε.diagram.presentation.map.edge e).source
      (ε.diagram.presentation.map.edge e).left.index.val
      (ε.diagram.presentation.map.edge e).target
      (ε.diagram.presentation.map.edge e).right.index.val := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  obtain ⟨hl, hlv⟩ := ray_cases hρ (ε.diagram.presentation.map.edge e).left
  obtain ⟨hr, hrv⟩ := ray_cases hρ (ε.diagram.presentation.map.edge e).right
  have hdual := (ε.diagram.presentation.map.edge e).dual
  rw [hlv, hrv, dual_rename_iff] at hdual
  exact link_kind_of_dual hl hr hdual

/-! ## Ports and links of a representative -/

/-- The star at a vertex. -/
private abbrev lab {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (v : Fin ε.diagram.presentation.graph.vertexCount) : Nat :=
  ε.diagram.presentation.map.vertex v

private theorem fin_two_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by omega))

private theorem fin_three_cases (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  have hv := v.isLt
  have h : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem fin_four_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  have hv := v.isLt
  have h : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

section Ports

variable {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)

/-- An available port is a position of the star at its vertex. -/
private theorem position_lt {p : RayPort ε.diagram.presentation.graph} (h : PortAvailable ε p) :
    p.position < size (lab ε p.vertex) := by
  obtain ⟨r, hr⟩ := ε.rawRayAtAvailablePort p h
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  rw [← hr]
  exact (ray_cases hρ r).1.2

/-- A position of the star at a vertex is an available port. -/
private theorem available (v : Fin ε.diagram.presentation.graph.vertexCount) {k : Nat}
    (hk : k < size (lab ε v)) : PortAvailable ε ⟨v, k⟩ := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  have hs : ε.raw (lab ε v) =
      some ⟨size (lab ε v), renameStar (ρ (lab ε v)).forward fun j => baseRay (lab ε v) j.val⟩ := by
    rw [← hρ]
    simp [renameRawConstellation, renameRawStar, Φ, label_lt ε v]
  exact portAvailable_of_ray ε ⟨v, k⟩ ⟨_, _, hs, ⟨k, hk⟩⟩ rfl

/-- Edge `g` **joins** the ports `p` and `q`, in either orientation. -/
def Joins (g : Fin ε.diagram.presentation.graph.edgeCount)
    (p q : RayPort ε.diagram.presentation.graph) : Prop :=
  SameUndirectedLink p q (ε.diagram.presentation.leftPort g) (ε.diagram.presentation.rightPort g)

variable {ε}

private theorem joins_edge (g : Fin ε.diagram.presentation.graph.edgeCount) :
    Joins ε g (ε.diagram.presentation.leftPort g) (ε.diagram.presentation.rightPort g) :=
  Or.inl ⟨rfl, rfl⟩

private theorem Joins.symm {g : Fin ε.diagram.presentation.graph.edgeCount}
    {p q : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) : Joins ε g q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

private theorem Joins.uses {g : Fin ε.diagram.presentation.graph.edgeCount}
    {p q : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) : PortUsedBy ε p g := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

/-- The other end of an edge is determined by one end. -/
private theorem Joins.unique {g : Fin ε.diagram.presentation.graph.edgeCount}
    {p q q' : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) (h' : Joins ε g p q') :
    q = q' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h2.trans h2'.symm
  · exact h2.trans (h1'.symm.trans (h1.trans h2'.symm))
  · exact h2.trans (h1'.symm.trans (h1.trans h2'.symm))
  · exact h2.trans h2'.symm

/-- An end of an edge is one of the two ports it joins. -/
private theorem Joins.mem {g : Fin ε.diagram.presentation.graph.edgeCount}
    {p q p' q' : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) (h' : Joins ε g p' q') :
    p' = p ∨ p' = q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact Or.inl (h1'.trans h1.symm)
  · exact Or.inr (h1'.trans h2.symm)
  · exact Or.inr (h1'.trans h2.symm)
  · exact Or.inl (h1'.trans h1.symm)

private theorem exists_joins {p : RayPort ε.diagram.presentation.graph} (h : PortIncident ε p) :
    ∃ g q, Joins ε g p q := by
  obtain ⟨g, hl | hr⟩ := h
  · exact ⟨g, _, Or.inl ⟨hl.symm, rfl⟩⟩
  · exact ⟨g, _, Or.inr ⟨hr.symm, rfl⟩⟩

private theorem link_ends (g : Fin ε.diagram.presentation.graph.edgeCount) :
    LinkKind (lab ε (ε.diagram.presentation.leftPort g).vertex)
      (ε.diagram.presentation.leftPort g).position
      (lab ε (ε.diagram.presentation.rightPort g).vertex)
      (ε.diagram.presentation.rightPort g).position := by
  have hk := link_kind ε g
  have hs := ε.diagram.presentation.map.preservesSource g
  have ht := ε.diagram.presentation.map.preservesTarget g
  change LinkKind (lab ε (ε.diagram.presentation.graph.source g))
    (ε.diagram.presentation.map.edge g).left.index.val
    (lab ε (ε.diagram.presentation.graph.target g))
    (ε.diagram.presentation.map.edge g).right.index.val
  generalize (ε.diagram.presentation.map.edge g).left.index.val = a at hk ⊢
  generalize (ε.diagram.presentation.map.edge g).right.index.val = b at hk ⊢
  rw [hs, ht] at hk
  exact hk

/-- **The two ends of an edge are a link of one of the six kinds.** -/
private theorem Joins.kind {g : Fin ε.diagram.presentation.graph.edgeCount}
    {p q : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) :
    LinkKind (lab ε p.vertex) p.position (lab ε q.vertex) q.position := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact link_ends g
  · exact linkKind_symm (link_ends g)

/-- In a ray-injective diagram, **an edge is determined by one of its ends.** -/
private theorem Joins.edge_eq (hi : DiagramRayInjective ε)
    {g g' : Fin ε.diagram.presentation.graph.edgeCount}
    {p q q' : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) (h' : Joins ε g' p q') :
    g = g' :=
  hi p g g' h.uses h'.uses

/-- So is the other end. -/
private theorem Joins.det (hi : DiagramRayInjective ε)
    {g g' : Fin ε.diagram.presentation.graph.edgeCount}
    {p q q' : RayPort ε.diagram.presentation.graph} (h : Joins ε g p q) (h' : Joins ε g' p q') :
    q = q' := by
  obtain rfl := h.edge_eq hi h'
  exact h.unique h'

/-- The ports an edge can use. -/
private theorem incident_kind {v : Fin ε.diagram.presentation.graph.vertexCount} {k : Nat}
    (h : PortIncident ε ⟨v, k⟩) :
    (lab ε v = 0 ∧ k < 3) ∨ ((lab ε v = 1 ∨ lab ε v = 2) ∧ k = 0) := by
  obtain ⟨g, q, hq⟩ := exists_joins h
  have hk := hq.kind
  change LinkKind (lab ε v) k _ _ at hk
  unfold LinkKind at hk
  omega

end Ports

/-! ## One `d`-ray and one `e`-ray -/

/-- The head `d`. -/
def headD : Head σ := .plain 2

/-- The head `e`. -/
def headE : Head σ := .plain 3

/-- A family of heads is **one `d` and one `e`**: each member is `d` or `e`, both
occur, and no two members share a head. -/
def OneDOneE {ι : Type} (h : ι → Option (Head σ)) : Prop :=
  (∀ i, h i = some headD ∨ h i = some headE) ∧ (∃ i, h i = some headD) ∧
    (∃ i, h i = some headE) ∧ ∀ i j, h i = h j → i = j

/-- It is carried along a bijection of the members. -/
theorem OneDOneE.of_bijection {ι κ : Type} {h : ι → Option (Head σ)}
    {h' : κ → Option (Head σ)} (b : IndexBijection ι κ) (hb : ∀ i, h' (b.forward i) = h i)
    (H : OneDOneE h) : OneDOneE h' := by
  obtain ⟨hall, ⟨i, hi⟩, ⟨j, hj⟩, hinj⟩ := H
  have hb' : ∀ k, h' k = h (b.backward k) := fun k => by rw [← hb, b.rightInv]
  refine ⟨fun k => by rw [hb']; exact hall _, ⟨b.forward i, (hb i).trans hi⟩,
    ⟨b.forward j, (hb j).trans hj⟩, fun k l hkl => ?_⟩
  rw [hb', hb'] at hkl
  rw [← b.rightInv k, ← b.rightInv l, hinj _ _ hkl]

/-- A raw star **with one `d`-ray and one `e`-ray**, and no other ray. -/
def DEStar (a : RawStar σ) : Prop :=
  OneDOneE fun i => headOf (a.2 i)

/-- Variants keep it, as renaming keeps heads. -/
theorem DEStar.of_variant {a b : RawStar σ} (h : a.Variant b) (ha : DEStar a) : DEStar b := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact OneDOneE.of_bijection π (fun i => by rw [← hρ i, headOf_rename]) ha

/-- An output star has one `d`-ray and one `e`-ray exactly when the heads of the
output are one `d` and one `e`. -/
theorem deStar_outputRawStar_iff {ι V : Type} {n : Nat} (o : IndexBijection (Fin n) ι)
    (c : ScopeCode V) (f : ι → ScopedTerm σ V) :
    DEStar (outputRawStar o c f) ↔ OneDOneE fun i => headOf ((f i).toSource c) :=
  ⟨OneDOneE.of_bijection o fun _ => rfl,
   OneDOneE.of_bijection o.symm fun i => by
     change headOf ((f (o.forward (o.backward i))).toSource c) = _
     rw [o.rightInv]⟩

/-- **The star at an occurrence of an execution has one `d`-ray and one `e`-ray**
exactly when the output of any presentation of its class has. -/
theorem deStar_starAt_iff (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {R : RawConstellation σ} {S : Bool → Nat → Prop}
    (o : (rayInjectiveExecutionRaw hMGU R S).Occurrence)
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    (hd : (rayInjectiveExecutionRaw_occurrences hMGU).forward o = d) (P : d.Presentation) :
    DEStar ((rayInjectiveExecutionRaw hMGU R S).starAt o) ↔
      OneDOneE fun p => headOf ((P.output p).toSource (ScopeCode.forFin _)) := by
  subst hd
  have hv := Quotient.exact ((rayInjectiveExecutionRaw_starAt hMGU o).trans
    (rayInjectiveExecution_eq hMGU P))
  exact ⟨fun h => (deStar_outputRawStar_iff _ _ _).mp (h.of_variant hv),
    fun h => ((deStar_outputRawStar_iff _ _ _).mpr h).of_variant (RawStar.Variant.symm hv)⟩

/-- The head of the ray of star `i` at position `k`. -/
def kindHead (i k : Nat) : Option (Head σ) :=
  headOf (baseRay i k)

private theorem baseRay_app (i k : Nat) : ∃ h args, baseRay i k = .app h args := by
  unfold baseRay
  split <;> exact ⟨_, _, rfl⟩

/-- A renamed instance of a ray has its head. -/
private theorem headOf_subst_rename (μ : Nat → Term σ) (ρ : Nat → Nat) (i k : Nat) :
    headOf (Term.subst μ (Term.rename ρ (baseRay i k))) = kindHead i k := by
  obtain ⟨h, args, he⟩ := baseRay_app i k
  unfold kindHead
  rw [he]
  rfl

private theorem kindHead_d {i k : Nat} (hk : RayKind i k) (h : kindHead i k = some headD) :
    i = 1 ∧ k = 1 := by
  rcases rayKind_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (injection h with h; injection h with h; exact absurd h (by decide))
    | (injection h with h; injection h)

private theorem kindHead_e {i k : Nat} (hk : RayKind i k) (h : kindHead i k = some headE) :
    i = 2 ∧ k = 1 := by
  rcases rayKind_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (injection h with h; injection h with h; exact absurd h (by decide))
    | (injection h with h; injection h)

/-- **The heads of an output over `Φ` are those of its free rays.** -/
theorem output_heads {S : Bool → Nat → Prop}
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S} (P : d.Presentation)
    (p : {p // FreePort P.diagram p}) :
    headOf ((P.output p).toSource (ScopeCode.forFin _)) =
      kindHead (lab P.diagram p.val.vertex) p.val.position := by
  obtain ⟨ρ, hρ⟩ := raw_renaming P.diagram
  rw [P.output_toSource_freeRay p, (ray_cases hρ (P.diagram.freeRay p)).2, headOf_subst_rename,
    P.diagram.freeRay_index p]

/-! ## The diagram `D` over `Φ` -/

/-- The ray of `Φ` at star `i` and position `k`. -/
def phiRay (i : Nat) (hi : i < 3) (k : Fin (size i)) : IndexedRay Φ i where
  count := size i
  star := fun j => baseRay i j.val
  found := by simp [Φ, hi]
  index := k

private theorem dual_b {S : Bool → Nat → Prop} (hS : ∀ p, S p 1) (m m' : Nat) :
    Dual S (colB true (.var m)) (colB false (.var m')) :=
  ⟨Or.inl (hS true), Or.inl (hS false), fun _ => .var 0, rfl⟩

private theorem dual_a {S : Bool → Nat → Prop} (hS : ∀ p, S p 0) (m m' : Nat) :
    Dual S (colA true (.var m)) (colA false (.var m')) :=
  ⟨Or.inl (hS true), Or.inl (hS false), fun _ => .var 0, rfl⟩

/-- The link `+b(x)` to `−b(x)`, between two vertices on `[+b(x), −b(x), +a(y)]`. -/
def bLink (S : Bool → Nat → Prop) (hS : ∀ p, S p 1) : DependencyEdge Φ S where
  source := 0
  target := 0
  left := phiRay 0 (by decide) ⟨0, by decide⟩
  right := phiRay 0 (by decide) ⟨1, by decide⟩
  dual := by exact dual_b hS 0 0

/-- The link `+a(y)` to the `−a(z)` of `[−a(z), d(z)]`. -/
def aLinkD (S : Bool → Nat → Prop) (hS : ∀ p, S p 0) : DependencyEdge Φ S where
  source := 0
  target := 1
  left := phiRay 0 (by decide) ⟨2, by decide⟩
  right := phiRay 1 (by decide) ⟨0, by decide⟩
  dual := by exact dual_a hS 1 0

/-- The link `+a(y)` to the `−a(z)` of `[−a(z), e(z)]`. -/
def aLinkE (S : Bool → Nat → Prop) (hS : ∀ p, S p 0) : DependencyEdge Φ S where
  source := 0
  target := 2
  left := phiRay 0 (by decide) ⟨2, by decide⟩
  right := phiRay 2 (by decide) ⟨0, by decide⟩
  dual := by exact dual_a hS 1 0

/-- The graph of `D`: the 2-cycle of edges 0 and 1 between vertices 0 and 1, and
edges 2 and 3 from them to vertices 2 and 3. -/
def cycleDEGraph : FiniteMultigraph where
  vertexCount := 4
  edgeCount := 4
  source := fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else if e.val = 2 then 0 else 1
  target := fun e => if e.val = 0 then 1 else if e.val = 1 then 0 else if e.val = 2 then 2 else 3

private theorem cycleDEGraph_connected : cycleDEGraph.Connected := by
  have toZero : ∀ v : Fin 4, FiniteMultigraph.Walk cycleDEGraph v (0 : Fin 4) := by
    intro v
    rcases fin_four_cases v with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 4) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .step (2 : Fin 4) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .step (3 : Fin 4) (Or.inr ⟨rfl, rfl⟩) (.step (0 : Fin 4) (Or.inr ⟨rfl, rfl⟩) (.refl _))
  exact ⟨by decide, fun u v => (toZero u).trans (toZero v).symm⟩

/-- Vertices 0 and 1 are on `[+b(x), −b(x), +a(y)]`, vertex 2 on `[−a(z), d(z)]`
and vertex 3 on `[−a(z), e(z)]`. -/
def cycleDEMap : GraphHomomorphism Φ SAB cycleDEGraph where
  vertex := fun v => if v.val ≤ 1 then 0 else v.val - 1
  vertexDefined := by
    intro v
    unfold Occurs
    rcases fin_four_cases v with rfl | rfl | rfl | rfl <;> rfl
  edge := fun e => if e.val ≤ 1 then bLink SAB (fun _ => Or.inr rfl)
    else if e.val = 2 then aLinkD SAB (fun _ => Or.inl rfl) else aLinkE SAB (fun _ => Or.inl rfl)
  preservesSource := by
    intro e
    rcases fin_four_cases e with rfl | rfl | rfl | rfl <;> rfl
  preservesTarget := by
    intro e
    rcases fin_four_cases e with rfl | rfl | rfl | rfl <;> rfl

/-- **`D`**: the 2-cycle of `[+b(x), −b(x), +a(y)]`, its two `+a(y)` linked to
`[−a(z), d(z)]` and to `[−a(z), e(z)]`. -/
def cycleDE : PresentedDiagram Φ SAB where
  presentation := ⟨cycleDEGraph, cycleDEMap⟩
  connected := cycleDEGraph_connected
  rayLinksSimple := by
    unfold SimpleRayLinks
    decide

/-- `D` over its constellation. -/
def cycleDEOver : DiagramOver (quotientOfRaw Φ) SAB :=
  presentedDiagramOver cycleDE

/-! ## The census over `Φ` -/

section Census

variable {S : Bool → Nat → Prop} {ε : DiagramOver (quotientOfRaw Φ) S}

/-- The heads of the free rays of a representative. -/
def freeHeads (ε : DiagramOver (quotientOfRaw Φ) S) : {p // FreePort ε p} → Option (Head σ) :=
  fun p => kindHead (lab ε p.val.vertex) p.val.position

/-- With one `d` and one `e` among the heads, a free ray is the `d(z)` or the
`e(z)` of its star. -/
private theorem free_cases (hDE : OneDOneE (freeHeads ε)) {p : RayPort ε.diagram.presentation.graph}
    (hp : FreePort ε p) : (lab ε p.vertex = 1 ∨ lab ε p.vertex = 2) ∧ p.position = 1 := by
  have hk : RayKind (lab ε p.vertex) p.position := ⟨label_lt ε _, position_lt ε hp.1⟩
  rcases hDE.1 ⟨p, hp⟩ with h | h
  · obtain ⟨h1, h2⟩ := kindHead_d hk h
    exact ⟨Or.inl h1, h2⟩
  · obtain ⟨h1, h2⟩ := kindHead_e hk h
    exact ⟨Or.inr h1, h2⟩

/-- The `d(z)` and `e(z)` rays are always free: no link uses an uncoloured ray. -/
private theorem plain_free {v : Fin ε.diagram.presentation.graph.vertexCount}
    (hv : lab ε v = 1 ∨ lab ε v = 2) : FreePort ε ⟨v, 1⟩ := by
  refine ⟨available ε v ?_, fun h => ?_⟩
  · rcases hv with hv | hv <;> rw [hv] <;> decide
  · rcases incident_kind h with ⟨h0, -⟩ | ⟨-, h1⟩
    · rcases hv with hv | hv <;> omega
    · exact absurd h1 (by decide)

/-- **With one `d` and one `e` among the heads, every other port is used.** -/
private theorem used (hDE : OneDOneE (freeHeads ε))
    {v : Fin ε.diagram.presentation.graph.vertexCount} {k : Nat} (hk : k < size (lab ε v))
    (hne : ¬ ((lab ε v = 1 ∨ lab ε v = 2) ∧ k = 1)) :
    PortIncident ε ⟨v, k⟩ :=
  Classical.byContradiction fun h => hne (free_cases hDE ⟨available ε v hk, h⟩)

private theorem exists_d (hDE : OneDOneE (freeHeads ε)) : ∃ v, lab ε v = 1 := by
  obtain ⟨⟨p, hp⟩, h⟩ := hDE.2.1
  exact ⟨p.vertex, (kindHead_d ⟨label_lt ε _, position_lt ε hp.1⟩ h).1⟩

private theorem exists_e (hDE : OneDOneE (freeHeads ε)) : ∃ v, lab ε v = 2 := by
  obtain ⟨⟨p, hp⟩, h⟩ := hDE.2.2.1
  exact ⟨p.vertex, (kindHead_e ⟨label_lt ε _, position_lt ε hp.1⟩ h).1⟩

/-- **One vertex on `[−a(z), d(z)]`, and one on `[−a(z), e(z)]`**: two would give two
free rays with one head. -/
private theorem unique_plain (hDE : OneDOneE (freeHeads ε))
    {v w : Fin ε.diagram.presentation.graph.vertexCount} (hvw : lab ε v = lab ε w)
    (hv : lab ε v = 1 ∨ lab ε v = 2) : v = w := by
  have hw : lab ε w = 1 ∨ lab ε w = 2 := hvw ▸ hv
  have h := hDE.2.2.2 ⟨⟨v, 1⟩, plain_free hv⟩ ⟨⟨w, 1⟩, plain_free hw⟩ (by
    change kindHead (lab ε v) 1 = kindHead (lab ε w) 1
    rw [hvw])
  exact congrArg RayPort.vertex (congrArg Subtype.val h)

/-- **No `b`-ray is linked to its own star**: a vertex with such a loop and its
`[−a(z), d(z)]` would be a component without any other vertex on
`[+b(x), −b(x), +a(y)]`. -/
private theorem no_loop (hi : DiagramRayInjective ε)
    {u₁ u₂ v₁ : Fin ε.diagram.presentation.graph.vertexCount}
    {g h₁ : Fin ε.diagram.presentation.graph.edgeCount}
    (hv₁ : lab ε v₁ = 1) (hu₂ : lab ε u₂ = 0) (hne : u₂ ≠ u₁) (hu₁ : lab ε u₁ = 0)
    (hg : Joins ε g ⟨u₁, 0⟩ ⟨u₁, 1⟩) (hh : Joins ε h₁ ⟨u₁, 2⟩ ⟨v₁, 0⟩) : False := by
  let T : Fin ε.diagram.presentation.graph.vertexCount → Prop := fun w => w = u₁ ∨ w = v₁
  have key : ∀ f p q, Joins ε f p q → T p.vertex → T q.vertex := by
    intro f p q hj hp
    obtain ⟨w, k⟩ := p
    have hk := hj.kind
    change LinkKind (lab ε w) k _ _ at hk
    rcases hp with hw | hw
    · change w = u₁ at hw
      rw [hw] at hj hk
      rw [hu₁] at hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by unfold LinkKind at hk; omega
      rcases hk' with rfl | rfl | rfl
      · exact Or.inl (congrArg RayPort.vertex (hj.det hi hg))
      · exact Or.inl (congrArg RayPort.vertex (hj.det hi hg.symm))
      · exact Or.inr (congrArg RayPort.vertex (hj.det hi hh))
    · change w = v₁ at hw
      rw [hw] at hj hk
      rw [hv₁] at hk
      have hk' : k = 0 := by unfold LinkKind at hk; omega
      subst hk'
      exact Or.inl (congrArg RayPort.vertex (hj.det hi hh.symm))
  have hclosed : ∀ e, T (ε.diagram.presentation.graph.source e) ↔
      T (ε.diagram.presentation.graph.target e) :=
    fun e => ⟨key e _ _ (joins_edge e), key e _ _ (joins_edge e).symm⟩
  rcases ε.diagram.connected.forall_of_closed T u₁ (Or.inl rfl) hclosed u₂ with h | h
  · exact hne h
  · rw [h, hv₁] at hu₂
    exact absurd hu₂ (by decide)

/-- **The shape of a representative with one `d`-ray and one `e`-ray free**: two
copies `u₁`, `u₂` of `[+b(x), −b(x), +a(y)]` in a 2-cycle of `b`-links, `u₁`'s
`+a(y)` linked to `[−a(z), d(z)]` at `v₁`, and `u₂`'s to `[−a(z), e(z)]` at `v₂`. -/
theorem census_shape (hi : DiagramRayInjective ε) (hDE : OneDOneE (freeHeads ε)) :
    ∃ u₁ u₂ v₁ v₂ : Fin ε.diagram.presentation.graph.vertexCount,
    ∃ g₁ g₂ h₁ h₂ : Fin ε.diagram.presentation.graph.edgeCount,
      lab ε u₁ = 0 ∧ lab ε u₂ = 0 ∧ lab ε v₁ = 1 ∧ lab ε v₂ = 2 ∧ u₁ ≠ u₂ ∧
      (∀ w, w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂) ∧
      Joins ε g₁ ⟨u₁, 0⟩ ⟨u₂, 1⟩ ∧ Joins ε g₂ ⟨u₂, 0⟩ ⟨u₁, 1⟩ ∧
      Joins ε h₁ ⟨u₁, 2⟩ ⟨v₁, 0⟩ ∧ Joins ε h₂ ⟨u₂, 2⟩ ⟨v₂, 0⟩ ∧
      ∀ f, f = g₁ ∨ f = g₂ ∨ f = h₁ ∨ f = h₂ := by
  obtain ⟨v₁, hv₁⟩ := exists_d hDE
  obtain ⟨v₂, hv₂⟩ := exists_e hDE
  -- The `a`-links.
  have alink : ∀ v, (lab ε v = 1 ∨ lab ε v = 2) →
      ∃ h u, lab ε u = 0 ∧ Joins ε h ⟨u, 2⟩ ⟨v, 0⟩ := by
    intro v hv
    have hinc : PortIncident ε ⟨v, 0⟩ :=
      used hDE (by rcases hv with hv | hv <;> rw [hv] <;> decide) (by omega)
    obtain ⟨h, ⟨u, k⟩, hj⟩ := exists_joins hinc
    have hk := hj.kind
    change LinkKind (lab ε v) 0 (lab ε u) k at hk
    have hu : lab ε u = 0 ∧ k = 2 := by unfold LinkKind at hk; omega
    obtain ⟨hu, rfl⟩ := hu
    exact ⟨h, u, hu, hj.symm⟩
  obtain ⟨h₁, u₁, hu₁, hh₁⟩ := alink v₁ (Or.inl hv₁)
  obtain ⟨h₂, u₂, hu₂, hh₂⟩ := alink v₂ (Or.inr hv₂)
  have hne : u₁ ≠ u₂ := by
    intro h
    rw [← h] at hh₂
    have hv := congrArg RayPort.vertex (hh₁.det hi hh₂)
    change v₁ = v₂ at hv
    rw [hv, hv₂] at hv₁
    exact absurd hv₁ (by decide)
  -- The vertices.
  have hvert : ∀ w, w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂ := by
    intro w
    have hw : lab ε w < 3 := label_lt ε w
    by_cases h1 : lab ε w = 1
    · exact Or.inr (Or.inr (Or.inl (unique_plain hDE (h1.trans hv₁.symm) (Or.inl h1))))
    by_cases h2 : lab ε w = 2
    · exact Or.inr (Or.inr (Or.inr (unique_plain hDE (h2.trans hv₂.symm) (Or.inr h2))))
    have h0 : lab ε w = 0 := by omega
    have hinc : PortIncident ε ⟨w, 2⟩ := used hDE (by rw [h0]; decide) (by omega)
    obtain ⟨g, ⟨x, k⟩, hj⟩ := exists_joins hinc
    have hk := hj.kind
    change LinkKind (lab ε w) 2 (lab ε x) k at hk
    have hx : (lab ε x = 1 ∨ lab ε x = 2) ∧ k = 0 := by unfold LinkKind at hk; omega
    obtain ⟨hx, rfl⟩ := hx
    rcases hx with hx | hx
    · rw [unique_plain hDE (hx.trans hv₁.symm) (Or.inl hx)] at hj
      exact Or.inl (congrArg RayPort.vertex (hj.symm.det hi hh₁.symm))
    · rw [unique_plain hDE (hx.trans hv₂.symm) (Or.inr hx)] at hj
      exact Or.inr (Or.inl (congrArg RayPort.vertex (hj.symm.det hi hh₂.symm)))
  have hcopy : ∀ w, lab ε w = 0 → w = u₁ ∨ w = u₂ := by
    intro w hw
    rcases hvert w with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, hv₁] at hw
      exact absurd hw (by decide)
    · rw [h, hv₂] at hw
      exact absurd hw (by decide)
  -- The `b`-links.
  have blink : ∀ u, lab ε u = 0 → ∃ g x, lab ε x = 0 ∧ Joins ε g ⟨u, 0⟩ ⟨x, 1⟩ := by
    intro u hu
    have hinc : PortIncident ε ⟨u, 0⟩ := used hDE (by rw [hu]; decide) (by omega)
    obtain ⟨g, ⟨x, k⟩, hj⟩ := exists_joins hinc
    have hk := hj.kind
    change LinkKind (lab ε u) 0 (lab ε x) k at hk
    have hx : lab ε x = 0 ∧ k = 1 := by unfold LinkKind at hk; omega
    obtain ⟨hx, rfl⟩ := hx
    exact ⟨g, x, hx, hj⟩
  obtain ⟨g₁, x₁, hx₁, hg₁⟩ := blink u₁ hu₁
  obtain ⟨g₂, x₂, hx₂, hg₂⟩ := blink u₂ hu₂
  have hx₁ : x₁ = u₂ := by
    rcases hcopy x₁ hx₁ with h | h
    · rw [h] at hg₁
      exact (no_loop hi hv₁ hu₂ (Ne.symm hne) hu₁ hg₁ hh₁).elim
    · exact h
  rw [hx₁] at hg₁
  have hx₂ : x₂ = u₁ := by
    rcases hcopy x₂ hx₂ with h | h
    · exact h
    · rw [h] at hg₂
      exact absurd (congrArg RayPort.vertex (hg₁.symm.det hi hg₂.symm)) hne
  rw [hx₂] at hg₂
  -- The edges.
  have hedge : ∀ f, f = g₁ ∨ f = g₂ ∨ f = h₁ ∨ f = h₂ := by
    intro f
    have hj := joins_edge f
    generalize ε.diagram.presentation.leftPort f = p at hj
    generalize ε.diagram.presentation.rightPort f = q at hj
    obtain ⟨w, k⟩ := p
    have hk := hj.kind
    change LinkKind (lab ε w) k _ _ at hk
    rcases hvert w with hw | hw | hw | hw <;> rw [hw] at hj hk
    · rw [hu₁] at hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by unfold LinkKind at hk; omega
      rcases hk' with rfl | rfl | rfl
      · exact Or.inl (hj.edge_eq hi hg₁)
      · exact Or.inr (Or.inl (hj.edge_eq hi hg₂.symm))
      · exact Or.inr (Or.inr (Or.inl (hj.edge_eq hi hh₁)))
    · rw [hu₂] at hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by unfold LinkKind at hk; omega
      rcases hk' with rfl | rfl | rfl
      · exact Or.inr (Or.inl (hj.edge_eq hi hg₂))
      · exact Or.inl (hj.edge_eq hi hg₁.symm)
      · exact Or.inr (Or.inr (Or.inr (hj.edge_eq hi hh₂)))
    · rw [hv₁] at hk
      have hk' : k = 0 := by unfold LinkKind at hk; omega
      subst hk'
      exact Or.inr (Or.inr (Or.inl (hj.edge_eq hi hh₁.symm)))
    · rw [hv₂] at hk
      have hk' : k = 0 := by unfold LinkKind at hk; omega
      subst hk'
      exact Or.inr (Or.inr (Or.inr (hj.edge_eq hi hh₂.symm)))
  exact ⟨u₁, u₂, v₁, v₂, g₁, g₂, h₁, h₂, hu₁, hu₂, hv₁, hv₂, hne, hvert, hg₁, hg₂, hh₁, hh₂,
    hedge⟩

/-- Four members of `Fin n`, numbered by `Fin 4`. -/
private def four {n : Nat} (a b c d : Fin n) (i : Fin 4) : Fin n :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- The numbering back. -/
private def unfour {n : Nat} (a b c : Fin n) (x : Fin n) : Fin 4 :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else 3

/-- `Fin n` with exactly four elements `a`, `b`, `c` and `d` is `Fin 4`. -/
private def ofFour {n : Nat} (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcover : ∀ x : Fin n, x = a ∨ x = b ∨ x = c ∨ x = d) : IndexBijection (Fin 4) (Fin n) where
  forward := four a b c d
  backward := unfour a b c
  leftInv := by
    intro i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · show unfour a b c a = 0
      simp [unfour]
    · show unfour a b c b = 1
      simp [unfour, Ne.symm hab]
    · show unfour a b c c = 2
      simp [unfour, Ne.symm hac, Ne.symm hbc]
    · show unfour a b c d = 3
      simp [unfour, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  rightInv := by
    intro x
    rcases hcover x with rfl | rfl | rfl | rfl
    · rw [show unfour x b c x = 0 by simp [unfour]]
      rfl
    · rw [show unfour a x c x = 1 by simp [unfour, Ne.symm hab]]
      rfl
    · rw [show unfour a b x x = 2 by simp [unfour, Ne.symm hac, Ne.symm hbc]]
      rfl
    · rw [show unfour a b c x = 3 by simp [unfour, Ne.symm had, Ne.symm hbd, Ne.symm hcd]]
      rfl

/-- **A ray-injective representative with one `d`-ray and one `e`-ray free is
`D`.** -/
theorem census_iso {ε : DiagramOver (quotientOfRaw Φ) SAB} (hi : DiagramRayInjective ε)
    (hDE : OneDOneE (freeHeads ε)) : Nonempty (DiagramOverIsomorphism cycleDEOver ε) := by
  obtain ⟨u₁, u₂, v₁, v₂, g₁, g₂, h₁, h₂, hu₁, hu₂, hv₁, hv₂, hne, hvert, hg₁, hg₂, hh₁, hh₂,
    hedge⟩ := census_shape hi hDE
  have lab_ne : ∀ {x y : Fin ε.diagram.presentation.graph.vertexCount}, lab ε x ≠ lab ε y → x ≠ y :=
    fun h hxy => h (congrArg _ hxy)
  have h13 : u₁ ≠ v₁ := lab_ne (by rw [hu₁, hv₁]; decide)
  have h14 : u₁ ≠ v₂ := lab_ne (by rw [hu₁, hv₂]; decide)
  have h23 : u₂ ≠ v₁ := lab_ne (by rw [hu₂, hv₁]; decide)
  have h24 : u₂ ≠ v₂ := lab_ne (by rw [hu₂, hv₂]; decide)
  have h34 : v₁ ≠ v₂ := lab_ne (by rw [hv₁, hv₂]; decide)
  have port_ne : ∀ {x y : Fin ε.diagram.presentation.graph.vertexCount} {k l : Nat}, x ≠ y →
      (⟨x, k⟩ : RayPort ε.diagram.presentation.graph) ≠ ⟨y, l⟩ :=
    fun h hp => h (congrArg RayPort.vertex hp)
  have pos_ne : ∀ {x y : Fin ε.diagram.presentation.graph.vertexCount} {k l : Nat}, k ≠ l →
      (⟨x, k⟩ : RayPort ε.diagram.presentation.graph) ≠ ⟨y, l⟩ :=
    fun h hp => h (congrArg RayPort.position hp)
  have e12 : g₁ ≠ g₂ := by
    rintro rfl
    rcases hg₁.mem hg₂ with h | h
    · exact port_ne (Ne.symm hne) h
    · exact pos_ne (by decide) h
  have e13 : g₁ ≠ h₁ := by
    rintro rfl
    rcases hg₁.mem hh₁ with h | h
    · exact pos_ne (by decide) h
    · exact port_ne hne h
  have e14 : g₁ ≠ h₂ := by
    rintro rfl
    rcases hg₁.mem hh₂ with h | h
    · exact port_ne (Ne.symm hne) h
    · exact pos_ne (by decide) h
  have e23 : g₂ ≠ h₁ := by
    rintro rfl
    rcases hg₂.mem hh₁ with h | h
    · exact port_ne hne h
    · exact pos_ne (by decide) h
  have e24 : g₂ ≠ h₂ := by
    rintro rfl
    rcases hg₂.mem hh₂ with h | h
    · exact pos_ne (by decide) h
    · exact port_ne (Ne.symm hne) h
  have e34 : h₁ ≠ h₂ := by
    rintro rfl
    rcases hh₁.mem hh₂ with h | h
    · exact port_ne (Ne.symm hne) h
    · exact port_ne h23 h
  refine ⟨{ vertex := ofFour u₁ u₂ v₁ v₂ hne h13 h14 h23 h24 h34 hvert
            edge := ofFour g₁ g₂ h₁ h₂ e12 e13 e14 e23 e24 e34 hedge
            starLabel := ?_
            rayLink := ?_ }⟩
  · intro v
    rcases fin_four_cases v with rfl | rfl | rfl | rfl
    · exact hu₁.symm
    · exact hu₂.symm
    · exact hv₁.symm
    · exact hv₂.symm
  · intro e
    rcases fin_four_cases e with rfl | rfl | rfl | rfl
    · exact hg₁
    · exact hg₂
    · exact hh₁
    · exact hh₂

/-- **The census over `Φ`**: a correct saturated class for `A ∪ B` whose output has
one `d`-ray and one `e`-ray is the class of `D`. -/
theorem class_eq_cycleDE (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SAB)
    (P : d.Presentation)
    (h : OneDOneE fun p => headOf ((P.output p).toSource (ScopeCode.forFin _))) :
    d.val.val = sourceDiagramOf cycleDEOver := by
  have hi : DiagramRayInjective P.diagram := by
    have h := d.val.property
    rw [← P.represents] at h
    exact h
  have hDE : OneDOneE (freeHeads P.diagram) := by
    have hfun : (fun p => headOf ((P.output p).toSource (ScopeCode.forFin _))) =
        freeHeads P.diagram := funext (output_heads P)
    rw [hfun] at h
    exact h
  obtain ⟨iso⟩ := census_iso hi hDE
  exact P.represents.symm.trans (sourceDiagram_eq_of_iso iso).symm

/-- **So at most one occurrence of `Ex_{A∪B}(Φ)` has one `d`-ray and one `e`-ray.** -/
theorem occurrence_eq_of_deStar (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (o o' : (rayInjectiveExecutionRaw hMGU Φ SAB).Occurrence)
    (h : DEStar ((rayInjectiveExecutionRaw hMGU Φ SAB).starAt o))
    (h' : DEStar ((rayInjectiveExecutionRaw hMGU Φ SAB).starAt o')) : o = o' := by
  let occ := rayInjectiveExecutionRaw_occurrences hMGU (Φ := Φ) (A := SAB)
  have hd := class_eq_cycleDE (occ.forward o) _
    ((deStar_starAt_iff hMGU o rfl ((occ.forward o).chosenPresentation hMGU)).mp h)
  have hd' := class_eq_cycleDE (occ.forward o') _
    ((deStar_starAt_iff hMGU o' rfl ((occ.forward o').chosenPresentation hMGU)).mp h')
  have heq : occ.forward o = occ.forward o' := Subtype.ext (Subtype.ext (hd.trans hd'.symm))
  rw [← occ.leftInv o, ← occ.leftInv o', heq]

end Census

/-! ## The classes for `B` -/

/-- Every ray of `Φ` itself is one of the seven. -/
private theorem phi_ray {i : Nat} (r : IndexedRay Φ i) :
    RayKind i r.index.val ∧ r.value = baseRay i r.index.val := by
  by_cases hi : i < 3
  · have hs : Φ i = some ⟨size i, fun j => baseRay i j.val⟩ := by simp [Φ, hi]
    have hc : r.count = size i := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < size i := hc ▸ r.index.isLt
    exact ⟨⟨hi, hb⟩, IndexedRay.value_eq_of_position r (phiRay i hi ⟨r.index.val, hb⟩) rfl⟩
  · have hf := r.found
    simp [Φ, hi] at hf

/-- A linkable port has a ray with a selected colour. -/
private theorem linkable_selected {S : Bool → Nat → Prop} {ε : DiagramOver (quotientOfRaw Φ) S}
    {p : RayPort ε.diagram.presentation.graph} (h : ε.Linkable p) :
    HasSelectedColour S (baseRay (lab ε p.vertex) p.position) := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  obtain ⟨out, d, hd, hk⟩ := h
  cases out with
  | true =>
      have hr := ray_cases hρ d.left
      have hc := d.dual.1
      rw [hr.2, hasSelectedColour_rename] at hc
      change d.source = lab ε p.vertex at hd
      change d.left.index.val = p.position at hk
      rw [← hd, ← hk]
      exact hc
  | false =>
      have hr := ray_cases hρ d.right
      have hc := d.dual.2.1
      rw [hr.2, hasSelectedColour_rename] at hc
      change d.target = lab ε p.vertex at hd
      change d.right.index.val = p.position at hk
      rw [← hd, ← hk]
      exact hc

private theorem colA_not_B (p : Bool) (t : Term σ) (ht : PlainTerm t) :
    ¬ HasSelectedColour SB (colA p t) := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.zero_ne_one h
  · exact PlainTerm.not_hasSelectedColour ht h

/-- The rays with a colour in `B` are the two `b`-rays. -/
private theorem selected_B {i k : Nat} (hk : RayKind i k) (h : HasSelectedColour SB (baseRay i k)) :
    i = 0 ∧ k < 2 := by
  rcases rayKind_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨rfl, by decide⟩
    | exact absurd h (colA_not_B _ _ (.var _))
    | exact absurd h (plainD_not_selected _ (.var 0))

/-- The graph of the 2-cycle `C`: edge 0 from vertex 0 to vertex 1, edge 1 back. -/
def cycleGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 1
  target := fun e => if e.val = 0 then 1 else 0

private theorem cycleGraph_connected : cycleGraph.Connected := by
  have toZero : ∀ w : Fin 2, FiniteMultigraph.Walk cycleGraph w (0 : Fin 2) := by
    intro w
    rcases fin_two_cases w with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  exact ⟨by decide, fun u v => (toZero u).trans (toZero v).symm⟩

/-- Both vertices are on `[+b(x), −b(x), +a(y)]`, and each edge links the
`+b(x)` of its source to the `−b(x)` of its target. -/
def cycleMap : GraphHomomorphism Φ SB cycleGraph where
  vertex := fun _ => 0
  vertexDefined := fun _ => rfl
  edge := fun _ => bLink SB fun _ => rfl
  preservesSource := fun _ => rfl
  preservesTarget := fun _ => rfl

/-- **The 2-cycle `C`** of `[+b(x), −b(x), +a(y)]`, for `B`. -/
def cycle : PresentedDiagram Φ SB where
  presentation := ⟨cycleGraph, cycleMap⟩
  connected := cycleGraph_connected
  rayLinksSimple := by
    unfold SimpleRayLinks
    decide

/-- `C` over its constellation. -/
def cycleOver : DiagramOver (quotientOfRaw Φ) SB :=
  presentedDiagramOver cycle

/-- The ports of `C` that its edges use: both `b`-rays of both vertices. -/
private theorem cycle_used (p : RayPort cycleOver.diagram.presentation.graph) :
    (∃ e, PortUsedBy cycleOver p e) ↔ p.position < 2 := by
  obtain ⟨v, k⟩ := p
  constructor
  · rintro ⟨e, h | h⟩ <;> rw [← h] <;> rcases fin_two_cases e with rfl | rfl <;> decide
  · intro hk
    have hk' : k = 0 ∨ k = 1 := by change k < 2 at hk; omega
    rcases fin_two_cases v with rfl | rfl <;> rcases hk' with rfl | rfl
    · exact ⟨(0 : Fin 2), Or.inl rfl⟩
    · exact ⟨(1 : Fin 2), Or.inr rfl⟩
    · exact ⟨(1 : Fin 2), Or.inl rfl⟩
    · exact ⟨(0 : Fin 2), Or.inr rfl⟩

private theorem cycle_rayInjective : DiagramRayInjective cycleOver := by
  intro p e f he hf
  rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases f with rfl | rfl
  · rfl
  · exfalso
    rcases he with he | he <;> rcases hf with hf | hf <;>
      exact absurd (he.trans hf.symm) (by decide)
  · exfalso
    rcases he with he | he <;> rcases hf with hf | hf <;>
      exact absurd (he.trans hf.symm) (by decide)
  · rfl

/-- The free ports of `C` are its two `+a(y)`. -/
private theorem cycle_free (p : RayPort cycleOver.diagram.presentation.graph) :
    FreePort cycleOver p ↔ p.position = 2 := by
  constructor
  · rintro ⟨hav, hinc⟩
    have hlt : p.position < 3 := position_lt cycleOver hav
    refine Classical.byContradiction fun hne => hinc ?_
    obtain ⟨e, he⟩ := (cycle_used p).mpr (by omega)
    exact ⟨e, he⟩
  · intro h
    refine ⟨available cycleOver p.vertex (by rw [h]; exact (by decide : 2 < 3)), fun ⟨e, he⟩ => ?_⟩
    have := (cycle_used p).mp ⟨e, he⟩
    omega

private theorem cycle_correct : cycleOver.correct2022 :=
  ⟨fun _ _ => .var ⟨0, cycleOver.diagram.connected.1⟩ 0, fun _ => rfl⟩

/-- `C` is saturated for `B`: its free rays `+a(y)` have no colour in `B`. -/
private theorem cycle_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf cycleOver, cycle_rayInjective⟩ :
      RayInjectiveDiagram (quotientOfRaw Φ) SB) := by
  refine rayInjectiveSaturated_of_not_linkable cycleOver cycle_rayInjective fun p hinc hlink => ?_
  have hk : RayKind (lab cycleOver p.vertex) p.position :=
    ⟨label_lt cycleOver _, position_lt cycleOver hlink.portAvailable⟩
  have h := selected_B hk (linkable_selected hlink)
  exact hinc (let ⟨e, he⟩ := (cycle_used p).mpr h.2; ⟨e, he⟩)

/-- **The class of `C`**, correct and saturated for `B`. -/
def cycleClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB :=
  ⟨⟨sourceDiagramOf cycleOver, cycle_rayInjective⟩, cycle_saturated, cycle_correct⟩

/-- The occurrence of `[−a(z), d(z)]` (`1`) or `[−a(z), e(z)]` (`2`). -/
def plainOcc (i : Nat) (hi : i = 1 ∨ i = 2) : Φ.Occurrence :=
  ⟨i, by rcases hi with rfl | rfl <;> rfl⟩

/-- The one-vertex diagram on it, for `B`. -/
def singleOver (i : Nat) (hi : i = 1 ∨ i = 2) : DiagramOver (quotientOfRaw Φ) SB :=
  DiagramOver.single SB (plainOcc i hi)

/-- It is saturated for `B`: its rays have no colour in `B`. -/
private theorem single_saturated (i : Nat) (hi : i = 1 ∨ i = 2) :
    RayInjectiveSaturated (⟨sourceDiagramOf (singleOver i hi), DiagramOver.single_rayInjective _⟩ :
      RayInjectiveDiagram (quotientOfRaw Φ) SB) := by
  refine rayInjectiveSaturated_of_not_linkable _ _ fun p _ hlink => ?_
  have hk : RayKind (lab (singleOver i hi) p.vertex) p.position :=
    ⟨label_lt (singleOver i hi) _, position_lt (singleOver i hi) hlink.portAvailable⟩
  have h := (selected_B hk (linkable_selected hlink)).1
  change i = 0 at h
  omega

/-- **The class of the one-vertex diagram on `[−a(z), d(z)]` or `[−a(z), e(z)]`.** -/
def singleClass (i : Nat) (hi : i = 1 ∨ i = 2) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB :=
  ⟨⟨sourceDiagramOf (singleOver i hi), DiagramOver.single_rayInjective _⟩, single_saturated i hi,
    DiagramOver.single_correct _⟩

/-- The free ports of the one-vertex diagram are its two rays. -/
private theorem single_free (i : Nat) (hi : i = 1 ∨ i = 2)
    (p : RayPort (singleOver i hi).diagram.presentation.graph) :
    FreePort (singleOver i hi) p ↔ p.position < 2 := by
  have hs : size (lab (singleOver i hi) p.vertex) = 2 := by
    change size i = 2
    rcases hi with rfl | rfl <;> rfl
  constructor
  · rintro ⟨hav, -⟩
    exact hs ▸ position_lt _ hav
  · intro h
    exact ⟨available _ p.vertex (hs ▸ h), fun ⟨e, _⟩ => Fin.elim0 e⟩

/-! ## The fragment, separation and normalisation -/

/-- **The example is in the fragment**: each ray is a colour applied to a variable,
or uncoloured. -/
theorem objective : Φ.Objective := by
  intro i r
  obtain ⟨hk, hv⟩ := phi_ray r
  rw [hv]
  generalize r.index.val = k at hk ⊢
  rcases rayKind_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨true, 1, Or.inr rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨false, 1, Or.inr rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨true, 0, Or.inl rfl, fun _ => .var 1, rfl, fun _ => .var 1⟩
  · exact .inr ⟨false, 0, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inl (.app 2 _ fun _ => .var 0)
  · exact .inr ⟨false, 0, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inl (.app 3 _ fun _ => .var 0)

/-- **The selections are colour names**: closed under `op`. -/
theorem SA_opClosed : OpClosed SA := fun _ _ h => h

/-- So is `B`. -/
theorem SB_opClosed : OpClosed SB := fun _ _ h => h

/-- `A` and `B` are disjoint. -/
theorem SA_SB_disjoint (p : Bool) (f : Nat) : SA p f → ¬ SB p f := by
  intro ha hb
  change f = 0 at ha
  change f = 1 at hb
  omega

/-- The rays with a colour in `A` are the three `a`-rays. -/
private theorem selected_A {i k : Nat} (hk : RayKind i k) (h : HasSelectedColour SA (baseRay i k)) :
    (i = 0 ∧ k = 2) ∨ ((i = 1 ∨ i = 2) ∧ k = 0) := by
  rcases rayKind_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | (left; exact ⟨rfl, rfl⟩)
    | (right; exact ⟨by decide, rfl⟩)
    | exact absurd h (plainD_not_selected _ (.var 0))
    | exact absurd h (plainE_not_selected _ (.var 0))
    | (rcases h with h | ⟨_, h⟩
       · exact (Nat.one_ne_zero h).elim
       · exact False.elim h)

/-- **`Φ` is separated** (H1): in `[+b(x), −b(x), +a(y)]`, the `b`-rays have the
variable `x` and the `a`-ray the variable `y`. -/
theorem separated : Φ.Separated SA SB := by
  intro i r s x hA hB hr hs
  obtain ⟨hkr, hvr⟩ := phi_ray r
  obtain ⟨hks, hvs⟩ := phi_ray s
  rw [hvr] at hA hr
  rw [hvs] at hB hs
  obtain ⟨rfl, hs2⟩ := selected_B hks hB
  rcases selected_A hkr hA with ⟨-, hr2⟩ | ⟨hi, -⟩
  · rw [hr2] at hr
    obtain ⟨_, hx⟩ := hr
    change 1 = x at hx
    have hs' : s.index.val = 0 ∨ s.index.val = 1 := by omega
    rcases hs' with h | h <;> rw [h] at hs <;> obtain ⟨_, hy⟩ := hs <;> change 0 = x at hy <;> omega
  · omega

/-- **So `Φ` meets H1′**, which the repaired partial execution uses
(`RawConstellation.Separated.renamesSelected`). -/
theorem renamesSelected : Φ.RenamesSelected SA SB :=
  separated.renamesSelected

/-- **`Φ` is normalising for `B`** (H2): `[+b(x), −b(x), +a(y)]` lies in `C`, and
the other two stars are classes on their own. -/
theorem normalising : Φ.Normalising SB := by
  intro o
  have ho : o.val < 3 := by
    have h := o.property
    by_cases hlt : o.val < 3
    · exact hlt
    · simp [Φ, hlt] at h
  have hcases : o.val = 0 ∨ o.val = 1 ∨ o.val = 2 := by omega
  rcases hcases with h | h | h
  · exact ⟨cycleClass, cycleOver, rfl, (0 : Fin 2), h.symm⟩
  · exact ⟨singleClass 1 (Or.inl rfl), singleOver 1 (Or.inl rfl), rfl, ⟨0, Nat.zero_lt_one⟩, h.symm⟩
  · exact ⟨singleClass 2 (Or.inr rfl), singleOver 2 (Or.inr rfl), rfl, ⟨0, Nat.zero_lt_one⟩, h.symm⟩

/-! ## The stars of `Ex_B(Φ)` -/

section Execution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- `Ex_B(Φ)`, placed in a raw constellation. -/
noncomputable abbrev ExB : RawConstellation σ := rayInjectiveExecutionRaw hMGU Φ SB

/-- The occurrence of `Ex_B(Φ)` of a class for `B`. -/
noncomputable def occOf (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB) :
    (ExB hMGU).Occurrence :=
  (rayInjectiveExecutionRaw_occurrences hMGU).backward c

/-- The aligned diagram at the occurrence of a class (#186) is isomorphic to any
representative of the class. -/
noncomputable def alignedIso (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB)
    (X : DiagramOver (quotientOfRaw Φ) SB) (hX : c.val.val = sourceDiagramOf X) :
    DiagramOverIsomorphism X ((execClass hMGU (occOf hMGU c)).aligned hMGU).diagram :=
  Classical.choice (Quotient.exact (hX.symm.trans
    ((congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB => d.val.val)
      ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv c)).symm.trans
      ((execClass hMGU (occOf hMGU c)).aligned hMGU).represents.symm)))

variable {hMGU}

private theorem mapRayPort_forward_symm {g h : FiniteMultigraph}
    (f : IndexBijection (Fin g.vertexCount) (Fin h.vertexCount)) (p : RayPort h) :
    mapRayPort f (mapRayPort f.symm p) = p := by
  cases p with
  | mk v j => simp [mapRayPort, IndexBijection.symm, f.rightInv]

section Positions

variable {o : (ExB hMGU).Occurrence} {X : DiagramOver (quotientOfRaw Φ) SB}
  (I : DiagramOverIsomorphism X ((execClass hMGU o).aligned hMGU).diagram)

/-- **The position of the star of `Ex_B(Φ)` at a free port** of a diagram
isomorphic to its class's aligned diagram (`execPort`, #186). -/
noncomputable def posOf (q : {q // FreePort X q}) : Fin ((ExB hMGU).starAt o).1 :=
  (execPort hMGU o).backward ⟨mapRayPort I.vertex q.val, (freePort_iso_iff I q.val).mp q.property⟩

private theorem execPort_posOf (q : {q // FreePort X q}) :
    ((execPort hMGU o).forward (posOf I q)).val = mapRayPort I.vertex q.val :=
  congrArg Subtype.val ((execPort hMGU o).rightInv _)

/-- Every position is at a free port. -/
theorem posOf_surjective (k : Fin ((ExB hMGU).starAt o).1) : ∃ q, posOf I q = k := by
  refine ⟨⟨mapRayPort I.symm.vertex ((execPort hMGU o).forward k).val,
    (freePort_iso_iff I.symm _).mp ((execPort hMGU o).forward k).property⟩, ?_⟩
  have h : (⟨mapRayPort I.vertex (mapRayPort I.symm.vertex ((execPort hMGU o).forward k).val),
      (freePort_iso_iff I _).mp ((freePort_iso_iff I.symm _).mp
        ((execPort hMGU o).forward k).property)⟩ : {p // FreePort _ p}) =
      (execPort hMGU o).forward k :=
    Subtype.ext (mapRayPort_forward_symm I.vertex _)
  unfold posOf
  rw [h]
  exact (execPort hMGU o).leftInv k

/-- Different free ports are at different positions. -/
theorem posOf_injective {q q' : {q // FreePort X q}} (h : posOf I q = posOf I q') : q = q' := by
  have h' := congrArg (fun k => mapRayPort I.vertex.symm ((execPort hMGU o).forward k).val) h
  simp only [execPort_posOf, mapRayPort_symm] at h'
  exact Subtype.ext h'

/-- The free ray of the aligned diagram at a position is the ray of `Φ` at the free port. -/
private theorem posOf_freeRay (q : {q // FreePort X q}) :
    (((execClass hMGU o).aligned hMGU).diagram.freeRay
        ((execPort hMGU o).forward (posOf I q))).value =
      baseRay (lab X q.val.vertex) q.val.position := by
  let P := (execClass hMGU o).aligned hMGU
  let p := (execPort hMGU o).forward (posOf I q)
  have h1 := (phi_ray (P.diagram.freeRay p)).2
  have hpos : (P.diagram.freeRay p).index.val = q.val.position :=
    (P.diagram.freeRay_index p).trans (congrArg RayPort.position (execPort_posOf I q))
  have hv : p.val.vertex = I.vertex.forward q.val.vertex :=
    congrArg RayPort.vertex (execPort_posOf I q)
  rw [hpos] at h1
  refine h1.trans ?_
  change baseRay (P.diagram.diagram.presentation.map.vertex p.val.vertex) _ = _
  rw [hv, ← I.starLabel q.val.vertex]

/-- **The ray of `Ex_B(Φ)` at a position is a renamed plain instance of the ray of
`Φ` at the free port.** -/
theorem posOf_ray (q : {q // FreePort X q}) :
    ∃ (f : Nat → Nat) (μ : Nat → Term σ), (∀ x, PlainTerm (μ x)) ∧
      ((ExB hMGU).starAt o).2 (posOf I q) =
        Term.rename f (Term.subst μ (baseRay (lab X q.val.vertex) q.val.position)) := by
  let P := (execClass hMGU o).aligned hMGU
  let p := (execPort hMGU o).forward (posOf I q)
  have hval := execPort_value hMGU o (posOf I q)
  rw [P.output_toSource_freeRay p, posOf_freeRay I q] at hval
  refine ⟨(execVariant hMGU o).permutation.backward, _, P.output_plain p.val.vertex, ?_⟩
  rw [← hval, Term.rename_backward_forward]

/-- **Under separation (H1), it only renames a ray with a colour in `A`**
(`Presentation.output_renamed`, #184). -/
theorem posOf_ray_selected (hsep : Φ.Separated SA SB) (q : {q // FreePort X q})
    (hA : HasSelectedColour SA (baseRay (lab X q.val.vertex) q.val.position)) :
    ∃ f : Nat → Nat, ((ExB hMGU).starAt o).2 (posOf I q) =
      Term.rename f (baseRay (lab X q.val.vertex) q.val.position) := by
  let P := (execClass hMGU o).aligned hMGU
  let p := (execPort hMGU o).forward (posOf I q)
  have hfr := posOf_freeRay I q
  obtain ⟨π, hπ⟩ := P.output_renamed hsep p (P.diagram.freeRay p) (P.diagram.freeRay_index p)
    (by rw [hfr]; exact hA)
  have hval := execPort_value hMGU o (posOf I q)
  rw [hπ, hfr] at hval
  refine ⟨(execVariant hMGU o).permutation.backward ∘ π.forward, ?_⟩
  rw [← Term.rename_comp, ← hval, Term.rename_backward_forward]

end Positions

variable (hMGU)

/-- The occurrence of `Ex_B(Φ)` of `C`'s class: the star `[+a(y₁), +a(y₂)]`. -/
noncomputable def occC : (ExB hMGU).Occurrence := occOf hMGU cycleClass

/-- The occurrence of `[−a(z), d(z)]` (`i = 1`) or `[−a(z), e(z)]` (`i = 2`). -/
noncomputable def occP (i : Nat) (hi : i = 1 ∨ i = 2) : (ExB hMGU).Occurrence :=
  occOf hMGU (singleClass i hi)

/-- `C`'s free port at vertex `v`, its `+a(y)`. -/
def cyclePort (v : Fin 2) : {q // FreePort cycleOver q} :=
  ⟨(⟨v, 2⟩ : RayPort cycleOver.diagram.presentation.graph), (cycle_free _).mpr rfl⟩

/-- The free port of the one-vertex diagram at position `k`. -/
def singlePort (i : Nat) (hi : i = 1 ∨ i = 2) (k : Nat) (hk : k < 2) :
    {q // FreePort (singleOver i hi) q} :=
  ⟨(⟨⟨0, Nat.zero_lt_one⟩, k⟩ : RayPort (singleOver i hi).diagram.presentation.graph),
    (single_free i hi _).mpr hk⟩

/-- The positions of the star at `C`'s occurrence: `C`'s free port at vertex `v`. -/
noncomputable def posC (v : Fin 2) : Fin ((ExB hMGU).starAt (occC hMGU)).1 :=
  posOf (alignedIso hMGU cycleClass cycleOver rfl) (cyclePort v)

/-- The position of `−a(z)` in the star at `[−a(z), d(z)]`'s or `[−a(z), e(z)]`'s
occurrence. -/
noncomputable def posA (i : Nat) (hi : i = 1 ∨ i = 2) :
    Fin ((ExB hMGU).starAt (occP hMGU i hi)).1 :=
  posOf (alignedIso hMGU (singleClass i hi) (singleOver i hi) rfl)
    (singlePort i hi 0 Nat.zero_lt_two)

/-- The position of `d(z)` or `e(z)` there. -/
noncomputable def posPlain (i : Nat) (hi : i = 1 ∨ i = 2) :
    Fin ((ExB hMGU).starAt (occP hMGU i hi)).1 :=
  posOf (alignedIso hMGU (singleClass i hi) (singleOver i hi) rfl)
    (singlePort i hi 1 Nat.one_lt_two)

/-- **The star at `C`'s occurrence has two positions**, `C`'s two free ports. -/
theorem posC_cases (k : Fin ((ExB hMGU).starAt (occC hMGU)).1) :
    k = posC hMGU 0 ∨ k = posC hMGU 1 := by
  obtain ⟨⟨⟨v, j⟩, hq⟩, rfl⟩ := posOf_surjective (alignedIso hMGU cycleClass cycleOver rfl) k
  have hj : j = 2 := (cycle_free _).mp hq
  subst hj
  rcases fin_two_cases v with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Its two positions are different. -/
theorem posC_ne : posC hMGU 0 ≠ posC hMGU 1 := by
  intro h
  have h' := congrArg (fun q => q.val.vertex.val) (posOf_injective _ h)
  exact absurd h' (by decide)

/-- **Each ray of the star at `C`'s occurrence is `+a(m)` for a variable `m`**, under
separation (H1). -/
theorem occC_ray (hsep : Φ.Separated SA SB) (k : Fin ((ExB hMGU).starAt (occC hMGU)).1) :
    ∃ m, ((ExB hMGU).starAt (occC hMGU)).2 k = colA true (.var m) := by
  obtain ⟨q, rfl⟩ := posOf_surjective (alignedIso hMGU cycleClass cycleOver rfl) k
  have hj : q.val.position = 2 := (cycle_free _).mp q.property
  have hb : baseRay (lab cycleOver q.val.vertex) q.val.position = colA true (.var 1) := by
    rw [hj]
    rfl
  obtain ⟨f, hf⟩ := posOf_ray_selected _ hsep q (by rw [hb]; exact Or.inl rfl)
  rw [hb] at hf
  exact ⟨f 1, hf⟩

/-- **The star at `[−a(z), d(z)]`'s or `[−a(z), e(z)]`'s occurrence has two
positions.** -/
theorem posP_cases (i : Nat) (hi : i = 1 ∨ i = 2) (k : Fin ((ExB hMGU).starAt (occP hMGU i hi)).1) :
    k = posA hMGU i hi ∨ k = posPlain hMGU i hi := by
  obtain ⟨⟨⟨v, j⟩, hq⟩, rfl⟩ :=
    posOf_surjective (alignedIso hMGU (singleClass i hi) (singleOver i hi) rfl) k
  have hj : j < 2 := (single_free i hi _).mp hq
  have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp v.isLt)
  subst hv
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Its two positions are different. -/
theorem posA_ne (i : Nat) (hi : i = 1 ∨ i = 2) : posA hMGU i hi ≠ posPlain hMGU i hi := by
  intro h
  exact Nat.zero_ne_one (congrArg (fun q => q.val.position) (posOf_injective _ h))

/-- **The ray at the position of `−a(z)` is `−a(m)`**, under separation (H1). -/
theorem posA_ray (hsep : Φ.Separated SA SB) (i : Nat) (hi : i = 1 ∨ i = 2) :
    ∃ m, ((ExB hMGU).starAt (occP hMGU i hi)).2 (posA hMGU i hi) = colA false (.var m) := by
  have hb : baseRay i 0 = colA false (.var 0) := by rcases hi with rfl | rfl <;> rfl
  obtain ⟨f, hf⟩ := posOf_ray_selected (alignedIso hMGU (singleClass i hi) (singleOver i hi) rfl)
    hsep (singlePort i hi 0 Nat.zero_lt_two) (by
      change HasSelectedColour SA (baseRay i 0)
      rw [hb]
      exact Or.inl rfl)
  change _ = Term.rename f (baseRay i 0) at hf
  rw [hb] at hf
  exact ⟨f 0, hf⟩

/-- **The ray at the position of `d(z)` or `e(z)` is uncoloured, with that head.** -/
theorem posPlain_ray (i : Nat) (hi : i = 1 ∨ i = 2) :
    PlainTerm (((ExB hMGU).starAt (occP hMGU i hi)).2 (posPlain hMGU i hi)) ∧
      headOf (((ExB hMGU).starAt (occP hMGU i hi)).2 (posPlain hMGU i hi)) = kindHead i 1 := by
  obtain ⟨f, μ, hμ, hf⟩ := posOf_ray (alignedIso hMGU (singleClass i hi) (singleOver i hi) rfl)
    (singlePort i hi 1 Nat.one_lt_two)
  have hf' : ((ExB hMGU).starAt (occP hMGU i hi)).2 (posPlain hMGU i hi) =
      Term.rename f (Term.subst μ (baseRay i 1)) := hf
  rw [hf', headOf_rename]
  have hp : PlainTerm (baseRay i 1) := by
    rcases hi with rfl | rfl
    · exact .app 2 _ fun _ => .var 0
    · exact .app 3 _ fun _ => .var 0
  refine ⟨(hp.subst_closed μ hμ).rename f, ?_⟩
  obtain ⟨h, args, he⟩ := baseRay_app i 1
  unfold kindHead
  rw [he]
  rfl

end Execution

/-! ## Two diagrams over `Ex_B(Φ)` -/

section Delta

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- Rays at equal indices and positions are equal. -/
private theorem IndexedRay.value_eq_of_index {R : RawConstellation σ} {i j : Nat} (h : i = j)
    (r : IndexedRay R i) (s : IndexedRay R j) (hpos : r.index.val = s.index.val) :
    r.value = s.value := by
  subst h
  exact IndexedRay.value_eq_of_position r s hpos

/-- A ray of the star at an occurrence of `Ex_B(Φ)`. -/
noncomputable def eRay (o : (ExB hMGU).Occurrence) (k : Fin ((ExB hMGU).starAt o).1) :
    IndexedRay (ExB hMGU) o.val where
  count := ((ExB hMGU).starAt o).1
  star := ((ExB hMGU).starAt o).2
  found := (Option.some_get o.property).symm
  index := k

/-- A ray of `Ex_B(Φ)` at an occurrence is the star's ray at its position. -/
private theorem ray_at (o : (ExB hMGU).Occurrence) (r : IndexedRay (ExB hMGU) o.val) :
    ∃ k : Fin ((ExB hMGU).starAt o).1,
      k.val = r.index.val ∧ r.value = ((ExB hMGU).starAt o).2 k := by
  have hc : r.count = ((ExB hMGU).starAt o).1 :=
    congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (Option.some_get o.property).symm))
  exact ⟨⟨r.index.val, hc ▸ r.index.isLt⟩, rfl,
    IndexedRay.value_eq_of_position r (eRay hMGU o ⟨r.index.val, hc ▸ r.index.isLt⟩) rfl⟩

/-- The graph of `Δ`: vertex 0 linked by edge 0 to vertex 1 and by edge 1 to
vertex 2. -/
def deltaGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun _ => 0
  target := fun e => if e.val = 0 then 1 else 2

private theorem deltaGraph_connected : deltaGraph.Connected := by
  have toZero : ∀ v : Fin 3, FiniteMultigraph.Walk deltaGraph v (0 : Fin 3) := by
    intro v
    rcases fin_three_cases v with rfl | rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
  exact ⟨by decide, fun u v => (toZero u).trans (toZero v).symm⟩

/-- The link from position `k` of the star `[+a(y₁), +a(y₂)]` at `C`'s occurrence
to the `−a(z)` of the star at `[−a(z), d(z)]`'s (`i = 1`) or `[−a(z), e(z)]`'s
(`i = 2`) occurrence. -/
noncomputable def deltaLink (i : Nat) (hi : i = 1 ∨ i = 2)
    (k : Fin ((ExB hMGU).starAt (occC hMGU)).1) : DependencyEdge (ExB hMGU) SAB where
  source := (occC hMGU).val
  target := (occP hMGU i hi).val
  left := eRay hMGU (occC hMGU) k
  right := eRay hMGU (occP hMGU i hi) (posA hMGU i hi)
  dual := by
    obtain ⟨m, hm⟩ := occC_ray hMGU separated k
    obtain ⟨m', hm'⟩ := posA_ray hMGU separated i hi
    change Dual SAB (((ExB hMGU).starAt (occC hMGU)).2 k)
      (((ExB hMGU).starAt (occP hMGU i hi)).2 (posA hMGU i hi))
    rw [hm, hm']
    exact dual_a (fun _ => Or.inl rfl) m m'

/-- `Δ` on the positions `kD` and `kE` of the star at `C`'s occurrence: vertex 0 on
that star, linked from `kD` to vertex 1 on `[−a(z), d(z)]`'s and from `kE` to
vertex 2 on `[−a(z), e(z)]`'s. -/
noncomputable def deltaMap (kD kE : Fin ((ExB hMGU).starAt (occC hMGU)).1) :
    GraphHomomorphism (ExB hMGU) SAB deltaGraph where
  vertex := fun v => if v.val = 0 then (occC hMGU).val
    else if v.val = 1 then (occP hMGU 1 (Or.inl rfl)).val else (occP hMGU 2 (Or.inr rfl)).val
  vertexDefined := by
    intro v
    rcases fin_three_cases v with rfl | rfl | rfl
    · exact (occC hMGU).property
    · exact (occP hMGU 1 _).property
    · exact (occP hMGU 2 _).property
  edge := fun e => if e.val = 0 then deltaLink hMGU 1 (Or.inl rfl) kD
    else deltaLink hMGU 2 (Or.inr rfl) kE
  preservesSource := by
    intro e
    rcases fin_two_cases e with rfl | rfl <;> rfl
  preservesTarget := by
    intro e
    rcases fin_two_cases e with rfl | rfl <;> rfl

/-- **`Δ`**, a diagram over `Ex_B(Φ)` for `A ∪ B`. -/
noncomputable def delta (kD kE : Fin ((ExB hMGU).starAt (occC hMGU)).1) :
    PresentedDiagram (ExB hMGU) SAB where
  presentation := ⟨deltaGraph, deltaMap hMGU kD kE⟩
  connected := deltaGraph_connected
  rayLinksSimple := by
    refine ⟨fun e h => ?_, fun e f hef h => ?_⟩
    · have hv := congrArg RayPort.vertex h
      rcases fin_two_cases e with rfl | rfl
      · have hv' : (0 : Fin 3) = 1 := hv
        exact absurd hv' (by decide)
      · have hv' : (0 : Fin 3) = 2 := hv
        exact absurd hv' (by decide)
    · rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases f with rfl | rfl
      · exact hef rfl
      · rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · have hv : (1 : Fin 3) = 2 := congrArg RayPort.vertex h
          exact absurd hv (by decide)
        · have hv : (0 : Fin 3) = 2 := congrArg RayPort.vertex h
          exact absurd hv (by decide)
      · rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · have hv : (2 : Fin 3) = 1 := congrArg RayPort.vertex h
          exact absurd hv (by decide)
        · have hv : (0 : Fin 3) = 1 := congrArg RayPort.vertex h
          exact absurd hv (by decide)
      · exact hef rfl

variable {hMGU} {kD kE : Fin ((ExB hMGU).starAt (occC hMGU)).1}

/-- `Δ` is ray-injective when its two links leave from different positions. -/
theorem delta_rayInjective (hk : kD ≠ kE) :
    DiagramRayInjective (presentedDiagramOver (delta hMGU kD kE)) := by
  intro p e f he hf
  rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases f with rfl | rfl
  · rfl
  · exfalso
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hk (Fin.ext (congrArg RayPort.position (he.trans hf.symm)))
    · have hv : (0 : Fin 3) = 2 := congrArg RayPort.vertex (he.trans hf.symm)
      exact absurd hv (by decide)
    · have hv : (1 : Fin 3) = 0 := congrArg RayPort.vertex (he.trans hf.symm)
      exact absurd hv (by decide)
    · have hv : (1 : Fin 3) = 2 := congrArg RayPort.vertex (he.trans hf.symm)
      exact absurd hv (by decide)
  · exfalso
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hk (Fin.ext (congrArg RayPort.position (hf.trans he.symm)))
    · have hv : (0 : Fin 3) = 1 := congrArg RayPort.vertex (he.trans hf.symm)
      exact absurd hv (by decide)
    · have hv : (2 : Fin 3) = 0 := congrArg RayPort.vertex (he.trans hf.symm)
      exact absurd hv (by decide)
    · have hv : (2 : Fin 3) = 1 := congrArg RayPort.vertex (he.trans hf.symm)
      exact absurd hv (by decide)
  · rfl

/-- `Δ` is correct: its two equations equate variables. -/
theorem delta_correct : (presentedDiagramOver (delta hMGU kD kE)).correct2022 := by
  obtain ⟨m₁, h₁⟩ := occC_ray hMGU separated kD
  obtain ⟨m₂, h₂⟩ := occC_ray hMGU separated kE
  obtain ⟨n₁, h₁'⟩ := posA_ray hMGU separated 1 (Or.inl rfl)
  obtain ⟨n₂, h₂'⟩ := posA_ray hMGU separated 2 (Or.inr rfl)
  refine ⟨fun _ _ => .var ⟨0, (presentedDiagramOver (delta hMGU kD kE)).diagram.connected.1⟩ 0,
    fun e => ?_⟩
  rcases fin_two_cases e with rfl | rfl
  · change ScopedTerm.subst _ (ScopedTerm.fromTerm _
        (Term.underlying (((ExB hMGU).starAt (occC hMGU)).2 kD))) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm _
        (Term.underlying (((ExB hMGU).starAt (occP hMGU 1 (Or.inl rfl))).2
          (posA hMGU 1 (Or.inl rfl)))))
    rw [h₁, h₁']
    rfl
  · change ScopedTerm.subst _ (ScopedTerm.fromTerm _
        (Term.underlying (((ExB hMGU).starAt (occC hMGU)).2 kE))) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm _
        (Term.underlying (((ExB hMGU).starAt (occP hMGU 2 (Or.inr rfl))).2
          (posA hMGU 2 (Or.inr rfl)))))
    rw [h₂, h₂']
    rfl

/-- The ray at a linkable port has a selected colour. -/
private theorem linkable_ray {Ψ : Constellation σ} {S : Bool → Nat → Prop} {δ : DiagramOver Ψ S}
    {p : RayPort δ.diagram.presentation.graph} (h : δ.Linkable p) :
    ∃ r : IndexedRay δ.raw (δ.diagram.presentation.map.vertex p.vertex),
      r.index.val = p.position ∧ HasSelectedColour S r.value := by
  obtain ⟨out, d, hd, hk⟩ := h
  cases out with
  | true => exact ⟨⟨d.left.count, d.left.star, hd ▸ d.left.found, d.left.index⟩, hk, d.dual.1⟩
  | false =>
      exact ⟨⟨d.right.count, d.right.star, hd ▸ d.right.found, d.right.index⟩, hk, d.dual.2.1⟩

/-- **The ports of `Δ` with a ray**: used by a link, or the `d(z)` at vertex 1, or
the `e(z)` at vertex 2. -/
private theorem delta_port (hcover : ∀ k, k = kD ∨ k = kE)
    {p : RayPort (presentedDiagramOver (delta hMGU kD kE)).diagram.presentation.graph}
    (r : IndexedRay (ExB hMGU) ((delta hMGU kD kE).presentation.map.vertex p.vertex))
    (hr : r.index.val = p.position) :
    PortIncident (presentedDiagramOver (delta hMGU kD kE)) p ∨
      (p.vertex.val = 1 ∧ p.position = (posPlain hMGU 1 (Or.inl rfl)).val) ∨
      (p.vertex.val = 2 ∧ p.position = (posPlain hMGU 2 (Or.inr rfl)).val) := by
  obtain ⟨v, k⟩ := p
  change r.index.val = k at hr
  rcases fin_three_cases v with rfl | rfl | rfl
  · obtain ⟨kk, hkk, -⟩ := ray_at hMGU (occC hMGU) r
    rcases hcover kk with h | h
    · refine Or.inl ⟨(0 : Fin 2), Or.inl ?_⟩
      change (⟨(0 : Fin 3), kD.val⟩ : RayPort deltaGraph) = ⟨(0 : Fin 3), k⟩
      rw [← h, hkk, hr]
    · refine Or.inl ⟨(1 : Fin 2), Or.inl ?_⟩
      change (⟨(0 : Fin 3), kE.val⟩ : RayPort deltaGraph) = ⟨(0 : Fin 3), k⟩
      rw [← h, hkk, hr]
  · obtain ⟨kk, hkk, -⟩ := ray_at hMGU (occP hMGU 1 (Or.inl rfl)) r
    rcases posP_cases hMGU 1 (Or.inl rfl) kk with h | h
    · refine Or.inl ⟨(0 : Fin 2), Or.inr ?_⟩
      change (⟨(1 : Fin 3), (posA hMGU 1 (Or.inl rfl)).val⟩ : RayPort deltaGraph) = ⟨(1 : Fin 3), k⟩
      rw [← h, hkk, hr]
    · exact Or.inr (Or.inl ⟨rfl, (hr.symm.trans hkk.symm).trans (congrArg Fin.val h)⟩)
  · obtain ⟨kk, hkk, -⟩ := ray_at hMGU (occP hMGU 2 (Or.inr rfl)) r
    rcases posP_cases hMGU 2 (Or.inr rfl) kk with h | h
    · refine Or.inl ⟨(1 : Fin 2), Or.inr ?_⟩
      change (⟨(2 : Fin 3), (posA hMGU 2 (Or.inr rfl)).val⟩ : RayPort deltaGraph) = ⟨(2 : Fin 3), k⟩
      rw [← h, hkk, hr]
    · exact Or.inr (Or.inr ⟨rfl, (hr.symm.trans hkk.symm).trans (congrArg Fin.val h)⟩)

/-- **`Δ` is saturated** when its links leave from both positions of `C`'s star: its
free rays `d(z)` and `e(z)` are uncoloured. -/
theorem delta_saturated (hk : kD ≠ kE) (hcover : ∀ k, k = kD ∨ k = kE) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (delta hMGU kD kE)),
      delta_rayInjective hk⟩ : RayInjectiveDiagram (quotientOfRaw (ExB hMGU)) SAB) := by
  refine rayInjectiveSaturated_of_not_linkable _ _ fun p hinc hlink => ?_
  obtain ⟨r, hr, hsel⟩ := linkable_ray hlink
  rcases delta_port hcover r hr with h | ⟨hv, hpos⟩ | ⟨hv, hpos⟩
  · exact hinc h
  · have hl : (delta hMGU kD kE).presentation.map.vertex p.vertex =
        (occP hMGU 1 (Or.inl rfl)).val := by
      rw [show p.vertex = (1 : Fin 3) from Fin.ext hv]
      rfl
    have hval := IndexedRay.value_eq_of_index hl r (eRay hMGU _ (posPlain hMGU 1 (Or.inl rfl)))
      (hr.trans hpos)
    exact PlainTerm.not_hasSelectedColour (posPlain_ray hMGU 1 (Or.inl rfl)).1
      (Eq.mp (congrArg (HasSelectedColour SAB) hval) hsel)
  · have hl : (delta hMGU kD kE).presentation.map.vertex p.vertex =
        (occP hMGU 2 (Or.inr rfl)).val := by
      rw [show p.vertex = (2 : Fin 3) from Fin.ext hv]
      rfl
    have hval := IndexedRay.value_eq_of_index hl r (eRay hMGU _ (posPlain hMGU 2 (Or.inr rfl)))
      (hr.trans hpos)
    exact PlainTerm.not_hasSelectedColour (posPlain_ray hMGU 2 (Or.inr rfl)).1
      (Eq.mp (congrArg (HasSelectedColour SAB) hval) hsel)

/-- The free ports of `Δ` are its `d(z)` and its `e(z)`. -/
theorem delta_free (hcover : ∀ k, k = kD ∨ k = kE)
    {p : RayPort (presentedDiagramOver (delta hMGU kD kE)).diagram.presentation.graph}
    (hp : FreePort (presentedDiagramOver (delta hMGU kD kE)) p) :
    (p.vertex.val = 1 ∧ p.position = (posPlain hMGU 1 (Or.inl rfl)).val) ∨
      (p.vertex.val = 2 ∧ p.position = (posPlain hMGU 2 (Or.inr rfl)).val) := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver (delta hMGU kD kE)).rawRayAtAvailablePort p hp.1
  rcases delta_port hcover r hr with h | h | h
  · exact absurd h hp.2
  · exact Or.inl h
  · exact Or.inr h

private theorem delta_plain_free_d :
    FreePort (presentedDiagramOver (delta hMGU kD kE))
      ⟨(1 : Fin 3), (posPlain hMGU 1 (Or.inl rfl)).val⟩ := by
  refine ⟨portAvailable_of_ray _ _ (eRay hMGU _ (posPlain hMGU 1 (Or.inl rfl))) rfl, ?_⟩
  rintro ⟨e, he | he⟩ <;> rcases fin_two_cases e with rfl | rfl
  · have hv : (0 : Fin 3) = 1 := congrArg RayPort.vertex he
    exact absurd hv (by decide)
  · have hv : (0 : Fin 3) = 1 := congrArg RayPort.vertex he
    exact absurd hv (by decide)
  · exact posA_ne hMGU 1 (Or.inl rfl) (Fin.ext (congrArg RayPort.position he))
  · have hv : (2 : Fin 3) = 1 := congrArg RayPort.vertex he
    exact absurd hv (by decide)

private theorem delta_plain_free_e :
    FreePort (presentedDiagramOver (delta hMGU kD kE))
      ⟨(2 : Fin 3), (posPlain hMGU 2 (Or.inr rfl)).val⟩ := by
  refine ⟨portAvailable_of_ray _ _ (eRay hMGU _ (posPlain hMGU 2 (Or.inr rfl))) rfl, ?_⟩
  rintro ⟨e, he | he⟩ <;> rcases fin_two_cases e with rfl | rfl
  · have hv : (0 : Fin 3) = 2 := congrArg RayPort.vertex he
    exact absurd hv (by decide)
  · have hv : (0 : Fin 3) = 2 := congrArg RayPort.vertex he
    exact absurd hv (by decide)
  · have hv : (1 : Fin 3) = 2 := congrArg RayPort.vertex he
    exact absurd hv (by decide)
  · exact posA_ne hMGU 2 (Or.inr rfl) (Fin.ext (congrArg RayPort.position he))

/-- **`Δ`'s class** over `Ex_B(Φ)` for `A ∪ B`. -/
noncomputable def deltaClass (hk : kD ≠ kE) (hcover : ∀ k, k = kD ∨ k = kE) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ExB hMGU)) SAB :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (delta hMGU kD kE)), delta_rayInjective hk⟩,
    delta_saturated hk hcover, delta_correct⟩

private theorem headOf_subst {μ : Nat → Term σ} {t : Term σ} {h : Head σ} (ht : headOf t = some h) :
    headOf (Term.subst μ t) = some h := by
  cases t with
  | var x => cases ht
  | app h' args => exact ht

private theorem rayPort_ext {g : FiniteMultigraph} {p q : RayPort g} (hv : p.vertex = q.vertex)
    (hp : p.position = q.position) : p = q := by
  obtain ⟨v, k⟩ := p
  obtain ⟨w, l⟩ := q
  change v = w at hv
  change k = l at hp
  subst hv
  subst hp
  rfl

/-- **The output of `Δ` has one `d`-ray and one `e`-ray**, for every principal
solution. -/
theorem delta_heads (hk : kD ≠ kE) (hcover : ∀ k, k = kD ∨ k = kE)
    (u : (presentedDiagramOver (delta hMGU kD kE)).PrincipalProblemSolution) :
    OneDOneE fun p => headOf
      (((⟨presentedDiagramOver (delta hMGU kD kE), rfl, u⟩ :
        (deltaClass hk hcover).Presentation).output p).toSource (ScopeCode.forFin _)) := by
  let P : (deltaClass hk hcover).Presentation := ⟨presentedDiagramOver (delta hMGU kD kE), rfl, u⟩
  have head_at : ∀ (p : {p // FreePort P.diagram p}) (i : Nat) (hi : i = 1 ∨ i = 2),
      (delta hMGU kD kE).presentation.map.vertex p.val.vertex = (occP hMGU i hi).val →
      p.val.position = (posPlain hMGU i hi).val →
      headOf ((P.output p).toSource (ScopeCode.forFin _)) = kindHead i 1 := by
    intro p i hi hl hpos
    have hval := IndexedRay.value_eq_of_index hl (P.diagram.freeRay p)
      (eRay hMGU _ (posPlain hMGU i hi)) ((P.diagram.freeRay_index p).trans hpos)
    have hk' : kindHead i 1 = some (if i = 1 then headD else headE) := by
      rcases hi with rfl | rfl <;> rfl
    have hh : headOf (P.diagram.freeRay p).value = some (if i = 1 then headD else headE) :=
      (congrArg headOf hval).trans ((posPlain_ray hMGU i hi).2.trans hk')
    rw [P.output_toSource_freeRay p, headOf_subst hh, hk']
  have hcases : ∀ p : {p // FreePort P.diagram p},
      (p.val.vertex.val = 1 ∧
        headOf ((P.output p).toSource (ScopeCode.forFin _)) = some headD) ∨
      (p.val.vertex.val = 2 ∧
        headOf ((P.output p).toSource (ScopeCode.forFin _)) = some headE) := by
    intro p
    rcases delta_free hcover p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩
    · exact Or.inl ⟨hv, head_at p 1 (Or.inl rfl)
        (by rw [show p.val.vertex = (1 : Fin 3) from Fin.ext hv]; rfl) hpos⟩
    · exact Or.inr ⟨hv, head_at p 2 (Or.inr rfl)
        (by rw [show p.val.vertex = (2 : Fin 3) from Fin.ext hv]; rfl) hpos⟩
  refine ⟨fun p => ?_, ⟨⟨_, delta_plain_free_d⟩, head_at _ 1 (Or.inl rfl) rfl rfl⟩,
    ⟨⟨_, delta_plain_free_e⟩, head_at _ 2 (Or.inr rfl) rfl rfl⟩, fun p q hpq => ?_⟩
  · rcases hcases p with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · have hDE : (some headD : Option (Head σ)) ≠ some headE := by
      intro h
      injection h with h
      injection h with h
      exact absurd h (by decide)
    apply Subtype.ext
    rcases delta_free hcover p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩ <;>
      rcases delta_free hcover q.property with ⟨hv', hpos'⟩ | ⟨hv', hpos'⟩
    · exact rayPort_ext (Fin.ext (hv.trans hv'.symm)) (hpos.trans hpos'.symm)
    · rcases hcases p with ⟨-, h⟩ | ⟨h1, -⟩
      · rcases hcases q with ⟨h2, -⟩ | ⟨-, h'⟩
        · exact absurd (hv'.symm.trans h2) (by decide)
        · exact absurd (h.symm.trans (hpq.trans h')) hDE
      · exact absurd (hv.symm.trans h1) (by decide)
    · rcases hcases p with ⟨h1, -⟩ | ⟨-, h⟩
      · exact absurd (hv.symm.trans h1) (by decide)
      · rcases hcases q with ⟨-, h'⟩ | ⟨h2, -⟩
        · exact absurd (h'.symm.trans (hpq.symm.trans h)) hDE
        · exact absurd (hv'.symm.trans h2) (by decide)
    · exact rayPort_ext (Fin.ext (hv.trans hv'.symm)) (hpos.trans hpos'.symm)

end Delta

/-! ## Two occurrences against one -/

section Conclusion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

private theorem cycle_ne_single (i : Nat) (hi : i = 1 ∨ i = 2) : cycleClass ≠ singleClass i hi := by
  intro h
  have h' : sourceDiagramOf cycleOver = sourceDiagramOf (singleOver i hi) :=
    congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB => d.val.val) h
  obtain ⟨I⟩ := Quotient.exact h'
  have h01 : I.vertex.forward (0 : Fin 2) = I.vertex.forward (1 : Fin 2) :=
    Fin.ext ((Nat.lt_one_iff.mp (I.vertex.forward (0 : Fin 2)).isLt).trans
      (Nat.lt_one_iff.mp (I.vertex.forward (1 : Fin 2)).isLt).symm)
  exact Nat.zero_ne_one (congrArg Fin.val (I.vertex.forward_injective h01))

private theorem single_ne : singleClass 1 (Or.inl rfl) ≠ singleClass 2 (Or.inr rfl) := by
  intro h
  have h' : sourceDiagramOf (singleOver 1 (Or.inl rfl)) =
      sourceDiagramOf (singleOver 2 (Or.inr rfl)) :=
    congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB => d.val.val) h
  obtain ⟨I⟩ := Quotient.exact h'
  have h12 : (1 : Nat) = 2 := I.starLabel ⟨0, Nat.zero_lt_one⟩
  exact absurd h12 (by decide)

private theorem occ_val_ne {c c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB}
    (h : c ≠ c') : (occOf hMGU c).val ≠ (occOf hMGU c').val :=
  fun hv => h ((rayInjectiveExecutionRaw_occurrences hMGU).backward_injective (Subtype.ext hv))

/-- **`Δ₁` and `Δ₂` are not isomorphic**: an isomorphism keeps the occurrences at
the vertices and the positions at the ends of the links, and `Δ₁` links position
`posC 0` to `[−a(z), d(z)]`, where `Δ₂` links `posC 1`. -/
theorem delta_not_iso :
    ¬ Nonempty (DiagramOverIsomorphism
      (presentedDiagramOver (delta hMGU (posC hMGU 0) (posC hMGU 1)))
      (presentedDiagramOver (delta hMGU (posC hMGU 1) (posC hMGU 0)))) := by
  rintro ⟨I⟩
  have hC1 := occ_val_ne hMGU (cycle_ne_single 1 (Or.inl rfl))
  have hC2 := occ_val_ne hMGU (cycle_ne_single 2 (Or.inr rfl))
  have h12 := occ_val_ne hMGU single_ne
  have hv0 : I.vertex.forward (0 : Fin 3) = (0 : Fin 3) := by
    have hl := I.starLabel (0 : Fin 3)
    rcases fin_three_cases (I.vertex.forward (0 : Fin 3)) with h | h | h
    · exact h
    · rw [h] at hl
      exact absurd hl hC1
    · rw [h] at hl
      exact absurd hl hC2
  have hv1 : I.vertex.forward (1 : Fin 3) = (1 : Fin 3) := by
    have hl := I.starLabel (1 : Fin 3)
    rcases fin_three_cases (I.vertex.forward (1 : Fin 3)) with h | h | h
    · rw [h] at hl
      exact absurd hl.symm hC1
    · exact h
    · rw [h] at hl
      exact absurd hl h12
  have hl := I.rayLink (0 : Fin 2)
  rcases fin_two_cases (I.edge.forward (0 : Fin 2)) with he | he <;> rw [he] at hl
  · rcases hl with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact posC_ne hMGU (Fin.ext (congrArg RayPort.position h1))
    · have h' : I.vertex.forward (0 : Fin 3) = (1 : Fin 3) := congrArg RayPort.vertex h1
      rw [hv0] at h'
      exact absurd (congrArg Fin.val h') (by decide : (0 : Nat) ≠ 1)
  · rcases hl with ⟨-, h2⟩ | ⟨h1, -⟩
    · have h' : I.vertex.forward (1 : Fin 3) = (2 : Fin 3) := congrArg RayPort.vertex h2
      rw [hv1] at h'
      exact absurd (congrArg Fin.val h') (by decide : (1 : Nat) ≠ 2)
    · have h' : I.vertex.forward (0 : Fin 3) = (2 : Fin 3) := congrArg RayPort.vertex h1
      rw [hv0] at h'
      exact absurd (congrArg Fin.val h') (by decide : (0 : Nat) ≠ 2)

/-- **`Δ₁`'s class**: `C`'s free port at vertex 0 linked to `[−a(z), d(z)]`, and at
vertex 1 to `[−a(z), e(z)]`. -/
noncomputable def deltaOne : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ExB hMGU)) SAB :=
  deltaClass (posC_ne hMGU) (posC_cases hMGU)

/-- **`Δ₂`'s class**: the other way round. -/
noncomputable def deltaTwo : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ExB hMGU)) SAB :=
  deltaClass (posC_ne hMGU).symm fun k => (posC_cases hMGU k).symm

/-- **They are different classes.** -/
theorem deltaOne_ne_deltaTwo : deltaOne hMGU ≠ deltaTwo hMGU := by
  intro h
  have h' : sourceDiagramOf (presentedDiagramOver (delta hMGU (posC hMGU 0) (posC hMGU 1))) =
      sourceDiagramOf (presentedDiagramOver (delta hMGU (posC hMGU 1) (posC hMGU 0))) :=
    congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ExB hMGU)) SAB =>
      d.val.val) h
  exact delta_not_iso hMGU (Quotient.exact h')

/-- The occurrence of a class of `Δ` in `Ex_{A∪B}(Ex_B(Φ))` has one `d`-ray and one
`e`-ray. -/
private theorem deStar_delta {kD kE : Fin ((ExB hMGU).starAt (occC hMGU)).1} (hk : kD ≠ kE)
    (hcover : ∀ k, k = kD ∨ k = kE) :
    DEStar ((rayInjectiveExecutionRaw hMGU (ExB hMGU) SAB).starAt
      ((rayInjectiveExecutionRaw_occurrences hMGU).backward (deltaClass hk hcover))) := by
  obtain ⟨u⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU
    (presentedDiagramOver (delta hMGU kD kE)) delta_correct (hMGU _)
  exact (deStar_starAt_iff hMGU _ ((rayInjectiveExecutionRaw_occurrences hMGU).rightInv _)
    ⟨presentedDiagramOver (delta hMGU kD kE), rfl, u⟩).mpr (delta_heads hk hcover u)

/-- **Two occurrences of `Ex_{A∪B}(Ex_B(Φ))` have one `d`-ray and one `e`-ray**:
those of `Δ₁`'s and `Δ₂`'s classes. -/
theorem two_occurrences :
    ∃ O O' : (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB).Occurrence,
      O ≠ O' ∧
      DEStar ((rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB).starAt O) ∧
      DEStar ((rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB).starAt O') :=
  ⟨_, _, fun h => deltaOne_ne_deltaTwo hMGU
      ((rayInjectiveExecutionRaw_occurrences hMGU).backward_injective h),
    deStar_delta hMGU (posC_ne hMGU) (posC_cases hMGU),
    deStar_delta hMGU (posC_ne hMGU).symm fun k => (posC_cases hMGU k).symm⟩

/-- **ES2022 Lemma 3.17 fails with multiplicities**, for `Φ′ = ∅`, inside the
fragment and under separation (H1) and normalisation for `B` (H2):
`Ex_{A∪B}(Ex_B(Φ))` has two occurrences with one `d`-ray and one `e`-ray
(`two_occurrences`), and `Ex_{A∪B}(Φ)` at most one (`occurrence_eq_of_deStar`), so
they are not equivalent presentations. -/
theorem lemma3_17_fails :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB)
      (rayInjectiveExecutionRaw hMGU Φ SAB) := by
  rintro ⟨e⟩
  obtain ⟨O, O', hne, h, h'⟩ := two_occurrences hMGU
  exact hne (e.occurrence.forward_injective (occurrence_eq_of_deStar hMGU _ _
    (h.of_variant (e.star O).variant) (h'.of_variant (e.star O').variant)))

/-- **So the two constellations differ, even up to presentation.** -/
theorem lemma3_17_fails_constellation :
    ¬ Constellation.PresentationEquivalent
      (rayInjectiveExecutionConstellation hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB)
      (rayInjectiveExecutionConstellation hMGU Φ SAB) :=
  fun h => lemma3_17_fails hMGU ((Constellation.presentationEquivalent_iff rfl rfl).mp h)

/-- **And Thm 3.18's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)` fails, counting classes**:
`Ex_{A∪B}(Ex_B(Φ))` and `Ex_A(Ex_B(Φ))` are equivalent presentations
(`rayInjectiveExecutionRaw_after`), so `Ex_A(Ex_B(Φ))` is not one of `Ex_{A∪B}(Φ)`.
Under these hypotheses, `rayInjectiveExecutionEntries_stages` proves the equation as
sets of entries. -/
theorem theorem3_18_fails :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SA)
      (rayInjectiveExecutionRaw hMGU Φ SAB) :=
  fun ⟨e⟩ => lemma3_17_fails hMGU
    ⟨(rayInjectiveExecutionRaw_after hMGU objective SA_opClosed SB_opClosed).trans e⟩

/-! ## One occurrence, and the expansion is not injective -/

/-- An occurrence whose class has the entry of a class with one `d`-ray and one
`e`-ray in its output has such a star. -/
private theorem deStar_of_entry {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (o : (rayInjectiveExecutionRaw hMGU R S).Occurrence)
    {d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S'} (P' : d'.Presentation)
    (h : OneDOneE fun p => headOf ((P'.output p).toSource (ScopeCode.forFin _)))
    (hentry : rayInjectiveExecution hMGU ((rayInjectiveExecutionRaw_occurrences hMGU).forward o) =
      rayInjectiveExecution hMGU d') :
    DEStar ((rayInjectiveExecutionRaw hMGU R S).starAt o) :=
  ((deStar_outputRawStar_iff _ _ _).mpr h).of_variant (RawStar.Variant.symm (Quotient.exact
    ((rayInjectiveExecutionRaw_starAt hMGU o).trans
      (hentry.trans (rayInjectiveExecution_eq hMGU P')))))

/-- **The expansion of `Δ` is `D`**: `Δ` and its expansion have one entry (#188), so
the census applies to the expansion class. -/
private theorem expandedClass_delta {kD kE : Fin ((ExB hMGU).starAt (occC hMGU)).1} (hk : kD ≠ kE)
    (hcover : ∀ k, k = kD ∨ k = kE) :
    (expandedClass hMGU (delta hMGU kD kE) (delta_rayInjective hk) delta_correct
      (expandedDiagram_saturated hMGU (delta hMGU kD kE) (delta_rayInjective hk) objective
        SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
        (delta_saturated hk hcover))).val.val =
      sourceDiagramOf cycleDEOver := by
  obtain ⟨u⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU
    (presentedDiagramOver (delta hMGU kD kE)) delta_correct (hMGU _)
  have hentry := rayInjectiveExecution_expansion_of_fragment hMGU (delta hMGU kD kE)
    (delta_rayInjective hk) delta_correct (delta_saturated hk hcover) objective SA_opClosed
    SB_opClosed SA_SB_disjoint renamesSelected normalising
  let X := expandedClass hMGU (delta hMGU kD kE) (delta_rayInjective hk) delta_correct
    (expandedDiagram_saturated hMGU (delta hMGU kD kE) (delta_rayInjective hk) objective
      SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising (delta_saturated hk hcover))
  let occ := rayInjectiveExecutionRaw_occurrences hMGU (Φ := Φ) (A := SAB)
  have hX : DEStar ((rayInjectiveExecutionRaw hMGU Φ SAB).starAt (occ.backward X)) :=
    deStar_of_entry hMGU _ (⟨presentedDiagramOver (delta hMGU kD kE), rfl, u⟩ :
      (deltaClass hk hcover).Presentation) (delta_heads hk hcover u)
      ((congrArg (rayInjectiveExecution hMGU) (occ.rightInv X)).trans hentry.symm)
  have h := class_eq_cycleDE (occ.forward (occ.backward X)) _
    ((deStar_starAt_iff hMGU _ rfl ((occ.forward (occ.backward X)).chosenPresentation hMGU)).mp hX)
  rw [occ.rightInv X] at h
  exact h

/-- **`Ex_{A∪B}(Φ)` has exactly one occurrence with one `d`-ray and one `e`-ray**:
the class of `D`, the expansion of `Δ₁` and of `Δ₂`. -/
theorem one_occurrence :
    ∃ o : (rayInjectiveExecutionRaw hMGU Φ SAB).Occurrence,
      DEStar ((rayInjectiveExecutionRaw hMGU Φ SAB).starAt o) ∧
      ∀ o', DEStar ((rayInjectiveExecutionRaw hMGU Φ SAB).starAt o') → o' = o := by
  obtain ⟨u⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU
    (presentedDiagramOver (delta hMGU (posC hMGU 0) (posC hMGU 1))) delta_correct (hMGU _)
  have hentry := rayInjectiveExecution_expansion_of_fragment hMGU
    (delta hMGU (posC hMGU 0) (posC hMGU 1)) (delta_rayInjective (posC_ne hMGU)) delta_correct
    (delta_saturated (posC_ne hMGU) (posC_cases hMGU))
    objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
  let occ := rayInjectiveExecutionRaw_occurrences hMGU (Φ := Φ) (A := SAB)
  have h := deStar_of_entry hMGU (occ.backward _) (⟨presentedDiagramOver (delta hMGU (posC hMGU 0)
      (posC hMGU 1)), rfl, u⟩ : (deltaOne hMGU).Presentation) (delta_heads _ _ u)
    ((congrArg (rayInjectiveExecution hMGU) (occ.rightInv _)).trans hentry.symm)
  exact ⟨_, h, fun o' h' => occurrence_eq_of_deStar hMGU o' _ h' h⟩

/-- **The expansion on classes is not injective** (#189): `Δ₁` and `Δ₂` are different
classes over `Ex_B(Φ)` with one expansion class over `Φ`, the class of `D`. -/
theorem expansionClass_not_injective :
    deltaOne hMGU ≠ deltaTwo hMGU ∧
      expansionClass hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
          (deltaOne hMGU) =
        expansionClass hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
          (deltaTwo hMGU) := by
  refine ⟨deltaOne_ne_deltaTwo hMGU, Subtype.ext (Subtype.ext ?_)⟩
  rw [expansionClass_eq hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
      (deltaOne hMGU) (delta hMGU (posC hMGU 0) (posC hMGU 1)) rfl
      (delta_rayInjective (posC_ne hMGU)),
    expansionClass_eq hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
      (deltaTwo hMGU) (delta hMGU (posC hMGU 1) (posC hMGU 0)) rfl
      (delta_rayInjective (posC_ne hMGU).symm)]
  exact (expandedClass_delta hMGU (posC_ne hMGU) (posC_cases hMGU)).trans
    (expandedClass_delta hMGU (posC_ne hMGU).symm fun k => (posC_cases hMGU k).symm).symm

include hMGU in
/-- **`Φ` is normalising for `A` too**, so it meets H2 for both selections, as #191's
`rayInjectiveExecutionEntries_confluence` asks: the class of `D`, the expansion of
`Δ₁`, is correct and saturated for `A ∪ B` and has a vertex at every star of `Φ`, so
each star lies in its part for `A`
(`RawConstellation.Normalising.of_contractionHypotheses_swap`). -/
theorem normalising_SA : Φ.Normalising SA := by
  let X := expansionClass hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected
    normalising (deltaOne hMGU)
  have hX : X.val.val = sourceDiagramOf cycleDEOver := by
    rw [expansionClass_eq hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected
      normalising (deltaOne hMGU) (delta hMGU (posC hMGU 0) (posC hMGU 1)) rfl
      (delta_rayInjective (posC_ne hMGU))]
    exact expandedClass_delta hMGU (posC_ne hMGU) (posC_cases hMGU)
  obtain ⟨i⟩ : Nonempty (DiagramOverIsomorphism cycleDEOver (presentedDiagramOver X.onRaw)) :=
    Quotient.exact (hX.symm.trans X.onRaw_class.symm)
  refine RawConstellation.Normalising.of_contractionHypotheses_swap
    (X.onRaw_contractionHypotheses objective SA_opClosed SB_opClosed SA_SB_disjoint) fun o => ?_
  have ho : o.val < 3 := by
    have h := o.property
    by_cases hlt : o.val < 3
    · exact hlt
    · simp [Φ, hlt] at h
  obtain ⟨w, hw⟩ : ∃ w : Fin 4, cycleDEMap.vertex w = o.val := by
    rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2) with h | h | h
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨2, by rw [h]; rfl⟩
    · exact ⟨3, by rw [h]; rfl⟩
  exact ⟨i.vertex.forward w, (i.starLabel w).symm.trans hw⟩

/-- **`Δ₁` and `Δ₂` have one entry**: each has its expansion's (#188), and the
expansions are one class. -/
theorem deltaOne_deltaTwo_entry :
    rayInjectiveExecution hMGU (deltaOne hMGU) = rayInjectiveExecution hMGU (deltaTwo hMGU) := by
  have h₁ := rayInjectiveExecution_expansion_of_fragment hMGU
    (delta hMGU (posC hMGU 0) (posC hMGU 1)) (delta_rayInjective (posC_ne hMGU)) delta_correct
    (delta_saturated (posC_ne hMGU) (posC_cases hMGU))
    objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
  have h₂ := rayInjectiveExecution_expansion_of_fragment hMGU
    (delta hMGU (posC hMGU 1) (posC hMGU 0)) (delta_rayInjective (posC_ne hMGU).symm) delta_correct
    (delta_saturated (posC_ne hMGU).symm fun k => (posC_cases hMGU k).symm)
    objective SA_opClosed SB_opClosed SA_SB_disjoint renamesSelected normalising
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact congrArg (rayInjectiveExecution hMGU) (Subtype.ext (Subtype.ext
    ((expandedClass_delta hMGU (posC_ne hMGU) (posC_cases hMGU)).trans
      (expandedClass_delta hMGU (posC_ne hMGU).symm fun k => (posC_cases hMGU k).symm).symm)))

end Conclusion

end TranscendentalSyntax.SourceStellar.MultiplicityCounterexample
