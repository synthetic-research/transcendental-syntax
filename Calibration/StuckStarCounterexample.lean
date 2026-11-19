import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.LocatedBehaviours

/-!
# A stuck star refutes Lemma 5.2 for `⊥^fin` on the ray-injective reconstruction

A calibration for #58 (C3, step 3b-i): the first obstacle of the design for step 3b, checked in
Lean. The signature has four colours with no argument, `b`, `b′`, `c` and `e`, and every colour is
selected, for the execution and for the orthogonality. No ray has a variable. The stars are
`G = [+b, +b′]` and `K = [−c, +c, +c, +e]`, with `P = G + K`, and the test is `R = [−b, −b′, −e]`.

**Which execution.** Everything below is about the library's execution, whose diagrams are
ray-injective (ES2020 Def 18, thesis §49.16), as #194's and #278's counterexamples are. ES2022
Def 2.16 asks less: the ray-linking graph must be simple, so one ray can be linked to two different
rays, as `K`'s `−c` to both of its `+c`. The counting argument of `K_stuck` then fails, and the
executions below have not been computed for that domain, where saturation also changes. So this
refutes Lemmas 5.2 and 5.12 on the ray-injective reconstruction, not as ES2022 prints its diagrams;
whether they fail there is open.

- **`K` is stuck** (`K_stuck`, `class_no_K`). Where only copies of `K` have `c`-rays (`OnlyKHasC`),
  as in `P` and in `P ⊎ R`, no ray-injective saturated diagram has a vertex labelled `K`. The `n`
  copies of `K` in a diagram have `2n` rays `+c` and `n` rays `−c`. Each `+c` can be linked, to
  `K`'s own `−c`, so each is linked, to a `−c`, and by ray-injectivity that injects `2n` ports into
  `n` (`no_double_injection`). An edge may have both its ends at one vertex, and the count does not
  change.
- **`Ex(P)` presents `G`**, multiplicities included (`execution_presentationEquivalent`). `G` and
  `K` have no link across, `G` has no link, and `K` has no class, so `P`'s one correct saturated
  class is the one-vertex diagram on `G` (`P_class_eq`), with the entry `[+b, +b′]`
  (`execution_entries`).
- **`P ⊎ R` has no correct saturated class** (`union_no_class`). A diagram with `K` is excluded. A
  diagram with `R`'s star has `−e`, which can be linked, to `K`'s `+e`, so it is linked, and then
  the diagram has `K`. And a diagram with `G` has `+b`, which can be linked, to `R`'s `−b`, so it is
  linked, and then the diagram has `R`'s star.
- **`Ex(P) ⊎ R` has infinitely many classes and entries** (`not_orthogonalFinClasses_G_R`,
  `not_orthogonalFin_G_R`). No `+e` is left, so in `G ⊎ R` the 2-cycle through `b` and `b′`
  (`cycleDiagram`) is ray-injective, correct and saturated, with `−e` free. Its covers are pairwise
  different classes, and the cover with `k + 1` levels has `k + 1` copies of `−e`
  (`not_orthogonalFin_of_onCycle`). `Ex(P)` presents `G`, so this carries over to `Ex(P) ⊎ R`
  (`not_orthogonalFin_executed`, `not_orthogonalFinClasses_executed`).
- **The printed premise holds.** No ray of `P` or `R` has a variable (`no_variable`), so Def 3.15's
  `P ⋒ R` is empty under every reading, as each asks for `X ∈ vars(r′)`. Def 3.15 is not formalised:
  that last step is a reading of it, not a theorem.
- **So Lemma 5.2, on the ray-injective reconstruction, fails for `⊥^fin` on sets of entries**
  (`lemma5_2_fails`, `not_seesExecution`): `P ⊥^fin R` holds, and `Ex(P) ⊥^fin R` does not. The
  earlier counterexamples there are for `⊥^1` on sets of entries (#194), and for `⊥^fin` and `⊥^1`
  counting classes (#278).
- **The same counting classes** (`lemma5_2_fails_classes`, `not_seesExecution_classes`), in the
  direction opposite to #278's, where `Φ ⊥^fin Φ′` fails and `Ex(Φ) ⊥^fin Φ′` holds.
- **Lemma 5.12, on the reconstruction, fails for `⊥^fin` on sets of entries** (`lemma5_12_fails`), and counting
  classes (`lemma5_12_fails_classes`): the behaviour `{R}^⊥` contains `P` and not `Ex(P)`.

A star that cannot saturate absorbs a divergence: `K` leaves `P ⊎ R` with no class, and executing
`P` first drops `K`, which sets the cycle free.

**The pair lies in #290's universe, and only H2 fails.**
- `P` and `R` normalise, on sets of entries and counting classes (`normalisingEntries_P_R`,
  `normalisingClasses_P_R`), that is, they have finitely many entries and classes. With a location
  for each colour (`Λ`), every constellation over this signature is located (`locatedAt`). So for
  the universe `𝒰_L` of all the locations, `P`, `R` and `Ex(P)` are members, and `O_L` relates `P`
  and `R` but not `Ex(P)` and `R` (`located_universe`, `located_universe_classes`).
- **H2 fails**: `K` lies in no class, so `¬ P.Normalising S` (`not_normalising`).
- **The links split** (`links_split`): `c` links only inside `P`, and `b`, `b′` and `e` only from
  `P` to `R`. So no ray of `P` can be linked both inside `P` and to `R`.
- **H1′ holds**, as `P` is located (`renamesSelected`, by `Locations.LocatedAt.renamesSelected`).
- By hand, not formalised: recolouring `c` into a fresh colour `c′` gives #284's split
  (`RawConstellation.SplitsLinks`; `σ` has no colour to spare, so the split is not built here), with
  `{±c′}` for its `B`. The fragment's conditions hold, and `R` has no ray coloured `c′`. So of
  `rayInjectiveExecutionEntries_preExecution`'s hypotheses only H2 fails, for the recoloured `P`.

**What this does and does not contradict.**
- #195's and #284's theorems stand: `rayInjectiveExecutionEntries_stages_disjointUnion` and
  `rayInjectiveExecutionEntries_preExecution` assume H2 (`hnorm`), and this pair fails it. So do the
  instances for the tests of proof-structures, which prove H2 (#203).
- **Thesis Lemma 69.8 is not refuted, as §§64.4 and 64.7 print the premise.** A ray is shared when
  it is reachable from a ray of each constellation by a non-empty path in the interaction map, whose
  edges join linked rays and any two rays of one star. `K`'s `+e` is reachable from `R`'s `−e`, by a
  link (`plus_e_linked`), and from `K`'s `−c`, within the star. So it is shared, and so is `G`'s
  `+b`, from `R`'s `−b` and from `G`'s `+b′`. §64.7 is not formalised: this is a reading of it, by
  hand, not a theorem. It rests on the edges within a star. §64.8's examples list only rays linked
  to both constellations, and no ray here is (`links_split`). On a reading of §64.7 that narrow,
  this pair would meet the premise and refute Lemma 69.8 as well.

Scope: the library's ray-injective reconstruction (ES2020 Def 18) of ES2022's execution (Def 2.27),
under `hMGU`, with ES2022's correctness (Def 2.23) and structural saturation (Def 2.19). Entries are
stars up to α and reindexing, and classes are counted up to diagram isomorphism. Under ES2022
Def 2.16's simple links the argument of `K_stuck` fails (above), and nothing is claimed for that
domain.

Not claimed: anything for `⊥^1` or `⊥^R`, where, by hand, this pair refutes nothing, as both sides
fail. The pair does not say which universes give H2, which is the rest of #58's step 3b.
-/

namespace TranscendentalSyntax.SourceStellar.StuckStarCounterexample

/-! ## The signature, the rays and their links -/

/-- Four colours with no argument: `b` (`0`), `b′` (`1`), `c` (`2`) and `e` (`3`). -/
def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f < 4

/-- Every colour, with either polarity. -/
def S : Bool → Nat → Prop := fun _ _ => True

/-- The colour `b`. -/
abbrev b : Fin 4 := 0

/-- The colour `b′`. -/
abbrev b' : Fin 4 := 1

/-- The colour `c`. -/
abbrev c : Fin 4 := 2

/-- The colour `e`. -/
abbrev e : Fin 4 := 3

/-- `±k`, for a colour `k`, with the polarity `p` (`true` for `+`). -/
def ray (k : Fin 4) (p : Bool) : Term σ := .app (.colour p k.val k.isLt) Fin.elim0

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- A ray determines its colour and polarity. -/
theorem ray_injective {k l : Fin 4} {p q : Bool} (h : ray k p = ray l q) : k = l ∧ p = q := by
  have hh := congrArg headOf h
  change some (Head.colour p k.val k.isLt) = some (Head.colour q l.val l.isLt) at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨Fin.ext hk, hp⟩

/-- **Two rays are dual exactly when they have one colour and opposite polarities.** -/
theorem dual_ray_iff {k l : Fin 4} {p q : Bool} : Dual S (ray k p) (ray l q) ↔ k = l ∧ p = !q := by
  constructor
  · rintro ⟨-, -, θ, hθ⟩
    have hh := congrArg headOf hθ
    change some (Head.colour p k.val k.isLt) = some (Head.colour (!q) l.val l.isLt) at hh
    injection hh with hh
    injection hh with hp hk
    exact ⟨Fin.ext hk, hp⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inl trivial, Or.inl trivial, fun _ => .var 0,
      congrArg (Term.app (.colour (!q) k.val k.isLt)) (funext fun i => Fin.elim0 i)⟩

/-- **A term with a selected colour is one of these rays**: no symbol has an argument. -/
theorem eq_ray_of_hasSelectedColour {B : Bool → Nat → Prop} :
    ∀ {t : Term σ}, HasSelectedColour B t → ∃ k p, t = ray k p
  | .var _, h => h.elim
  | .app (.plain _) _, ⟨i, _⟩ => Fin.elim0 i
  | .app (.colour p f hf) _, _ => ⟨⟨f, hf⟩, p,
      congrArg (Term.app (.colour p f hf)) (funext fun i => Fin.elim0 i)⟩

/-- **The other end of a link at the ray `±k` is `∓k`.** -/
theorem eq_of_dual {k : Fin 4} {p : Bool} {t : Term σ}
    (h : Dual S (ray k p) t ∨ Dual S t (ray k p)) : t = ray k (!p) := by
  rcases h with h | h
  · obtain ⟨l, q, rfl⟩ := eq_ray_of_hasSelectedColour h.2.1
    obtain ⟨rfl, rfl⟩ := dual_ray_iff.mp h
    rw [Bool.not_not]
  · obtain ⟨l, q, rfl⟩ := eq_ray_of_hasSelectedColour h.1
    obtain ⟨rfl, rfl⟩ := dual_ray_iff.mp h
    rfl

/-- These rays have no variable. -/
theorem ray_noVar (k : Fin 4) (p : Bool) (x : Nat) : ¬ (ray k p).HasVar x :=
  fun ⟨i, _⟩ => Fin.elim0 i

/-- A colour and a polarity, for a star's rays. -/
abbrev Tag := Fin 4 × Bool

/-- Two rays are linked when they have one colour and opposite polarities (`dual_ray_iff`). -/
abbrev Linked (x y : Tag) : Prop := x.1 = y.1 ∧ x.2 = !y.2

/-- A star from the tags of its rays. -/
def starOf (L : List Tag) : RawStar σ := ⟨L.length, fun i => ray (L.get i).1 (L.get i).2⟩

/-- The tags of `G = [+b, +b′]`. -/
def listG : List Tag := [(b, true), (b', true)]

/-- The tags of `K = [−c, +c, +c, +e]`. -/
def listK : List Tag := [(c, false), (c, true), (c, true), (e, true)]

/-- The tags of `R = [−b, −b′, −e]`. -/
def listR : List Tag := [(b, false), (b', false), (e, false)]

/-- `G = [+b, +b′]`. -/
abbrev starG : RawStar σ := starOf listG

/-- `K = [−c, +c, +c, +e]`. -/
abbrev starK : RawStar σ := starOf listK

/-- The star `[−b, −b′, −e]`. -/
abbrev starR : RawStar σ := starOf listR

/-- `G` alone. -/
def Gc : RawConstellation σ := RawConstellation.ofList [starG]

/-- `K` alone. -/
def Kc : RawConstellation σ := RawConstellation.ofList [starK]

/-- **`P = G + K`**: `G` at `0` and `K` at `1`. -/
abbrev P : RawConstellation σ := Gc.disjointUnion Kc

/-- **`R = [−b, −b′, −e]`.** -/
def R : RawConstellation σ := RawConstellation.ofList [starR]

/-! ## Rays of constellations of these stars -/

/-- The ray of a star given by its tags, at a position. -/
def rayAt {Ψ : RawConstellation σ} {i : Nat} {L : List Tag} (hs : Ψ i = some (starOf L))
    (j : Fin L.length) : IndexedRay Ψ i :=
  ⟨L.length, (starOf L).2, hs, j⟩

/-- A ray at a star given by its tags is the ray of its tag at its position. -/
theorem value_of_found {Ψ : RawConstellation σ} {i : Nat} {L : List Tag}
    (hs : Ψ i = some (starOf L)) (r : IndexedRay Ψ i) :
    ∃ h : r.index.val < L.length,
      r.value = ray (L.get ⟨r.index.val, h⟩).1 (L.get ⟨r.index.val, h⟩).2 := by
  have hc : r.count = L.length := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
  have h : r.index.val < L.length := hc ▸ r.index.isLt
  exact ⟨h, IndexedRay.value_eq_of_position r (rayAt hs ⟨r.index.val, h⟩) rfl⟩

/-- **The stars of `Ψ` are among those with the tags `Ls`.** -/
def StarsIn (Ψ : RawConstellation σ) (Ls : List (List Tag)) : Prop :=
  ∀ i s, Ψ i = some s → ∃ L ∈ Ls, s = starOf L

/-- The stars of a constellation of one star. -/
theorem starsIn_ofList (L : List Tag) : StarsIn (RawConstellation.ofList [starOf L]) [L] := by
  rintro (_ | i) s h
  · exact ⟨L, List.mem_singleton_self L, (Option.some.inj h).symm⟩
  · simp [RawConstellation.ofList] at h

/-- The stars of a union. -/
theorem StarsIn.disjointUnion {X Y : RawConstellation σ} {A B : List (List Tag)} (hX : StarsIn X A)
    (hY : StarsIn Y B) : StarsIn (X.disjointUnion Y) (A ++ B) := by
  intro i s h
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · rw [RawConstellation.disjointUnion_of_even X Y hi] at h
    obtain ⟨L, hL, hs⟩ := hX _ s h
    exact ⟨L, List.mem_append_left _ hL, hs⟩
  · rw [RawConstellation.disjointUnion_of_odd X Y hi] at h
    obtain ⟨L, hL, hs⟩ := hY _ s h
    exact ⟨L, List.mem_append_right _ hL, hs⟩

theorem Gc_starsIn : StarsIn Gc [listG] := starsIn_ofList listG

theorem Kc_starsIn : StarsIn Kc [listK] := starsIn_ofList listK

theorem R_starsIn : StarsIn R [listR] := starsIn_ofList listR

theorem P_starsIn : StarsIn P [listG, listK] := Gc_starsIn.disjointUnion Kc_starsIn

theorem union_starsIn : StarsIn (P.disjointUnion R) [listG, listK, listR] :=
  P_starsIn.disjointUnion R_starsIn

theorem GR_starsIn : StarsIn (Gc.disjointUnion R) [listG, listR] :=
  Gc_starsIn.disjointUnion R_starsIn

section Rays

variable {Ψ : RawConstellation σ} {Ls : List (List Tag)}

/-- **A ray of `Ψ` is at a star of `Ls`, with its tag there.** -/
theorem StarsIn.ray_cases (h : StarsIn Ψ Ls) {i : Nat} (r : IndexedRay Ψ i) :
    ∃ L ∈ Ls, Ψ i = some (starOf L) ∧ ∃ x ∈ L, r.value = ray x.1 x.2 := by
  obtain ⟨L, hL, hs⟩ := h i _ r.found
  have hf : Ψ i = some (starOf L) := r.found.trans (congrArg some hs)
  obtain ⟨hk, hv⟩ := value_of_found hf r
  exact ⟨L, hL, hf, _, List.get_mem L ⟨r.index.val, hk⟩, hv⟩

/-- **A ray of `Ψ` has a tag of `Ls`.** -/
theorem StarsIn.ray_mem (h : StarsIn Ψ Ls) {i : Nat} (r : IndexedRay Ψ i) :
    ∃ x ∈ Ls.flatten, r.value = ray x.1 x.2 := by
  obtain ⟨L, hL, -, x, hx, hr⟩ := h.ray_cases r
  exact ⟨x, List.mem_flatten.mpr ⟨L, hL, hx⟩, hr⟩

/-- **No link when no two tags are linked.** -/
theorem StarsIn.no_edge (h : StarsIn Ψ Ls)
    (hL : ∀ x ∈ Ls.flatten, ∀ y ∈ Ls.flatten, ¬ Linked x y) (d : DependencyEdge Ψ S) : False := by
  obtain ⟨x, hx, hr⟩ := h.ray_mem d.left
  obtain ⟨y, hy, hs⟩ := h.ray_mem d.right
  have hd := d.dual
  rw [hr, hs] at hd
  exact hL x hx y hy (dual_ray_iff.mp hd)

/-- **No link across when no tag of one side is linked to a tag of the other.** -/
theorem StarsIn.noLinkAcross {X Y : RawConstellation σ} {A B : List (List Tag)} (hX : StarsIn X A)
    (hY : StarsIn Y B) (hL : ∀ x ∈ A.flatten, ∀ y ∈ B.flatten, ¬ Linked x y ∧ ¬ Linked y x) :
    X.NoLinkAcross Y S := by
  intro i j r s
  obtain ⟨x, hx, hr⟩ := hX.ray_mem r
  obtain ⟨y, hy, hs⟩ := hY.ray_mem s
  rw [hr, hs]
  exact ⟨fun hd => (hL x hx y hy).1 (dual_ray_iff.mp hd),
    fun hd => (hL x hx y hy).2 (dual_ray_iff.mp hd)⟩

/-- **A vertex of a diagram over `Ψ` is labelled by a star of `Ls`.** -/
theorem StarsIn.vertex_label (h : StarsIn Ψ Ls) (δ : PresentedDiagram Ψ S)
    (v : Fin δ.presentation.graph.vertexCount) :
    ∃ L ∈ Ls, Ψ (δ.presentation.map.vertex v) = some (starOf L) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (δ.presentation.map.vertexDefined v)
  obtain ⟨L, hL, rfl⟩ := h _ s hs
  exact ⟨L, hL, hs⟩

/-- **A ray with a given tag is at a star with that tag.** -/
theorem StarsIn.label_of_ray (h : StarsIn Ψ Ls) {i : Nat} (r : IndexedRay Ψ i) {x : Tag}
    (hr : r.value = ray x.1 x.2) : ∃ L ∈ Ls, Ψ i = some (starOf L) ∧ x ∈ L := by
  obtain ⟨L, hL, hf, y, hy, hv⟩ := h.ray_cases r
  obtain ⟨h1, h2⟩ := ray_injective (hr.symm.trans hv)
  exact ⟨L, hL, hf, Prod.ext h1 h2 ▸ hy⟩

/-- **No ray of `Ψ` has a variable.** -/
theorem StarsIn.noVar (h : StarsIn Ψ Ls) {i : Nat} (r : IndexedRay Ψ i) (x : Nat) :
    ¬ r.value.HasVar x := by
  obtain ⟨y, -, hr⟩ := h.ray_mem r
  rw [hr]
  exact ray_noVar _ _ x

end Rays

/-! ## A location for each colour -/

/-- **A location for each colour**, whose pattern is the colour, colour-erased: no variable, and
two colours have no common instance. -/
def Λ : Locations σ (Fin 4) where
  pattern k := .app (.plain k.val) Fin.elim0
  pattern_hasVar_eq _ _ _ hx _ := by
    obtain ⟨i, _⟩ := hx
    exact Fin.elim0 i
  pattern_apart {k k'} h θ θ' heq := by
    have hh := congrArg headOf heq
    change some (Head.plain k.val) = some (Head.plain k'.val) at hh
    injection hh with hh
    injection hh with hh
    exact h (Fin.ext hh)

/-- **A ray `±k` is at the location `k`.** -/
theorem at_ray (k : Fin 4) (p : Bool) : Λ.At k (ray k p) :=
  ⟨VariablePermutation.identity,
    congrArg (Term.app (.plain k.val)) (funext fun i => Fin.elim0 i)⟩

/-- **Every constellation over `σ` is located**, for any selection: a ray with a selected colour is
some `±k`, at the location `k`. -/
theorem locatedAt (A : Bool → Nat → Prop) (Ψ : RawConstellation σ) :
    Λ.LocatedAt (fun _ => True) A Ψ := fun _ hr => by
  obtain ⟨k, p, hv⟩ := eq_ray_of_hasSelectedColour hr
  exact ⟨k, trivial, hv ▸ at_ray k p⟩

/-! ## `K` is stuck -/

section Stuck

private theorem fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- **Two copies of a part of `Fin m` with a member do not inject into that part**, as `2n ≤ n` only
for `n = 0`. Send each thing outside the part to itself, each member to its image from the first
copy, and one more thing to a member's image from the second copy: that injects `m + 1` things into
`m` (`no_injection_fin_succ`). -/
theorem no_double_injection {m : Nat} (A : Fin m → Prop) (g : Fin m → Fin 2 → Fin m)
    (hA : ∀ w j, A w → A (g w j))
    (hg : ∀ w j w' j', A w → A w' → g w j = g w' j' → w = w' ∧ j = j') {v : Fin m} (hv : A v) :
    False := by
  classical
  refine no_injection_fin_succ m (fun i =>
    if hi : i.val < m then (if A ⟨i.val, hi⟩ then g ⟨i.val, hi⟩ 0 else ⟨i.val, hi⟩)
    else g v 1) fun i i' hii' => ?_
  simp only at hii'
  by_cases hi : i.val < m <;> by_cases hi' : i'.val < m
  · rw [dite_eq_left hi, dite_eq_left hi'] at hii'
    by_cases hw : A ⟨i.val, hi⟩ <;> by_cases hw' : A ⟨i'.val, hi'⟩
    · rw [ite_eq_left hw, ite_eq_left hw'] at hii'
      exact Fin.ext (Fin.mk.inj (hg _ _ _ _ hw hw' hii').1)
    · rw [ite_eq_left hw, ite_eq_right hw'] at hii'
      exact absurd (hii' ▸ hA _ _ hw) hw'
    · rw [ite_eq_right hw, ite_eq_left hw'] at hii'
      exact absurd (hii'.symm ▸ hA _ _ hw') hw
    · rw [ite_eq_right hw, ite_eq_right hw'] at hii'
      exact Fin.ext (Fin.mk.inj hii')
  · rw [dite_eq_left hi, dite_eq_right hi'] at hii'
    by_cases hw : A ⟨i.val, hi⟩
    · rw [ite_eq_left hw] at hii'
      exact absurd (hg _ _ _ _ hw hv hii').2 (by decide)
    · rw [ite_eq_right hw] at hii'
      exact absurd (hii' ▸ hA _ _ hv) hw
  · rw [dite_eq_right hi, dite_eq_left hi'] at hii'
    by_cases hw' : A ⟨i'.val, hi'⟩
    · rw [ite_eq_left hw'] at hii'
      exact absurd (hg _ _ _ _ hv hw' hii').2 (by decide)
    · rw [ite_eq_right hw'] at hii'
      exact absurd (hii'.symm ▸ hA _ _ hv) hw'
  · have := i.isLt
    have := i'.isLt
    exact Fin.ext (by omega)

/-- If two ends of an edge are both different from a third, they are equal. -/
private theorem eq_of_both_ends {α : Type} {a b x y z : α} (hx : a = x ∨ b = x)
    (hy : a = y ∨ b = y) (hz : a = z ∨ b = z) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first
      | rfl
      | exact absurd rfl hxy
      | exact absurd rfl hxz

variable {Ψ : RawConstellation σ} (δ : PresentedDiagram Ψ S)

/-- **In a saturated diagram, a ray that a link of `Ψ` can use is used**: otherwise a new star
could be linked there (`rayInjectiveSaturated_iff_not_linkable`). -/
theorem incident_of_dual
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {v : Fin δ.presentation.graph.vertexCount} (r : IndexedRay Ψ (δ.presentation.map.vertex v))
    {j : Nat} (s : IndexedRay Ψ j) (hd : Dual S r.value s.value) :
    PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩ :=
  Classical.byContradiction fun h => hsat _ h ⟨true, ⟨_, j, r, s, hd⟩, rfl, rfl⟩

/-- **The other end of an edge at a port is a ray dual to the port's**, in either order. The two
ends may be at one vertex. -/
theorem other_end {v : Fin δ.presentation.graph.vertexCount}
    (r : IndexedRay Ψ (δ.presentation.map.vertex v)) {f : Fin δ.presentation.graph.edgeCount}
    (hf : PortUsedBy (presentedDiagramOver δ) ⟨v, r.index.val⟩ f) :
    ∃ (w : Fin δ.presentation.graph.vertexCount) (s : IndexedRay Ψ (δ.presentation.map.vertex w)),
      PortUsedBy (presentedDiagramOver δ) ⟨w, s.index.val⟩ f ∧
        (Dual S r.value s.value ∨ Dual S s.value r.value) := by
  rcases hf with he | he
  · have hv : δ.presentation.graph.source f = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge f).left.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge f).left.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge f).left.castOcc (δ.presentation.map.preservesSource f)) hk.symm
    refine ⟨δ.presentation.graph.target f,
      (δ.presentation.map.edge f).right.castOcc (δ.presentation.map.preservesTarget f),
      .inr rfl, ?_⟩
    rw [hval]
    exact .inl (δ.presentation.map.edge f).dual
  · have hv : δ.presentation.graph.target f = v := congrArg RayPort.vertex he
    have hk : (δ.presentation.map.edge f).right.index.val = r.index.val :=
      congrArg RayPort.position he
    subst hv
    have hval : r.value = (δ.presentation.map.edge f).right.value :=
      IndexedRay.value_eq_of_position r
        ((δ.presentation.map.edge f).right.castOcc (δ.presentation.map.preservesTarget f)) hk.symm
    refine ⟨δ.presentation.graph.source f,
      (δ.presentation.map.edge f).left.castOcc (δ.presentation.map.preservesSource f),
      .inl rfl, ?_⟩
    rw [hval]
    exact .inr (δ.presentation.map.edge f).dual

/-- **Only copies of `K` have `c`-rays** in `Ψ`. -/
def OnlyKHasC (Ψ : RawConstellation σ) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Ψ i) (p : Bool), r.value = ray c p → Ψ i = some starK

/-- **Each `+c` of a vertex labelled `K` is linked to the `−c` of a vertex labelled `K`**, in a
saturated diagram: the star's own `−c` gives a dependency edge, so the ray is used, and the other
end of its edge is a `−c`, which only copies of `K` have, at their position `0`. -/
theorem plus_c_linked (hΨ : OnlyKHasC Ψ)
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {w : Fin δ.presentation.graph.vertexCount}
    (hw : Ψ (δ.presentation.map.vertex w) = some starK) (j : Fin 2) :
    ∃ u, Ψ (δ.presentation.map.vertex u) = some starK ∧
      ∃ f, PortUsedBy (presentedDiagramOver δ) ⟨u, 0⟩ f ∧
        PortUsedBy (presentedDiagramOver δ) ⟨w, j.val + 1⟩ f := by
  let r : IndexedRay Ψ (δ.presentation.map.vertex w) :=
    rayAt hw ⟨j.val + 1, by have := j.isLt; show j.val + 1 < 4; omega⟩
  have hr : r.value = ray c true := by
    rcases fin2_cases j with rfl | rfl <;> rfl
  obtain ⟨f, hf⟩ := incident_of_dual δ hsat r (rayAt hw ⟨0, by decide⟩)
    (by rw [hr]; exact dual_ray_iff.mpr ⟨rfl, rfl⟩)
  obtain ⟨u, s, hus, hd⟩ := other_end δ r hf
  have hsv : s.value = ray c false := eq_of_dual (by rwa [hr] at hd)
  have hu := hΨ s false hsv
  obtain ⟨hk, hv⟩ := value_of_found hu s
  have hpos : s.index.val = 0 := by
    obtain ⟨h1, h2⟩ := ray_injective (hsv.symm.trans hv)
    exact (by decide : ∀ n : Fin listK.length, c = (listK.get n).1 → false = (listK.get n).2 →
      n.val = 0) ⟨_, hk⟩ h1 h2
  rw [hpos] at hus
  exact ⟨u, hu, f, hus, hf⟩

/-- **`K` is stuck: if only copies of `K` have `c`-rays, a saturated ray-injective diagram has no
vertex labelled `K`.** Correctness plays no part. If a vertex has the label `K`, so that `n ≥ 1`
vertices do, each of their `2n` rays `+c` is linked to a `−c` (`plus_c_linked`). By ray-injectivity
a `−c` is at one edge, and that edge has one other end, a `+c`. So this is an injection from `2n`
ports into `n` (`no_double_injection`). An edge may have both its ends at one vertex: a star's `+c`
may be linked to its own `−c`, or two copies linked in a cycle, and the count does not change. -/
theorem K_stuck (hΨ : OnlyKHasC Ψ) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : ∀ q, ¬ PortIncident (presentedDiagramOver δ) q →
      ¬ (presentedDiagramOver δ).Linkable q)
    {v : Fin δ.presentation.graph.vertexCount}
    (hv : Ψ (δ.presentation.map.vertex v) = some starK) : False := by
  have total : ∀ x : Fin δ.presentation.graph.vertexCount × Fin 2,
      ∃ u, Ψ (δ.presentation.map.vertex x.1) = some starK →
        Ψ (δ.presentation.map.vertex u) = some starK ∧
          ∃ f, PortUsedBy (presentedDiagramOver δ) ⟨u, 0⟩ f ∧
            PortUsedBy (presentedDiagramOver δ) ⟨x.1, x.2.val + 1⟩ f := by
    rintro ⟨w, j⟩
    by_cases hw : Ψ (δ.presentation.map.vertex w) = some starK
    · obtain ⟨u, hu⟩ := plus_c_linked δ hΨ hsat hw j
      exact ⟨u, fun _ => hu⟩
    · exact ⟨w, fun h => absurd h hw⟩
  obtain ⟨g, hg⟩ := Classical.skolem.mp total
  refine no_double_injection (fun w => Ψ (δ.presentation.map.vertex w) = some starK)
    (fun w j => g (w, j)) (fun w j hw => (hg (w, j) hw).1) ?_ hv
  intro w j w' j' hw hw' heq
  obtain ⟨-, f, hf0, hf1⟩ := hg (w, j) hw
  obtain ⟨-, f', hf0', hf1'⟩ := hg (w', j') hw'
  have heq' : g (w, j) = g (w', j') := heq
  rw [← heq'] at hf0'
  obtain rfl : f = f' := hi _ f f' hf0 hf0'
  have key := eq_of_both_ends hf0 hf1 hf1'
    (fun h => by have := congrArg RayPort.position h; simp at this)
    (fun h => by have := congrArg RayPort.position h; simp at this)
  exact ⟨congrArg RayPort.vertex key, Fin.ext (by
    have := congrArg RayPort.position key
    simpa using this)⟩

/-- **No correct saturated class has a vertex labelled `K`**, when only copies of `K` have
`c`-rays. -/
theorem class_no_K (hΨ : OnlyKHasC Ψ) (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S)
    {v : Fin D.onRaw.presentation.graph.vertexCount}
    (hv : Ψ (D.onRaw.presentation.map.vertex v) = some starK) : False :=
  K_stuck D.onRaw hΨ D.onRaw_rayInjective
    ((rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp D.onRaw_saturated) hv

end Stuck

/-! ## `Ex(P)`: the one class is `G` alone -/

section ExecutionP

/-- **Only copies of `K` have `c`-rays**, when no other star of `Ls` has one. -/
theorem StarsIn.onlyKHasC {Ψ : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn Ψ Ls)
    (hL : ∀ L ∈ Ls, ∀ p, (c, p) ∈ L → L = listK) : OnlyKHasC Ψ := by
  intro i r p hr
  obtain ⟨L, hmem, hf, hx⟩ := h.label_of_ray r (x := (c, p)) hr
  rw [hf, hL L hmem p hx]

theorem Kc_onlyKHasC : OnlyKHasC Kc := Kc_starsIn.onlyKHasC (by decide)

theorem P_onlyKHasC : OnlyKHasC P := P_starsIn.onlyKHasC (by decide)

theorem union_onlyKHasC : OnlyKHasC (P.disjointUnion R) := union_starsIn.onlyKHasC (by decide)

/-- **`K` alone has no correct saturated class.** -/
theorem Kc_no_class (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Kc) S) : False := by
  obtain ⟨L, hL, hf⟩ := Kc_starsIn.vertex_label D.onRaw ⟨0, D.onRaw.connected.1⟩
  rw [List.mem_singleton.mp hL] at hf
  exact class_no_K Kc_onlyKHasC D hf

/-- **`G` has no link**: its rays are positive. -/
theorem Gc_unlinked : DependencyEdge Gc S → False := Gc_starsIn.no_edge (by decide)

/-- **`R` has no link**: its rays are negative. -/
theorem R_unlinked : DependencyEdge R S → False := R_starsIn.no_edge (by decide)

/-- **No link across `G` and `K`.** -/
theorem Gc_noLinkAcross_Kc : Gc.NoLinkAcross Kc S :=
  Gc_starsIn.noLinkAcross Kc_starsIn (by decide)

/-- **A constellation of one star with no link has one class**, that star's one-vertex diagram
(#179's census, `unlinkedCensus`). -/
theorem ofList_class_eq {s : RawStar σ}
    (h : DependencyEdge (RawConstellation.ofList [s]) S → False)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (RawConstellation.ofList [s])) S) :
    d = RayInjectiveCorrectSaturatedDiagram.single h ⟨0, rfl⟩ := by
  have ho : ∀ o : (RawConstellation.ofList [s]).Occurrence, o = ⟨0, rfl⟩ := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    rcases Nat.eq_zero_or_pos i with h | h
    · exact h
    · rw [show RawConstellation.ofList [s] i = none from List.getElem?_eq_none (by simp; omega)]
        at hi
      simp at hi
  rw [← (unlinkedCensus h).leftInv d, ho ((unlinkedCensus h).forward d)]
  rfl

/-- The class of `G` alone. -/
noncomputable def Gclass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Gc) S :=
  RayInjectiveCorrectSaturatedDiagram.single Gc_unlinked ⟨0, rfl⟩

/-- **The class of `G` alone, in `P`**: the one-vertex diagram on `G`. -/
noncomputable def Pclass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw P) S :=
  RayInjectiveCorrectSaturatedDiagram.inl Kc Gc_noLinkAcross_Kc Gclass

/-- **`P` has one correct saturated class, the one-vertex diagram on `G`**: with no link across, a
class of `P` is one of `G` or one of `K` (ES2022 Lemma 3.14, `elim_split`), and `K` has none. -/
theorem P_class_eq (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw P) S) : d = Pclass := by
  have h := RayInjectiveCorrectSaturatedDiagram.elim_split Gc_noLinkAcross_Kc d
  rcases hs : d.split Gc_noLinkAcross_Kc with d' | d'
  · rw [hs] at h
    rw [← h, ofList_class_eq Gc_unlinked d']
    rfl
  · exact (Kc_no_class d').elim

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Its entry is `[+b, +b′]`.** -/
theorem Pclass_entry : rayInjectiveExecution hMGU Pclass = Quotient.mk _ starG :=
  (rayInjectiveExecution_inl hMGU Gc_noLinkAcross_Kc _).trans
    (rayInjectiveExecution_single hMGU Gc_unlinked _)

/-- **`Ex(P)` has the one entry `[+b, +b′]`.** -/
theorem execution_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU P S s ↔ s = Quotient.mk _ starG := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [P_class_eq d]
    exact Pclass_entry hMGU
  · rintro rfl
    exact ⟨Pclass, Pclass_entry hMGU⟩

/-- **`Ex(P)` presents `G`**, multiplicities included: `P` has one class, whose entry is
`[+b, +b′]`. -/
theorem execution_presentationEquivalent :
    (rayInjectiveExecutionRaw hMGU P S).PresentationEquivalent Gc := by
  have h := rayInjectiveExecutionRaw_presentationEquivalent_of hMGU (code := fun _ => 0)
    (fun d d' _ => (P_class_eq d).trans (P_class_eq d').symm) (star := fun _ => starG)
    fun d => by rw [P_class_eq d, Pclass_entry hMGU]
  have hfam : RawConstellation.ofFamily
      (fun _ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw P) S => 0)
      (fun _ => starG) = Gc := by
    funext k
    unfold RawConstellation.ofFamily
    by_cases hk : k = 0
    · subst hk
      rw [dite_eq_left ⟨Pclass, rfl⟩]
      rfl
    · rw [dite_eq_right (fun ⟨_, h⟩ => hk h.symm)]
      exact (List.getElem?_eq_none (by simp; omega)).symm
  rw [hfam] at h
  exact h

end ExecutionP

/-! ## `Ex(P ⊎ R)`: no class -/

section Union

/-- **`P ⊎ R` has no correct saturated class.** A vertex labelled `K` is excluded (`class_no_K`). So
is one labelled with `R`'s star: its `−e` can be linked, to `K`'s `+e`, so it is linked, and the
other end of the edge is at a copy of `K`. And so is one labelled `G`: its `+b` can be linked, to
`R`'s `−b`, so it is linked, and the other end of the edge is at a copy of `R`'s star. -/
theorem union_no_class
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (P.disjointUnion R)) S) : False := by
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  have noK : ∀ w, (P.disjointUnion R) (D.onRaw.presentation.map.vertex w) ≠ some starK :=
    fun w hw => class_no_K union_onlyKHasC D hw
  have noR : ∀ w, (P.disjointUnion R) (D.onRaw.presentation.map.vertex w) ≠ some starR := by
    intro w hw
    obtain ⟨f, hf⟩ := incident_of_dual D.onRaw hsat (rayAt hw ⟨2, by decide⟩)
      (rayAt (i := 2) (L := listK) rfl ⟨3, by decide⟩) (dual_ray_iff.mpr ⟨rfl, rfl⟩)
    obtain ⟨u, s, -, hd⟩ := other_end D.onRaw (rayAt hw ⟨2, by decide⟩) hf
    obtain ⟨L, hL, hu, hx⟩ := union_starsIn.label_of_ray s (x := (e, true)) (eq_of_dual hd)
    rw [(by decide : ∀ L ∈ [listG, listK, listR], (e, true) ∈ L → L = listK) L hL hx] at hu
    exact noK u hu
  have noG : ∀ w, (P.disjointUnion R) (D.onRaw.presentation.map.vertex w) ≠ some starG := by
    intro w hw
    obtain ⟨f, hf⟩ := incident_of_dual D.onRaw hsat (rayAt hw ⟨0, by decide⟩)
      (rayAt (i := 1) (L := listR) rfl ⟨0, by decide⟩) (dual_ray_iff.mpr ⟨rfl, rfl⟩)
    obtain ⟨u, s, -, hd⟩ := other_end D.onRaw (rayAt hw ⟨0, by decide⟩) hf
    obtain ⟨L, hL, hu, hx⟩ := union_starsIn.label_of_ray s (x := (b, false)) (eq_of_dual hd)
    rw [(by decide : ∀ L ∈ [listG, listK, listR], (b, false) ∈ L → L = listR) L hL hx] at hu
    exact noR u hu
  obtain ⟨L, hL, hf⟩ := union_starsIn.vertex_label D.onRaw ⟨0, D.onRaw.connected.1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact noG _ hf
  · exact noK _ hf
  · exact noR _ hf

end Union

/-! ## `G ⊎ R`: the 2-cycle through `b` and `b′`, with a free `−e` -/

section Cycle

/-- `G ⊎ R`: `G` at `0` and `R`'s star at `1`. It presents `Ex(P) ⊎ R`. -/
abbrev GR : RawConstellation σ := Gc.disjointUnion R

theorem GR_zero : GR 0 = some starG := rfl

theorem GR_one : GR 1 = some starR := rfl

/-- The link from `G` to `R`'s star of the colour `b` (`k = 0`) or `b′` (`k = 1`). -/
def cycleLink (k : Fin 2) : DependencyEdge GR S where
  source := 0
  target := 1
  left := rayAt GR_zero ⟨k.val, k.isLt⟩
  right := rayAt GR_one ⟨k.val, by have := k.isLt; show k.val < 3; omega⟩
  dual := by rcases fin2_cases k with rfl | rfl <;> exact dual_ray_iff.mpr ⟨rfl, rfl⟩

/-- Two vertices joined by two edges. -/
def cycleGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 2
  source _ := 0
  target _ := 1

/-- **The 2-cycle**: `G` once and `R`'s star once, linked by `b` (the edge `0`) and by `b′` (the
edge `1`). -/
def cycleDiagram : PresentedDiagram GR S where
  presentation :=
    { graph := cycleGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by rcases fin2_cases v with rfl | rfl <;> rfl
          edge := fun f => cycleLink f
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨by decide, fun u v => by
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayLinksSimple := ⟨by decide, by decide⟩

/-- **It is ray-injective**: its two links share no end. -/
theorem cycle_rayInjective : DiagramRayInjective (presentedDiagramOver cycleDiagram) := by
  intro p f f' hf hf'
  rcases fin2_cases f with rfl | rfl <;> rcases fin2_cases f' with rfl | rfl <;>
    first
    | rfl
    | (rcases hf with hf | hf <;> rcases hf' with hf' | hf' <;>
        exact absurd (hf.trans hf'.symm) (by decide))

/-- **It is correct**: located constellations have renaming links
(`Locations.LocatedAt.renamingLinked`), so all their diagrams are correct. -/
theorem cycle_correct : (presentedDiagramOver cycleDiagram).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect
    (Locations.LocatedAt.renamingLinked (locatedAt S GR)) cycleDiagram

/-- **Each port of either star at a position below `2` is at a link.** -/
theorem cycle_portIncident (v : Fin 2) {k : Nat} (hk : k < 2) :
    PortIncident (presentedDiagramOver cycleDiagram) ⟨v, k⟩ := by
  rcases fin2_cases v with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨⟨0, by decide⟩, Or.inl rfl⟩
  · exact ⟨⟨1, by decide⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by decide⟩, Or.inr rfl⟩
  · exact ⟨⟨1, by decide⟩, Or.inr rfl⟩

/-- **`−e` has no partner in `G ⊎ R`**, so the ends of a link there are at positions below `2`: the
only ray of `G ⊎ R` at another position is `−e`, and `G ⊎ R` has no `+e`. -/
theorem GR_link_position (d : DependencyEdge GR S) :
    d.left.index.val < 2 ∧ d.right.index.val < 2 := by
  have value : ∀ {i : Nat} (r : IndexedRay GR i), 2 ≤ r.index.val → r.value = ray e false := by
    intro i r h2
    obtain ⟨L, hL, hf, -⟩ := GR_starsIn.ray_cases r
    obtain ⟨hk, hv⟩ := value_of_found hf r
    rw [hv, (by decide : ∀ L ∈ [listG, listR], ∀ n : Fin L.length, 2 ≤ n.val →
      L.get n = (e, false)) L hL ⟨_, hk⟩ h2]
  have noPlus : ∀ {i : Nat} (r : IndexedRay GR i), r.value ≠ ray e true := by
    intro i r h
    obtain ⟨L, hL, -, hx⟩ := GR_starsIn.label_of_ray r (x := (e, true)) h
    exact (by decide : ∀ L ∈ [listG, listR], (e, true) ∉ L) L hL hx
  have hd := d.dual
  constructor
  · refine Nat.lt_of_not_le fun h2 => noPlus d.right ?_
    rw [value d.left h2] at hd
    exact eq_of_dual (.inl hd)
  · refine Nat.lt_of_not_le fun h2 => noPlus d.left ?_
    rw [value d.right h2] at hd
    exact eq_of_dual (.inr hd)

/-- **It is saturated** (#185's criterion): the rays of both stars at positions below `2` are at
links, and `−e` cannot be linked (`GR_link_position`). -/
theorem cycle_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver cycleDiagram),
      cycle_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw GR) S) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hfree ⟨out, d, -, hk⟩
  apply hfree
  have hk' : cond out d.left.index.val d.right.index.val = k := hk
  refine cycle_portIncident v ?_
  rw [← hk']
  cases out
  · exact (GR_link_position d).2
  · exact (GR_link_position d).1

/-- The link by `b`. -/
def cycleEdge : Fin cycleDiagram.presentation.graph.edgeCount := ⟨0, by decide⟩

/-- **The link by `b` lies on a cycle**: the link by `b′` joins its two ends. -/
theorem cycle_onCycle : cycleDiagram.presentation.graph.OnCycle cycleEdge :=
  .step ⟨1, by decide⟩ (by decide) (Or.inl ⟨rfl, rfl⟩) (.refl _)

/-- **`−e` is a free port**: no link uses the position `2`. -/
theorem cycle_freePort :
    FreePort (presentedDiagramOver cycleDiagram) ⟨⟨1, Nat.one_lt_two⟩, 2⟩ := by
  refine ⟨portAvailable_of_ray _ _ (rayAt GR_one ⟨2, by decide⟩) rfl, ?_⟩
  rintro ⟨f, hf | hf⟩ <;>
    rcases fin2_cases f with rfl | rfl <;> exact absurd (congrArg RayPort.position hf) (by decide)

/-- **`G` and `R` are not orthogonal for `⊥^fin` counting classes**: the covers of the 2-cycle are
infinitely many classes (`not_orthogonalFinClasses_of_onCycle`). -/
theorem not_orthogonalFinClasses_G_R : ¬ OrthogonalFinClasses S Gc R :=
  not_orthogonalFinClasses_of_onCycle (presentedDiagramOver cycleDiagram) cycle_rayInjective
    cycle_saturated cycle_correct cycleEdge cycle_onCycle

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Nor on sets of entries**: the entry of the cover with `k + 1` levels has `k + 1` copies of
`−e`, so the entries are pairwise different (`not_orthogonalFin_of_onCycle`). -/
theorem not_orthogonalFin_G_R : ¬ OrthogonalFin hMGU S Gc R :=
  not_orthogonalFin_of_onCycle hMGU (presentedDiagramOver cycleDiagram) cycle_rayInjective
    cycle_saturated cycle_correct cycleEdge cycle_onCycle ⟨_, cycle_freePort⟩

end Cycle

/-! ## Lemma 5.2 and Lemma 5.12 fail on the reconstruction -/

section Failures

/-- **No ray of `P` or `R` has a variable.** Def 3.15's `P ⋒ R` collects variables `X ∈ vars(r′)`,
for rays `r′` of `P ⊎ R`, so it is empty, on any reading of the definition: Lemma 5.2's printed
premise holds. Def 3.15 is not formalised, so that step is a reading of it, not a theorem. -/
theorem no_variable :
    (∀ {i : Nat} (r : IndexedRay P i) (x : Nat), ¬ r.value.HasVar x) ∧
      ∀ {i : Nat} (r : IndexedRay R i) (x : Nat), ¬ r.value.HasVar x :=
  ⟨fun r x => P_starsIn.noVar r x, fun r x => R_starsIn.noVar r x⟩

/-- **`K`'s `+e` can be linked to `R`'s `−e`**, in `P ⊎ R`, which has `G` at `0`, `R`'s star at `1`
and `K` at `2`. Read as printed, thesis §64.4's interaction map also joins any two rays of one star,
so `+e` is reachable by non-empty paths from `R`'s `−e` and from `K`'s `−c`, and §64.7 counts it as
shared. §64.7 is not formalised: that step is a reading of it, not a theorem. -/
theorem plus_e_linked :
    ∃ d : DependencyEdge (P.disjointUnion R) S,
      d.source = 2 ∧ d.left.index.val = 3 ∧ d.target = 1 ∧ d.right.index.val = 2 :=
  ⟨⟨2, 1, rayAt (L := listK) rfl ⟨3, by decide⟩, rayAt (L := listR) rfl ⟨2, by decide⟩,
    dual_ray_iff.mpr ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, rfl⟩

/-- **`P ⊥^fin R`, counting classes**: `P ⊎ R` has no class (`union_no_class`). -/
theorem orthogonalFinClasses_P_R : OrthogonalFinClasses S P R :=
  ⟨[], fun D => (union_no_class D).elim⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **So `P ⊥^fin R`, on sets of entries.** -/
theorem orthogonalFin_P_R : OrthogonalFin hMGU S P R :=
  OrthogonalFinClasses.orthogonalFin hMGU S orthogonalFinClasses_P_R

/-- **`Ex(P)` is not orthogonal to `R` for `⊥^fin`, on sets of entries**: `Ex(P)` presents `G`, and
`⊥^fin` does not see presentations. -/
theorem not_orthogonalFin_executed :
    ¬ OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU P S) R := fun h => by
  obtain ⟨ε⟩ := execution_presentationEquivalent hMGU
  exact not_orthogonalFin_G_R hMGU ((presentationInvariant_orthogonalFin hMGU S ε R).mp h)

/-- **Nor counting classes.** -/
theorem not_orthogonalFinClasses_executed :
    ¬ OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU P S) R := fun h => by
  obtain ⟨ε⟩ := execution_presentationEquivalent hMGU
  exact not_orthogonalFinClasses_G_R ((presentationInvariant_orthogonalFinClasses S ε R).mp h)

/-- **Lemma 5.2 fails for `⊥^fin`, on sets of entries, on the ray-injective reconstruction**, with
its printed premise holding on any reading (`no_variable`): `P ⊥^fin R` holds, as `Ex(P ⊎ R)` has no entry, and `Ex(P) ⊥^fin R` fails,
as `Ex(Ex(P) ⊎ R)` has infinitely many. Under ES2022 Def 2.16's simple links, not computed. -/
theorem lemma5_2_fails :
    OrthogonalFin hMGU S P R ∧ ¬ OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU P S) R :=
  ⟨orthogonalFin_P_R hMGU, not_orthogonalFin_executed hMGU⟩

/-- **So `R` does not see `P` and its execution alike** (`SeesExecution`, #288's predicate), for
`⊥^fin` on sets of entries. -/
theorem not_seesExecution :
    ¬ SeesExecution (OrthogonalFin hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) P R :=
  fun h => not_orthogonalFin_executed hMGU (h.mp (orthogonalFin_P_R hMGU))

/-- **The same counting classes**, in the direction opposite to #278's
(`BehavioursClassesExamples.not_orthogonalFinClasses`): `P ⊎ R` has no class, and `Ex(P) ⊎ R` has
infinitely many. -/
theorem lemma5_2_fails_classes :
    OrthogonalFinClasses S P R ∧
      ¬ OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU P S) R :=
  ⟨orthogonalFinClasses_P_R, not_orthogonalFinClasses_executed hMGU⟩

/-- **So `R` does not see them alike counting classes either.** -/
theorem not_seesExecution_classes :
    ¬ SeesExecution (OrthogonalFinClasses S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) P R :=
  fun h => not_orthogonalFinClasses_executed hMGU (h.mp orthogonalFinClasses_P_R)

/-- **The behaviour `{R}^⊥` for `⊥^fin`, on sets of entries**, every colour selected. -/
def finBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalFin hMGU S) (fun Ψ => Ψ = R)

/-- **Lemma 5.12 fails for `⊥^fin`, on sets of entries, on the ray-injective reconstruction**:
`{R}^⊥` is a behaviour, and it contains `P` but not `Ex(P)`. -/
theorem lemma5_12_fails :
    PreBehaviour.IsBehaviour (OrthogonalFin hMGU S) (finBehaviour hMGU) ∧
      finBehaviour hMGU P ∧ ¬ finBehaviour hMGU (rayInjectiveExecutionRaw hMGU P S) := by
  refine ⟨⟨_, rfl⟩, ?_, fun h => not_orthogonalFin_executed hMGU
    ((orthogonalFin_comm hMGU S R _).mp (h R rfl))⟩
  rintro _ rfl
  exact (orthogonalFin_comm hMGU S P R).mp (orthogonalFin_P_R hMGU)

/-- **The behaviour `{R}^⊥` for `⊥^fin`, counting classes.** -/
def finClassesBehaviour : PreBehaviour σ :=
  PreBehaviour.orthogonal (OrthogonalFinClasses S) (fun Ψ => Ψ = R)

/-- **The same counting classes**, in the direction opposite to #278's
(`BehavioursClassesExamples.finClasses_lemma5_12_fails`): `{R}^⊥` contains `P` but not `Ex(P)`. -/
theorem lemma5_12_fails_classes :
    PreBehaviour.IsBehaviour (OrthogonalFinClasses S) finClassesBehaviour ∧
      finClassesBehaviour P ∧ ¬ finClassesBehaviour (rayInjectiveExecutionRaw hMGU P S) := by
  refine ⟨⟨_, rfl⟩, ?_, fun h => not_orthogonalFinClasses_executed hMGU
    ((orthogonalFinClasses_comm S R _).mp (h R rfl))⟩
  rintro _ rfl
  exact (orthogonalFinClasses_comm S P R).mp orthogonalFinClasses_P_R

end Failures

/-! ## In the located universe, only H2 fails -/

section Universe

/-- **`P` and `R` normalise, counting classes**: each has one class (`P_class_eq`,
`ofList_class_eq`). -/
theorem normalisingClasses_P_R : NormalisingClasses S P ∧ NormalisingClasses S R :=
  ⟨⟨[Pclass], fun d => List.mem_singleton.mpr (P_class_eq d)⟩,
    ⟨[RayInjectiveCorrectSaturatedDiagram.single R_unlinked ⟨0, rfl⟩],
      fun d => List.mem_singleton.mpr (ofList_class_eq R_unlinked d)⟩⟩

/-- **`P` is not normalising (H2 fails)**: `K` lies in no correct saturated class (`class_no_K`). -/
theorem not_normalising : ¬ P.Normalising S := by
  intro h
  obtain ⟨d, δ, hδ, v, hv⟩ := h ⟨1, rfl⟩
  obtain ⟨iso⟩ := Quotient.exact (hδ.trans d.onRaw_class.symm)
  have hlabel : d.onRaw.presentation.map.vertex (iso.vertex.forward v) = 1 :=
    (iso.starLabel v).symm.trans hv
  exact class_no_K P_onlyKHasC d (v := iso.vertex.forward v) (by rw [hlabel]; rfl)

/-- **H1′ holds**, for any two selections: `P` is located for both
(`Locations.LocatedAt.renamesSelected`). -/
theorem renamesSelected (A B : Bool → Nat → Prop) : P.RenamesSelected A B :=
  Locations.LocatedAt.renamesSelected (locatedAt A P) (locatedAt B P)

/-- **The links split**: a link inside `P` is by `c`, a link from `P` to `R` is not, so it is by
`b`, `b′` or `e`, and `R` has no link inside. So no ray of `P` can be linked both inside `P` and to
`R`. -/
theorem links_split :
    (∀ {i j : Nat} (r : IndexedRay P i) (s : IndexedRay P j), Dual S r.value s.value →
      (∃ p, r.value = ray c p) ∧ ∃ q, s.value = ray c q) ∧
    (∀ {i j : Nat} (r : IndexedRay P i) (s : IndexedRay R j),
      (Dual S r.value s.value ∨ Dual S s.value r.value) → ¬ ∃ p, r.value = ray c p) ∧
    (DependencyEdge R S → False) := by
  refine ⟨fun r s hd => ?_, fun r s hd hc => ?_, R_unlinked⟩
  · obtain ⟨x, hx, hr⟩ := P_starsIn.ray_mem r
    obtain ⟨y, hy, hs⟩ := P_starsIn.ray_mem s
    rw [hr, hs] at hd
    obtain ⟨h1, h2⟩ := (by decide : ∀ x ∈ [listG, listK].flatten, ∀ y ∈ [listG, listK].flatten,
      Linked x y → x.1 = c ∧ y.1 = c) x hx y hy (dual_ray_iff.mp hd)
    exact ⟨⟨x.2, by rw [hr, h1]⟩, ⟨y.2, by rw [hs, h2]⟩⟩
  · obtain ⟨x, hx, hr⟩ := P_starsIn.ray_mem r
    obtain ⟨y, hy, hs⟩ := R_starsIn.ray_mem s
    obtain ⟨p, hp⟩ := hc
    have hxc : x.1 = c := (ray_injective (hr.symm.trans hp)).1
    rw [hr, hs] at hd
    have hl : Linked x y ∨ Linked y x := hd.imp dual_ray_iff.mp dual_ray_iff.mp
    exact (by decide : ∀ x ∈ [listG, listK].flatten, ∀ y ∈ [listR].flatten,
      (Linked x y ∨ Linked y x) → x.1 ≠ c) x hx y hy hl hxc

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **`P` and `R` normalise, on sets of entries.** -/
theorem normalisingEntries_P_R : NormalisingEntries hMGU S P ∧ NormalisingEntries hMGU S R :=
  ⟨finiteEntries_of_finiteClasses hMGU normalisingClasses_P_R.1,
    finiteEntries_of_finiteClasses hMGU normalisingClasses_P_R.2⟩

/-- **In #290's located universe `𝒰_L`, for the set `L` of all the locations, on sets of entries**:
`P`, `R` and `Ex(P)` are members; `P ⊥ R` holds and `Ex(P) ⊥ R` fails, for its relation `O_L`. -/
theorem located_universe :
    Λ.NormalisingEntriesAt hMGU S (fun _ => True) P ∧
      Λ.NormalisingEntriesAt hMGU S (fun _ => True) R ∧
      Λ.NormalisingEntriesAt hMGU S (fun _ => True) (rayInjectiveExecutionRaw hMGU P S) ∧
      Λ.OrthogonalFinAt hMGU S (fun _ => True) P R ∧
      ¬ Λ.OrthogonalFinAt hMGU S (fun _ => True) (rayInjectiveExecutionRaw hMGU P S) R := by
  obtain ⟨ε⟩ := execution_presentationEquivalent hMGU
  exact ⟨⟨(normalisingEntries_P_R hMGU).1, locatedAt S P⟩,
    ⟨(normalisingEntries_P_R hMGU).2, locatedAt S R⟩,
    ⟨((baseUniverse_normalisingEntries hMGU S).congr ε).mpr
      (finiteEntries_of_finiteClasses hMGU ⟨[Gclass], fun d => List.mem_singleton.mpr
        (ofList_class_eq Gc_unlinked d)⟩), locatedAt S _⟩,
    ⟨orthogonalFin_P_R hMGU, locatedAt S _⟩, fun h => not_orthogonalFin_executed hMGU h.1⟩

/-- **And counting classes.** -/
theorem located_universe_classes :
    Λ.NormalisingClassesAt S (fun _ => True) P ∧ Λ.NormalisingClassesAt S (fun _ => True) R ∧
      Λ.NormalisingClassesAt S (fun _ => True) (rayInjectiveExecutionRaw hMGU P S) ∧
      Λ.OrthogonalFinClassesAt S (fun _ => True) P R ∧
      ¬ Λ.OrthogonalFinClassesAt S (fun _ => True) (rayInjectiveExecutionRaw hMGU P S) R := by
  obtain ⟨ε⟩ := execution_presentationEquivalent hMGU
  exact ⟨⟨normalisingClasses_P_R.1, locatedAt S P⟩, ⟨normalisingClasses_P_R.2, locatedAt S R⟩,
    ⟨((baseUniverse_normalisingClasses S).congr ε).mpr
      ⟨[Gclass], fun d => List.mem_singleton.mpr (ofList_class_eq Gc_unlinked d)⟩, locatedAt S _⟩,
    ⟨orthogonalFinClasses_P_R, locatedAt S _⟩, fun h => not_orthogonalFinClasses_executed hMGU h.1⟩

end Universe

end TranscendentalSyntax.SourceStellar.StuckStarCounterexample
