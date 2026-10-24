import Calibration.SequentTestsExamples
import TranscendentalSyntax.ExecutionHeadRenaming
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.ProofStructureTensorPar
import TranscendentalSyntax.ProofStructureTestNormalisation

/-!
# Def 5.4 read literally, on `⊢ X⊥, X`

A calibration of the reading of ES2022 Def 5.4 that `SequentTests` takes (#216), against the
literal alternative (#135, the note in comment 6359709207, reading point 2; #216's review).
Def 5.4 sets `Test(⊢ Γ)^ϕ[v] := v☀` "where ℓ(v) is not an atomic formula", explaining that
"we reject the translation of atomic formulas because they depend upon a proof-structure S".
`SequentTests` removes only the axiom bullet's star, which depends on `S` through the address,
and keeps the conclusion stars. Here `v☀` is removed whole at an atomic vertex
(`sequentTestLiteral`), conclusion star included.

- **The literal test of `⊢ X⊥, X` is empty** (`axiom_sequentTestLiteral`): both formulas are
  atomic.
- **So the adapters link to nothing** (`literalT_unlinked`). Beside the literal test, the
  adapters of the axiom `(0, 1)` (`SequentTestsExamples.axiom_adapters`) have the rays
  `−t.p_v(X)` and `+c.q_w(g·X)`, and no two are dual for `{±c, ±t}`: an adapter's `+c`-ray has
  no `−c` partner, and its `−t`-ray no `+t` one.
- **The structure's test** (#198's Def 4.27) is `[−t.p₀(X), +c.p₀(g·X)] + [−t.p₁(X), +c.p₁(g·X)]
  + [−c.p₀(g·X), p₀(X)] + [−c.p₁(g·X), p₁(X)]` (`axiom_test`). Its rays have the one variable
  `X` (`testAx_oneVariable`), and each `c`-ray has one partner (`testAx_uniquePartners`),
  with the same colour-erased term (`testAx_equalLinked`). The class of the first atom's
  star with its conclusion's (`atomClass`, #202's component) has the free rays `−t.p₀(X)`
  and `p₀(X)` (`atom_freePort_iff`), so its entry is `[−t.p₀(X), p₀(X)]`
  (`atomClass_entry`, #209's lemma), an entry of the test's execution for `{±c, ±t}` too
  (`testAx_entry`, through #198's `test?_sameLinks`).
- **So, read literally, the sequent that Prop 5.7's proof takes, `⊢ X⊥, X` (`Γ := ∆`), admits
  no adapters, even up to a renaming of heads.** That refutes the proof's choice of sequent,
  not the proposition, which asks for some sequent and some constellation of adapters `Φ`
  (see Scope). The literal test of `⊢ X⊥, X` is empty, so every ray of
  `Test(⊢ X⊥, X)^ϕ ⊎ Φ` is one of `Φ`'s. An adapter's rays have opposite polarities to rays of
  the constellation (Def 5.6), so each has a colour: at its head for the library's adapters
  (`RawConstellation.IsAdapter`), and possibly only inside it, as Def 2.2 allows. Here a
  coloured ray is one with a colour anywhere (`Term.hasColour`), which covers both. For any
  constellation all of whose rays are coloured, every ray of every entry of its execution is
  coloured
  (`rayInjectiveExecution_hasSelectedColour`, in `ExecutedColours`): each is a ray of the
  constellation up to renaming, with the principal solution's terms substituted. The
  structure's test has an entry with the uncoloured root `p₀(X)`, and a renaming of heads
  (#215) keeps a root uncoloured. So no renaming makes one execution's entries the other's
  renamed, as #217's comparison does under `SequentTests`' reading: for every constellation of
  coloured rays in place of `Φ` and every selection on the sequent's side
  (`literal_prop_5_7_fails_coloured`), for every constellation of adapters
  (`literal_prop_5_7_fails_any_adapters`), and for the axiom's own adapters
  (`literal_prop_5_7_fails`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, with the
structure's test executed for `{±c, ±t}`. The sequent is `⊢ X⊥, X`, the one Prop 5.7's proof
takes (`Γ := ∆`). What is proved is that no constellation of coloured rays, adapters among
them, gives Prop 5.7's equality for that sequent. Prop 5.7 asks for some sequent as well, and
whether some other sequent and adapters give it is open: the literal test of a sequent with a
compound formula keeps that formula's conclusion star, whose root is uncoloured, so the
argument here does not apply. The literal reading is one reading of Def 5.4's wording, the
removal of the atomic vertices' stars, and these results say nothing against other
reconstructions of it. The literal reading is defined here only, to calibrate the choice;
`SequentTests` keeps its reading.
-/

namespace TranscendentalSyntax.MLL.SequentTestsLiteralExamples

open SourceStellar ProofStructure SequentTestsExamples

/-- **Def 5.4 read literally**: `v☀` is rejected whole at an atomic vertex, so an atomic
formula of `Γ` has no conclusion star either. -/
def sequentTestLiteral (Γ : List Formula) (ϕ : SequentVertex → Bool) :
    RawConstellation signature :=
  RawConstellation.ofList ((Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
    (Γ.zipIdx.filter fun ai => !ai.1.IsAtomic).map fun ai => conclusionVertexStar ai.2)

/-- **Read literally, the test of `⊢ X⊥, X` is empty.** -/
theorem axiom_sequentTestLiteral (ϕ : SequentVertex → Bool) :
    sequentTestLiteral axiomSequent ϕ = RawConstellation.ofList [] := rfl

/-- The adapters of the axiom `(0, 1)`. -/
def adaptersAx : RawConstellation signature :=
  RawConstellation.ofList [adapterStar (0 : Fin 2) [] (0, []), adapterStar (1 : Fin 2) [] (1, [])]

/-- The literal test beside the adapters. -/
def literalT (ϕ : SequentVertex → Bool) : RawConstellation signature :=
  (sequentTestLiteral axiomSequent ϕ).disjointUnion adaptersAx

/-- The head of a term, if any. -/
private def headOf : Term signature → Option (Head signature)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
private theorem dual_heads {A : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : signature.colourable k} {hk' : signature.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head signature)) → Term signature}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head signature)) → Term signature}
    (h : Dual A (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- The rays of an adapter: `−t.p_v(X)` and `+c.q_w(g·X)`. -/
private theorem adapter_ray {i : Nat} (r : IndexedRay adaptersAx i) :
    (∃ v : Fin 2, r.value = colouredWith .t false (located v X)) ∨
      ∃ w : SequentVertex, r.value = vertexRay true w := by
  obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray r
  rw [show r.value = s.2 k from hk]
  rcases List.mem_cons.mp hs with rfl | hs
  · by_cases h : k.val = 0
    · exact .inl ⟨0, by simp [adapterStar, binaryStar, h, pathTerm]⟩
    · exact .inr ⟨(0, []), by simp [adapterStar, binaryStar, h]⟩
  · obtain rfl := List.mem_singleton.mp hs
    by_cases h : k.val = 0
    · exact .inl ⟨1, by simp [adapterStar, binaryStar, h, pathTerm]⟩
    · exact .inr ⟨(1, []), by simp [adapterStar, binaryStar, h]⟩

/-- A ray of the literal test beside the adapters is an adapter's. -/
private theorem literalT_ray {ϕ : SequentVertex → Bool} {i : Nat} (r : IndexedRay (literalT ϕ) i) :
    (∃ v : Fin 2, r.value = colouredWith .t false (located v X)) ∨
      ∃ w : SequentVertex, r.value = vertexRay true w := by
  by_cases h : i % 2 = 0
  · have hf := r.found
    simp [literalT, RawConstellation.disjointUnion, h, axiom_sequentTestLiteral,
      RawConstellation.ofList] at hf
  · have hs : literalT ϕ i = adaptersAx (i / 2) := by
      simp [literalT, RawConstellation.disjointUnion, h]
    exact adapter_ray { count := r.count, star := r.star, found := hs ▸ r.found, index := r.index }

/-- **No two rays of the literal test beside the adapters are linked**, for `{±c, ±t}`: an
adapter's `+c`-ray has no `−c` partner, and its `−t`-ray no `+t` one. -/
theorem literalT_unlinked (ϕ : SequentVertex → Bool) :
    DependencyEdge (literalT ϕ) selectCT → False := by
  rintro ⟨i, j, r, s, hd⟩
  rcases literalT_ray r with ⟨v, hv⟩ | ⟨w, hw⟩ <;>
    rcases literalT_ray s with ⟨v', hv'⟩ | ⟨w', hw'⟩
  · rw [hv, hv'] at hd
    exact absurd (dual_heads hd).1 (by decide)
  · rw [hv, hw'] at hd
    exact absurd (dual_heads hd).2 (by decide)
  · rw [hw, hv'] at hd
    exact absurd (dual_heads hd).2 (by decide)
  · rw [hw, hw'] at hd
    exact absurd (dual_heads hd).1 (by decide)

/-! ## The structure's test -/

/-- The rays of the axiom's test (Def 4.27), by star and position: `[−t.p₀(X), +c.p₀(g·X)]`,
`[−t.p₁(X), +c.p₁(g·X)]`, `[−c.p₀(g·X), p₀(X)]` and `[−c.p₁(g·X), p₁(X)]`. -/
def tray : Nat → Nat → Term signature
  | 0, 0 => colouredWith .t false (located (0 : Fin 2) X)
  | 0, _ => coloured true (located (0 : Fin 2) gX)
  | 1, 0 => colouredWith .t false (located (1 : Fin 2) X)
  | 1, _ => coloured true (located (1 : Fin 2) gX)
  | 2, 0 => coloured false (located (0 : Fin 2) gX)
  | 2, _ => located (0 : Fin 2) X
  | _, 0 => coloured false (located (1 : Fin 2) gX)
  | _, _ => located (1 : Fin 2) X

/-- The axiom's test. -/
def testAx : RawConstellation signature := fun i =>
  if i < 4 then some ⟨2, fun j => tray i j.val⟩ else none

private theorem star_eq (i : Nat) :
    (⟨2, fun j => if j.val = 0 then tray i 0 else tray i 1⟩ : RawStar signature) =
      ⟨2, fun j => tray i j.val⟩ := by
  congr 1
  funext j
  have hj := j.isLt
  by_cases h : j.val = 0
  · simp [h]
  · have h1 : j.val = 1 := by omega
    simp [h1]

/-- **It is #198's test of the axiom `(0, 1)`.** -/
theorem axiom_test : axiomStructure.test? [] = some testAx := by
  have h : axiomStructure.test? [] = some (RawConstellation.ofList
      [binaryStar (tray 0 0) (tray 0 1), binaryStar (tray 1 0) (tray 1 1),
        binaryStar (tray 2 0) (tray 2 1), binaryStar (tray 3 0) (tray 3 1)]) := rfl
  rw [h]
  congr 1
  funext i
  by_cases h4 : i < 4
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      exact (congrArg some (star_eq _)).trans (by simp [testAx])
  · have hn : RawConstellation.ofList
        [binaryStar (tray 0 0) (tray 0 1), binaryStar (tray 1 0) (tray 1 1),
          binaryStar (tray 2 0) (tray 2 1), binaryStar (tray 3 0) (tray 3 1)] i = none := by
      simp [RawConstellation.ofList]
      omega
    rw [hn]
    simp [testAx, h4]

theorem testAx_of_lt {i : Nat} (hi : i < 4) : testAx i = some ⟨2, fun j => tray i j.val⟩ := by
  simp [testAx, hi]

/-- The ray at a star and a position. -/
def canon (i n : Nat) (hi : i < 4) (hn : n < 2) : IndexedRay testAx i :=
  { count := 2, star := fun j => tray i j.val, found := testAx_of_lt hi, index := ⟨n, hn⟩ }

/-- **Every ray is at a star below 4 and a position below 2.** -/
theorem tray_cases {i : Nat} (r : IndexedRay testAx i) :
    i < 4 ∧ r.index.val < 2 ∧ r.value = tray i r.index.val := by
  have hi : i < 4 := by
    by_cases h : i < 4
    · exact h
    · have hf := r.found
      simp [testAx, h] at hf
  have hc : r.count = 2 :=
    congrArg Sigma.fst (Option.some.inj (r.found.symm.trans (testAx_of_lt hi)))
  have hb : r.index.val < 2 := by omega
  exact ⟨hi, hb, IndexedRay.value_eq_of_position r (canon i r.index.val hi hb) rfl⟩

/-- The eight rays. -/
def RayKind (i n : Nat) : Prop := i < 4 ∧ n < 2

/-- The two links for `{±c}`, each atom's `+c`-ray to its conclusion's `−c`-ray, in either
orientation. -/
def LinkKind (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 1 ∧ j = 2 ∧ m = 0) ∨ (i = 2 ∧ n = 0 ∧ j = 0 ∧ m = 1) ∨
    (i = 1 ∧ n = 1 ∧ j = 3 ∧ m = 0) ∨ (i = 3 ∧ n = 0 ∧ j = 1 ∧ m = 1)

/-- A `t`-ray has no colour in `{±c}`. -/
private theorem not_selected_t (v : Fin 2) :
    ¬ HasSelectedColour selectC (colouredWith .t false (located v X)) := by
  rintro (h | ⟨_, h⟩)
  · change (4 : Nat) = 0 at h
    exact absurd h (by decide)
  · exact PlainTerm.not_hasSelectedColour (plainTerm_located v plainTerm_X) h

/-- A root has no colour. -/
private theorem not_selected_root {A : Bool → Nat → Prop} (v : Fin 2) :
    ¬ HasSelectedColour A (located v X) :=
  PlainTerm.not_hasSelectedColour (plainTerm_located v plainTerm_X)

/-- **Two rays are dual for `{±c}` exactly when they form one of the two links.** -/
theorem dual_iff_linkKind {i n j m : Nat} (hl : RayKind i n) (hr : RayKind j m) :
    Dual selectC (tray i n) (tray j m) ↔ LinkKind i n j m := by
  obtain ⟨hi, hn⟩ := hl
  obtain ⟨hj, hm⟩ := hr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hn' with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl <;> rcases hm' with rfl | rfl
  all_goals first
    | exact ⟨fun _ => by unfold LinkKind; decide, fun _ => dual_c true _⟩
    | exact ⟨fun _ => by unfold LinkKind; decide, fun _ => dual_c false _⟩
    | exact ⟨fun h => absurd (eq_not_of_dual_c h) (by decide),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_t _),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_t _),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_root _),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_root _),
        fun h => absurd h (by unfold LinkKind; decide)⟩

/-- Dual rays of the axiom's test form a link. -/
theorem linkKind_of_dual {i j : Nat} {r : IndexedRay testAx i} {s : IndexedRay testAx j}
    (hd : Dual selectC r.value s.value) : LinkKind i r.index.val j s.index.val := by
  obtain ⟨hi, hn, hrv⟩ := tray_cases r
  obtain ⟨hj, hm, hsv⟩ := tray_cases s
  rw [hrv, hsv] at hd
  exact (dual_iff_linkKind ⟨hi, hn⟩ ⟨hj, hm⟩).mp hd

/-- `g·X` has the variable `X`, and no other. -/
private theorem oneVariable_gX : gX.HasVar 0 ∧ ∀ z, gX.HasVar z → z = 0 := by
  refine ⟨⟨⟨1, by decide⟩, rfl⟩, fun z ⟨i, hi⟩ => ?_⟩
  by_cases h : i.val = 0
  · change (if i.val = 0 then gTerm else X).HasVar z at hi
    simp only [h, ite_true] at hi
    exact hi.elim fun j _ => Fin.elim0 j
  · change (if i.val = 0 then gTerm else X).HasVar z at hi
    simp only [h, ite_false] at hi
    exact hi.symm

/-- `p_v(t)` has exactly the variables of `t`. -/
private theorem oneVariable_located (v : Fin 2) {t : Term signature}
    (ht : t.HasVar 0 ∧ ∀ z, t.HasVar z → z = 0) :
    (located v t).HasVar 0 ∧ ∀ z, (located v t).HasVar z → z = 0 :=
  ⟨⟨⟨0, by rw [show (Head.plain (6 + 2 * v.val) : Head signature).arity =
      signature.arity (6 + 2 * v.val) from rfl, arity_located v]; exact Nat.one_pos⟩, ht.1⟩,
    fun z ⟨_, h⟩ => ht.2 z h⟩

/-- A coloured `±k.t` has exactly the variables of `t`. -/
private theorem oneVariable_colouredWith (k : Colour) (b : Bool) {t : Term signature}
    (ht : t.HasVar 0 ∧ ∀ z, t.HasVar z → z = 0) :
    (colouredWith k b t).HasVar 0 ∧ ∀ z, (colouredWith k b t).HasVar z → z = 0 :=
  ⟨⟨⟨0, by rw [show (Head.colour b k.symbol k.colourable : Head signature).arity =
      signature.arity k.symbol from rfl, arity_of_colourable k.colourable]; exact Nat.one_pos⟩,
      ht.1⟩,
    fun z ⟨_, h⟩ => ht.2 z h⟩

/-- `X` is the variable `X`. -/
private theorem oneVariable_X : X.HasVar 0 ∧ ∀ z, X.HasVar z → z = 0 :=
  ⟨rfl, fun _ h => h.symm⟩

/-- **Every ray of the axiom's test has the one variable `X`.** -/
theorem testAx_oneVariable : testAx.OneVariable := by
  intro i r
  obtain ⟨hi, hn, hv⟩ := tray_cases r
  rw [hv]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hn' with h | h <;> rw [h]
  · exact oneVariable_colouredWith .t false (oneVariable_located 0 oneVariable_X)
  · exact oneVariable_colouredWith .c true (oneVariable_located 0 oneVariable_gX)
  · exact oneVariable_colouredWith .t false (oneVariable_located 1 oneVariable_X)
  · exact oneVariable_colouredWith .c true (oneVariable_located 1 oneVariable_gX)
  · exact oneVariable_colouredWith .c false (oneVariable_located 0 oneVariable_gX)
  · exact oneVariable_located 0 oneVariable_X
  · exact oneVariable_colouredWith .c false (oneVariable_located 1 oneVariable_gX)
  · exact oneVariable_located 1 oneVariable_X

/-- **Its links join `+c.p_v(g·X)` and `−c.p_v(g·X)`, which have one colour-erased term.** -/
theorem testAx_equalLinked : testAx.EqualLinked selectC := by
  intro i j s s' hd
  have hk := linkKind_of_dual hd
  rw [(tray_cases s).2.2, (tray_cases s').2.2]
  rcases hk with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- Its stars are at `0` to `3`. -/
theorem testAx_supportBelow : testAx.SupportBelow 4 := by
  intro i hi
  by_cases h : i < 4
  · exact h
  · simp [testAx, h] at hi

/-- **Every `c`-ray has one partner.** -/
theorem testAx_uniquePartners : testAx.UniquePartners selectC := by
  intro i r hsel
  obtain ⟨hi, hn, hv⟩ := tray_cases r
  have hex : ∃ j m, j < 4 ∧ m < 2 ∧ LinkKind i r.index.val j m := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;> rcases hn' with h | h
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_t 0)
    · exact ⟨2, 0, by decide, by decide, by unfold LinkKind; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_t 1)
    · exact ⟨3, 0, by decide, by decide, by unfold LinkKind; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold LinkKind; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_root 0)
    · exact ⟨1, 1, by decide, by decide, by unfold LinkKind; omega⟩
    · rw [hv, h] at hsel
      exact absurd hsel (not_selected_root 1)
  obtain ⟨j, m, hj, hm, hk⟩ := hex
  refine ⟨j, canon j m hj hm, ?_, fun j' s' hd' => ?_⟩
  · rw [hv]
    exact (dual_iff_linkKind ⟨hi, hn⟩ ⟨hj, hm⟩).mpr hk
  · have hk' := linkKind_of_dual hd'
    change j' = j ∧ s'.index.val = m
    unfold LinkKind at hk hk'
    omega

/-- The star `0` is present. -/
theorem testAx_zero : (testAx 0).isSome := rfl

/-- The ray `−t.p₀(X)`, at star `0`. -/
def rayT0 : IndexedRay testAx 0 := canon 0 0 (by decide) (by decide)

/-- The root `p₀(X)`, at star `2`. -/
def rayRoot0 : IndexedRay testAx 2 := canon 2 1 (by decide) (by decide)

/-- **The class of the first atom and its conclusion**: #202's diagram of the component of
`[−t.p₀(X), +c.p₀(g·X)]`, correct by equal links. -/
noncomputable def atomClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw testAx) selectC :=
  testAx.componentClass testAx_supportBelow testAx_uniquePartners
    (RawConstellation.EqualLinked.renamingLinked testAx_equalLinked) ⟨0, testAx_zero⟩

/-- Its diagram. -/
noncomputable abbrev atomDiagram : DiagramOver (quotientOfRaw testAx) selectC :=
  presentedDiagramOver (testAx.componentDiagram 4 0 testAx_supportBelow testAx_uniquePartners
    testAx_zero)

theorem zero_mem : 0 ∈ testAx.component selectC 4 0 :=
  testAx.self_mem_component testAx_supportBelow testAx_zero

theorem two_mem : 2 ∈ testAx.component selectC 4 0 := by
  have hd : Dual selectC (canon 0 1 (by decide) (by decide)).value
      (canon 2 0 (by decide) (by decide)).value :=
    (dual_iff_linkKind (i := 0) (n := 1) (j := 2) (m := 0) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩).mpr (by unfold LinkKind; decide)
  exact testAx.mem_component_of_linked testAx_supportBelow zero_mem ⟨_, _, hd⟩

/-- The vertices of the atom's star and of its conclusion's. -/
noncomputable abbrev v0 : Fin (testAx.component selectC 4 0).length :=
  testAx.componentVertex 4 0 zero_mem
noncomputable abbrev v2 : Fin (testAx.component selectC 4 0).length :=
  testAx.componentVertex 4 0 two_mem

theorem label_v0 : atomDiagram.diagram.presentation.map.vertex v0 = 0 :=
  testAx.componentVertex_label zero_mem

theorem label_v2 : atomDiagram.diagram.presentation.map.vertex v2 = 2 :=
  testAx.componentVertex_label two_mem

theorem v0_ne_v2 : v0 ≠ v2 := by
  intro h
  have h' := congrArg atomDiagram.diagram.presentation.map.vertex h
  rw [label_v0, label_v2] at h'
  exact absurd h' (by decide)

/-- A ray at a star, as a ray at a vertex labelled by that star. -/
private def atLabel {i j : Nat} (h : j = i) (r : IndexedRay testAx i) : IndexedRay testAx j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- The rays of the component with no colour in `{±c}`. -/
private theorem unselected_ray {i : Nat} (r : IndexedRay testAx i)
    (hK : i ∈ testAx.component selectC 4 0) (h : ¬ HasSelectedColour selectC r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 2 ∧ r.index.val = 1) := by
  obtain ⟨hi, hn, hv⟩ := tray_cases r
  -- The component of `0` holds the stars `0` and `2` only: the other two link only with each other.
  have hcomp : i = 0 ∨ i = 2 := by
    obtain ⟨-, -, hreach⟩ := testAx.mem_component.mp hK
    have key : ∀ k, testAx.LinkReach selectC 0 k → k = 0 ∨ k = 2 := by
      intro k hk
      induction hk with
      | refl => exact .inl rfl
      | tail _ hl ih =>
          obtain ⟨r', s', hd⟩ := hl
          have hlk := linkKind_of_dual hd
          rcases ih with rfl | rfl <;> unfold LinkKind at hlk <;> omega
    exact key i hreach
  have hn' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hcomp with rfl | rfl <;> rcases hn' with h' | h' <;> rw [hv, h'] at h
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact .inr ⟨rfl, h'⟩

theorem eq_v0 {v : Fin (testAx.component selectC 4 0).length}
    (h : atomDiagram.diagram.presentation.map.vertex v = 0) : v = v0 :=
  testAx.component_vertex_inj (h.trans label_v0.symm)

theorem eq_v2 {v : Fin (testAx.component selectC 4 0).length}
    (h : atomDiagram.diagram.presentation.map.vertex v = 2) : v = v2 :=
  testAx.component_vertex_inj (h.trans label_v2.symm)

/-- **A port of the component's diagram is free exactly when it carries `−t.p₀(X)` or the
root `p₀(X)`.** -/
theorem atom_freePort_iff (p : RayPort atomDiagram.diagram.presentation.graph) :
    FreePort atomDiagram p ↔
      (p.vertex = v0 ∧ p.position = 0) ∨ (p.vertex = v2 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := atomDiagram.rawRayAtAvailablePort p hp.1
    have hsel := (testAx.componentDiagram_freePort_iff testAx_supportBelow
      testAx_uniquePartners testAx_zero p r hr).mp hp
    have hK : atomDiagram.diagram.presentation.map.vertex p.vertex ∈
        testAx.component selectC 4 0 := List.getElem_mem p.vertex.isLt
    rcases unselected_ray r hK hsel with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · exact .inl ⟨eq_v0 hi, hr ▸ hn⟩
    · exact .inr ⟨eq_v2 hi, hr ▸ hn⟩
  · rintro (⟨hv, hpos⟩ | ⟨hv, hpos⟩)
    · obtain ⟨w, k⟩ := p
      change w = v0 at hv
      change k = 0 at hpos
      subst hv hpos
      exact (testAx.componentDiagram_freePort_iff testAx_supportBelow testAx_uniquePartners
        testAx_zero ⟨v0, 0⟩ (atLabel label_v0 rayT0) rfl).mpr
        (not_selected_t 0)
    · obtain ⟨w, k⟩ := p
      change w = v2 at hv
      change k = 1 at hpos
      subst hv hpos
      exact (testAx.componentDiagram_freePort_iff testAx_supportBelow testAx_uniquePartners
        testAx_zero ⟨v2, 1⟩ (atLabel label_v2 rayRoot0) rfl).mpr
        (not_selected_root 0)

/-- The free port `−t.p₀(X)`. -/
noncomputable def portT :
    {p : RayPort atomDiagram.diagram.presentation.graph // FreePort atomDiagram p} :=
  ⟨⟨v0, 0⟩, (atom_freePort_iff _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `p₀(X)`. -/
noncomputable def portRoot :
    {p : RayPort atomDiagram.diagram.presentation.graph // FreePort atomDiagram p} :=
  ⟨⟨v2, 1⟩, (atom_freePort_iff _).mpr (.inr ⟨rfl, rfl⟩)⟩

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

open Classical in
/-- The two free ports, `−t.p₀(X)` first. -/
noncomputable def atomOrder :
    IndexBijection (Fin 2)
      {p : RayPort atomDiagram.diagram.presentation.graph // FreePort atomDiagram p} where
  forward j := if j.val = 0 then portT else portRoot
  backward p := if p.val.vertex = v0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm v0_ne_v2)
  rightInv p := by
    rcases (atom_freePort_iff p.val).mp p.property with ⟨hv, hpos⟩ | ⟨hv, hpos⟩
    · have hb : (if p.val.vertex = v0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hv h
      show (if (if p.val.vertex = v0 then (0 : Fin 2) else 1).val = 0 then portT else portRoot) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = v0 at hv
      change k = 0 at hpos
      subst hv hpos
      rfl
    · have hne : p.val.vertex ≠ v0 := hv ▸ Ne.symm v0_ne_v2
      have hb : (if p.val.vertex = v0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = v0 then (0 : Fin 2) else 1).val = 0 then portT else portRoot) = p
      rw [hb]
      obtain ⟨⟨w, k⟩, hp⟩ := p
      change w = v2 at hv
      change k = 1 at hpos
      subst hv hpos
      rfl

/-- The star `[−t.p₀(X), p₀(X)]`. -/
def starTRoot : RawStar signature := binaryStar (tray 0 0) (tray 2 1)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entry of the first atom's class is `[−t.p₀(X), p₀(X)]`**, with the uncoloured root
`p₀(X)`, by #209's lemma. -/
theorem atomClass_entry : rayInjectiveExecution hMGU atomClass = Quotient.mk _ starTRoot := by
  refine rayInjectiveExecution_oneVariable_eq hMGU atomDiagram rfl testAx_oneVariable
    testAx_equalLinked starTRoot.2 atomOrder fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · exact atomDiagram.freeRayValue_eq portT
      (atLabel label_v0 rayT0) rfl
  · exact atomDiagram.freeRayValue_eq portRoot
      (atLabel label_v2 rayRoot0) rfl

/-- **So `[−t.p₀(X), p₀(X)]` is an entry of the test's execution**, for `{±c, ±t}` as for
`{±c}`: the test has no `t`-link (#198's `test?_sameLinks`). -/
theorem testAx_entry : rayInjectiveExecutionEntries hMGU testAx selectCT (Quotient.mk _ starTRoot) := by
  have h := rayInjectiveExecutionEntries_reselect hMGU (test?_sameLinks axiom_test)
  change rayInjectiveExecutionEntries hMGU testAx (fun b f => selectC b f ∨ selectT b f)
    (Quotient.mk _ starTRoot)
  rw [h]
  exact ⟨atomClass, atomClass_entry hMGU⟩

/-! ## Prop 5.7 under the literal reading -/

/-- A term in which a colour occurs has a colour among all colours. -/
private theorem hasSelectedColour_of_hasColour {t : Term signature} (h : t.hasColour = true) :
    HasSelectedColour (fun _ _ => True) t := by
  induction t with
  | var x => cases h
  | app head args ih =>
      cases head with
      | plain f =>
          obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
          exact ⟨i, ih i hi⟩
      | colour p f hf => exact Or.inl trivial

/-- A ray of the literal test of `⊢ X⊥, X` beside `A` is a ray of `A`: that test is empty. -/
private theorem literal_ray {ϕ : SequentVertex → Bool} {A : RawConstellation signature}
    {i : Nat} (r : IndexedRay ((sequentTestLiteral axiomSequent ϕ).disjointUnion A) i) :
    ∃ r' : IndexedRay A (i / 2), r'.value = r.value := by
  by_cases h : i % 2 = 0
  · have hf := r.found
    simp [RawConstellation.disjointUnion, h, axiom_sequentTestLiteral,
      RawConstellation.ofList] at hf
  · have hs : (sequentTestLiteral axiomSequent ϕ).disjointUnion A i = A (i / 2) := by
      simp [RawConstellation.disjointUnion, h]
    exact ⟨{ count := r.count, star := r.star, found := hs ▸ r.found, index := r.index }, rfl⟩

/-- **Read literally, the sequent `⊢ X⊥, X` of Prop 5.7's proof admits no constellation of
coloured rays in place of the adapters, even up to a renaming of heads**, for every selection
`S` of the colours that the execution beside the test links. A coloured ray has a colour
anywhere in it (`Term.hasColour`), so rays with only internal colours count. The literal test of `⊢ X⊥, X` is empty, so every ray
of `Test(⊢ X⊥, X)^ϕ ⊎ A` is a ray of `A`, and coloured; so is every ray of every entry of its
execution (`rayInjectiveExecution_hasSelectedColour`). The structure's test has the entry
`[−t.p₀(X), p₀(X)]` (`testAx_entry`), and a renaming of heads keeps the root `p₀(X)`
uncoloured. So no renaming `μ` makes the entries of `Ex(Test(⊢ X⊥, X)^ϕ ⊎ A)` those of
`Ex(Φ_S^{test})` renamed. -/
theorem literal_prop_5_7_fails_coloured (ϕ : SequentVertex → Bool) (μ : HeadRenaming signature)
    (S : Bool → Nat → Prop) {A : RawConstellation signature}
    (hA : ∀ {i : Nat} (r : IndexedRay A i), r.value.hasColour = true) :
    ¬ ∀ s, rayInjectiveExecutionEntries hMGU
        ((sequentTestLiteral axiomSequent ϕ).disjointUnion A) S s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU testAx selectCT t ∧
        UnorderedAlphaStar.mapHeads μ t = s := by
  intro H
  obtain ⟨d, hd⟩ := (H _).mpr ⟨_, testAx_entry hMGU, rfl⟩
  have hc : ∀ {i : Nat} (r : IndexedRay ((sequentTestLiteral axiomSequent ϕ).disjointUnion A) i),
      HasSelectedColour (fun _ _ => True) r.value := fun r => by
    obtain ⟨r', hr'⟩ := literal_ray r
    exact hr' ▸ hasSelectedColour_of_hasColour (hA r')
  -- The second ray of the renamed entry is the renamed root `p₀(X)`, with no colour.
  obtain ⟨_, h⟩ := rayInjectiveExecution_hasSelectedColour hMGU hc d
    ((UnorderedAlphaStar.mapHeads_mk μ starTRoot).symm.trans hd.symm) ⟨1, Nat.one_lt_two⟩
  exact h

/-- **So no constellation of adapters in the library's sense works** (`RawConstellation.IsAdapter`,
Def 5.6 with colours at the rays' heads), whatever constellation `W` they adapt. Def 5.6's
adapters whose rays have only internal colours are covered by `literal_prop_5_7_fails_coloured`,
since each of their rays has a colour somewhere. `W` is
arbitrary because the readings differ on it: read literally, Def 5.6's adapters for the vehicle
`+t.Φ^ax_S` beside the test of `⊢ X⊥, X` adapt the vehicle alone, since that test is empty,
while the axiom's own adapters adapt the vehicle beside `SequentTests`' test
(`SequentTestsExamples.axiom_isAdapter`). -/
theorem literal_prop_5_7_fails_any_adapters (ϕ : SequentVertex → Bool)
    (μ : HeadRenaming signature) (S : Bool → Nat → Prop) {W A : RawConstellation signature}
    (hA : ∀ {i : Nat} {s : RawStar signature}, A i = some s → W.IsAdapter s) :
    ¬ ∀ s, rayInjectiveExecutionEntries hMGU
        ((sequentTestLiteral axiomSequent ϕ).disjointUnion A) S s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU testAx selectCT t ∧
        UnorderedAlphaStar.mapHeads μ t = s :=
  literal_prop_5_7_fails_coloured hMGU ϕ μ S fun r => by
    obtain ⟨p, f, hf, args, h⟩ := ((hA r.found).2 r.index).1
    have h' : r.value = .app (.colour p f hf) args := h
    rw [h']
    rfl

/-- **Read literally, the axiom's own adapters do not work for `⊢ X⊥, X`, even up to a renaming
of heads**: the case of `literal_prop_5_7_fails_coloured` for `{±c, ±t}` and the
adapters `adaptersAx`, whose rays are `−t.p_v(X)` and `+c.q_w(g·X)`. -/
theorem literal_prop_5_7_fails (ϕ : SequentVertex → Bool) (μ : HeadRenaming signature) :
    ¬ ∀ s, rayInjectiveExecutionEntries hMGU (literalT ϕ) selectCT s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU testAx selectCT t ∧
        UnorderedAlphaStar.mapHeads μ t = s :=
  literal_prop_5_7_fails_coloured hMGU ϕ μ selectCT fun r => by
    rcases adapter_ray r with ⟨v, hv⟩ | ⟨w, hw⟩
    · rw [hv]
      rfl
    · rw [hw]
      rfl

end TranscendentalSyntax.MLL.SequentTestsLiteralExamples
