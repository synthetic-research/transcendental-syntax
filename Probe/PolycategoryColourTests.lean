import Probe.PolycategoryAtomicTests

/-!
# Probe (research only, #58 C3): tests with coloured leaves, counted star by star (P9 d′, step 1)

Track P. The tests of the atomic experiment, at the leaves of any placement. Every result is
[Lean].

**The tests.** For a list `ls` of leaves with the members' signs `s`, and a colour `c ℓ ∈ {l, r}` at
each leaf:
- `colourStars ls s c`: one one-ray star `[∓ℓ(c ℓ)]` for each leaf, with the opposite of the
  member's sign and the constant `c ℓ` (`branchTerm`).
- `colourTest ls s c = blank ⊎ colourStars ls s c`, with `blank = [X]`, the star of its own of
  `T_sep`. For a placement `Θ`, `placedTest Θ c` uses its leaves (`leafList`) and signs.

**The counting, star by star** (`colour_noClass_iff`). For a constellation `Φ` whose rays are plain
or at the leaves, with the member's sign, each leaf held once (`ColourSide`):
- a test star of a leaf links only with the ray of `Φ` there, when its constant unifies with the
  payload (`colour_linkedRefs`);
- `colourStars ls s c ⊎ Φ` has **no class** exactly when every payload at a leaf unifies with the
  colour there, and every star of `Φ` is in **conflict** (`ConflictAt`): two of its rays at leaves
  of different colours have one variable for payload. Given the first part, the payloads are
  variables or the constants of their leaves (`var_or_eq_of_unifiable`), so a star has no class iff
  two of its leaves share a variable with different colours.
Each direction: a test star whose payload does not unify is isolated, hence a class
(`unifiable_of_colourNoClass`); a star without conflict is solved by one substitution, so it and its
test stars are a tree with a solution, hence a class (`conflict_of_colourNoClass`,
`not_noClass_of_starTree`, `noClass_part`); a star in conflict cannot be solved by the class's
substitution at that star (`colour_noClass`, `exists_centre_substitution`).
`blank_union_singleClass_iff`: beside `blank`, exactly one class says no class in the rest.

So (`orthogonal_colourTest_iff`, and for an admissible arrow `orthogonal_placedTest_iff`): `Φ`
passes a colour test exactly when its payloads unify with the colours and every star is in conflict.

**Auxiliary**: `splitEquiv`, `noClass_part` (a part closed under links); `presents_ofList` (a
constellation presents the list of variants of its stars); `starKeep_pair` (a star with exactly two
rays that are not plain, without its plain rays).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFormulaAssociativity (noClass_of_presentationEquiv)
open ProbeResidual (erasePlain keepRays ofFn_listStar)

/-! ## Parts of a constellation closed under links -/

section Parts

open Classical

variable {σ : Signature} {S : Bool → Nat → Prop} {R : RawConstellation σ} {P : Nat → Prop}

/-- **The stars of `R` at the indices in `P`**, the other indices having no star. -/
noncomputable def part (P : Nat → Prop) (R : RawConstellation σ) : RawConstellation σ :=
  fun j => if P j then R j else none

theorem part_of {j : Nat} (h : P j) : part P R j = R j := ite_eq_left h

theorem part_of_not {j : Nat} (h : ¬ P j) : part P R j = none := ite_eq_right h

theorem part_isSome {j : Nat} : (part P R j).isSome ↔ P j ∧ (R j).isSome := by
  by_cases h : P j
  · rw [part_of h]; simp [h]
  · rw [part_of_not h]; simp [h]

theorem part_rayRef {j p : Nat} : (part P R).rayRef j p = if P j then R.rayRef j p else none := by
  by_cases h : P j
  · simp only [RawConstellation.rayRef, part_of h, h, ↓reduceIte]
  · simp only [RawConstellation.rayRef, part_of_not h, h, ↓reduceIte]

/-- The index, in the union of the two parts, of the star `j`. -/
noncomputable def splitIndex (P : Nat → Prop) (j : Nat) : Nat := if P j then 2 * j else 2 * j + 1

theorem splitIndex_apply (P : Nat → Prop) (R : RawConstellation σ) (j : Nat) :
    (part P R).disjointUnion (part (fun j => ¬ P j) R) (splitIndex P j) = R j := by
  by_cases h : P j
  · rw [splitIndex, ite_eq_left h, RawConstellation.disjointUnion_even, part_of h]
  · rw [splitIndex, ite_eq_right h, RawConstellation.disjointUnion_odd,
      part_of (P := fun j => ¬ P j) h]

theorem splitIndex_div (P : Nat → Prop) (j : Nat) : splitIndex P j / 2 = j := by
  unfold splitIndex
  split <;> omega

theorem splitIndex_of_union {n : Nat}
    (h : ((part P R).disjointUnion (part (fun j => ¬ P j) R) n).isSome) :
    splitIndex P (n / 2) = n ∧ (R (n / 2)).isSome := by
  unfold RawConstellation.disjointUnion at h
  split at h
  · obtain ⟨hP, hR⟩ := part_isSome.mp h
    refine ⟨?_, hR⟩
    rw [splitIndex, ite_eq_left hP]
    omega
  · obtain ⟨hP, hR⟩ := part_isSome.mp h
    refine ⟨?_, hR⟩
    rw [splitIndex, ite_eq_right hP]
    omega

/-- **A constellation is its part in `P` and the rest.** -/
noncomputable def splitEquiv (P : Nat → Prop) (R : RawConstellation σ) :
    R.PresentationEquiv ((part P R).disjointUnion (part (fun j => ¬ P j) R)) :=
  RawConstellation.PresentationEquiv.ofOccurrences
    { forward := fun o => ⟨splitIndex P o.val, by rw [splitIndex_apply]; exact o.property⟩
      backward := fun o => ⟨o.val / 2, (splitIndex_of_union o.property).2⟩
      leftInv := fun o => Subtype.ext (splitIndex_div P o.val)
      rightInv := fun o => Subtype.ext (splitIndex_of_union o.property).1 } fun o => by
        have e := splitIndex_apply P R o.val
        refine Option.some.inj ?_
        rw [RawConstellation.starAt, RawConstellation.starAt, Option.some_get, Option.some_get]
        exact e.symm

/-- **A part closed under links has no class when the constellation has none.** -/
theorem noClass_part (hP : ∀ a b, R.LinkedRefs S a b → (P a.1 ↔ P b.1)) (h : R.NoClass S) :
    (part P R).NoClass S := fun d => by
  have hval : ∀ {Q : Nat → Prop} {i : Nat} (r : IndexedRay (part Q R) i),
      Q i ∧ R.rayRef i r.index.val = some r.value := fun {Q i} r => by
    have hr := r.rayRef_eq
    rw [part_rayRef] at hr
    by_cases hQ : Q i
    · rw [ite_eq_left hQ] at hr
      exact ⟨hQ, hr⟩
    · rw [ite_eq_right hQ] at hr
      cases hr
  have hNL : (part P R).NoLinkAcross (part (fun j => ¬ P j) R) S := fun r s => by
    obtain ⟨hr, er⟩ := hval r
    obtain ⟨hs, es⟩ := hval s
    exact ⟨fun hd => hs ((hP (_, r.index.val) (_, s.index.val) ⟨_, _, er, es, hd⟩).mp hr),
      fun hd => hs ((hP (_, r.index.val) (_, s.index.val) ⟨_, _, er, es, hd.symm⟩).mp hr)⟩
  exact noClass_of_presentationEquiv (splitEquiv P R) h
    (RayInjectiveCorrectSaturatedDiagram.inl _ hNL d)

end Parts

/-! ## A constellation presented by the list of its stars -/

section Lists

open Classical

variable {σ : Signature} {E : RawConstellation σ}

/-- **A constellation with one star presents that star**, up to a variant. -/
theorem presents_single {k : Nat} {s s' : RawStar σ} (hall : ∀ o : E.Occurrence, o.val = k)
    (hk : E k = some s') (g : s'.VariantMap s) :
    E.PresentationEquivalent (RawConstellation.ofList [s]) :=
  ⟨⟨⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨k, by rw [hk]; rfl⟩, fun o => Subtype.ext (hall o).symm,
    fun o => Subtype.ext (by
      have := RawConstellation.ofList_isSome_iff.mp o.property
      simp only [List.length_singleton] at this
      show 0 = o.val
      omega)⟩, fun o =>
    (RawStar.VariantMap.ofEq (Option.some.inj ((Option.some_get o.property).trans
      (by rw [hall o, hk])))).trans g⟩⟩

/-- **A constellation with the stars at the indices `l` presents the list of their variants.** -/
theorem presents_ofList : ∀ (l : List (Nat × RawStar σ)), (l.map Prod.fst).Nodup →
    ∀ {E : RawConstellation σ}, (∀ j, (E j).isSome ↔ j ∈ l.map Prod.fst) →
      (∀ e ∈ l, ∃ s', E e.1 = some s' ∧ Nonempty (s'.VariantMap e.2)) →
        E.PresentationEquivalent (RawConstellation.ofList (l.map Prod.snd))
  | [], _, E, hall, _ => by
      have hno : ∀ o : E.Occurrence, False := fun o => by
        have := (hall o.val).mp o.property
        simp at this
      have hno' : ∀ o : (RawConstellation.ofList ([] : List (RawStar σ))).Occurrence, False :=
        fun o => by
          have := RawConstellation.ofList_isSome_iff.mp o.property
          simp at this
      exact ⟨⟨⟨fun o => (hno o).elim, fun o => (hno' o).elim, fun o => (hno o).elim,
        fun o => (hno' o).elim⟩, fun o => (hno o).elim⟩⟩
  | e :: l, hnd, E, hall, hst => by
      rw [List.map_cons, List.nodup_cons] at hnd
      let P : Nat → Prop := (· = e.1)
      obtain ⟨s', hs', g⟩ := hst e List.mem_cons_self
      obtain ⟨g⟩ := g
      have he₁ : (part P E).PresentationEquivalent (RawConstellation.ofList [e.2]) := by
        refine presents_single (k := e.1) (s' := s') (fun o => (part_isSome.mp o.property).1) ?_ g
        rw [part_of (P := P) (j := e.1) rfl]
        exact hs'
      have he₂ : (part (fun j => ¬ P j) E).PresentationEquivalent
          (RawConstellation.ofList (l.map Prod.snd)) := by
        refine presents_ofList l hnd.2 (fun j => ?_) (fun e' he' => ?_)
        · rw [part_isSome, hall]
          rw [List.map_cons, List.mem_cons]
          constructor
          · rintro ⟨hj, hj' | hj'⟩
            · exact absurd hj' hj
            · exact hj'
          · exact fun hj => ⟨fun hj' => hnd.1 (hj' ▸ hj), .inr hj⟩
        · obtain ⟨s'', hs'', g''⟩ := hst e' (List.mem_cons_of_mem _ he')
          refine ⟨s'', ?_, g''⟩
          have hne : ¬ P e'.1 := fun hj => hnd.1 (hj ▸ List.mem_map_of_mem he')
          rw [part_of hne]
          exact hs''
      obtain ⟨f₁⟩ := he₁
      obtain ⟨f₂⟩ := he₂
      exact ⟨(splitEquiv P E).trans ((f₁.disjointUnion f₂).trans
        (RawConstellation.ofListAppend [e.2] (l.map Prod.snd)).symm)⟩

/-- **A star with exactly two rays that are not plain**, kept without its plain rays, is the
two-ray star of them. -/
theorem starKeep_pair {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) {p₀ p₁ : Nat} {r₀ r₁ : Term signature}
    (e₀ : Φ.rayRef k p₀ = some r₀) (e₁ : Φ.rayRef k p₁ = some r₁) (h₀ : ¬ PlainTerm r₀)
    (h₁ : ¬ PlainTerm r₁) (hne : r₀ ≠ r₁)
    (hall : ∀ {p : Nat} {x : Term signature}, Φ.rayRef k p = some x → ¬ PlainTerm x →
      (p = p₀ ∧ x = r₀) ∨ (p = p₁ ∧ x = r₁)) :
    Nonempty ((starKeep (fun t => ¬ PlainTerm t) s).VariantMap (binaryStar r₀ r₁)) := by
  have at_ : ∀ {p t}, Φ.rayRef k p = some t → t ∈ List.ofFn s.2 := fun {p t} hp => by
    rw [rayRef_of_star hs] at hp
    split at hp
    · exact List.mem_ofFn.mpr ⟨_, Option.some.inj hp⟩
    · cases hp
  let q : Term signature → Bool := fun t => @decide (¬ PlainTerm t) (Classical.propDecidable _)
  have hq : ∀ t, q t = true ↔ ¬ PlainTerm t := fun t =>
    @decide_eq_true_iff _ (Classical.propDecidable _)
  have hmem : ∀ a, a ∈ (List.ofFn s.2).filter q ↔ a ∈ [r₀, r₁] := fun a => by
    rw [List.mem_filter, hq]
    constructor
    · rintro ⟨ha, hn⟩
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ha
      rcases hall (p := p.val) (by rw [rayRef_of_star hs, dite_eq_left p.isLt]) hn with
        ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp
    · intro ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨at_ e₀, h₀⟩
      · rw [List.mem_singleton.mp ha]
        exact ⟨at_ e₁, h₁⟩
  have hnd : ((List.ofFn s.2).filter q).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_filter, List.pairwise_iff_getElem]
    intro a b ha hb hab hna hnb he
    rw [List.getElem_ofFn] at hna hnb he
    rw [List.getElem_ofFn] at he
    have ra : Φ.rayRef k a = some (s.2 ⟨a, by simpa using ha⟩) := by
      rw [rayRef_of_star hs, dite_eq_left]
    have rb : Φ.rayRef k b = some (s.2 ⟨b, by simpa using hb⟩) := by
      rw [rayRef_of_star hs, dite_eq_left]
    rcases hall ra ((hq _).mp hna) with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ <;>
      rcases hall rb ((hq _).mp hnb) with ⟨rfl, eb⟩ | ⟨rfl, eb⟩
    · omega
    · exact hne (ea.symm.trans (he.trans eb))
    · exact hne (eb.symm.trans (he.symm.trans ea))
    · omega
  have hnd' : [r₀, r₁].Nodup := by
    simp [List.Nodup, List.pairwise_cons]
    exact hne
  obtain ⟨g⟩ : Nonempty ((starKeep (fun t => ¬ PlainTerm t) s).VariantMap (binaryStar r₀ r₁)) := by
    refine RawStar.nonempty_variantMap_of_perm ?_
    rw [← listStar_pair, ofFn_listStar]
    unfold starKeep
    rw [ofFn_listStar]
    exact (List.perm_ext_iff_of_nodup hnd hnd').mpr hmem
  exact ⟨g⟩

/-- **The two-ray star of one variable at two sites is a variant of the same star with `X`.** -/
theorem binaryStar_rename (b b' : Bool) (ℓ ℓ' : StableSite) (x : Nat) :
    Nonempty ((binaryStar (siteRay b ℓ (.var x)) (siteRay b' ℓ' (.var x))).VariantMap
      (binaryStar (siteRay b ℓ X) (siteRay b' ℓ' X))) := by
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(x, 0)] (by simp)
  have hx : ρ.forward x = 0 := hρ _ (List.mem_singleton_self _)
  refine ⟨⟨IndexBijection.identity _, ρ, fun j => ?_⟩⟩
  match j with
  | ⟨0, _⟩ => exact congrArg (siteRay b ℓ) (congrArg Term.var hx)
  | ⟨1, _⟩ => exact congrArg (siteRay b' ℓ') (congrArg Term.var hx)

end Lists

/-! ## A star of its own, and the stars a class has a vertex at -/

section Classes

open Classical

variable {σ : Signature} {B : Bool → Nat → Prop}

/-- **A star of its own turns one class into no class**: exactly one class beside the blank star
means no class in the rest. -/
theorem blank_union_singleClass_iff (X Φ : RawConstellation signature) :
    ((blank.disjointUnion X).disjointUnion Φ).SingleClass selectStable ↔
      (X.disjointUnion Φ).NoClass selectStable := by
  have hb : blank.SingleClass selectStable := (blank_oneClass (L := L₀)).2
  obtain ⟨d, -⟩ := id hb
  have e := RawConstellation.disjointUnion_assoc blank X Φ
  constructor
  · intro h
    rcases (singleClass_disjointUnion_iff (blank_noLinkAcross _)).mp
      (RawConstellation.SingleClass.of_presentationEquiv e h) with ⟨-, hn⟩ | ⟨hn, -⟩
    · exact hn
    · exact (hn d).elim
  · intro h
    exact RawConstellation.SingleClass.of_presentationEquiv e.symm
      ((singleClass_disjointUnion_iff (blank_noLinkAcross _)).mpr (.inl ⟨hb, h⟩))

/-- **A class has a vertex over a star of `C`**, when every star reaches one, and its solution
solves the links of that star: the argument of
`RayInjectiveCorrectSaturatedDiagram.exists_vertexSubstitution_solving_links`, for a set of
stars. -/
theorem exists_centre_substitution {Φ : RawConstellation σ} (hone : Φ.AtMostOnePartner B)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) (C : Nat → Prop)
    (hreach : ∀ o' : Φ.Occurrence, ∃ o, C o ∧ Φ.LinkReach B o'.val o) :
    ∃ o, C o ∧ ∃ α : Nat → Term σ, ∀ p x j q y, Φ.rayRef o p = some x → Φ.rayRef j q = some y →
      Dual B x y → ∃ β : Nat → Term σ,
        Term.subst α (Term.underlying x) = Term.subst β (Term.underlying y) := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  obtain ⟨o, ho, hr⟩ := hreach ⟨_, hocc⟩
  obtain ⟨w, hw⟩ := PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl hr
  refine ⟨o, ho, fun z => ScopedTerm.forget (θ w z), fun p x j q y hx hy hd => ?_⟩
  rw [← hw] at hx
  obtain ⟨w', -, e⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx hy hd
  exact ⟨_, e⟩

/-- **A part closed under links that is a star with one-ray stars around it, solved by one
substitution of the middle star, has a class.** The part `P` contains `o`; each of its links joins
`o` to another star, where it has one position; every star of `P` links to `o`; and `μ` solves
the links of `o`, the other ends taking the identity substitution. -/
theorem not_noClass_of_starTree {R : RawConstellation signature} {N : Nat}
    (hN : R.SupportBelow N) (hone : R.AtMostOnePartner selectStable) {o : Nat}
    (ho : (R o).isSome) {P : Nat → Prop} (hPo : P o)
    (hP : ∀ a b, R.LinkedRefs selectStable a b → (P a.1 ↔ P b.1))
    (hends : ∀ a b, R.LinkedRefs selectStable a b → P a.1 →
      (a.1 = o ∧ b.1 ≠ o) ∨ (a.1 ≠ o ∧ b.1 = o))
    (hleaf : ∀ a b a' b', R.LinkedRefs selectStable a b → R.LinkedRefs selectStable a' b' →
      P a.1 → a.1 ≠ o → a'.1 = a.1 → a = a')
    (hlink : ∀ j, P j → j ≠ o → (R j).isSome → ∃ a b, R.LinkedRefs selectStable a b ∧
      a.1 = o ∧ b.1 = j)
    (μ : Nat → Term signature) (hμ : ∀ p x j q y, R.rayRef o p = some x →
      R.rayRef j q = some y → Dual selectStable x y →
        Term.subst μ (Term.underlying x) = Term.underlying y) :
    ¬ R.NoClass selectStable := by
  intro hno
  let R' := part P R
  have hNL : R'.NoClass selectStable := noClass_part hP hno
  have lift : ∀ a b, R'.LinkedRefs selectStable a b →
      R.LinkedRefs selectStable a b ∧ P a.1 ∧ P b.1 := by
    rintro a b ⟨x, y, hx, hy, hd⟩
    rw [part_rayRef] at hx hy
    split at hx
    · split at hy
      · exact ⟨⟨x, y, hx, hy, hd⟩, by assumption, by assumption⟩
      · cases hy
    · cases hx
  have back : ∀ {a b}, R.LinkedRefs selectStable a b → P a.1 → P b.1 →
      R'.LinkedRefs selectStable a b := by
    rintro a b ⟨x, y, hx, hy, hd⟩ ha hb
    exact ⟨x, y, by rw [part_rayRef, ite_eq_left ha]; exact hx,
      by rw [part_rayRef, ite_eq_left hb]; exact hy, hd⟩
  have hsup : R'.SupportBelow N := fun j hj => hN j (part_isSome.mp hj).2
  have hone' : R'.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hb hc =>
      RawConstellation.atMostOnePartner_iff_linked.mp hone a b c (lift _ _ hb).1 (lift _ _ hc).1
  let ρ : Nat → Nat := fun j => if j = o then 0 else 1
  have hρ : ∀ {a b}, R'.LinkedRefs selectStable a b →
      (a.1 = o ∧ b.1 ≠ o) ∨ (a.1 ≠ o ∧ b.1 = o) := fun {a b} h =>
    hends a b (lift _ _ h).1 (lift _ _ h).2.1
  let κ : Nat → Nat → Term signature := fun j => if j = o then μ else Term.var
  have κ_o : κ o = μ := ite_eq_left rfl
  have κ_ne : ∀ {j}, j ≠ o → κ j = Term.var := fun h => ite_eq_right h
  have hκ : R'.LinksSolvedBySubstitutions selectStable κ := by
    intro i j r s hd
    have hl : R'.LinkedRefs selectStable (i, r.index.val) (j, s.index.val) :=
      ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
    obtain ⟨⟨x, y, hx, hy, hd'⟩, hPi, hPj⟩ := lift _ _ hl
    have hrx : R.rayRef i r.index.val = some r.value := by
      have := r.rayRef_eq
      rw [part_rayRef, ite_eq_left hPi] at this
      exact this
    have hsx : R.rayRef j s.index.val = some s.value := by
      have := s.rayRef_eq
      rw [part_rayRef, ite_eq_left hPj] at this
      exact this
    rcases hρ hl with ⟨ho', hne⟩ | ⟨hne, ho'⟩
    · have ho'' : i = o := ho'
      subst ho''
      rw [κ_o, κ_ne hne, Term.subst_var]
      exact hμ _ _ _ _ _ hrx hsx hd
    · have ho'' : j = o := ho'
      subst ho''
      rw [κ_ne hne, κ_o, Term.subst_var]
      exact (hμ _ _ _ _ _ hsx hrx hd.symm).symm
  have hSC : R'.SingleClass selectStable :=
    singleClass_of_solvedRankedTree hsup hone' ρ (fun i p j q h => ?_) ?_
      (part_isSome.mpr ⟨hPo, ho⟩) ?_ hκ
  · obtain ⟨d, -⟩ := hSC
    exact hNL d
  · rcases hρ h with ⟨ho', hne⟩ | ⟨hne, ho'⟩
    · refine .inl ?_
      show (if j = o then 0 else 1) = (if i = o then 0 else 1) + 1
      rw [ite_eq_left ho', ite_eq_right hne]
    · refine .inr ?_
      show (if i = o then 0 else 1) = (if j = o then 0 else 1) + 1
      rw [ite_eq_right hne, ite_eq_left ho']
  · intro i p q j p' k q' h h' hj hk
    have hi : i ≠ o := fun e => by
      have hρo : ρ o = 0 := ite_eq_left rfl
      rw [e, hρo] at hj
      exact Nat.not_lt_zero _ hj
    have e := hleaf (i, p) (j, p') (i, q) (k, q') (lift _ _ h).1 (lift _ _ h').1
      (lift _ _ h).2.1 hi rfl
    exact congrArg Prod.snd e
  · intro o'
    by_cases ho' : o'.val = o
    · rw [ho']
      exact .refl
    · obtain ⟨hPj, hRj⟩ := part_isSome.mp o'.property
      obtain ⟨a, b, hab, rfl, e⟩ := hlink _ hPj ho' hRj
      have hl := back hab hPo (by rw [e]; exact hPj)
      rw [← e]
      exact .single (RawConstellation.linked_of_rayRef hl.choose_spec.choose_spec.1
        hl.choose_spec.choose_spec.2.1 hl.choose_spec.choose_spec.2.2)

end Classes

/-! ## The colour tests -/

section Tests

open Classical

/-- **The test stars of the leaves `ls`**: at each leaf `ℓ`, the one-ray star with the opposite of
the sign `s ℓ` and the constant `c ℓ`. -/
def colourStars (ls : List StableSite) (s : StableSite → Bool) (c : StableSite → Branch) :
    RawConstellation signature :=
  RawConstellation.ofList (ls.map fun ℓ => unaryStar (siteRay (!s ℓ) ℓ (branchTerm (c ℓ))))

/-- **The colour test**: a star of its own, and the test stars of the leaves. -/
def colourTest (ls : List StableSite) (s : StableSite → Bool) (c : StableSite → Branch) :
    RawConstellation signature :=
  blank.disjointUnion (colourStars ls s c)

theorem colourStars_rayRef {ls : List StableSite} {s : StableSite → Bool} {c : StableSite → Branch}
    {i p : Nat} {x : Term signature} :
    (colourStars ls s c).rayRef i p = some x ↔
      ∃ ℓ, ls[i]? = some ℓ ∧ p = 0 ∧ x = siteRay (!s ℓ) ℓ (branchTerm (c ℓ)) := by
  have hst : (colourStars ls s c) i =
      (ls[i]?).map fun ℓ => unaryStar (siteRay (!s ℓ) ℓ (branchTerm (c ℓ))) := by
    show (ls.map _)[i]? = _
    rw [List.getElem?_map]
  cases hi : ls[i]? with
  | none =>
      simp only [RawConstellation.rayRef, hst, hi, Option.map_none]
      constructor
      · intro h
        cases h
      · rintro ⟨ℓ, h, -⟩
        cases h
  | some ℓ =>
      simp only [RawConstellation.rayRef, hst, hi, Option.map_some, unaryStar]
      constructor
      · intro h
        split at h
        · rename_i hp
          refine ⟨ℓ, rfl, by omega, (Option.some.inj h).symm⟩
        · cases h
      · rintro ⟨ℓ', h, rfl, rfl⟩
        cases h
        simp

theorem colourStars_isSome {ls : List StableSite} {s : StableSite → Bool}
    {c : StableSite → Branch} {i : Nat} :
    ((colourStars ls s c) i).isSome ↔ ∃ ℓ, ls[i]? = some ℓ := by
  show ((ls.map fun ℓ => unaryStar (siteRay (!s ℓ) ℓ (branchTerm (c ℓ))))[i]?).isSome ↔ _
  rw [List.getElem?_map, Option.isSome_map, Option.isSome_iff_exists]

/-- **What the test reads of a constellation**: rays that are plain or at the leaves, with the
member's sign, each leaf held once, and no other star. -/
structure ColourSide (ls : List StableSite) (s : StableSite → Bool)
    (Φ : RawConstellation signature) : Prop where
  nodup : ls.Nodup
  support : ∃ N, Φ.SupportBelow N
  shape : ∀ {k p : Nat} {x : Term signature}, Φ.rayRef k p = some x → PlainTerm x ∨
    ∃ ℓ t, ℓ ∈ ls ∧ PlainTerm t ∧ x = siteRay (s ℓ) ℓ t
  unique : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) → Φ.rayRef k' p' = some (siteRay (s ℓ) ℓ t') →
      (k, p) = (k', p')
  held : ∀ ℓ ∈ ls, ∃ k p t, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)

variable {ls : List StableSite} {s : StableSite → Bool} {c : StableSite → Branch}
  {Φ : RawConstellation signature}

/-- The rays of the union: those of the test stars at even indices, those of `Φ` at odd ones. -/
theorem colourUnion_even {i p : Nat} :
    ((colourStars ls s c).disjointUnion Φ).rayRef (2 * i) p = (colourStars ls s c).rayRef i p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * i / 2 = i by omega]

theorem colourUnion_odd {k p : Nat} :
    ((colourStars ls s c).disjointUnion Φ).rayRef (2 * k + 1) p = Φ.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]

/-- **The links of the union**: between the test star of a leaf and the ray of `Φ` there, when
the constant unifies with the payload. -/
theorem colour_linkedRefs (h : ColourSide ls s Φ) {a b : Nat × Nat}
    (hl : ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b) :
    ∃ i k p ℓ t, ls[i]? = some ℓ ∧ Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) ∧ PlainTerm t ∧
      Unifiable (branchTerm (c ℓ)) t ∧ ((a = (2 * i, 0) ∧ b = (2 * k + 1, p)) ∨
        (a = (2 * k + 1, p) ∧ b = (2 * i, 0))) := by
  obtain ⟨x, y, hx, hy, hd⟩ := hl
  have kind : ∀ {n q : Nat} {z : Term signature},
      ((colourStars ls s c).disjointUnion Φ).rayRef n q = some z →
        (∃ i ℓ, n = 2 * i ∧ q = 0 ∧ ls[i]? = some ℓ ∧ z = siteRay (!s ℓ) ℓ (branchTerm (c ℓ))) ∨
          (∃ k, n = 2 * k + 1 ∧ Φ.rayRef k q = some z) := fun {n q z} hz => by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [show n = 2 * (n / 2) by omega, colourUnion_even] at hz
      obtain ⟨ℓ, h1, h2, h3⟩ := colourStars_rayRef.mp hz
      exact .inl ⟨n / 2, ℓ, by omega, h2, h1, h3⟩
    · rw [show n = 2 * (n / 2) + 1 by omega, colourUnion_odd] at hz
      exact .inr ⟨n / 2, by omega, hz⟩
  have test : ∀ {i : Nat} {ℓ ℓ' : StableSite} {t : Term signature}, ls[i]? = some ℓ →
      PlainTerm t → Dual selectStable (siteRay (!s ℓ) ℓ (branchTerm (c ℓ)))
        (siteRay (s ℓ') ℓ' t) → ℓ = ℓ' ∧ Unifiable (branchTerm (c ℓ)) t := fun hi ht hd => by
    obtain ⟨-, e, hu⟩ := (dual_siteRay_iff (plainTerm_branchTerm _) ht).mp hd
    exact ⟨e, hu⟩
  rcases kind hx with ⟨i, ℓ, ha, ha', hi, rfl⟩ | ⟨k, ha, hk⟩ <;>
    rcases kind hy with ⟨i', ℓ', hb, hb', hi', rfl⟩ | ⟨k', hb, hk'⟩
  · exact absurd ((dual_siteRay_iff (plainTerm_branchTerm _) (plainTerm_branchTerm _)).mp hd)
      (fun e => by
        obtain ⟨e₁, rfl, -⟩ := e
        cases hs : s ℓ <;> simp [hs] at e₁)
  · rcases h.shape hk' with hp | ⟨ℓ', t, hℓ', ht, rfl⟩
    · exact absurd hd (not_dual_plain_right hp)
    · obtain ⟨rfl, hu⟩ := test hi ht hd
      exact ⟨i, k', _, ℓ, t, hi, hk', ht, hu,
        .inl ⟨Prod.ext ha (by simpa using ha'), Prod.ext hb rfl⟩⟩
  · rcases h.shape hk with hp | ⟨ℓ, t, hℓ, ht, rfl⟩
    · exact absurd hd (not_dual_plain_left hp)
    · obtain ⟨rfl, hu⟩ := test hi' ht hd.symm
      exact ⟨i', k, _, ℓ', t, hi', hk, ht, hu,
        .inr ⟨Prod.ext ha rfl, Prod.ext hb (by simpa using hb')⟩⟩
  · rcases h.shape hk with hp | ⟨ℓ, t, hℓ, ht, rfl⟩
    · exact absurd hd (not_dual_plain_left hp)
    · rcases h.shape hk' with hp | ⟨ℓ', t', hℓ', ht', rfl⟩
      · exact absurd hd (not_dual_plain_right hp)
      · obtain ⟨e₁, rfl, -⟩ := (dual_siteRay_iff ht ht').mp hd
        cases hs : s ℓ <;> simp [hs] at e₁

/-- The converse: a constant that unifies with the payload is linked to it. -/
theorem colour_linked {i k p : Nat} {ℓ : StableSite} {t : Term signature} (hi : ls[i]? = some ℓ)
    (hk : Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)) (ht : PlainTerm t)
    (hu : Unifiable (branchTerm (c ℓ)) t) :
    ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable (2 * i, 0) (2 * k + 1, p) :=
  ⟨_, _, by rw [colourUnion_even]; exact colourStars_rayRef.mpr ⟨ℓ, hi, rfl, rfl⟩,
    by rw [colourUnion_odd]; exact hk,
    (dual_siteRay_iff (plainTerm_branchTerm _) ht).mpr ⟨rfl, rfl, hu⟩⟩

theorem getElem?_unique {i i' : Nat} {ℓ : StableSite} (h : ls.Nodup) (hi : ls[i]? = some ℓ)
    (hi' : ls[i']? = some ℓ) : i = i' :=
  (h.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1).mp (hi.trans hi'.symm)

theorem colour_atMostOnePartner (h : ColourSide ls s Φ) :
    ((colourStars ls s c).disjointUnion Φ).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_linked.mpr fun a b d hb hd => by
    obtain ⟨i, k, p, ℓ, t, hi, hk, -, -, (⟨ea, eb⟩ | ⟨ea, eb⟩)⟩ := colour_linkedRefs h hb <;>
      obtain ⟨i', k', p', ℓ', t', hi', hk', -, -, (⟨ea', eb'⟩ | ⟨ea', eb'⟩)⟩ :=
        colour_linkedRefs h hd
    · have e : i = i' := by have := congrArg Prod.fst (ea.symm.trans ea'); simp only at this; omega
      subst e
      obtain rfl : ℓ = ℓ' := Option.some.inj (hi.symm.trans hi')
      have := h.unique hk hk'
      rw [eb, eb']
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨by omega, this.2⟩
    · have := congrArg Prod.fst (ea.symm.trans ea')
      simp only at this
      omega
    · have := congrArg Prod.fst (ea.symm.trans ea')
      simp only at this
      omega
    · have hkp : (2 * k + 1, p) = (2 * k' + 1, p') := ea.symm.trans ea'
      have hk₀ : k = k' := by have := congrArg Prod.fst hkp; simp only at this; omega
      have hp₀ : p = p' := by have := congrArg Prod.snd hkp; simpa using this
      subst hk₀ hp₀
      obtain ⟨rfl, -⟩ : ℓ = ℓ' ∧ True := by
        have := Option.some.inj (hk.symm.trans hk')
        exact ⟨(siteRay_inj this).2.1, trivial⟩
      have e := getElem?_unique h.nodup hi hi'
      subst e
      exact eb.trans eb'.symm

/-- **A star of `Φ` is in conflict** when two of its rays are at leaves of different colours and
have one variable for payload. -/
def ConflictAt (s : StableSite → Bool) (c : StableSite → Branch) (Φ : RawConstellation signature)
    (k : Nat) : Prop :=
  ∃ p p' ℓ ℓ' x, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (.var x)) ∧
    Φ.rayRef k p' = some (siteRay (s ℓ') ℓ' (.var x)) ∧ c ℓ ≠ c ℓ'

/-- **With every payload unified and every star in conflict there is no class**: a class would
solve the two links of a shared variable with two constants. -/
theorem colour_noClass (h : ColourSide ls s Φ)
    (hU : ∀ k p ℓ t, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) → Unifiable (branchTerm (c ℓ)) t)
    (hC : ∀ k, (Φ k).isSome → ConflictAt s c Φ k) :
    ((colourStars ls s c).disjointUnion Φ).NoClass selectStable := by
  intro D
  have hone : ((colourStars ls s c).disjointUnion Φ).AtMostOnePartner selectStable :=
    colour_atMostOnePartner h
  have leaf : ∀ {k q ℓ t}, Φ.rayRef k q = some (siteRay (s ℓ) ℓ t) → ∃ i, ls[i]? = some ℓ :=
    fun {k q ℓ t} hr => by
      rcases h.shape hr with hp | ⟨ℓ', t', hℓ', -, e⟩
      · exact absurd hp siteRay_not_plain
      · obtain ⟨-, rfl, -⟩ := siteRay_inj e
        exact List.mem_iff_getElem?.mp hℓ'
  obtain ⟨o, ⟨k, rfl, hk⟩, α, hα⟩ := exists_centre_substitution hone D
    (fun n => ∃ k, n = 2 * k + 1 ∧ (Φ k).isSome) (fun o' => by
      rcases Nat.mod_two_eq_zero_or_one o'.val with hn | hn
      · have ho := o'.property
        rw [show o'.val = 2 * (o'.val / 2) by omega, RawConstellation.disjointUnion_even] at ho
        obtain ⟨ℓ, hi⟩ := colourStars_isSome.mp ho
        obtain ⟨k, p, t, hr⟩ := h.held ℓ (List.mem_iff_getElem?.mpr ⟨_, hi⟩)
        rcases h.shape hr with hp | ⟨ℓ', t', -, ht, e⟩
        · exact absurd hp siteRay_not_plain
        · obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
          refine ⟨2 * k + 1, ⟨k, rfl, RawConstellation.isSome_of_rayRef hr⟩, ?_⟩
          have hl := colour_linked hi hr ht (hU k p ℓ _ hr)
          rw [show o'.val = 2 * (o'.val / 2) by omega]
          exact .single (RawConstellation.linked_of_rayRef hl.choose_spec.choose_spec.1
            hl.choose_spec.choose_spec.2.1 hl.choose_spec.choose_spec.2.2)
      · have ho := o'.property
        rw [show o'.val = 2 * (o'.val / 2) + 1 by omega, RawConstellation.disjointUnion_odd] at ho
        exact ⟨o'.val, ⟨o'.val / 2, by omega, ho⟩, .refl⟩)
  obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hne⟩ := hC k hk
  have key : ∀ {q ℓ}, Φ.rayRef k q = some (siteRay (s ℓ) ℓ (.var x)) →
      α x = branchTerm (c ℓ) := fun {q ℓ} hq => by
    obtain ⟨i, hi⟩ := leaf hq
    have hl := colour_linked hi hq (PlainTerm.var x) (hU k q ℓ _ hq)
    obtain ⟨y, x', hy, hx', hd⟩ := hl
    have e : x' = siteRay (s ℓ) ℓ (.var x) := by
      rw [colourUnion_odd] at hx'
      exact Option.some.inj (hx'.symm.trans hq)
    have e' : y = siteRay (!s ℓ) ℓ (branchTerm (c ℓ)) := by
      rw [colourUnion_even] at hy
      obtain ⟨ℓ₁, h₁, -, h₂⟩ := colourStars_rayRef.mp hy
      rw [h₂, Option.some.inj (h₁.symm.trans hi)]
    obtain ⟨β, hβ⟩ := hα q x' (2 * i) 0 y hx' hy hd.symm
    rw [e, e'] at hβ
    have := subst_underlying_siteRay_inj (PlainTerm.var x) (plainTerm_branchTerm _) hβ
    rw [subst_branchTerm] at this
    exact this
  exact hne (branchTerm_injective ((key hr).symm.trans (key hr')))

/-- The support of the union. -/
theorem colour_supportBelow (h : ColourSide ls s Φ) :
    ∃ N, ((colourStars ls s c).disjointUnion Φ).SupportBelow N := by
  obtain ⟨N, hN⟩ := h.support
  have hT : (colourStars ls s c).SupportBelow ls.length := fun i hi => by
    obtain ⟨ℓ, hℓ⟩ := colourStars_isSome.mp hi
    exact (List.getElem?_eq_some_iff.mp hℓ).1
  exact ⟨_, hT.disjointUnion hN⟩

/-- **With no class, the constants unify with the payloads**: the test star of a leaf whose payload
does not unify with its constant is isolated, so it is a class by itself. -/
theorem unifiable_of_colourNoClass (h : ColourSide ls s Φ)
    (hno : ((colourStars ls s c).disjointUnion Φ).NoClass selectStable) {k p : Nat}
    {ℓ : StableSite} {t : Term signature} (hr : Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)) :
    Unifiable (branchTerm (c ℓ)) t := by
  refine Classical.byContradiction fun hu => ?_
  obtain ⟨N, hN⟩ := colour_supportBelow (c := c) h
  obtain ⟨i, hi⟩ : ∃ i, ls[i]? = some ℓ := by
    rcases h.shape hr with hp | ⟨ℓ', t', hℓ', -, e⟩
    · exact absurd hp siteRay_not_plain
    · obtain ⟨-, rfl, -⟩ := siteRay_inj e
      exact List.mem_iff_getElem?.mp hℓ'
  -- no link touches the test star of `ℓ`
  have none_ : ∀ {a b}, ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b →
      a.1 ≠ 2 * i := fun {a b} hl ha => by
    obtain ⟨i', k', p', ℓ', t', hi', hr', -, hu', (⟨ea, -⟩ | ⟨ea, -⟩)⟩ := colour_linkedRefs h hl
    · have e : i' = i := by have := congrArg Prod.fst ea; simp only at this; omega
      subst e
      obtain rfl : ℓ = ℓ' := Option.some.inj (hi.symm.trans hi')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.unique hr hr')
      have et := (siteRay_inj (Option.some.inj (hr.symm.trans hr'))).2.2
      exact hu (et ▸ hu')
    · have := congrArg Prod.fst ea; simp only at this; omega
  have hiso : ((colourStars ls s c).disjointUnion Φ (2 * i)).isSome := by
    rw [RawConstellation.disjointUnion_even]
    exact colourStars_isSome.mpr ⟨ℓ, hi⟩
  refine not_noClass_of_starTree hN (colour_atMostOnePartner h) hiso (P := (· = 2 * i)) rfl
    (fun a b hl => ⟨fun h => absurd h (none_ hl), fun h => absurd h (none_ hl.symm)⟩)
    (fun a b hl ha => absurd ha (none_ hl)) (fun a b a' b' hl _ ha => absurd ha (none_ hl))
    (fun j hj hne _ => absurd hj hne) Term.var (fun p x j q y hx hy hd => ?_) hno
  exact absurd rfl (none_ (a := (2 * i, p)) (b := (j, q)) ⟨x, y, hx, hy, hd⟩)

/-- **With no class, every star is in conflict**: a star whose rays at leaves of one colour each
solved variable has a solution, and then its test stars and it form a class. -/
theorem conflict_of_colourNoClass (h : ColourSide ls s Φ)
    (hno : ((colourStars ls s c).disjointUnion Φ).NoClass selectStable) {k : Nat}
    (hk : (Φ k).isSome) : ConflictAt s c Φ k := by
  refine Classical.byContradiction fun hC => ?_
  obtain ⟨N, hN⟩ := colour_supportBelow (c := c) h
  have hU : ∀ {k p ℓ t}, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) →
      Unifiable (branchTerm (c ℓ)) t := fun hr => unifiable_of_colourNoClass h hno hr
  -- the substitution of the star
  have nc : ∀ {p p' ℓ ℓ' x}, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (.var x)) →
      Φ.rayRef k p' = some (siteRay (s ℓ') ℓ' (.var x)) → c ℓ = c ℓ' := fun {p p' ℓ ℓ' x} hr hr' =>
    Classical.byContradiction fun hne => hC ⟨p, p', ℓ, ℓ', x, hr, hr', hne⟩
  let μ : Nat → Term signature := fun x =>
    if hx : ∃ p ℓ, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (.var x)) then
      branchTerm (c (Classical.choose (Classical.choose_spec hx))) else .var x
  have μ_var : ∀ {p ℓ x}, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (.var x)) →
      μ x = branchTerm (c ℓ) := fun {p ℓ x} hr => by
    have hx : ∃ p ℓ, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (.var x)) := ⟨p, ℓ, hr⟩
    show (if hx : _ then _ else _) = _
    rw [dite_eq_left hx]
    rw [nc (Classical.choose_spec (Classical.choose_spec hx)) hr]
  let P : Nat → Prop := fun n => n = 2 * k + 1 ∨
    ∃ i ℓ p t, n = 2 * i ∧ ls[i]? = some ℓ ∧ Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)
  -- the links of the part
  have hP : ∀ a b, ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b →
      (P a.1 ↔ P b.1) := by
    have half : ∀ {a b}, ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b →
        P a.1 → P b.1 := fun {a b} hl ha => by
      obtain ⟨i, k', p, ℓ, t, hi, hr, ht, hu, (⟨ea, eb⟩ | ⟨ea, eb⟩)⟩ := colour_linkedRefs h hl
      · -- `a` is the test star of `ℓ`, `b` a ray of `Φ`
        have hb : b.1 = 2 * k' + 1 := congrArg Prod.fst eb
        rcases ha with ha | ⟨i', ℓ', p', t', ha', hi', hr'⟩
        · exact absurd (ea ▸ ha) (by simp only; omega)
        · have ei : i' = i := by have := congrArg Prod.fst ea; simp only at this; omega
          subst ei
          obtain rfl : ℓ' = ℓ := Option.some.inj (hi'.symm.trans hi)
          obtain ⟨rfl, -⟩ := Prod.mk.inj (h.unique hr' hr)
          exact .inl hb
      · have ha' : a.1 = 2 * k' + 1 := congrArg Prod.fst ea
        have hb : b.1 = 2 * i := congrArg Prod.fst eb
        rcases ha with ha | ⟨i', -, -, -, ha', -⟩
        · have : k' = k := by omega
          subst this
          exact .inr ⟨i, ℓ, p, t, hb, hi, hr⟩
        · omega
    exact fun a b hl => ⟨half hl, half hl.symm⟩
  have hPo : P (2 * k + 1) := .inl rfl
  have hstar : ((colourStars ls s c).disjointUnion Φ (2 * k + 1)).isSome := by
    rw [RawConstellation.disjointUnion_odd]
    exact hk
  have hends : ∀ a b, ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b →
      P a.1 → (a.1 = 2 * k + 1 ∧ b.1 ≠ 2 * k + 1) ∨ (a.1 ≠ 2 * k + 1 ∧ b.1 = 2 * k + 1) := by
    intro a b hl ha
    have hb := (hP a b hl).mp ha
    obtain ⟨i, k', p, ℓ, t, hi, hr, ht, hu, (⟨ea, eb⟩ | ⟨ea, eb⟩)⟩ := colour_linkedRefs h hl
    · have ha₁ : a.1 = 2 * i := congrArg Prod.fst ea
      have hb₁ : b.1 = 2 * k' + 1 := congrArg Prod.fst eb
      rcases hb with hb | ⟨i', -, -, -, hb, -⟩
      · exact .inr ⟨by omega, hb⟩
      · omega
    · have ha₁ : a.1 = 2 * k' + 1 := congrArg Prod.fst ea
      have hb₁ : b.1 = 2 * i := congrArg Prod.fst eb
      rcases ha with ha | ⟨i', -, -, -, ha, -⟩
      · exact .inl ⟨ha, by omega⟩
      · omega
  have hleaf : ∀ a b a' b', ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b →
      ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a' b' →
        P a.1 → a.1 ≠ 2 * k + 1 → a'.1 = a.1 → a = a' := by
    intro a b a' b' hl hl' ha hne haa'
    obtain ⟨i, k', p, ℓ, t, hi, hr, -, -, (⟨ea, eb⟩ | ⟨ea, eb⟩)⟩ := colour_linkedRefs h hl
    · obtain ⟨i', k'', p', ℓ', t', hi', hr', -, -, (⟨ea', eb'⟩ | ⟨ea', eb'⟩)⟩ :=
        colour_linkedRefs h hl'
      · rw [ea, ea'] at haa' ⊢
        simp only at haa'
        rw [show i = i' by omega]
      · rw [ea, ea'] at haa'
        simp only at haa'
        omega
    · exfalso
      have ha₁ : a.1 = 2 * k' + 1 := congrArg Prod.fst ea
      rcases ha with ha | ⟨i', -, -, -, ha, -⟩
      · exact hne ha
      · omega
  have hlink : ∀ j, P j → j ≠ 2 * k + 1 → ((colourStars ls s c).disjointUnion Φ j).isSome →
      ∃ a b, ((colourStars ls s c).disjointUnion Φ).LinkedRefs selectStable a b ∧
        a.1 = 2 * k + 1 ∧ b.1 = j := by
    intro j hj hne _
    rcases hj with hj | ⟨i, ℓ, p, t, hj, hi, hr⟩
    · exact absurd hj hne
    · rcases h.shape hr with hp | ⟨ℓ', t', -, ht, e⟩
      · exact absurd hp siteRay_not_plain
      · obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
        exact ⟨_, _, (colour_linked hi hr ht (hU hr)).symm, rfl, hj.symm⟩
  have hμ : ∀ p x j q y, ((colourStars ls s c).disjointUnion Φ).rayRef (2 * k + 1) p = some x →
      ((colourStars ls s c).disjointUnion Φ).rayRef j q = some y → Dual selectStable x y →
        Term.subst μ (Term.underlying x) = Term.underlying y := by
    intro p x j q y hx hy hd
    obtain ⟨i, k', p', ℓ, t, hi, hr, ht, hu, (⟨ea, eb⟩ | ⟨ea, eb⟩)⟩ :=
      colour_linkedRefs h (a := (2 * k + 1, p)) (b := (j, q)) ⟨x, y, hx, hy, hd⟩
    · have := congrArg Prod.fst ea; simp only at this; omega
    · have hk' : k' = k := by have := congrArg Prod.fst ea; simp only at this; omega
      have hp' : p' = p := by have := congrArg Prod.snd ea; simpa using this.symm
      subst hk' hp'
      have hj : j = 2 * i := congrArg Prod.fst eb
      have hq : q = 0 := congrArg Prod.snd eb
      subst hj hq
      have ex : x = siteRay (s ℓ) ℓ t := by
        rw [colourUnion_odd] at hx
        exact Option.some.inj (hx.symm.trans hr)
      have ey : y = siteRay (!s ℓ) ℓ (branchTerm (c ℓ)) := by
        rw [colourUnion_even] at hy
        obtain ⟨ℓ₁, h₁, -, h₂⟩ := colourStars_rayRef.mp hy
        rw [h₂, Option.some.inj (h₁.symm.trans hi)]
      have hsol : Term.subst μ t = branchTerm (c ℓ) := by
        rcases var_or_eq_of_unifiable hu with ⟨v, rfl⟩ | rfl
        · exact μ_var hr
        · exact subst_branchTerm _ _
      rw [ex, ey, subst_underlying_siteRay _ _ _ ht]
      show _ = Term.app (.plain ℓ.colour) (fun _ => Term.underlying (branchTerm (c ℓ)))
      rw [PlainTerm.underlying_eq (plainTerm_branchTerm _), hsol]
  exact not_noClass_of_starTree hN (colour_atMostOnePartner h) hstar hPo hP hends hleaf hlink μ hμ
    hno

/-- **The classes of the test stars beside `Φ`, counted star by star**: there is none exactly when
every payload unifies with the constant at its leaf and every star is in conflict. -/
theorem colour_noClass_iff (h : ColourSide ls s Φ) :
    ((colourStars ls s c).disjointUnion Φ).NoClass selectStable ↔
      (∀ k p ℓ t, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) → Unifiable (branchTerm (c ℓ)) t) ∧
        ∀ k, (Φ k).isSome → ConflictAt s c Φ k :=
  ⟨fun hno => ⟨fun _ _ _ _ hr => unifiable_of_colourNoClass h hno hr,
      fun _ hk => conflict_of_colourNoClass h hno hk⟩,
    fun ⟨hU, hC⟩ => colour_noClass h hU hC⟩

/-- **Orthogonality to a colour test**, at the leaves' sites and any larger set of them: every
payload unifies with the constant at its leaf, and every star is in conflict. -/
theorem orthogonal_colourTest_iff {L : StableSite → Prop} (h : ColourSide ls s Φ)
    (hL : ∀ ℓ ∈ ls, L ℓ) (hΦ : Located L Φ) :
    Orthogonal L (colourTest ls s c) Φ ↔
      (∀ k p ℓ t, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) → Unifiable (branchTerm (c ℓ)) t) ∧
        ∀ k, (Φ k).isSome → ConflictAt s c Φ k := by
  rw [← colour_noClass_iff h]
  constructor
  · exact fun ho => (blank_union_singleClass_iff _ _).mp ho.2
  · intro hno
    have hs := (blank_union_singleClass_iff (colourStars ls s c) Φ).mpr hno
    have e := RawConstellation.disjointUnion_assoc blank (colourStars ls s c) Φ
    have hb : blank.SupportBelow 1 := fun j hj => by
      rw [blank_isSome hj]
      omega
    obtain ⟨N, hN⟩ := colour_supportBelow (c := c) h
    have hu : Universe L (blank.disjointUnion ((colourStars ls s c).disjointUnion Φ)) := by
      refine ⟨⟨⟨_, hb.disjointUnion hN⟩, ?_, ?_⟩, ?_⟩
      · exact RawConstellation.AtMostOnePartner.disjointUnion (blank_noLinkAcross _)
          (RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha _ _ hd _ =>
            absurd (blank_rayRef ha ▸ hd.1) (not_selected_var 0)) (colour_atMostOnePartner h)
      · exact (RawConstellation.SingleClass.of_presentationEquiv e hs).finiteClasses
      · intro k p y hy
        rw [RawConstellation.rayRef_disjointUnion] at hy
        split at hy
        · rw [blank_rayRef hy]
          exact .inr (PlainTerm.var 0)
        · rw [RawConstellation.rayRef_disjointUnion] at hy
          split at hy
          · obtain ⟨ℓ, hi, -, rfl⟩ := colourStars_rayRef.mp hy
            exact .inl ⟨_, _, _, hL ℓ (List.mem_iff_getElem?.mpr ⟨_, hi⟩),
              plainTerm_branchTerm _, rfl⟩
          · exact hΦ _ _ _ hy
    exact ⟨hu.of_equiv (fun _ h => h) e.symm, hs⟩

end Tests

/-! ## The leaves of an admissible arrow -/

section Arrows

open Classical

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **The leaves of a placement**, as a list of sites. -/
def leafList (Θ : Placement) : List StableSite := (MLL.placedLeaves Θ).map StableSite.address

theorem mem_leafList {ℓ : StableSite} : ℓ ∈ leafList Θ ↔ placedSites Θ ℓ := by
  unfold leafList
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, π, hπ, rfl⟩ := MLL.mem_placedLeaves.mp hx
    refine ⟨c, hc, (ProbeFrozenCut.formulaSites_iff_route c.1 c.2).mpr ⟨π, ?_, rfl⟩⟩
    rw [leafRoutes_eq_routes]
    exact hπ
  · rintro ⟨c, hc, hℓ⟩
    obtain ⟨π, hπ, rfl⟩ := (ProbeFrozenCut.formulaSites_iff_route c.1 c.2).mp hℓ
    exact ⟨_, MLL.mem_placedLeaves.mpr ⟨c, hc, π, leafRoutes_eq_routes c.1 ▸ hπ, rfl⟩, rfl⟩

theorem leafList_nodup (hΘ : PlacedApart Θ) : (leafList Θ).Nodup := by
  unfold leafList
  have h := MLL.PlacedApart.nodup_leaves hΘ
  exact (List.pairwise_map.mpr (h.imp fun hne e => hne (StableSite.address.inj e)))

/-- **What a colour test reads of an admissible arrow.** -/
theorem admissible_colourSide (hΘ : PlacedApart Θ) (h : IsAdmissibleArrow Θ Φ) :
    ColourSide (leafList Θ) (placedSign Θ) Φ where
  nodup := leafList_nodup hΘ
  support := h.arrow.mem.1.1.1
  shape := fun {k p x} hx => by
    rcases h.arrow.mem.1.2 k p x hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · obtain ⟨rfl, -⟩ := sign_of_admissible hΘ h hx
      exact .inr ⟨ℓ, t, mem_leafList.mpr hℓ, ht, rfl⟩
    · exact .inl hp
  unique := fun {ℓ k p k' p' t t'} hx hx' =>
    (placed_atMostOneRayPerSite hΘ h.arrow.mem).eq hx hx'
  held := fun ℓ hℓ => by
    obtain ⟨c, hc, hcℓ⟩ := mem_leafList.mp hℓ
    have hsign := placedSign_eq_leafSign hΘ hc hcℓ
    obtain ⟨π, hπ, rfl⟩ := (ProbeFrozenCut.formulaSites_iff_route c.1 c.2).mp hcℓ
    obtain ⟨-, k, ⟨p, t, hk⟩, -⟩ :=
      ProbeFrozenCut.leafCoverage_iff_starPartition.mp ((h.admissible c hc).complete π hπ)
    exact ⟨k, p, t, by rw [hsign]; exact hk⟩

/-- **The colour test of a placement**: the colours `c` of its leaves, with the members' signs. -/
noncomputable def placedTest (Θ : Placement) (c : StableSite → Branch) :
    RawConstellation signature :=
  colourTest (leafList Θ) (placedSign Θ) c

/-- **Orthogonality of an admissible arrow to the colour test of its placement.** -/
theorem orthogonal_placedTest_iff (hΘ : PlacedApart Θ) (h : IsAdmissibleArrow Θ Φ)
    {c : StableSite → Branch} :
    Orthogonal (placedSites Θ) (placedTest Θ c) Φ ↔
      (∀ k p ℓ t, Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t) →
        Unifiable (branchTerm (c ℓ)) t) ∧
        ∀ k, (Φ k).isSome → ConflictAt (placedSign Θ) c Φ k :=
  orthogonal_colourTest_iff (admissible_colourSide hΘ h) (fun _ hℓ => mem_leafList.mp hℓ)
    h.arrow.mem.1.2

end Arrows

end TranscendentalSyntax.MLL.ProbeMultiplicative
