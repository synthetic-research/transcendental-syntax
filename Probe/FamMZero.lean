import Probe.FamMCarrable

/-!
# Research probe (#58, C3): F3.6–F3.8, the formal empty object and comprehension

**Never merged into main.** A probe of review 29 (#58, issuecomment-7226312781), on the research
branch `research/c3-free-term-lifts`. It proves agent F's F3.6, F3.7 and F3.8 (agent F's report,
§4; record issuecomment-7225925637, §1) in `Fam_×(M)⁰` (`Probe.FamM`).

**`Fam_×(M)⁰`** (`ObZero`, `HomZero`, `HomZero.comp`): `Fam_×(M)` with a strict initial object `0`
adjoined, as `none`: one arrow from `0` to every object, none from a family to `0`. Its pullbacks are
universal cones (`ConeZero`, `ConeZero.IsPullback`, `HasPullbackZero`), with apex and stages among
its objects; `CarrableZero p` says that a map `p` of `Fam_×(M)` has a pullback in `Fam_×(M)⁰` along
every arrow into its codomain. The convention `Γ ⅋ 0 := 0` concerns products and enters no statement
here. `hasPullbackZero_iff` reduces these pullbacks to `Fam_×(M)`: the apex `0` is a pullback exactly
when no family has a cone, and a family is a pullback apex in `Fam_×(M)⁰` exactly when it is one in
`Fam_×(M)`, since the cones from `0` factor uniquely.

**F3.6** (`carrableZero_indexDotX`, `carrableZero_rDotX`). For all sorts `i` and `e`, the map
`(indexTerm i)·x : Y_e → Y_i` is carrable in `Fam_×(M)⁰`; for `i = 0` it is `r·x`, agent F's E2
(`e = 0`) and agent E's `κ` (`e = 1`). Write `σ = (k, s)`, with `s ∈ M(δ_k, i)`.
- If `s = x`, the pullback is `Δ` with the sort of `k` changed to `e` (`Ctx.resort`).
- If `s = (indexTerm i)·b` with `b ∈ M(δ_k, e)`, the pullback is `Δ`, with the legs `(k, b)` and the
  identity.
- Otherwise no family has a cone (`M.of_inst`), and the pullback is `0`.
It is not carrable in `Fam_×(M)` (`not_carrable_indexDotX`, by F3.4), and the family it represents is
not constant: `id_{Y_i}` has no section (`sections_indexDotX_id`), while `(indexTerm i)·x` has one.

**F3.7** (`not_carrableZero_of_ground`, `not_carrable_of_ground`). A map with a ground output is not
carrable in `Fam_×(M)`, in `C⁺`, or in `Fam_×(M)⁰`. Along agent F's `σ : E ⅋ Y₀ → Γ`, which moves the
ground output onto the new component `★`, no cone is even a weak pullback for the stage `Y₀`
(`no_weak_pullback_of_ground`).

**F3.8** (`sections_of_carrableZero`). For `p : E → Γ` carrable in `Fam_×(M)⁰`, the sections of each
`σ : Δ → Γ` through `p` (`Sections p σ`, the arrows `u` with `p ∘ u = σ`) are none, or in bijection
with `Hom Δ B` for the constant type `B = E.unused p.att`, the components of `E` that no output
comes from, by composition with the projection `E → B`. The bijection is natural in `Δ`
(`toUnused_comp_precomp`), and the stages with a section form a sieve (`Sections.precomp`). This is
"a proposition times a constant type". Its proof is F3.7 and agent E's Theorem R for maps without
ground outputs (`sectionsBijection`), whose term step is (M-c), that is, Lemma U(a).

**Lemma U and `Fam_×(M)`.** `Fam_×(M)` is not literally an instance of Lemma U's setting
(`FreeTermLifts.TuplePresentation`): an arrow whose component is ground remembers the component it
comes from, which its term tuple forgets, so (U3)'s equality of tuples does not determine arrows.
For the natural encoding (`encode`, `encodeSubst`), (U2) holds (`encode_comp`) and (U3) fails
(`encode_not_injective`).
F3.7 removes ground outputs from a carrable `p`, but a section `u` may still have ground components.
On the components that `p` uses, their attachment is fixed by `σ` anyway; on the unused ones it is
free, and is counted by `Hom Δ B`. So the conclusion of Lemma U holds, with `Hom Δ B` for the term
assignments, and the proof is Lemma U's, with the attachments carried along.
-/

namespace TranscendentalSyntax.MLL.ProbeFamM

open SourceStellar
open LocalisedStellar (indexTerm indexTerm_injective)
open SourceStellar.FreeTermLifts (HasVar Ground Bijection eq_of_subst_eq)

/-! ## `Fam_×(M)⁰` -/

section Zero

/-- **The objects of `Fam_×(M)⁰`**: `none` is the formal strict initial object `0`, and `some Γ` a
nonempty family. -/
def ObZero : Option Ctx → Prop
  | none => True
  | some Γ => ObC Γ

/-- **The arrows of `Fam_×(M)⁰`**: one from `0` to every object, none from a family to `0`, and
those of `Fam_×(M)` between families. -/
def HomZero : Option Ctx → Option Ctx → Type
  | none, _ => PUnit
  | some _, none => PEmpty
  | some Δ, some Γ => Hom Δ Γ

/-- **Composition in `Fam_×(M)⁰`.** -/
def HomZero.comp {A B C : Option Ctx} (g : HomZero B C) (f : HomZero A B) : HomZero A C :=
  match A, B, C, g, f with
  | none, _, _, _, _ => PUnit.unit
  | some _, none, _, _, f => PEmpty.elim f
  | some _, some _, none, g, _ => PEmpty.elim g
  | some _, some _, some _, g, f => Hom.comp g f

/-- A map of `Fam_×(M)` as a map of `Fam_×(M)⁰`. -/
def Hom.toZero {Δ Γ : Ctx} (f : Hom Δ Γ) : HomZero (some Δ) (some Γ) :=
  f

/-- **A cone in `Fam_×(M)⁰`.** -/
structure ConeZero {E Γ Δ : Option Ctx} (p : HomZero E Γ) (σ : HomZero Δ Γ) (D : Option Ctx) where
  fst : HomZero D E
  snd : HomZero D Δ
  comm : HomZero.comp p fst = HomZero.comp σ snd

/-- **A pullback cone in `Fam_×(M)⁰`**: every cone from an object factors through it, uniquely. -/
def ConeZero.IsPullback {E Γ Δ : Option Ctx} {p : HomZero E Γ} {σ : HomZero Δ Γ} {P : Option Ctx}
    (c : ConeZero p σ P) : Prop :=
  ∀ D, ObZero D → ∀ d : ConeZero p σ D, ∃ m : HomZero D P,
    (HomZero.comp c.fst m = d.fst ∧ HomZero.comp c.snd m = d.snd) ∧
    ∀ m' : HomZero D P, HomZero.comp c.fst m' = d.fst → HomZero.comp c.snd m' = d.snd → m' = m

/-- **`p` has a pullback along `σ` in `Fam_×(M)⁰`.** -/
def HasPullbackZero {E Γ Δ : Option Ctx} (p : HomZero E Γ) (σ : HomZero Δ Γ) : Prop :=
  ∃ P, ObZero P ∧ ∃ c : ConeZero p σ P, c.IsPullback

/-- **A map of `Fam_×(M)` is carrable in `Fam_×(M)⁰`**: it has a pullback there along every arrow
into its codomain, from `0` or from a family. -/
def CarrableZero {E Γ : Ctx} (p : Hom E Γ) : Prop :=
  ∀ Δ : Option Ctx, ObZero Δ → ∀ σ : HomZero Δ (some Γ), HasPullbackZero p.toZero σ

variable {E Γ Δ : Ctx}

/-- **Along an arrow from `0`, the pullback is `0`.** -/
theorem hasPullbackZero_of_initial (p : Hom E Γ) (σ : HomZero none (some Γ)) :
    HasPullbackZero p.toZero σ := by
  refine ⟨none, trivial, ⟨PUnit.unit, PUnit.unit, rfl⟩, fun D _ d => ?_⟩
  cases D with
  | none => exact ⟨PUnit.unit, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  | some D => exact PEmpty.elim d.snd

/-- **Pullbacks in `Fam_×(M)⁰`, of maps of `Fam_×(M)`**: one exists exactly when no family has a
cone (the apex is then `0`), or a pullback exists in `Fam_×(M)`. -/
theorem hasPullbackZero_iff (p : Hom E Γ) (σ : Hom Δ Γ) :
    HasPullbackZero p.toZero σ.toZero ↔
      (∀ D, ObC D → Cone p σ D → False) ∨ HasPullback ObC p σ := by
  constructor
  · rintro ⟨P, hP, c, hc⟩
    cases P with
    | none =>
        refine .inl fun D hD d => ?_
        obtain ⟨m, -⟩ := hc (some D) hD ⟨d.fst, d.snd, d.comm⟩
        exact PEmpty.elim m
    | some P =>
        refine .inr ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => ?_⟩
        obtain ⟨m, ⟨h₁, h₂⟩, hu⟩ := hc (some D) hD ⟨d.fst, d.snd, d.comm⟩
        exact ⟨m, ⟨h₁, h₂⟩, fun m' h₁' h₂' => hu m' h₁' h₂'⟩
  · rintro (h | ⟨P, hP, c, hc⟩)
    · refine ⟨none, trivial, ⟨PUnit.unit, PUnit.unit, rfl⟩, fun D hD d => ?_⟩
      cases D with
      | none => exact ⟨PUnit.unit, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
      | some D => exact (h D hD ⟨d.fst, d.snd, d.comm⟩).elim
    · refine ⟨some P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => ?_⟩
      cases D with
      | none => exact ⟨PUnit.unit, ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
      | some D =>
          obtain ⟨m, ⟨h₁, h₂⟩, hu⟩ := hc D hD ⟨d.fst, d.snd, d.comm⟩
          exact ⟨m, ⟨h₁, h₂⟩, fun m' h₁' h₂' => hu m' h₁' h₂'⟩

/-- **Carrability in `Fam_×(M)⁰`, in `Fam_×(M)`'s terms.** -/
theorem carrableZero_iff (p : Hom E Γ) :
    CarrableZero p ↔
      ∀ Δ, ObC Δ → ∀ σ : Hom Δ Γ, (∀ D, ObC D → Cone p σ D → False) ∨ HasPullback ObC p σ := by
  constructor
  · intro h Δ hΔ σ
    exact (hasPullbackZero_iff p σ).mp (h (some Δ) hΔ σ)
  · intro h Δ hΔ σ
    cases Δ with
    | none => exact hasPullbackZero_of_initial p σ
    | some Δ => exact (hasPullbackZero_iff p σ).mpr (h Δ hΔ σ)

/-- **A map carrable in `Fam_×(M)` is carrable in `Fam_×(M)⁰`.** -/
theorem Carrable.carrableZero {p : Hom E Γ} (hp : Carrable ObC p) : CarrableZero p :=
  (carrableZero_iff p).mpr fun Δ hΔ σ => .inr (hp Δ hΔ σ)

end Zero

/-! ## F3.6: `r·x` is carrable in `Fam_×(M)⁰` -/

section F36

variable {Δ : Ctx}

/-- **`(indexTerm i)·x : Y_e → Y_i`.** For `i = 0` this is `r·x`. -/
def indexDotX (i e : Nat) : Hom (single e) (single i) where
  att _ := ⟨0, Nat.one_pos⟩
  term _ := dot (indexTerm i) X
  typed _ := M_dot e i oneVar_X

/-- For `i = 0` the term is `r·x`. -/
theorem indexDotX_zero_term (e : Nat) (k : Fin 1) :
    (indexDotX 0 e).term k = dot (branchTerm .right) X := rfl

/-- **`Δ` with the sort of the component `k` changed to `e`.** -/
abbrev Ctx.resort (Δ : Ctx) (k : Fin Δ.len) (e : Nat) : Ctx :=
  ⟨Δ.len, fun j => if j = k then e else Δ.sort j⟩

theorem Ctx.resort_sort_self (Δ : Ctx) (k : Fin Δ.len) (e : Nat) : (Δ.resort k e).sort k = e :=
  ite_eq_left rfl

theorem Ctx.resort_sort_ne (Δ : Ctx) {k j : Fin Δ.len} (e : Nat) (h : j ≠ k) :
    (Δ.resort k e).sort j = Δ.sort j :=
  ite_eq_right h

theorem fin_one_eq (a b : Fin 1) : a = b :=
  Fin.ext (by omega)

/-- **The equations of a cone over `(indexTerm i)·x` and `σ = (k, s)`.** -/
theorem cone_indexDotX {i e : Nat} {σ : Hom Δ (single i)} {D : Ctx}
    (d : Cone (indexDotX i e) σ D) :
    d.fst.att ⟨0, Nat.one_pos⟩ = d.snd.att (σ.att ⟨0, Nat.one_pos⟩) ∧
      dot (indexTerm i) (d.fst.term ⟨0, Nat.one_pos⟩) =
        inst (d.snd.term (σ.att ⟨0, Nat.one_pos⟩)) (σ.term ⟨0, Nat.one_pos⟩) := by
  have h₁ := congrArg (fun f : Hom D (single i) => f.att ⟨0, Nat.one_pos⟩) d.comm
  have h₂ := congrArg (fun f : Hom D (single i) => f.term ⟨0, Nat.one_pos⟩) d.comm
  simp only [Hom.comp_att, Hom.comp_term, indexDotX, inst_dot, inst_indexTerm, inst_X] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **F3.6, the case `s = x`**: the pullback is `Δ` with the sort of `k` changed to `e`. -/
theorem hasPullback_indexDotX_of_X {i e : Nat} (σ : Hom Δ (single i)) (hΔ : ObC Δ)
    (hk : Δ.sort (σ.att ⟨0, Nat.one_pos⟩) = i) (hs : σ.term ⟨0, Nat.one_pos⟩ = X) :
    HasPullback ObC (indexDotX i e) σ := by
  classical
  obtain ⟨k, hkdef⟩ : ∃ k, k = σ.att ⟨0, Nat.one_pos⟩ := ⟨_, rfl⟩
  rw [← hkdef] at hk
  let P := Δ.resort k e
  let l₁ : Hom P (single e) :=
    { att := fun _ => k
      term := fun _ => X
      typed := fun _ => M_X_iff.mpr (Ctx.resort_sort_self Δ k e) }
  let l₂ : Hom P Δ :=
    { att := fun j => j
      term := fun j => if j = k then dot (indexTerm i) X else X
      typed := fun j => by
        by_cases h : j = k
        · subst h
          simp only [ite_eq_left]
          rw [Ctx.resort_sort_self, hk]
          exact M_dot e i oneVar_X
        · simp only [ite_eq_right h]
          rw [Ctx.resort_sort_ne Δ e h]
          exact M_X _ }
  have hcomm : (indexDotX i e).comp l₁ = σ.comp l₂ := by
    refine Hom.ext (funext fun a => ?_) (funext fun a => ?_)
    · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
      exact hkdef
    · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
      simp only [Hom.comp_term, indexDotX, inst_dot, inst_indexTerm, inst_X, l₁, l₂]
      rw [hs, inst_X, ← hkdef, ite_eq_left rfl]
  refine ⟨P, hΔ, ⟨l₁, l₂, hcomm⟩, fun D _ d => ?_⟩
  obtain ⟨hatt, hterm⟩ := cone_indexDotX d
  rw [← hkdef, hs, inst_X] at hterm
  rw [← hkdef] at hatt
  let m : Hom D P :=
    { att := fun j => d.snd.att j
      term := fun j => if j = k then d.fst.term ⟨0, Nat.one_pos⟩ else d.snd.term j
      typed := fun j => by
        show M (D.sort (d.snd.att j)) ((Δ.resort k e).sort j)
          (if j = k then d.fst.term ⟨0, Nat.one_pos⟩ else d.snd.term j)
        by_cases h : j = k
        · rw [ite_eq_left h, h, Ctx.resort_sort_self, ← hatt]
          exact d.fst.typed _
        · rw [ite_eq_right h, Ctx.resort_sort_ne Δ e h]
          exact d.snd.typed j }
  refine ⟨m, ⟨?_, ?_⟩, fun m' h₁ h₂ => ?_⟩
  · refine Hom.ext (funext fun a => ?_) (funext fun a => ?_)
    · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
      exact hatt.symm
    · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
      show inst (if k = k then d.fst.term ⟨0, Nat.one_pos⟩ else d.snd.term k) X =
        d.fst.term ⟨0, Nat.one_pos⟩
      rw [ite_eq_left rfl, inst_X]
  · refine Hom.ext (funext fun j => rfl) (funext fun j => ?_)
    show inst (if j = k then d.fst.term ⟨0, Nat.one_pos⟩ else d.snd.term j)
      (if j = k then dot (indexTerm i) X else X) = d.snd.term j
    by_cases h : j = k
    · rw [ite_eq_left h, ite_eq_left h, inst_dot, inst_indexTerm, inst_X, h]
      exact hterm
    · rw [ite_eq_right h, ite_eq_right h, inst_X]
  · refine Hom.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg (fun f : Hom D Δ => f.att j) h₂
    · show m'.term j = if j = k then d.fst.term ⟨0, Nat.one_pos⟩ else d.snd.term j
      by_cases h : j = k
      · rw [ite_eq_left h, h]
        have := congrArg (fun f : Hom D (single e) => f.term ⟨0, Nat.one_pos⟩) h₁
        exact this
      · rw [ite_eq_right h]
        have := congrArg (fun f : Hom D Δ => f.term j) h₂
        change inst (m'.term j) (if j = k then dot (indexTerm i) X else X) = d.snd.term j at this
        rw [ite_eq_right h, inst_X] at this
        exact this

/-- **F3.6, the case `s = (indexTerm i)·b` with `b ∈ M(δ_k, e)`**: the pullback is `Δ`, with the
legs `(k, b)` and the identity. -/
theorem hasPullback_indexDotX_of_mem {i e : Nat} (σ : Hom Δ (single i)) (hΔ : ObC Δ)
    {b : Term signature} (hs : σ.term ⟨0, Nat.one_pos⟩ = dot (indexTerm i) b)
    (hb : M (Δ.sort (σ.att ⟨0, Nat.one_pos⟩)) e b) :
    HasPullback ObC (indexDotX i e) σ := by
  let l₁ : Hom Δ (single e) :=
    { att := fun _ => σ.att ⟨0, Nat.one_pos⟩
      term := fun _ => b
      typed := fun _ => hb }
  have hcomm : (indexDotX i e).comp l₁ = σ.comp (Hom.id Δ) := by
    rw [Hom.comp_id]
    refine Hom.ext (funext fun a => ?_) (funext fun a => ?_)
    · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
      rfl
    · rw [fin_one_eq a ⟨0, Nat.one_pos⟩, hs]
      simp only [Hom.comp_term, indexDotX, inst_dot, inst_indexTerm, inst_X, l₁]
  refine ⟨Δ, hΔ, ⟨l₁, Hom.id Δ, hcomm⟩, fun D _ d => ⟨d.snd, ⟨?_, Hom.id_comp _⟩,
    fun m' _ h₂ => by rw [← h₂, Hom.id_comp]⟩⟩
  obtain ⟨hatt, hterm⟩ := cone_indexDotX d
  rw [hs, inst_dot, inst_indexTerm] at hterm
  refine Hom.ext (funext fun a => ?_) (funext fun a => ?_)
  · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
    exact hatt.symm
  · rw [fin_one_eq a ⟨0, Nat.one_pos⟩]
    exact (dot_inj hterm).2.symm

/-- **F3.6, the remaining case**: if `s = (indexTerm i)·b` with `b ∉ M(δ_k, e)`, no family has a
cone, by `M.of_inst`. -/
theorem no_cone_indexDotX {i e : Nat} (σ : Hom Δ (single i)) {b : Term signature}
    (hs : σ.term ⟨0, Nat.one_pos⟩ = dot (indexTerm i) b) (hb : OneVar b)
    (hnb : ¬ M (Δ.sort (σ.att ⟨0, Nat.one_pos⟩)) e b) (D : Ctx) :
    Cone (indexDotX i e) σ D → False := fun d => by
  obtain ⟨hatt, hterm⟩ := cone_indexDotX d
  rw [hs, inst_dot, inst_indexTerm] at hterm
  have hu := d.fst.typed ⟨0, Nat.one_pos⟩
  rw [(dot_inj hterm).2, hatt] at hu
  exact hnb (M.of_inst hb (d.snd.typed _) hu)

/-- **F3.6** (agent F): `(indexTerm i)·x : Y_e → Y_i` is carrable in `Fam_×(M)⁰`, for all sorts
`i` and `e`. -/
theorem carrableZero_indexDotX (i e : Nat) : CarrableZero (indexDotX i e) := by
  refine (carrableZero_iff _).mpr fun Δ hΔ σ => ?_
  rcases σ.typed ⟨0, Nat.one_pos⟩ with ⟨hk, hs⟩ | ⟨b, hb, hs⟩
  · exact .inr (hasPullback_indexDotX_of_X σ hΔ hk hs)
  · by_cases hmem : M (Δ.sort (σ.att ⟨0, Nat.one_pos⟩)) e b
    · exact .inr (hasPullback_indexDotX_of_mem σ hΔ hs hmem)
    · exact .inl fun D _ => no_cone_indexDotX σ hs hb hmem D

/-- **F3.6 for `r·x`** (agent F's E2 for `e = 0`, agent E's `κ` for `e = 1`). -/
theorem carrableZero_rDotX (e : Nat) : CarrableZero (indexDotX 0 e) :=
  carrableZero_indexDotX 0 e

/-- **`(indexTerm i)·x` is not carrable in `Fam_×(M)`** (F3.4: its term is not `x`), so `Fam_×(M)⁰`
gains it. -/
theorem not_carrable_indexDotX (i e : Nat) : ¬ Carrable ObC (indexDotX i e) := fun h =>
  dot_ne_var _ _ 0 ((Carrable.injective_and_X (Ob := ObC) Nat.one_pos h).2 ⟨0, Nat.one_pos⟩)

end F36

/-! ## Sections -/

section Sections

variable {E Γ Δ Δ' : Ctx}

/-- **The sections of `σ` through `p`**: the arrows `u : Δ → E` with `p ∘ u = σ`. With
comprehension, they are the terms of the family represented by `p`, at `σ`. -/
def Sections (p : Hom E Γ) (σ : Hom Δ Γ) : Type :=
  {u : Hom Δ E // p.comp u = σ}

/-- **The stages with a section form a sieve**: precomposition carries sections to sections. -/
def Sections.precomp {p : Hom E Γ} {σ : Hom Δ Γ} (u : Sections p σ) (τ : Hom Δ' Δ) :
    Sections p (σ.comp τ) :=
  ⟨u.1.comp τ, by rw [← Hom.comp_assoc, u.2]⟩

/-- **The family of `(indexTerm i)·x` is not constant**: `id_{Y_i}` has no section through it. -/
theorem sections_indexDotX_id (i e : Nat) : Sections (indexDotX i e) (Hom.id (single i)) → False :=
  fun u => by
    have h := congrArg (fun f : Hom (single i) (single i) => f.term ⟨0, Nat.one_pos⟩) u.2
    simp only [Hom.comp_term, indexDotX, inst_dot, inst_indexTerm, Hom.id_term] at h
    exact dot_ne_var _ _ 0 h

/-- ... while `(indexTerm i)·x` itself has one. -/
theorem sections_indexDotX_self (i e : Nat) : Nonempty (Sections (indexDotX i e) (indexDotX i e)) :=
  ⟨⟨Hom.id _, Hom.comp_id _⟩⟩

/-- **Agent E's Theorem R, first half**: if no output of `p` is ground, two sections agree on every
component that some output comes from: in attachment, because `σ` fixes it, and in term, by (M-c),
that is, Lemma U(a). -/
theorem sections_agree {p : Hom E Γ} (hp : ∀ k, ¬ Ground (p.term k)) {σ : Hom Δ Γ}
    {u u' : Hom Δ E} (hu : p.comp u = σ) (hu' : p.comp u' = σ) (k : Fin Γ.len) :
    u.att (p.att k) = u'.att (p.att k) ∧ u.term (p.att k) = u'.term (p.att k) := by
  have h := hu.trans hu'.symm
  refine ⟨congrArg (fun f : Hom Δ Γ => f.att k) h, ?_⟩
  obtain ⟨y, hy⟩ := Classical.not_forall.mp (hp k)
  exact eq_of_subst_eq (θ := fun _ => u.term (p.att k)) (θ' := fun _ => u'.term (p.att k))
    (Classical.not_not.mp hy) (congrArg (fun f : Hom Δ Γ => f.term k) h)

/-- **Agent E's Theorem R, second half**: changing a section on the components that no output comes
from gives a section. -/
theorem comp_eq_of_agree {p : Hom E Γ} {σ : Hom Δ Γ} {u u' : Hom Δ E} (hu : p.comp u = σ)
    (h : ∀ k, u.att (p.att k) = u'.att (p.att k) ∧ u.term (p.att k) = u'.term (p.att k)) :
    p.comp u' = σ := by
  rw [← hu]
  exact Hom.ext (funext fun k => (h k).1.symm) (funext fun k => by
    simp only [Hom.comp_term]
    rw [(h k).2])

open Classical in
/-- **A section `u₀`, with its unused components replaced by `v`.** -/
noncomputable def glue (p : Hom E Γ) (u₀ : Hom Δ E) (v : Hom Δ (E.unused p.att)) : Hom Δ E where
  att j := if h : ∃ k, p.att k = j then u₀.att j
    else v.att (unusedIndex p.att j fun k hk => h ⟨k, hk⟩)
  term j := if h : ∃ k, p.att k = j then u₀.term j
    else v.term (unusedIndex p.att j fun k hk => h ⟨k, hk⟩)
  typed j := by
    by_cases h : ∃ k, p.att k = j
    · simp only [dite_eq_left h]
      exact u₀.typed j
    · simp only [dite_eq_right h]
      have hv := v.typed (unusedIndex p.att j fun k hk => h ⟨k, hk⟩)
      simp only [Ctx.unused, getElem_unusedIndex] at hv
      exact hv

theorem glue_used (p : Hom E Γ) (u₀ : Hom Δ E) (v : Hom Δ (E.unused p.att)) (k : Fin Γ.len) :
    (glue p u₀ v).att (p.att k) = u₀.att (p.att k) ∧
      (glue p u₀ v).term (p.att k) = u₀.term (p.att k) := by
  have h : ∃ k', p.att k' = p.att k := ⟨k, rfl⟩
  exact ⟨dite_eq_left h, dite_eq_left h⟩

theorem glue_unused (p : Hom E Γ) (u₀ : Hom Δ E) (v : Hom Δ (E.unused p.att))
    (i : Fin (unusedList p.att).length) :
    (glue p u₀ v).att (unusedList p.att)[i] = v.att i ∧
      (glue p u₀ v).term (unusedList p.att)[i] = v.term i := by
  have h : ¬ ∃ k, p.att k = (unusedList p.att)[i] := fun ⟨k, hk⟩ => unused_getElem p.att i k hk
  constructor
  · simp only [glue, dite_eq_right h]
    rw [unusedIndex_getElem]
  · simp only [glue, dite_eq_right h]
    rw [unusedIndex_getElem]

theorem toUnused_comp_glue (p : Hom E Γ) (u₀ : Hom Δ E) (v : Hom Δ (E.unused p.att)) :
    (E.toUnused p.att).comp (glue p u₀ v) = v :=
  Hom.ext (funext fun i => (glue_unused p u₀ v i).1)
    (funext fun i => by
      simp only [Hom.comp_term, Ctx.toUnused, inst_X]
      exact (glue_unused p u₀ v i).2)

/-- **Agent E's Theorem R**: if no output of `p` is ground, the sections of `σ` through `p` are none,
or in bijection with `Hom Δ B`, `B` the components of `E` that no output comes from, by composition
with the projection `E → B`. -/
noncomputable def sectionsBijection (p : Hom E Γ) (hp : ∀ k, ¬ Ground (p.term k)) (σ : Hom Δ Γ) :
    Bijection (Sections p σ) (PLift (Nonempty (Sections p σ)) × Hom Δ (E.unused p.att)) where
  toFun u := (⟨⟨u⟩⟩, (E.toUnused p.att).comp u.1)
  invFun b :=
    let u₀ := Classical.choice b.1.down
    ⟨glue p u₀.1 b.2, comp_eq_of_agree u₀.2 fun k => by
      rw [(glue_used p u₀.1 b.2 k).1, (glue_used p u₀.1 b.2 k).2]
      exact ⟨rfl, rfl⟩⟩
  left_inv u := by
    apply Subtype.ext
    let u₀ := Classical.choice (⟨u⟩ : Nonempty (Sections p σ))
    change glue p u₀.1 ((E.toUnused p.att).comp u.1) = u.1
    refine Hom.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases h : ∃ k, p.att k = j
      · obtain ⟨k, rfl⟩ := h
        rw [(glue_used p _ _ k).1]
        exact (sections_agree hp u₀.2 u.2 k).1
      · have hj : ∀ k, p.att k ≠ j := fun k hk => h ⟨k, hk⟩
        have e := getElem_unusedIndex p.att j hj
        rw [← e, (glue_unused p _ _ _).1]
        rfl
    · by_cases h : ∃ k, p.att k = j
      · obtain ⟨k, rfl⟩ := h
        rw [(glue_used p _ _ k).2]
        exact (sections_agree hp u₀.2 u.2 k).2
      · have hj : ∀ k, p.att k ≠ j := fun k hk => h ⟨k, hk⟩
        have e := getElem_unusedIndex p.att j hj
        rw [← e, (glue_unused p _ _ _).2]
        rfl
  right_inv b := by
    obtain ⟨h, v⟩ := b
    exact Prod.ext rfl (toUnused_comp_glue p _ v)

/-- **The bijection of Theorem R is natural in the stage**: composition with the projection commutes
with precomposition. -/
theorem toUnused_comp_precomp {p : Hom E Γ} {σ : Hom Δ Γ} (u : Sections p σ) (τ : Hom Δ' Δ) :
    (E.toUnused p.att).comp (u.precomp τ).1 = ((E.toUnused p.att).comp u.1).comp τ :=
  (Hom.comp_assoc _ _ _).symm

end Sections

/-! ## F3.7: ground outputs are not carrable -/

section F37

variable {E Γ : Ctx}

/-- **The new component `★` of `E ⅋ Y₀`.** -/
def star (E : Ctx) : Fin (E.append (single 0)).len :=
  Fin.natAdd E.len ⟨0, Nat.one_pos⟩

theorem append_single_sort_star (E : Ctx) : (E.append (single 0)).sort (star E) = 0 :=
  Ctx.append_sort_natAdd E (single 0) _

/-- **Agent F's `σ : E ⅋ Y₀ → Γ` for F3.7**: the output `k₀` moved onto `★`, the others as in `p`. -/
def groundSigma (p : Hom E Γ) (k₀ : Fin Γ.len) (hg : Ground (p.term k₀)) :
    Hom (E.append (single 0)) Γ where
  att k := if k = k₀ then star E else Fin.castAdd 1 (p.att k)
  term k := p.term k
  typed k := by
    show M ((E.append (single 0)).sort (if k = k₀ then star E else Fin.castAdd 1 (p.att k)))
      (Γ.sort k) (p.term k)
    by_cases h : k = k₀
    · rw [ite_eq_left h, append_single_sort_star]
      exact (p.typed k).of_ground (by rw [h]; exact hg) 0
    · rw [ite_eq_right h, Ctx.append_sort_castAdd]
      exact p.typed k

/-- **The map `Y₀ → E ⅋ Y₀` that is `u` on `E` and `w` on `★`.** -/
def pairMap (u : Hom (single 0) E) (w : Term signature) (hw : M 0 0 w) :
    Hom (single 0) (E.append (single 0)) where
  att _ := ⟨0, Nat.one_pos⟩
  term := Fin.addCases u.term fun _ => w
  typed i := by
    induction i using Fin.addCases with
    | left j =>
        simp only [Fin.addCases_left]
        have := u.typed j
        rw [fin_one_eq (u.att j) ⟨0, Nat.one_pos⟩] at this
        exact this
    | right j =>
        simp only [Fin.addCases_right]
        exact hw

/-- **Every `u : Y₀ → E`, paired with any `w ∈ M(0, 0)`, gives a cone over `p` and `σ`.** -/
def pairCone (p : Hom E Γ) {k₀ : Fin Γ.len} (hg : Ground (p.term k₀)) (u : Hom (single 0) E)
    (w : Term signature) (hw : M 0 0 w) : Cone p (groundSigma p k₀ hg) (single 0) where
  fst := u
  snd := pairMap u w hw
  comm := by
    refine Hom.ext (funext fun k => fin_one_eq _ _) (funext fun k => ?_)
    simp only [Hom.comp_term, groundSigma, pairMap]
    by_cases h : k = k₀
    · subst h
      rw [ite_eq_left rfl, star, Fin.addCases_right, inst_of_ground hg, inst_of_ground hg]
    · rw [ite_eq_right h, Fin.addCases_left]

/-- **The core of F3.7**: along `groundSigma`, no cone is a weak pullback for the stage `Y₀`, that
is, not every cone from `Y₀` factors through it. -/
theorem no_weak_pullback_of_ground (p : Hom E Γ) {k₀ : Fin Γ.len} (hg : Ground (p.term k₀))
    {R : Ctx} (c : Cone p (groundSigma p k₀ hg) R)
    (hc : ∀ d : Cone p (groundSigma p k₀ hg) (single 0),
      ∃ m : Hom (single 0) R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) : False := by
  -- The `k₀`-th equation: `u⁰_{j₀}` and `τ⁰_★` come from one component `l₀` of `R`.
  have hl : c.fst.att (p.att k₀) = c.snd.att (star E) := by
    have := congrArg (fun f : Hom R Γ => f.att k₀) c.comm
    simpa [groundSigma] using this
  -- For a mediator `m` of a cone `(u, ⟨u, w⟩)`:
  have key : ∀ (u : Hom (single 0) E) (w : Term signature) (hw : M 0 0 w),
      ∃ a : Term signature, inst a (c.fst.term (p.att k₀)) = u.term (p.att k₀) ∧
        inst a (c.snd.term (star E)) = w := by
    intro u w hw
    obtain ⟨m, h₁, h₂⟩ := hc (pairCone p hg u w hw)
    refine ⟨m.term (c.fst.att (p.att k₀)), ?_, ?_⟩
    · exact congrArg (fun f : Hom (single 0) E => f.term (p.att k₀)) h₁
    · have := congrArg (fun f : Hom (single 0) (E.append (single 0)) => f.term (star E)) h₂
      simp only [Hom.comp_term, pairCone, pairMap, star, Fin.addCases_right] at this
      rw [hl]
      exact this
  -- Two constant maps `Y₀ → E`, which differ at `j₀`.
  let u₁ := constMap E (fun _ => branchTerm .left) fun _ => oneVar_branchTerm _
  let u₂ := constMap E (fun _ => dot (branchTerm .left) (branchTerm .left)) fun _ =>
    oneVar_dot (oneVar_branchTerm _) (oneVar_branchTerm _)
  by_cases hg₀ : Ground (c.fst.term (p.att k₀))
  · -- `u⁰_{j₀}` ground: then `u_{j₀}` cannot vary, but `u₁` and `u₂` differ there.
    obtain ⟨a₁, h₁, -⟩ := key u₁ X (M_X 0)
    obtain ⟨a₂, h₂, -⟩ := key u₂ X (M_X 0)
    rw [inst_of_ground hg₀] at h₁ h₂
    have := (dot_inj (h₁.symm.trans h₂)).2
    exact dot_ne_branchTerm _ _ .left this.symm
  · -- `u⁰_{j₀}` has a variable: then `u` fixes the mediator at `l₀` (M-c), which fixes `τ_★`,
    -- but `τ_★` can be `x` or `r·x`.
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hg₀
    obtain ⟨a₁, h₁, h₁'⟩ := key u₁ X (M_X 0)
    obtain ⟨a₂, h₂, h₂'⟩ := key u₁ (dot (indexTerm 0) X) (M_dot 0 0 oneVar_X)
    have ha : a₁ = a₂ := eq_of_subst_eq (θ := fun _ => a₁) (θ' := fun _ => a₂)
      (Classical.not_not.mp hy) (h₁.trans h₂.symm)
    rw [ha, h₂'] at h₁'
    exact dot_ne_var _ _ 0 h₁'

/-- **F3.7 in `Fam_×(M)` and in `C⁺`** (agent F): a map with a ground output is not carrable, for any
class of stages containing `Y₀` and `E ⅋ Y₀`. -/
theorem not_carrable_of_ground {Ob : Ctx → Prop} (hY : Ob (single 0)) (p : Hom E Γ) {k₀ : Fin Γ.len}
    (hg : Ground (p.term k₀)) (hE : Ob (E.append (single 0))) : ¬ Carrable Ob p := fun hp => by
  obtain ⟨R, -, c, hc⟩ := hp _ hE (groundSigma p k₀ hg)
  exact no_weak_pullback_of_ground p hg c fun d =>
    let ⟨m, hm, _⟩ := hc _ hY d
    ⟨m, hm⟩

/-- **F3.7 in `Fam_×(M)⁰`** (agent F): a map with a ground output is not carrable, even with the
formal empty object. Cones exist from `Y₀`, so the pullback cannot be `0`. -/
theorem not_carrableZero_of_ground (p : Hom E Γ) {k₀ : Fin Γ.len} (hg : Ground (p.term k₀)) :
    ¬ CarrableZero p := fun hp => by
  have hE : ObC (E.append (single 0)) := obC_append (single 0) (Nat.lt_of_lt_of_le
    (Fin.pos (p.att k₀)) (Nat.le_refl _))
  rcases (carrableZero_iff p).mp hp _ hE (groundSigma p k₀ hg) with hno | ⟨R, -, c, hc⟩
  · exact hno (single 0) Nat.one_pos (pairCone p hg
      (constMap E (fun _ => branchTerm .left) fun _ => oneVar_branchTerm _) X (M_X 0))
  · exact no_weak_pullback_of_ground p hg c fun d =>
      let ⟨m, hm, _⟩ := hc (single 0) Nat.one_pos d
      ⟨m, hm⟩

/-- **A map carrable in `Fam_×(M)⁰` has no ground output.** -/
theorem CarrableZero.not_ground {p : Hom E Γ} (hp : CarrableZero p) (k : Fin Γ.len) :
    ¬ Ground (p.term k) :=
  fun hg => not_carrableZero_of_ground p hg hp

end F37

/-! ## F3.8: comprehension-stable families are propositions times constants -/

section F38

variable {E Γ Δ : Ctx}

/-- **F3.8** (agent F): if `p : E → Γ` is carrable in `Fam_×(M)⁰`, then for every `σ : Δ → Γ` the
sections of `σ` through `p` are none, or in bijection with `Hom Δ B`, where `B = E.unused p.att`
is the constant type of the components that no output of `p` comes from. The bijection is
composition with the projection `E → B`, natural in `Δ` (`toUnused_comp_precomp`). -/
theorem sections_of_carrableZero {p : Hom E Γ} (hp : CarrableZero p) (σ : Hom Δ Γ) :
    Nonempty (Bijection (Sections p σ) (PLift (Nonempty (Sections p σ)) × Hom Δ (E.unused p.att))) ∧
      (sectionsBijection p hp.not_ground σ).toFun = fun u => (⟨⟨u⟩⟩, (E.toUnused p.att).comp u.1) :=
  ⟨⟨sectionsBijection p hp.not_ground σ⟩, rfl⟩

end F38

/-! ## Lemma U and `Fam_×(M)`: the term tuple of an arrow -/

section Encoding

/-- **The term tuple of an arrow** `f : Δ → Γ`: output `k` is `t_k` with `x` replaced by the
variable `att k`, the variable of `Δ`'s component that the output comes from. -/
def encode {Δ Γ : Ctx} (f : Hom Δ Γ) : Fin Γ.len → Term signature :=
  fun k => (f.term k).subst fun _ => .var (f.att k).val

/-- **The substitution of an arrow** `u : Δ → E`: the variable of `E`'s component `j` goes to the
`j`-th term of `u`'s tuple. -/
def encodeSubst {Δ E : Ctx} (u : Hom Δ E) : Nat → Term signature :=
  fun j => if h : j < E.len then encode u ⟨j, h⟩ else .var j

/-- **(U2) holds for this encoding**: the tuple of a composite is the substitution of the tuples. -/
theorem encode_comp {D E Γ : Ctx} (g : Hom E Γ) (f : Hom D E) :
    encode (g.comp f) = FreeTermLifts.comp (encode g) (encodeSubst f) := by
  funext k
  simp only [encode, FreeTermLifts.comp, Hom.comp_term, Hom.comp_att, inst,
    FreeTermLifts.subst_subst]
  have h : (g.att k).val < E.len := (g.att k).isLt
  congr 1
  funext _
  change _ = encodeSubst f (g.att k).val
  rw [encodeSubst, dite_eq_left h]
  rfl

/-- **(U3) fails for this encoding**: the constant maps `Y₀ ⅋ Y₀ → Y₀` with the term `r·l`, from the
first and from the second component, are distinct arrows with one tuple. So `Fam_×(M)` is not
presented by its term tuples in the sense of `FreeTermLifts.TuplePresentation`. -/
theorem encode_not_injective :
    ∃ f g : Hom ((single 0).append (single 0)) (single 0), f ≠ g ∧ encode f = encode g := by
  let c := dot (indexTerm 0) (branchTerm .left)
  have hc : ∀ i, M i 0 c := fun i => M_dot i 0 (oneVar_branchTerm .left)
  refine ⟨⟨fun _ => ⟨0, by decide⟩, fun _ => c, fun _ => hc _⟩,
    ⟨fun _ => ⟨1, by decide⟩, fun _ => c, fun _ => hc _⟩, fun h => ?_, ?_⟩
  · have := congrArg (fun f : Hom ((single 0).append (single 0)) (single 0) =>
      (f.att ⟨0, Nat.one_pos⟩).val) h
    simp at this
  · funext k
    simp only [encode]
    rw [FreeTermLifts.subst_of_ground (ground_indexDot (ground_branchTerm .left)),
      FreeTermLifts.subst_of_ground (ground_indexDot (ground_branchTerm .left))]

end Encoding

end TranscendentalSyntax.MLL.ProbeFamM
