import Probe.PolycategoryErasedCut
import Probe.PolycategoryUnsharedVehicle
import Probe.PolycategoryMemberCount
import Probe.PolycategoryPairing
import TranscendentalSyntax.LocatedOneClassProperness

/-!
# Probe (research only, #58 C3): the atomic sequent and its tests (P9 d′, smallest experiment)

Track P, the smallest experiment of the note on observations. Every result is [Lean] unless it is
labelled. `⊢ Xᵢ, Xᵢ^⊥` is placed at the roots `0` and `1` (`Θ₀ i`), with sites `s₀ = 0` and
`s₁ = 1` (`L₀`). `Orthogonal L₀ T Φ` is the model's relative orthogonality: `T ⊎ Φ` lies in the
universe at `L₀` and has exactly one correct saturated class. `wire (0, []) (1, [])` is the axiom
vehicle `Φ₀ = [+0(X), −1(X)]`, and `wm t₀ t₁` is the star `[+0(t₀), −1(t₁)]`.

**The tests** (constellations).
- `testL` (`T_l`), `[−0(l)] ⊎ [+1(l)]`, and `testR` (`T_r`), `[−0(r)] ⊎ [+1(r)]`: one test star at
  each root, with the same constant at both. They are meant to see the payloads: they pass a star
  whose payloads have a common instance in the constant (`pairTest_orthogonal`; the converse is
  [hand]).
- `testSep` (`T_sep`), `[X] ⊎ [−0(l)] ⊎ [+1(r)]`: a star of its own, `[X]` (`blank`), and one test
  star at each root, with different constants. It is meant to see the sharing: `[X]` is one class
  and links with nothing, so `T_sep ⊥ Φ` says that `[−0(l)] ⊎ [+1(r)] ⊎ Φ` has **no** class
  (`testSep_singleClass_iff`).

**The result.** For every admissible arrow `Φ` over `Θ₀ i`:
`SameErased Φ Φ₀ ↔ Orthogonal L₀ testSep Φ` (`sameErased_wire_iff_testSep`), and so
`SameErased Φ Φ₀ ↔ Orthogonal L₀ testL Φ ∧ Orthogonal L₀ testR Φ ∧ Orthogonal L₀ testSep Φ`
(`sameErased_wire_iff`). **`T_sep` is enough by itself**; `T_l` and `T_r` are implied by it, and
they do not replace it: the admissible arrow `[+0(X), −1(Y)]` passes both and not `T_sep`
(`unshared_testL_testR_not_testSep`). So no admissible arrow is a counterexample to either
direction. The reason `T_sep` sees the payloads as well: a test star that does not unify with the
payload it meets is isolated, so it is a class by itself (`unifiable_of_noClass`); a payload that
unifies with a constant is a variable or that constant (`var_or_eq_of_unifiable`); and every case
but one variable shared by the two rays has a joint solution, which is a class.

**The structure** (`exists_star`): an admissible arrow over `Θ₀ i` has one star
(`admissible_starCount`, `k⊗ + 1 = 1`), which holds one ray at each root besides plain rays; so it
is `~E` to a two-ray star `wm t₀ t₁`, and `T_sep ⊥ wm t₀ t₁` holds exactly when `t₀` and `t₁` are
one variable (`testSep_star_iff`).

**The corollary** (`definable_upToErased_iff`): for an admissible arrow `Φ`, there is a definable
arrow `Φ'` over `Θ₀ i` with `SameErased Φ Φ'` exactly when `Orthogonal L₀ testSep Φ`; the same with
the three tests (`definable_upToErased_iff_three`). The definable arrows over this sequent are all
`~E` the wire (`sameErased_wire_of_definable`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
the one sequent `⊢ Xᵢ, Xᵢ^⊥` at the roots, for every `i`. No `hMGU`. The tests are constellations,
not all in the orthogonal of the placement: `T_sep` fails the member `[+0(X), −1(Y)]`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeResidual (erasePlain keepRays ofFn_listStar)
open ProbeFormulaAssociativity (noClass_of_presentationEquiv)

/-! ## The sites and the tests -/

section Objects

/-- The site of the root `0`, and that of the root `1`. -/
abbrev s₀ : StableSite := .address (0, [])
abbrev s₁ : StableSite := .address (1, [])

theorem s₀_ne_s₁ : s₀ ≠ s₁ := fun h => by cases StableSite.address.inj h

/-- The sites of the experiment: the two roots. -/
abbrev L₀ : StableSite → Prop := fun ℓ => ℓ = s₀ ∨ ℓ = s₁

/-- **The two-ray star** `[+0(t₀), −1(t₁)]`. -/
abbrev wm (t₀ t₁ : Term signature) : RawConstellation signature := twoRay true s₀ t₀ false s₁ t₁

/-- **The pair test** `[−0(c)] ⊎ ([+1(c')] ⊎ ∅)`: one test star at each root. -/
abbrev pairTest (c c' : Term signature) : RawConstellation signature :=
  (oneRay false s₀ c).disjointUnion
    ((oneRay true s₁ c').disjointUnion (emptyConstellation signature))

/-- **The two constants**: the branch constants `l` and `r`. -/
abbrev constL : Term signature := branchTerm .left
abbrev constR : Term signature := branchTerm .right

/-- **The test `T_l`**: the constant `l` at both roots. -/
abbrev testL : RawConstellation signature := pairTest constL constL

/-- **The test `T_r`**: the constant `r` at both roots. -/
abbrev testR : RawConstellation signature := pairTest constR constR

/-- **The test `T_sep`**: a star of its own, and the constants `l` and `r` at the two roots. -/
abbrev testSep : RawConstellation signature := blank.disjointUnion (pairTest constL constR)

theorem plainTerm_constL : PlainTerm constL := plainTerm_branchTerm _
theorem plainTerm_constR : PlainTerm constR := plainTerm_branchTerm _

/-- The star with a test star at each end: `[−0(c)] ⊎ (wm t₀ t₁ ⊎ [+1(c')])`. -/
abbrev gl (c t₀ t₁ c' : Term signature) : RawConstellation signature :=
  gluing (oneRay false s₀ c) (wm t₀ t₁) (oneRay true s₁ c')

noncomputable def pairEquiv (c c' t₀ t₁ : Term signature) :
    ((pairTest c c').disjointUnion (wm t₀ t₁)).PresentationEquiv (gl c t₀ t₁ c') :=
  axiomEquiv (oneRay false s₀ c) (oneRay true s₁ c') (wm t₀ t₁)

theorem supportBelow_oneRay (b : Bool) (ℓ : StableSite) (c : Term signature) :
    (oneRay b ℓ c).SupportBelow 1 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simp at this
  omega

end Objects

/-! ## The pair tests -/

section Pair

variable {c c' t₀ t₁ : Term signature}

/-- **A star with the two test stars, solved jointly, is in the universe and has one class.** -/
theorem gl_universe_singleClass (hc : PlainTerm c) (hc' : PlainTerm c') (h₀ : PlainTerm t₀)
    (h₁ : PlainTerm t₁) (hj : ∃ α μ β : Nat → Term signature, Term.subst α c = Term.subst μ t₀ ∧
      Term.subst μ t₁ = Term.subst β c') :
    Universe L₀ (gl c t₀ t₁ c') ∧ (gl c t₀ t₁ c').SingleClass selectStable := by
  obtain ⟨α, μ, β, hj⟩ := hj
  exact gluing_universe_singleClass (c₁ := true) (c₂ := false) (α := α) (μ := μ) (β := β)
    (side_oneRay false s₀ hc) (side_oneRay true s₁ hc') (by rfl) s₀_ne_s₁ h₀ h₁
    (supportBelow_oneRay _ _ _) (supportBelow_oneRay _ _ _) hj

/-- **The pair test passes a star whose payloads are solved jointly** by the two constants. -/
theorem pairTest_orthogonal (hc : PlainTerm c) (hc' : PlainTerm c') (h₀ : PlainTerm t₀)
    (h₁ : PlainTerm t₁) (hj : ∃ α μ β : Nat → Term signature, Term.subst α c = Term.subst μ t₀ ∧
      Term.subst μ t₁ = Term.subst β c') :
    Orthogonal L₀ (pairTest c c') (wm t₀ t₁) := by
  have hg := gl_universe_singleClass hc hc' h₀ h₁ hj
  have e := pairEquiv c c' t₀ t₁
  exact ⟨hg.1.of_equiv (fun _ h => h) e.symm,
    RawConstellation.SingleClass.of_presentationEquiv e.symm hg.2⟩

/-- **The wire passes `T_l` and `T_r`**; so does the star with its variable unshared. -/
theorem pairTest_passes (c : Term signature) (hc : PlainTerm c) (x y : Nat) :
    Orthogonal L₀ (pairTest c c) (wm (.var x) (.var y)) :=
  pairTest_orthogonal hc hc (PlainTerm.var x) (PlainTerm.var y)
    ⟨Term.var, fun _ => c, Term.var, Term.subst_var _, (Term.subst_var _).symm⟩

end Pair

/-! ## The separating test -/

section Separating

variable {t₀ t₁ : Term signature}

/-- **A test star that does not unify with the payload it meets leaves a class**: it links with
nothing, and is a class by itself. -/
theorem unifiable_of_noClass {c₁ c₂ : Bool} {ℓ₁ ℓ₂ : StableSite} {w₁ w₂ c c' : Term signature}
    (hℓ : ℓ₁ ≠ ℓ₂) (h₁ : PlainTerm w₁) (h₂ : PlainTerm w₂) (hc : PlainTerm c) (hc' : PlainTerm c')
    (hno : (gluing (oneRay (!c₁) ℓ₁ c) (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂)
      (oneRay (!c₂) ℓ₂ c')).NoClass selectStable) : Unifiable c w₁ := by
  refine Classical.byContradiction fun hu => ?_
  have hn : (oneRay (!c₁) ℓ₁ c).NoLinkAcross
      ((twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂).disjointUnion (oneRay (!c₂) ℓ₂ c')) selectStable := fun r s => by
    obtain ⟨-, -, hr⟩ := rayRef_ofList_unaryStar r.rayRef_eq
    have hs : s.value = siteRay c₁ ℓ₁ w₁ ∨ s.value = siteRay c₂ ℓ₂ w₂ ∨
        s.value = siteRay (!c₂) ℓ₂ c' := by
      have h := s.rayRef_eq
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · rcases twoRay_rayRef h with ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩
        · exact .inl e
        · exact .inr (.inl e)
      · exact .inr (.inr (rayRef_ofList_unaryStar h).2.2)
    rw [hr]
    constructor <;> intro hd <;> rcases hs with e | e | e <;> rw [e] at hd
    · exact hu ((dual_siteRay_iff hc h₁).mp hd).2.2
    · exact hℓ ((dual_siteRay_iff hc h₂).mp hd).2.1
    · exact hℓ ((dual_siteRay_iff hc hc').mp hd).2.1
    · exact hu ((dual_siteRay_iff h₁ hc).mp hd).2.2.symm
    · exact hℓ ((dual_siteRay_iff h₂ hc).mp hd).2.1.symm
    · exact hℓ ((dual_siteRay_iff hc' hc).mp hd).2.1.symm
  obtain ⟨d, -⟩ := oneRay_singleClass (c := !c₁) (ℓ := ℓ₁) hc
  exact hno (RayInjectiveCorrectSaturatedDiagram.inl _ hn d)

/-- **A gluing read from the other end.** -/
noncomputable def gluingSwap {A M M' B : RawConstellation signature} (e : M.PresentationEquiv M') :
    (gluing A M B).PresentationEquiv (gluing B M' A) :=
  let i := RawConstellation.PresentationEquiv.refl
  ((i A).disjointUnion (RawConstellation.disjointUnion_comm M B)).trans
    ((RawConstellation.disjointUnion_assoc A B M).symm.trans
      (((RawConstellation.disjointUnion_comm A B).disjointUnion (i M)).trans
        ((RawConstellation.disjointUnion_assoc B A M).trans
          ((i B).disjointUnion ((RawConstellation.disjointUnion_comm A M).trans
            (e.disjointUnion (i A)))))))

/-- **A payload that unifies with a constant is a variable or the constant.** -/
theorem var_or_eq_of_unifiable {b : Branch} {t : Term signature}
    (h : Unifiable (branchTerm b) t) : (∃ x, t = .var x) ∨ t = branchTerm b := by
  cases t with
  | var x => exact .inl ⟨x, rfl⟩
  | app head args =>
      obtain ⟨α, β, e⟩ := h
      rw [subst_branchTerm] at e
      right
      cases b <;>
      · change Term.app _ _ = Term.app head fun i => Term.subst β (args i) at e
        injection e with e₁ e₂
        subst e₁
        exact congrArg (Term.app _) (funext fun j => Fin.elim0 j)

/-- **If the star with the two constants has no class, its payloads are one variable.** -/
theorem eq_var_of_noClass (h₀ : PlainTerm t₀) (h₁ : PlainTerm t₁)
    (hno : (gl constL t₀ t₁ constR).NoClass selectStable) : ∃ x, t₀ = .var x ∧ t₁ = .var x := by
  have hl : Unifiable constL t₀ := unifiable_of_noClass (c₁ := true) (c₂ := false) s₀_ne_s₁ h₀ h₁
    plainTerm_constL plainTerm_constR hno
  have hr : Unifiable constR t₁ := unifiable_of_noClass (c₁ := false) (c₂ := true)
    (ℓ₁ := s₁) (ℓ₂ := s₀) (c := constR) (c' := constL) (Ne.symm s₀_ne_s₁) h₁ h₀ plainTerm_constR
    plainTerm_constL (noClass_of_presentationEquiv
      (gluingSwap (ofListSingle (binaryStar_swap _ _))) hno)
  have solved : ∀ μ : Nat → Term signature, Term.subst μ t₀ = constL → Term.subst μ t₁ = constR →
      False := fun μ e₀ e₁ => by
    obtain ⟨-, d, -⟩ := gl_universe_singleClass plainTerm_constL plainTerm_constR h₀ h₁
      ⟨Term.var, μ, Term.var, (Term.subst_var _).trans e₀.symm, e₁.trans (Term.subst_var _).symm⟩
    exact hno d
  rcases var_or_eq_of_unifiable hl with ⟨x, rfl⟩ | rfl <;>
    rcases var_or_eq_of_unifiable hr with ⟨y, rfl⟩ | rfl
  · by_cases hxy : x = y
    · exact ⟨x, rfl, hxy ▸ rfl⟩
    · exact (solved (fun n => if n = x then constL else constR) (ite_eq_left rfl)
        (ite_eq_right fun e => hxy e.symm)).elim
  · exact (solved (fun _ => constL) rfl (subst_branchTerm _ _)).elim
  · exact (solved (fun _ => constR) (subst_branchTerm _ _) rfl).elim
  · exact (solved Term.var (Term.subst_var _) (Term.subst_var _)).elim

/-- The rays of the star with a test star at each end. -/
theorem gl_rayRef {c c' : Term signature} {n p : Nat} {x : Term signature}
    (h : (gl c t₀ t₁ c').rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = siteRay false s₀ c) ∨ (n = 1 ∧ p = 0 ∧ x = siteRay true s₀ t₀) ∨
      (n = 1 ∧ p = 1 ∧ x = siteRay false s₁ t₁) ∨ (n = 3 ∧ p = 0 ∧ x = siteRay true s₁ c') := by
  rcases rayRef_gluing h with ⟨hn, h⟩ | ⟨hn, h⟩ | ⟨hn, h⟩
  · obtain ⟨hk, rfl, rfl⟩ := rayRef_ofList_unaryStar h
    exact .inl ⟨by omega, rfl, rfl⟩
  · rcases twoRay_rayRef h with ⟨hk, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨by omega, rfl, rfl⟩))
  · obtain ⟨hk, rfl, rfl⟩ := rayRef_ofList_unaryStar h
    exact .inr (.inr (.inr ⟨by omega, rfl, rfl⟩))

theorem gl_atMostOnePartner {c c' : Term signature} (hc : PlainTerm c) (hc' : PlainTerm c')
    (h₀ : PlainTerm t₀) (h₁ : PlainTerm t₁) : (gl c t₀ t₁ c').AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b d x y z ha hb hd hdb hdd => by
    have links := fun a b h => linkedRefs_gluing (c₁ := true) (c₂ := false) (w₁ := t₀) (w₂ := t₁)
      (A := oneRay false s₀ c) (B := oneRay true s₁ c') (side_oneRay false s₀ hc)
      (side_oneRay true s₁ hc') s₀_ne_s₁ h₀ h₁ a b h
    rcases links a b ⟨_, _, ha, hb, hdb⟩ with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
      rcases links a d ⟨_, _, ha, hd, hdd⟩ with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
      rw [p2, q2] <;> rw [p1] at q1 <;> simp only [Prod.mk.injEq] at q1 ⊢ <;> omega

/-- **The star whose rays share a variable has no class with the two constants**: the variable would
be `l` and `r`. Both ends link to it, and the class has one substitution per star, solving them. -/
theorem gl_shared_noClass (x : Nat) :
    (gl constL (.var x) (.var x) constR).NoClass selectStable := by
  intro D
  have hone : (gl constL (.var x) (.var x) constR).AtMostOnePartner selectStable :=
    gl_atMostOnePartner plainTerm_constL plainTerm_constR (PlainTerm.var x) (PlainTerm.var x)
  have v00 : (gl constL (.var x) (.var x) constR).rayRef 0 0 = some (siteRay false s₀ constL) := rfl
  have v10 : (gl constL (.var x) (.var x) constR).rayRef 1 0 =
      some (siteRay true s₀ (.var x)) := rfl
  have v11 : (gl constL (.var x) (.var x) constR).rayRef 1 1 =
      some (siteRay false s₁ (.var x)) := rfl
  have v30 : (gl constL (.var x) (.var x) constR).rayRef 3 0 = some (siteRay true s₁ constR) := rfl
  have d10 : Dual selectStable (siteRay true s₀ (Term.var x : Term signature))
      (siteRay false s₀ constL) :=
    (dual_siteRay_iff (PlainTerm.var x) plainTerm_constL).mpr ⟨rfl, rfl, unifiable_var x _⟩
  have d13 : Dual selectStable (siteRay false s₁ (Term.var x : Term signature))
      (siteRay true s₁ constR) :=
    (dual_siteRay_iff (PlainTerm.var x) plainTerm_constR).mpr ⟨rfl, rfl, unifiable_var x _⟩
  have hreach : ∀ o : (gl constL (.var x) (.var x) constR).Occurrence,
      (gl constL (.var x) (.var x) constR).LinkReach selectStable o.val 1 := by
    intro o
    have l01 : (gl constL (.var x) (.var x) constR).Linked selectStable 0 1 :=
      RawConstellation.linked_of_rayRef (a := (0, 0)) (b := (1, 0)) v00 v10
        ((dual_siteRay_iff plainTerm_constL (PlainTerm.var x)).mpr
          ⟨rfl, rfl, (unifiable_var x _).symm⟩)
    have l31 : (gl constL (.var x) (.var x) constR).Linked selectStable 3 1 :=
      RawConstellation.linked_of_rayRef (a := (3, 0)) (b := (1, 1)) v30 v11
        ((dual_siteRay_iff plainTerm_constR (PlainTerm.var x)).mpr
          ⟨rfl, rfl, (unifiable_var x _).symm⟩)
    rcases isSome_gluing o.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals have := eq_zero_of_ofList_singleton_isSome _ h2
    · rw [show o.val = 0 by omega]
      exact .single l01
    · rw [show o.val = 1 by omega]
      exact .refl
    · rw [show o.val = 3 by omega]
      exact .single l31
  obtain ⟨α, hα⟩ := D.exists_vertexSubstitution_solving_links hone hreach
  obtain ⟨β, e₁⟩ := hα 0 _ 0 0 _ v10 v00 d10
  obtain ⟨β', e₂⟩ := hα 1 _ 3 0 _ v11 v30 d13
  have k₁ := subst_underlying_siteRay_inj (PlainTerm.var x) plainTerm_constL e₁
  have k₂ := subst_underlying_siteRay_inj (PlainTerm.var x) plainTerm_constR e₂
  rw [subst_branchTerm] at k₁ k₂
  exact Branch.noConfusion (branchTerm_injective (k₁.symm.trans k₂))

/-- **The separating test regrouped**: the blank star beside the star with the two constants. -/
noncomputable def sepEquiv (t₀ t₁ : Term signature) :
    (testSep.disjointUnion (wm t₀ t₁)).PresentationEquiv
      (blank.disjointUnion (gl constL t₀ t₁ constR)) :=
  (RawConstellation.disjointUnion_assoc blank (pairTest constL constR) (wm t₀ t₁)).trans
    ((RawConstellation.PresentationEquiv.refl blank).disjointUnion (pairEquiv constL constR t₀ t₁))

/-- **Exactly one class beside `T_sep` means no class in the rest**, for every constellation: the
star `[X]` is one class and links with nothing. -/
theorem testSep_singleClass_iff (Φ : RawConstellation signature) :
    (testSep.disjointUnion Φ).SingleClass selectStable ↔
      ((pairTest constL constR).disjointUnion Φ).NoClass selectStable := by
  have hb : blank.SingleClass selectStable := (blank_oneClass (L := L₀)).2
  obtain ⟨d, -⟩ := id hb
  have e := RawConstellation.disjointUnion_assoc blank (pairTest constL constR) Φ
  constructor
  · intro h
    rcases (singleClass_disjointUnion_iff (blank_noLinkAcross _)).mp
      (RawConstellation.SingleClass.of_presentationEquiv e h) with ⟨-, hn⟩ | ⟨hn, -⟩
    · exact hn
    · exact (hn d).elim
  · intro h
    exact RawConstellation.SingleClass.of_presentationEquiv e.symm
      ((singleClass_disjointUnion_iff (blank_noLinkAcross _)).mpr (.inl ⟨hb, h⟩))

/-- **`T_sep` passes the star whose rays share a variable.** -/
theorem testSep_orthogonal (x : Nat) : Orthogonal L₀ testSep (wm (.var x) (.var x)) := by
  have hs := (testSep_singleClass_iff _).mpr
    (noClass_of_presentationEquiv (pairEquiv constL constR (.var x) (.var x)).symm
      (gl_shared_noClass x))
  have e := sepEquiv (.var x) (.var x)
  have hb : blank.SupportBelow 1 := fun j hj => by
    rw [blank_isSome hj]
    omega
  have hM : (wm (.var x) (.var x)).SupportBelow 1 := fun i hi => by
    have := RawConstellation.ofList_isSome_iff.mp hi
    simp at this
    omega
  have hu : Universe L₀ (blank.disjointUnion (gl constL (.var x) (.var x) constR)) := by
    refine ⟨⟨⟨_, hb.disjointUnion ((supportBelow_oneRay _ _ _).disjointUnion
      (hM.disjointUnion (supportBelow_oneRay _ _ _)))⟩, ?_, ?_⟩, ?_⟩
    · exact RawConstellation.AtMostOnePartner.disjointUnion (blank_noLinkAcross _)
        (RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha _ _ hd _ =>
          absurd (blank_rayRef ha ▸ hd.1) (not_selected_var 0))
        (gl_atMostOnePartner plainTerm_constL plainTerm_constR (PlainTerm.var x) (PlainTerm.var x))
    · exact (RawConstellation.SingleClass.of_presentationEquiv e hs).finiteClasses
    · intro k p y hy
      rw [RawConstellation.rayRef_disjointUnion] at hy
      split at hy
      · rw [blank_rayRef hy]
        exact .inr (PlainTerm.var 0)
      · rcases gl_rayRef hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact .inl ⟨_, _, _, .inl rfl, plainTerm_constL, rfl⟩
        · exact .inl ⟨_, _, _, .inl rfl, PlainTerm.var x, rfl⟩
        · exact .inl ⟨_, _, _, .inr rfl, PlainTerm.var x, rfl⟩
        · exact .inl ⟨_, _, _, .inr rfl, plainTerm_constR, rfl⟩
  exact ⟨hu.of_equiv (fun _ h => h) e.symm, hs⟩

/-- **`T_sep` passes a two-ray star exactly when its payloads are one variable.** -/
theorem testSep_star_iff (h₀ : PlainTerm t₀) (h₁ : PlainTerm t₁) :
    Orthogonal L₀ testSep (wm t₀ t₁) ↔ ∃ x, t₀ = .var x ∧ t₁ = .var x := by
  constructor
  · exact fun h => eq_var_of_noClass h₀ h₁ (noClass_of_presentationEquiv
      (pairEquiv constL constR t₀ t₁) ((testSep_singleClass_iff _).mp h.2))
  · rintro ⟨x, rfl, rfl⟩
    exact testSep_orthogonal x

end Separating

/-! ## The admissible arrows over the atomic sequent -/

section Structure

open Classical

variable {i : Nat} {Φ : RawConstellation signature}

/-- **The placement of `⊢ Xᵢ, Xᵢ^⊥`** at the roots `0` and `1`. -/
abbrev Θ₀ (i : Nat) : Placement := rootPlacement [.atom i, .negAtom i] 0

/-- **A count of one has one element.** -/
theorem eq_of_keyCount_eq_one {N : Nat} {S : Nat → Prop} (h : keyCount N S = 1) {a b : Nat}
    (ha : a < N) (hb : b < N) (hSa : S a) (hSb : S b) : a = b := by
  refine Classical.byContradiction fun hab => ?_
  have e : keyCount N S = keyCount N fun j => j = a ∨ (j = b ∨ (S j ∧ j ≠ a ∧ j ≠ b)) :=
    keyCount_congr fun j _ => ⟨fun hj => by
      by_cases hja : j = a
      · exact .inl hja
      · by_cases hjb : j = b
        · exact .inr (.inl hjb)
        · exact .inr (.inr ⟨hj, hja, hjb⟩), fun hj => by
      rcases hj with rfl | rfl | hj
      · exact hSa
      · exact hSb
      · exact hj.1⟩
  rw [h, keyCount_or (fun j _ h₁ h₂ => h₂.elim (fun h => hab (h₁ ▸ h)) fun h => h.2.1 h₁),
    keyCount_or (fun j _ h₁ h₂ => h₂.2.2 h₁), keyCount_eq_one ha, keyCount_eq_one hb] at e
  omega

/-- **The sites of the atomic sequent.** -/
theorem placedSites_Θ₀ {ℓ : StableSite} (h : placedSites (Θ₀ i) ℓ) : L₀ ℓ := by
  obtain ⟨c, hc, hℓ⟩ := h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inl hℓ
  · rw [List.mem_singleton.mp hc] at hℓ
    exact .inr hℓ

/-- **An admissible arrow over the atomic sequent has one star** (`admissible_starCount`,
`k⊗ + 1 = 1`). -/
theorem star_eq (h : IsAdmissibleArrow (Θ₀ i) Φ) {k k' : Nat} (hk : (Φ k).isSome)
    (hk' : (Φ k').isSome) : k = k' := by
  obtain ⟨M, hM⟩ := h.arrow.mem.1.1.1
  have hN : ∀ ℓ, placedSites (Θ₀ i) ℓ → ℓ.key < s₀.key + s₁.key + 1 := fun ℓ hℓ => by
    rcases placedSites_Θ₀ hℓ with rfl | rfl <;> omega
  have hc := admissible_starCount h.arrow.apart (by simp [rootPlacement]) h hM hN
  exact eq_of_keyCount_eq_one (hc.trans rfl) (hM k hk) (hM k' hk') hk hk'

/-- **The structure of the admissible arrows over the atomic sequent.** Such an arrow has one star,
which holds one ray at each root, and up to its plain rays is the two-ray star with their
payloads. -/
theorem exists_star (h : IsAdmissibleArrow (Θ₀ i) Φ) :
    ∃ (k p₀ p₁ : Nat) (t₀ t₁ : Term signature), Φ.rayRef k p₀ = some (siteRay true s₀ t₀) ∧
      Φ.rayRef k p₁ = some (siteRay false s₁ t₁) ∧ PlainTerm t₀ ∧ PlainTerm t₁ ∧
        SameErased Φ (wm t₀ t₁) := by
  have hΘ := h.arrow.apart
  have hl : Located (placedSites (Θ₀ i)) Φ := h.arrow.mem.1.2
  have hu := placed_atMostOneRayPerSite hΘ h.arrow.mem
  obtain ⟨-, k₀, p₀, t₀, e₀⟩ := (h.admissible (.atom i, (0, [])) List.mem_cons_self).complete []
    (List.mem_singleton_self _)
  obtain ⟨-, k₁, p₁, t₁, e₁⟩ := (h.admissible (.negAtom i, (1, []))
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))).complete [] (List.mem_singleton_self _)
  change Φ.rayRef k₀ p₀ = some (siteRay true s₀ t₀) at e₀
  change Φ.rayRef k₁ p₁ = some (siteRay false s₁ t₁) at e₁
  obtain rfl : k₁ = k₀ := star_eq h (RawConstellation.isSome_of_rayRef e₁)
    (RawConstellation.isSome_of_rayRef e₀)
  refine ⟨k₁, p₀, p₁, t₀, t₁, e₀, e₁, (hl.rayRef_siteRay e₀).1, (hl.rayRef_siteRay e₁).1, ?_⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef e₀)
  have sg₀ : placedSign (Θ₀ i) s₀ = true :=
    placedSign_eq_leafSign hΘ (c := (.atom i, (0, []))) List.mem_cons_self rfl
  have sg₁ : placedSign (Θ₀ i) s₁ = false :=
    (placedSign_eq_leafSign hΘ (c := (.negAtom i, (1, [])))
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl).trans (by simp [isNegativeLeaf])
  -- the rays that are not plain are the two site rays
  have hray : ∀ {p x}, Φ.rayRef k₁ p = some x → ¬ PlainTerm x →
      (p = p₀ ∧ x = siteRay true s₀ t₀) ∨ (p = p₁ ∧ x = siteRay false s₁ t₁) := by
    intro p x hx hn
    rcases hl k₁ p x hx with ⟨b, ℓ, t, -, -, rfl⟩ | hp
    · obtain ⟨rfl, hℓ⟩ := sign_of_admissible hΘ h hx
      rcases placedSites_Θ₀ hℓ with rfl | rfl
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (hu.eq hx (by rw [sg₀]; exact e₀))
        exact .inl ⟨rfl, Option.some.inj (hx.symm.trans e₀)⟩
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (hu.eq hx (by rw [sg₁]; exact e₁))
        exact .inr ⟨rfl, Option.some.inj (hx.symm.trans e₁)⟩
    · exact absurd hp hn
  have at_ : ∀ {p t}, Φ.rayRef k₁ p = some t → t ∈ List.ofFn s.2 := fun {p t} hp => by
    rw [rayRef_of_star hs] at hp
    split at hp
    · exact List.mem_ofFn.mpr ⟨_, Option.some.inj hp⟩
    · cases hp
  let q : Term signature → Bool := fun t => @decide (¬ PlainTerm t) (Classical.propDecidable _)
  have hq : ∀ t, q t = true ↔ ¬ PlainTerm t := fun t =>
    @decide_eq_true_iff _ (Classical.propDecidable _)
  have hmem : ∀ a, a ∈ (List.ofFn s.2).filter q ↔
      a ∈ [siteRay true s₀ t₀, siteRay false s₁ t₁] := fun a => by
    rw [List.mem_filter, hq]
    constructor
    · rintro ⟨ha, hn⟩
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ha
      rcases hray (p := p.val) (by rw [rayRef_of_star hs, dite_eq_left p.isLt]) hn with
        ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp
    · intro ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨at_ e₀, siteRay_not_plain⟩
      · rw [List.mem_singleton.mp ha]
        exact ⟨at_ e₁, siteRay_not_plain⟩
  have hnd : ((List.ofFn s.2).filter q).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_filter, List.pairwise_iff_getElem]
    intro a b ha hb hab hna hnb he
    rw [List.getElem_ofFn] at hna hnb he
    rw [List.getElem_ofFn] at he
    have ra : Φ.rayRef k₁ a = some (s.2 ⟨a, by simpa using ha⟩) := by
      rw [rayRef_of_star hs, dite_eq_left]
    have rb : Φ.rayRef k₁ b = some (s.2 ⟨b, by simpa using hb⟩) := by
      rw [rayRef_of_star hs, dite_eq_left]
    rcases hray ra ((hq _).mp hna) with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ <;>
      rcases hray rb ((hq _).mp hnb) with ⟨rfl, eb⟩ | ⟨rfl, eb⟩
    · omega
    · exact s₀_ne_s₁ (siteRay_inj (ea.symm.trans (he.trans eb))).2.1
    · exact s₀_ne_s₁ (siteRay_inj (ea.symm.trans (he.trans eb))).2.1.symm
    · omega
  have hnd' : [siteRay true s₀ t₀, siteRay false s₁ t₁].Nodup := by
    simp [List.Nodup, List.pairwise_cons]
    exact fun e => s₀_ne_s₁ (siteRay_inj e).2.1
  obtain ⟨g⟩ : Nonempty ((starKeep (fun t => ¬ PlainTerm t) s).VariantMap
      (binaryStar (siteRay true s₀ t₀) (siteRay false s₁ t₁))) := by
    refine RawStar.nonempty_variantMap_of_perm ?_
    rw [← listStar_pair, ofFn_listStar]
    unfold starKeep
    rw [ofFn_listStar]
    exact (List.perm_ext_iff_of_nodup hnd hnd').mpr hmem
  -- up to its plain rays, the arrow is the two-ray star
  have hk : erasePlain Φ k₁ = some (starKeep (fun t => ¬ PlainTerm t) s) := by
    show keepRays (fun t => ¬ PlainTerm t) Φ k₁ = _
    rw [keepRays_apply, hs]
    rfl
  have hall : ∀ o : (erasePlain Φ).Occurrence, o.val = k₁ := fun o =>
    star_eq h ((keepRays_isSome _ _ _).symm.trans o.property) (by rw [hs]; rfl)
  have hE : (erasePlain Φ).PresentationEquivalent (wm t₀ t₁) :=
    ⟨⟨⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨k₁, by rw [hk]; rfl⟩, fun o => Subtype.ext (hall o).symm,
      fun o => Subtype.ext (eq_zero_of_ofList_singleton_isSome _ o.property).symm⟩, fun o =>
      (RawStar.VariantMap.ofEq (Option.some.inj ((Option.some_get o.property).trans
        (by rw [hall o, hk])))).trans g⟩⟩
  exact (sameErased_erasePlain Φ).trans (SameErased.of_equivalent hE)

/-- **The shared star is a renaming of the wire.** -/
theorem sameErased_shared (x : Nat) :
    SameErased (wm (.var x) (.var x)) (wire (0, []) (1, [])) := by
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(x, 0)] (by simp)
  have hx : ρ.forward x = 0 := hρ _ (List.mem_singleton_self _)
  refine SameErased.of_equivalent ⟨ofListSingle ⟨IndexBijection.identity _, ρ, fun j => ?_⟩⟩
  match j with
  | ⟨0, _⟩ => exact congrArg (siteRay true s₀) (congrArg Term.var hx)
  | ⟨1, _⟩ => exact congrArg (siteRay false s₁) (congrArg Term.var hx)

/-- **`T_sep` sees the wire up to its plain rays**, among the admissible arrows over `⊢ Xᵢ, Xᵢ^⊥`
at the roots `0` and `1`: `Φ ~E Φ₀` exactly when `T_sep ⊥ Φ`, at the two sites. -/
theorem sameErased_wire_iff_testSep (h : IsAdmissibleArrow (Θ₀ i) Φ) :
    SameErased Φ (wire (0, []) (1, [])) ↔ Orthogonal L₀ testSep Φ := by
  constructor
  · intro e
    rw [orthogonal_sameErased_iff e]
    exact testSep_orthogonal 0
  · intro hT
    obtain ⟨-, -, -, t₀, t₁, -, -, h₀, h₁, e⟩ := exists_star h
    rw [orthogonal_sameErased_iff e] at hT
    obtain ⟨x, rfl, rfl⟩ := (testSep_star_iff h₀ h₁).mp hT
    exact e.trans (sameErased_shared x)

/-- **The three tests.** -/
theorem sameErased_wire_iff (h : IsAdmissibleArrow (Θ₀ i) Φ) :
    SameErased Φ (wire (0, []) (1, [])) ↔
      Orthogonal L₀ testL Φ ∧ Orthogonal L₀ testR Φ ∧ Orthogonal L₀ testSep Φ := by
  refine ⟨fun e => ⟨?_, ?_, ?_⟩, fun hT => (sameErased_wire_iff_testSep h).mpr hT.2.2⟩
  · rw [orthogonal_sameErased_iff e]
    exact pairTest_passes constL plainTerm_constL 0 0
  · rw [orthogonal_sameErased_iff e]
    exact pairTest_passes constR plainTerm_constR 0 0
  · exact (sameErased_wire_iff_testSep h).mp e

/-- **`T_l` and `T_r` are not enough**: the admissible arrow `[+0(X), −1(Y)]` passes both, and not
`T_sep`. -/
theorem unshared_testL_testR_not_testSep (i : Nat) :
    IsAdmissibleArrow (Θ₀ i) (unshared (0, []) (1, [])) ∧
      Orthogonal L₀ testL (unshared (0, []) (1, [])) ∧
        Orthogonal L₀ testR (unshared (0, []) (1, [])) ∧
          ¬ Orthogonal L₀ testSep (unshared (0, []) (1, [])) := by
  refine ⟨unshared_isAdmissibleArrow (rootPlacement_apart [.atom i, .negAtom i] 0),
    pairTest_passes constL plainTerm_constL 0 1, pairTest_passes constR plainTerm_constR 0 1,
    fun h => ?_⟩
  obtain ⟨x, e, e'⟩ := (testSep_star_iff (PlainTerm.var 0) (PlainTerm.var 1)).mp h
  injection e with e
  injection e' with e'
  omega

/-! ## The definable arrows -/

/-- **A definable arrow over the atomic sequent is `~E` the wire.** -/
theorem sameErased_wire_of_definable (h : IsDefinableArrow (Θ₀ i) Φ) :
    SameErased Φ (wire (0, []) (1, [])) := by
  obtain ⟨k, p₀, p₁, t₀, t₁, e₀, e₁, -, -, e⟩ := exists_star h.admissible
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef e₀)
  obtain ⟨b, ℓ, ℓ', x, rfl⟩ := h.wires k s hs
  have hx : t₀ = .var x := by
    rcases rayRef_binary hs e₀ with ⟨-, e⟩ | ⟨-, e⟩ <;> exact (siteRay_inj e).2.2
  have hy : t₁ = .var x := by
    rcases rayRef_binary hs e₁ with ⟨-, e⟩ | ⟨-, e⟩ <;> exact (siteRay_inj e).2.2
  subst hx hy
  exact e.trans (sameErased_shared x)

/-- **Definable up to `~E`, at the atomic sequent.** For an admissible arrow `Φ` over `⊢ Xᵢ, Xᵢ^⊥`
at the roots, there is a definable arrow `Φ'` there with `Φ ~E Φ'` exactly when `T_sep ⊥ Φ`. -/
theorem definable_upToErased_iff (h : IsAdmissibleArrow (Θ₀ i) Φ) :
    (∃ Φ', IsDefinableArrow (Θ₀ i) Φ' ∧ SameErased Φ Φ') ↔ Orthogonal L₀ testSep Φ := by
  rw [← sameErased_wire_iff_testSep h]
  exact ⟨fun ⟨_, hd, e⟩ => e.trans (sameErased_wire_of_definable hd),
    fun e => ⟨_, axiomVehicle_definable i, e⟩⟩

/-- **The same with the three tests.** -/
theorem definable_upToErased_iff_three (h : IsAdmissibleArrow (Θ₀ i) Φ) :
    (∃ Φ', IsDefinableArrow (Θ₀ i) Φ' ∧ SameErased Φ Φ') ↔
      Orthogonal L₀ testL Φ ∧ Orthogonal L₀ testR Φ ∧ Orthogonal L₀ testSep Φ := by
  rw [← sameErased_wire_iff h]
  exact ⟨fun ⟨_, hd, e⟩ => e.trans (sameErased_wire_of_definable hd),
    fun e => ⟨_, axiomVehicle_definable i, e⟩⟩

end Structure

end TranscendentalSyntax.MLL.ProbeMultiplicative
