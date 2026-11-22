import Probe.V0Prefix

/-!
# Probe (experiment only, #58 C3): (V0) with a *selected* extra objective prefix colour `c`

The selection is `selC = selectStable ∪ {c}` (`selectStable⁺`); the universe `OUC L` (`𝒰ᵒ⁺`) is
`ProbeV0Prefix`'s located condition (`OLocated`: selected site rays `±ℓ(t)` with `L ℓ`, plain
padding, and `±c(t)`, `±t(t)` with `t` plain) with the linear base taken for `selC`. `O¹`,
negations, `Ωᵒ_i` and the axiom membership are all taken for `selC` (`OOneC`, `onegC`, `OΩC`,
`oaxiomParC`). `t` stays unselected, so its rays stay inert.

- Step 1: `singleClass_congr`, `linear_congr` (no ray coloured `c`: same links, same class count).
- Members are `c`-free (`orth_noC`) and keep `ProbeV0Prefix`'s shape (`member_sideC`).
- Gate 1: `mistyped_rejectedC`; `typed_realised_cfree` against every `c`-free test; against the
  classless test `K` (`K_otest`, `K_classless`, `K_unreached`), `realised_junk`. Tests with
  `c`-trees joined to the special star are not covered.
- Step 3: tests of two positive atoms link through `c` (`tests_link`), and the orthogonal of the
  pretensor of their tests is empty (`par_atoms_empty`).

Counting classes, the library's ray-injective execution, stable sites. A reconstruction (#58's
label 6), not ES2022 Def 6.1 or Thm 6.14 as printed. Experiment only.
-/

namespace TranscendentalSyntax.MLL.ProbeV0SelC

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples ProbeV0Prefix

/-! ## Step 1: selections that agree on the rays present -/

section Congruence

variable {σ : Signature} {Φ : RawConstellation σ} {S S' : Bool → Nat → Prop}

theorem singleClass_of_sameLinks (h : Φ.SameLinks S S') (hs : Φ.SingleClass S) :
    Φ.SingleClass S' := by
  obtain ⟨d, hd⟩ := hs
  let e := RayInjectiveCorrectSaturatedDiagram.reselectBijection h
  exact ⟨e.forward d, fun d' => by rw [← e.rightInv d', hd (e.backward d')]⟩

theorem finiteClasses_of_sameLinks (h : Φ.SameLinks S S') (hs : Φ.FiniteClasses S) :
    Φ.FiniteClasses S' := by
  obtain ⟨L, hL⟩ := hs
  let e := RayInjectiveCorrectSaturatedDiagram.reselectBijection h
  exact ⟨L.map e.forward, fun d => by rw [← e.rightInv d]; exact List.mem_map_of_mem (hL _)⟩

theorem atMostOnePartner_of_sameLinks (h : Φ.SameLinks S S') (hs : Φ.AtMostOnePartner S) :
    Φ.AtMostOnePartner S' :=
  fun r s s' hd hd' => hs r s s' ((h r s).mpr hd) ((h r s').mpr hd')

theorem linear_of_sameLinks (h : Φ.SameLinks S S') (hs : LinearConstellations S Φ) :
    LinearConstellations S' Φ :=
  ⟨hs.1, atMostOnePartner_of_sameLinks h hs.2.1, finiteClasses_of_sameLinks h hs.2.2⟩

end Congruence

/-- **`selectStable⁺`**: the site colours and `c`, with either polarity. -/
def selC : Bool → Nat → Prop := fun p f => selectStable p f ∨ f = Colour.c.symbol

section Congruence

variable {σ : Signature} {Φ : RawConstellation σ}

/-- **Without a `c`-ray the two selections give the same links.** -/
theorem sameLinks_noC (h : Φ.NoSelectedRay (fun _ f => f = Colour.c.symbol)) :
    Φ.SameLinks selectStable selC :=
  RawConstellation.NoSelectedRay.sameLinks_or (A := selectStable) h

/-- **Step 1 (congruence).** On a constellation with no ray coloured `c` (anywhere in the ray),
`selectStable` and `selectStable⁺` give one class together, and the same linear base. Any
signature, any constellation. -/
theorem singleClass_congr (h : Φ.NoSelectedRay (fun _ f => f = Colour.c.symbol)) :
    Φ.SingleClass selectStable ↔ Φ.SingleClass selC :=
  ⟨singleClass_of_sameLinks (sameLinks_noC h), singleClass_of_sameLinks (RawConstellation.SameLinks.symm (sameLinks_noC h))⟩

theorem linear_congr (h : Φ.NoSelectedRay (fun _ f => f = Colour.c.symbol)) :
    LinearConstellations selectStable Φ ↔ LinearConstellations selC Φ :=
  ⟨linear_of_sameLinks (sameLinks_noC h), linear_of_sameLinks (RawConstellation.SameLinks.symm (sameLinks_noC h))⟩

end Congruence

/-! ## The universe `𝒰ᵒ⁺` with `c` selected -/

section Universe

/-- **A `c`-ray** `±c(t)`, `t` plain. -/
def IsC (x : Term signature) : Prop :=
  ∃ (b : Bool) (t : Term signature), PlainTerm t ∧ x = cray .c b t

/-- **`𝒰ᵒ⁺_L` for `selC`.** -/
def OUC (L : StableSite → Prop) : PreBehaviour signature :=
  fun Φ => LinearConstellations selC Φ ∧ OLocated L Φ

/-- **`O¹` for `selC`.** -/
def OOneC (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  OUC L (X.disjointUnion Y) ∧ (X.disjointUnion Y).SingleClass selC

/-- **The negation for `selC`.** -/
def onegC (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (OUC L) (OOneC L) A

/-- **`Ωᵒ⁺_i` for `selC`.** -/
def OΩC (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  onegC (· = ℓ) (onegC (· = ℓ) (gens i ℓ))

def otestsC (i : Nat) (u : SequentVertex) : PreBehaviour signature :=
  onegC (addressSite u) (OΩC i (.address u))

def otestsNegC (j : Nat) (v : SequentVertex) : PreBehaviour signature :=
  onegC (addressSite v) (onegC (addressSite v) (OΩC j (.address v)))

/-- **`⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v` for `selC`.** -/
def oaxiomParC (i j : Nat) (u v : SequentVertex) : PreBehaviour signature :=
  onegC (placedSites [(.atom i, u), (.negAtom j, v)])
    ((otestsC i u).pretensor ((otestsNegC j v).pretensor fun Φ => Φ = emptyConstellation signature))

theorem hasSel_colouredBy {A : Bool → Nat → Prop} {f : Nat} {hf : signature.colourable f}
    {b : Bool} {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour A (colouredBy f hf b t) ↔ A b f := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact absurd h (PlainTerm.not_hasSelectedColour ht)
  · exact Or.inl

theorem ray_ne_cray {b b' : Bool} {ℓ : StableSite} {k : Colour} {t t' : Term signature} :
    ray b ℓ t ≠ cray k b' t' := fun he => by
  unfold ray cray colouredBy at he
  injection he with hh
  injection hh with _ hc
  exact colour_ne_colour ℓ k hc

theorem t_not_selC (b : Bool) : ¬ selC b Colour.t.symbol := by
  rintro (⟨ℓ, hℓ⟩ | h)
  · exact colour_ne_colour ℓ .t hℓ.symm
  · exact absurd h (by decide)

/-- **Duality for `selC` on rays of `𝒰ᵒ⁺`**: two site rays dual for `selectStable`, or two
`c`-rays of opposite signs. Plain padding and `t`-rays are never linked. -/
theorem dual_selC_cases {L L' : StableSite → Prop} {x y : Term signature} (hx : ObjAt L x)
    (hy : ObjAt L' y) (hd : Dual selC x y) :
    (¬ IsC x ∧ ¬ IsC y ∧ Dual selectStable x y) ∨
      ∃ (b : Bool) (t t' : Term signature), PlainTerm t ∧ PlainTerm t' ∧ x = cray .c b t ∧
        y = cray .c (!b) t' := by
  rcases hx with ⟨b, ℓ, t, -, ht, rfl⟩ | hx | ⟨k, b, t, ht, rfl⟩
  · rcases hy with ⟨b', ℓ', t', -, ht', rfl⟩ | hy | ⟨k', b', t', ht', rfl⟩
    · refine .inl ⟨fun ⟨_, _, _, he⟩ => ray_ne_cray he, fun ⟨_, _, _, he⟩ => ray_ne_cray he,
        Or.inl ⟨ℓ, rfl⟩, Or.inl ⟨ℓ', rfl⟩, hd.2.2⟩
    · exact absurd hd.2.1 (plain_not_selected hy)
    · unfold ray cray at hd
      obtain ⟨-, -, -, hf, -⟩ := (dual_colouredBy_iff ht ht').mp hd
      exact absurd hf (colour_ne_colour ℓ k')
  · exact absurd hd.1 (plain_not_selected hx)
  · rcases hy with ⟨b', ℓ', t', -, ht', rfl⟩ | hy | ⟨k', b', t', ht', rfl⟩
    · unfold ray cray at hd
      obtain ⟨-, -, -, hf, -⟩ := (dual_colouredBy_iff ht ht').mp hd
      exact absurd hf.symm (colour_ne_colour ℓ' k)
    · exact absurd hd.2.1 (plain_not_selected hy)
    · unfold cray at hd
      obtain ⟨h1, h2, hb, hf, -⟩ := (dual_colouredBy_iff ht ht').mp hd
      cases k <;> cases k'
      · refine .inr ⟨b, t, t', ht, ht', rfl, ?_⟩
        rw [hb, Bool.not_not]
      · exact absurd hf (by decide)
      · exact absurd hf (by decide)
      · exact absurd h1 (t_not_selC b)

/-- **With no two `c`-rays of opposite signs, the two selections give the same links.** -/
theorem sameLinks_of_noOpp {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hloc : OLocated L Φ)
    (h : ∀ k p k' p' (b : Bool) (t t' : Term signature), Φ.rayRef k p = some (cray .c b t) →
      Φ.rayRef k' p' = some (cray .c (!b) t') → False) :
    Φ.SameLinks selectStable selC := fun r s =>
  ⟨Dual.mono (fun _ _ h => .inl h), fun hd => by
    rcases dual_selC_cases (hloc _ _ _ r.rayRef_eq) (hloc _ _ _ s.rayRef_eq) hd with
      ⟨-, -, h'⟩ | ⟨b, t, t', -, -, e1, e2⟩
    · exact h'
    · exact (h _ _ _ _ b t t' (r.rayRef_eq.trans (congrArg some e1))
        (s.rayRef_eq.trans (congrArg some e2))).elim⟩

/-- **A located constellation with no `c`-ray has no ray coloured `c`.** -/
theorem noSel_of {L : StableSite → Prop} {Φ : RawConstellation signature} (hloc : OLocated L Φ)
    (h : ∀ k p (b : Bool) (t : Term signature), Φ.rayRef k p ≠ some (cray .c b t)) :
    Φ.NoSelectedRay (fun _ f => f = Colour.c.symbol) := fun s hs => by
  rcases hloc _ _ _ s.rayRef_eq with ⟨b, ℓ, t, -, ht, he⟩ | hp | ⟨k, b, t, ht, he⟩
  · rw [he] at hs
    exact colour_ne_colour ℓ .c ((hasSel_colouredBy ht).mp hs)
  · exact plain_not_selected hp hs
  · cases k
    · exact h _ _ b t (s.rayRef_eq.trans (congrArg some he))
    · rw [he] at hs
      exact absurd ((hasSel_colouredBy ht).mp hs) (by decide)

theorem OUC_iff {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Φ.SameLinks selectStable selC) : OUC L Φ ↔ OU L Φ :=
  ⟨fun H => ⟨linear_of_sameLinks (RawConstellation.SameLinks.symm h) H.1, H.2⟩, fun H => ⟨linear_of_sameLinks h H.1, H.2⟩⟩

theorem OOneC_iff {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : (X.disjointUnion Y).SameLinks selectStable selC) : OOneC L X Y ↔ OOneAt L X Y :=
  ⟨fun H => ⟨(OUC_iff h).mp H.1, singleClass_of_sameLinks (RawConstellation.SameLinks.symm h) H.2⟩,
    fun H => ⟨(OUC_iff h).mpr H.1, singleClass_of_sameLinks h H.2⟩⟩

end Universe

/-! ## Basic facts for `selC` -/

section Basics

/-- **No `c`-ray.** -/
def NoC (Φ : RawConstellation signature) : Prop :=
  ∀ k p (b : Bool) (t : Term signature), Φ.rayRef k p ≠ some (cray .c b t)

/-- **Every `c`-ray has the sign `b₀`.** -/
def OneSign (b₀ : Bool) (Φ : RawConstellation signature) : Prop :=
  ∀ k p (b : Bool) (t : Term signature), Φ.rayRef k p = some (cray .c b t) → b = b₀

theorem NoC.oneSign {Φ : RawConstellation signature} (h : NoC Φ) (b₀ : Bool) : OneSign b₀ Φ :=
  fun k p b t hx => (h k p b t hx).elim

theorem ref_even (X Y : RawConstellation signature) (k p : Nat) :
    (X.disjointUnion Y).rayRef (2 * k) p = X.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]

theorem ref_odd (X Y : RawConstellation signature) (k p : Nat) :
    (X.disjointUnion Y).rayRef (2 * k + 1) p = Y.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem ref_union {X Y : RawConstellation signature} {n p : Nat} {x : Term signature}
    (h : (X.disjointUnion Y).rayRef n p = some x) :
    (n % 2 = 0 ∧ X.rayRef (n / 2) p = some x) ∨ (n % 2 = 1 ∧ Y.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h; exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h; exact .inr ⟨by omega, h⟩

theorem OneSign.union {b₀ : Bool} {X Y : RawConstellation signature} (hX : OneSign b₀ X)
    (hY : OneSign b₀ Y) : OneSign b₀ (X.disjointUnion Y) := fun k p b t h => by
  rcases ref_union h with ⟨-, h⟩ | ⟨-, h⟩
  · exact hX _ _ _ _ h
  · exact hY _ _ _ _ h

theorem NoC.union {X Y : RawConstellation signature} (hX : NoC X) (hY : NoC Y) :
    NoC (X.disjointUnion Y) := fun k p b t h => by
  rcases ref_union h with ⟨-, h⟩ | ⟨-, h⟩
  · exact hX _ _ _ _ h
  · exact hY _ _ _ _ h

theorem oloc_union {L : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : OLocated L X) (hY : OLocated L Y) : OLocated L (X.disjointUnion Y) := fun k p x h => by
  rcases ref_union h with ⟨-, h⟩ | ⟨-, h⟩
  · exact hX _ _ _ h
  · exact hY _ _ _ h

theorem sameLinks_oneSign {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hloc : OLocated L Φ) {b₀ : Bool} (h : OneSign b₀ Φ) : Φ.SameLinks selectStable selC :=
  sameLinks_of_noOpp hloc fun k p k' p' b t t' h1 h2 => by
    have e1 := h _ _ _ _ h1
    have e2 := h _ _ _ _ h2
    subst e1
    exact bool_ne_not b e2.symm

theorem sameLinks_C {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hloc : OLocated L Φ) (h : NoC Φ) : Φ.SameLinks selectStable selC :=
  sameLinks_oneSign hloc (h.oneSign true)

theorem one_noC (c : Bool) (ℓ : StableSite) (t : Term signature) : NoC (one c ℓ t) :=
  fun k p b t' h => by
    obtain ⟨-, -, he⟩ := unary_rayRef h
    exact ray_ne_cray he.symm

theorem empty_noC : NoC (emptyConstellation signature) := fun k p b t h =>
  absurd (occ_of_rayRef h) (by simp [emptyConstellation])

theorem gens_noC {i : Nat} {ℓ : StableSite} {ψ : RawConstellation signature} (h : gens i ℓ ψ) :
    NoC ψ := by
  rcases h with rfl | rfl <;> exact one_noC _ _ _

theorem wire_noC (u v : SequentVertex) : NoC (wire u v) := fun k p b t h => by
  rw [wire_eq] at h
  obtain ⟨-, (⟨-, he⟩ | ⟨-, he⟩)⟩ := mid_ref h <;> exact ray_ne_cray he.symm

theorem cray_inj {k k' : Colour} {b b' : Bool} {t t' : Term signature}
    (h : cray k b t = cray k' b' t') : k = k' ∧ b = b' ∧ t = t' := by
  unfold cray colouredBy at h
  injection h with hh ha
  injection hh with hb hc
  cases k <;> cases k' <;> simp [Colour.symbol] at hc <;>
    exact ⟨rfl, hb, congrFun (eq_of_heq ha) ⟨0, Nat.zero_lt_one⟩⟩

theorem cray_plain {k : Colour} {b : Bool} {t : Term signature} {L : StableSite → Prop}
    (h : ObjAt L (cray k b t)) : PlainTerm t := by
  rcases h with ⟨_, _, _, _, _, he⟩ | hp | ⟨k', b', t', ht', he⟩
  · exact (ray_ne_cray he.symm).elim
  · unfold cray colouredBy at hp; cases hp
  · rw [(cray_inj he).2.2]; exact ht'

/-- **Duality of two `c`-rays for `selC`**: opposite signs, unifiable payloads. -/
theorem dual_cray_iff {b b' : Bool} {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s) :
    Dual selC (cray .c b t) (cray .c b' s) ↔ b = !b' ∧ Unif t s := by
  unfold cray
  rw [dual_colouredBy_iff ht hs, PlainTerm.opposite_eq (PlainTerm.rename _ hs)]
  constructor
  · rintro ⟨-, -, hb, -, θ, hθ⟩
    refine ⟨hb, fun x => θ (2 * x), fun x => θ (2 * x + 1), ?_⟩
    rw [Term.subst_rename, Term.subst_rename] at hθ
    exact hθ
  · rintro ⟨hb, α, β, e⟩
    refine ⟨.inr rfl, .inr rfl, hb, rfl, fun x => if x % 2 = 0 then α (x / 2) else β (x / 2), ?_⟩
    rw [Term.subst_rename, Term.subst_rename]
    have h1 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x)) = α :=
      funext fun x => by
        show (if 2 * x % 2 = 0 then α (2 * x / 2) else β (2 * x / 2)) = α x
        simp only [show 2 * x % 2 = 0 by omega, ↓reduceIte, show 2 * x / 2 = x by omega]
    have h2 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x + 1)) = β :=
      funext fun x => by
        show (if (2 * x + 1) % 2 = 0 then α ((2 * x + 1) / 2) else β ((2 * x + 1) / 2)) = β x
        simp only [show ¬ (2 * x + 1) % 2 = 0 by omega, ↓reduceIte,
          show (2 * x + 1) / 2 = x by omega]
    rw [h1, h2]
    exact e

theorem subst_underlying_cray (θ : Nat → Term signature) (k : Colour) (b : Bool)
    {t : Term signature} (ht : PlainTerm t) :
    Term.subst θ (Term.underlying (cray k b t)) =
      .app (.plain k.symbol) (fun _ => Term.subst θ t) := by
  show Term.app (.plain k.symbol) (fun _ => Term.subst θ (Term.underlying t)) = _
  rw [PlainTerm.underlying_eq ht]

theorem OUC.of_equiv {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ)
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') (h : OUC L Φ) : OUC L' Φ' :=
  ⟨((baseUniverse_linearConstellations selC).congr e).mp h.1,
    (h.2.of_presentationEquiv e).mono hL⟩

theorem OOneC.of_equiv {L L' : StableSite → Prop} {X Y X' Y' : RawConstellation signature}
    (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y')) (hL : ∀ ℓ, L ℓ → L' ℓ)
    (h : OOneC L X Y) : OOneC L' X' Y' :=
  ⟨h.1.of_equiv hL e, RawConstellation.SingleClass.of_presentationEquiv e h.2⟩

theorem OOneC.symm {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : OOneC L X Y) : OOneC L Y X :=
  h.of_equiv (RawConstellation.disjointUnion_comm X Y) fun _ h => h

theorem gens_OUC {i : Nat} {ℓ : StableSite} : ∀ Φ, gens i ℓ Φ → OUC (· = ℓ) Φ := fun Φ hΦ =>
  have h := gens_OU Φ hΦ
  (OUC_iff (sameLinks_C h.2 (gens_noC hΦ))).mpr h

theorem gens_memC {i : Nat} {ℓ : StableSite} : ∀ Φ, gens i ℓ Φ → OΩC i ℓ Φ :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneC.symm) gens_OUC

theorem test_of_gensTestC {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : onegC (· = ℓ) (gens i ℓ) a) : onegC (· = ℓ) (OΩC i ℓ) a :=
  ⟨h.1, fun _ hm => (hm.2 _ h).symm⟩

/-- **A `c`-free test of the generators for `selectStable` is one for `selC`.** -/
theorem liftTest {i : Nat} {ℓ : StableSite} {T : RawConstellation signature} (hT : NoC T)
    (h : oneg (· = ℓ) (gens i ℓ) T) : onegC (· = ℓ) (gens i ℓ) T :=
  ⟨(OUC_iff (sameLinks_C h.1.2 hT)).mpr h.1, fun ψ hψ =>
    (OOneC_iff (sameLinks_C (h.2 ψ hψ).1.2 ((gens_noC hψ).union hT))).mpr (h.2 ψ hψ)⟩

theorem finite_of_single {σ : Signature} {Φ : RawConstellation σ} {S : Bool → Nat → Prop}
    (h : Φ.SingleClass S) : Φ.FiniteClasses S :=
  let ⟨d, hd⟩ := h
  ⟨[d], fun d' => by rw [hd d']; exact List.mem_singleton_self _⟩

/-- **A union with no link across, one class on the left and none on the right, has one
class.** -/
theorem singleClass_union_classless {σ : Signature} {Ψ₁ Ψ₂ : RawConstellation σ}
    {S : Bool → Nat → Prop} (h : Ψ₁.NoLinkAcross Ψ₂ S) (h1 : Ψ₁.SingleClass S)
    (h2 : ∀ _ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ₂) S, False) :
    (Ψ₁.disjointUnion Ψ₂).SingleClass S := by
  obtain ⟨c, hc⟩ := h1
  let e := RayInjectiveCorrectSaturatedDiagram.unionBijection h
  have key : ∀ s, e.backward s = e.backward (.inl c) := by
    rintro (c' | c')
    · rw [hc c']
    · exact (h2 c').elim
  exact ⟨e.backward (.inl c), fun d => by rw [← e.leftInv d]; exact key _⟩

theorem one_single {c : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    (one c ℓ t).SingleClass selectStable :=
  (noLinks_facts (N := 1)
    (fun n hn => by have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega)
    fun a b x y hx hy => by
      obtain ⟨-, -, rfl⟩ := unary_rayRef hx
      obtain ⟨-, -, rfl⟩ := unary_rayRef hy
      exact fun hd => bool_ne_not _ ((dual_ray_iff ht ht).mp hd).1).2.mpr
    ⟨⟨⟨0, rfl⟩⟩, fun o o' => by rw [one_star_occ _ o.property, one_star_occ _ o'.property]⟩

/-- **Every ray is a `c`-ray.** -/
def AllC (Φ : RawConstellation signature) : Prop :=
  ∀ k p (x : Term signature), Φ.rayRef k p = some x → IsC x

/-- **No link between a `c`-free side and an all-`c` side.** -/
theorem noLinkAcross_C {L L' : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : OLocated L X) (hXc : NoC X) (hY : OLocated L' Y) (hYc : AllC Y) :
    X.NoLinkAcross Y selC := fun r s => by
  have hs := hYc _ _ _ s.rayRef_eq
  have rx := hX _ _ _ r.rayRef_eq
  have sy := hY _ _ _ s.rayRef_eq
  constructor
  · intro hd
    rcases dual_selC_cases rx sy hd with ⟨-, hn, -⟩ | ⟨b, t, t', -, -, e1, -⟩
    · exact hn hs
    · exact hXc _ _ _ _ (r.rayRef_eq.trans (congrArg some e1))
  · intro hd
    rcases dual_selC_cases sy rx hd with ⟨hn, -, -⟩ | ⟨b, t, t', -, -, -, e2⟩
    · exact hn hs
    · exact hXc _ _ _ _ (r.rayRef_eq.trans (congrArg some e2))

end Basics

/-! ## Members are `c`-free; their shape -/

section Members

theorem pair_odd {n p : Nat} {r : Nat × Nat} (h : (n / 2, p) = r) (hn : n % 2 = 1) :
    (n, p) = (2 * r.1 + 1, r.2) := by
  obtain ⟨r1, r2⟩ := r
  simp only [Prod.mk.injEq] at h ⊢; omega

/-- **A side ⊎ a one-ray star of the opposite sign is one class** (for `selectStable`, in
`ProbeV0Prefix`'s universe), when the payloads unify. -/
theorem side_pair {c : Bool} {ℓ : StableSite} {s t : Term signature}
    {A : RawConstellation signature} {r : Nat × Nat} {N : Nat} (hA : Side A ℓ (!c) t r)
    (hr : (A r.1).isSome) (hN : A.SupportBelow N) (hs : PlainTerm s) (hu : Unif s t) :
    OOneAt (· = ℓ) (one c ℓ s) A := by
  let P := (one c ℓ s).disjointUnion A
  have v0 : P.rayRef 0 0 = some (ray c ℓ s) := oneU_ref0
  have vA : P.rayRef (2 * r.1 + 1) r.2 = some (ray (!c) ℓ t) := by
    rw [oneU_refOdd]; exact hA.special hr
  have links : ∀ a b, P.LinkedRefs selectStable a b →
      (a = (0, 0) ∧ b = (2 * r.1 + 1, r.2)) ∨ (a = (2 * r.1 + 1, r.2) ∧ b = (0, 0)) := by
    rintro a b ⟨x, y, hx, hy, hd⟩
    rcases oneU_ref hx with ⟨h1, h2, rfl⟩ | ⟨ha, hx⟩ <;>
      rcases oneU_ref hy with ⟨h1', h2', rfl⟩ | ⟨hb, hy⟩
    · exact absurd ((dual_ray_iff hs hs).mp hd).1 (bool_ne_not c)
    · obtain ⟨hq, -, -⟩ := side_mid hA hs hy hd.symm
      exact .inl ⟨Prod.ext h1 h2, pair_odd hq hb⟩
    · obtain ⟨hq, -, -⟩ := side_mid hA hs hx hd
      exact .inr ⟨pair_odd hq ha, Prod.ext h1' h2'⟩
    · exact absurd hd (side_internal hA hx hy)
  have hNone : (one c ℓ s).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  have hNP : P.SupportBelow _ := hNone.disjointUnion hN
  have hone : P.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c' v w w' ha hb hc hd hd' => by
      rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links a c' ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega
  obtain ⟨α, β, e⟩ := hu
  have e' : Term.subst α (Term.underlying (ray c ℓ s)) =
      Term.subst β (Term.underlying (ray (!c) ℓ t)) := by
    rw [subst_underlying_ray _ _ _ hs, subst_underlying_ray _ _ _ hA.plain, e]
  have k1 : (if 2 * r.1 + 1 = 0 then α else β) = β := by simp
  have hκ : LinksSolvedByS P selectStable (fun n => if n = 0 then α else β) := by
    intro i j q q' hd
    rcases links (i, q.index.val) (j, q'.index.val) ⟨_, _, q.rayRef_eq, q'.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [val_of q h1 v0, val_of q' h2 vA]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      simp only [k1, ↓reduceIte]; exact e'
    · rw [val_of q h1 vA, val_of q' h2 v0]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      simp only [k1, ↓reduceIte]; exact e'.symm
  have hac : DependencyAcyclic P selectStable := by
    refine acyclic_of_grading hone (fun n => n % 2) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' _ _ => ?_) (fun i p q j p' k q' h h' _ _ => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  have dl : P.LinkedRefs selectStable (0, 0) (2 * r.1 + 1, r.2) :=
    ⟨_, _, v0, vA, (dual_ray_iff hs hA.plain).mpr ⟨by rw [Bool.not_not], rfl, α, β, e⟩⟩
  have reach0 : ∀ o : P.Occurrence, P.LinkReach selectStable 0 o.val := fun o => by
    rcases oneU_occ o.property with h | ⟨h1, h2⟩
    · rw [h]; exact .refl
    · have := hA.occ _ h2
      rw [show o.val = 2 * r.1 + 1 by omega]
      obtain ⟨v, w, hv, hw, hd⟩ := dl
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
  exact ⟨⟨⟨⟨_, hNP⟩, hone, finiteClasses_of_acyclicS hNP hone hκ hac⟩, oneU_loc hs hA.loc⟩,
    (singleClass_iffS hNP hone hκ hac).mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' =>
      (reach0 o).symm.trans (reach0 o')⟩⟩

/-- The star `[−ℓ(X), kc(X), kc(X)]`: the special ray and two `c`-rays of sign `k`. -/
def tstar (ℓ : StableSite) (k : Bool) : RawStar signature :=
  ⟨3, fun i => if i.val = 0 then ray false ℓ X else cray .c k X⟩

/-- **The detecting test** `[−ℓ(X), kc(X), kc(X)]`. -/
abbrev Tst (ℓ : StableSite) (k : Bool) : RawConstellation signature :=
  RawConstellation.ofList [tstar ℓ k]

theorem Tst_ref {ℓ : StableSite} {k : Bool} {n p : Nat} {x : Term signature}
    (h : (Tst ℓ k).rayRef n p = some x) :
    n = 0 ∧ ((p = 0 ∧ x = ray false ℓ X) ∨ (0 < p ∧ x = cray .c k X)) := by
  obtain ⟨rfl, hp, rfl⟩ := rayRef_single h
  refine ⟨rfl, ?_⟩
  by_cases h0 : p = 0
  · subst h0; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨by omega, by simp [tstar, h0]⟩

theorem Tst_side (ℓ : StableSite) (k : Bool) : Side (Tst ℓ k) ℓ false X (0, 0) where
  plain := plainTerm_X
  loc := fun n p x h => by
    rcases (Tst_ref h).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨false, ℓ, X, rfl, plainTerm_X, rfl⟩
    · exact .inr (.inr ⟨.c, k, X, plainTerm_X, rfl⟩)
  occ := fun n hn => by
    show n = 0
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  special := fun _ => rfl
  uniq := fun n p t' h => by
    obtain ⟨rfl, (⟨rfl, -⟩ | ⟨-, he⟩)⟩ := Tst_ref h
    · rfl
    · exact (ray_ne_cray he).elim
  free := fun n p s h => by
    obtain ⟨-, (⟨-, he⟩ | ⟨-, he⟩)⟩ := Tst_ref h
    · exact absurd (ray_inj he).1 (by decide)
    · exact (ray_ne_cray he).elim

theorem Tst_OU (ℓ : StableSite) (k : Bool) : OU (· = ℓ) (Tst ℓ k) := by
  have hN : (Tst ℓ k).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, (Tst_side ℓ k).loc⟩
  rcases (Tst_ref hx).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rcases (Tst_ref hy).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact fun hd => absurd ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
    · exact not_dual_inert_right (.inr ⟨.c, k, X, plainTerm_X, rfl⟩)
  · exact not_dual_inert_left (.inr ⟨.c, k, X, plainTerm_X, rfl⟩)

/-- **The detecting test is a test of the generators for `selC`**, for either sign `k`: its two
`c`-rays have one sign, so they link nothing. -/
theorem Tst_test (i : Nat) (ℓ : StableSite) (k : Bool) : onegC (· = ℓ) (gens i ℓ) (Tst ℓ k) := by
  have hs : OneSign k (Tst ℓ k) := fun n p b t h => by
    rcases (Tst_ref h).2 with ⟨-, he⟩ | ⟨-, he⟩
    · exact (ray_ne_cray he.symm).elim
    · exact (cray_inj he).2.1
  have hN : (Tst ℓ k).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨(OUC_iff (sameLinks_oneSign (Tst_side ℓ k).loc hs)).mpr (Tst_OU ℓ k), fun ψ hψ => ?_⟩
  have hp : OOneAt (· = ℓ) ψ (Tst ℓ k) := by
    rcases hψ with rfl | rfl
    · exact side_pair (c := true) (Tst_side ℓ k) rfl hN plainTerm_X (unif_X X)
    · exact side_pair (c := true) (Tst_side ℓ k) rfl hN (plainTerm_idxX i) (unif_X _).symm
  exact (OOneC_iff (sameLinks_oneSign hp.1.2 (((gens_noC hψ).oneSign k).union hs))).mpr hp

/-- **Constellations orthogonal to every test of the generators have no `c`-ray.** A `c`-ray
`σc(t)` of `b` would be dual to both `c`-rays of `[−ℓ(X), (¬σ)c(X), (¬σ)c(X)]`, two partners. -/
theorem orth_noC {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (htest : ∀ T, onegC (· = ℓ) (gens i ℓ) T → OOneC (· = ℓ) T b) : NoC b := by
  intro k p σ t h
  have hO := htest _ (Tst_test i ℓ (!σ))
  have r1 : ((Tst ℓ (!σ)).disjointUnion b).rayRef (2 * k + 1) p = some (cray .c σ t) :=
    (ref_odd _ _ k p).trans h
  have ht : PlainTerm t := cray_plain (hO.1.2 _ _ _ r1)
  have r2 : ((Tst ℓ (!σ)).disjointUnion b).rayRef (2 * 0) 1 = some (cray .c (!σ) X) :=
    (ref_even _ _ 0 1).trans rfl
  have r3 : ((Tst ℓ (!σ)).disjointUnion b).rayRef (2 * 0) 2 = some (cray .c (!σ) X) :=
    (ref_even _ _ 0 2).trans rfl
  have hd : Dual selC (cray .c σ t) (cray .c (!σ) X) :=
    (dual_cray_iff ht plainTerm_X).mpr ⟨by rw [Bool.not_not], (unif_X t).symm⟩
  have := RawConstellation.atMostOnePartner_iff_refs.mp hO.1.1.2.1 (2 * k + 1, p) (2 * 0, 1)
    (2 * 0, 2) _ _ _ r1 r2 r3 hd hd
  simp at this

/-- **Members (gate 1), for `selC`**: a constellation of `𝒰ᵒ⁺_ℓ` orthogonal to every test of the
generators has no `c`-ray, and is one star whose one positive ray `+ℓ(s)` unifies with every
plain `t` that unifies with `i·Y` (as `ProbeV0Prefix.member_side_of`). -/
theorem member_sideC {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (hb : OUC (· = ℓ) b) (htest : ∀ T, onegC (· = ℓ) (gens i ℓ) T → OOneC (· = ℓ) T b) :
    NoC b ∧ ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s := by
  have hc := orth_noC htest
  have hb' : OU (· = ℓ) b := (OUC_iff (sameLinks_C hb.2 hc)).mp hb
  have low : ∀ T, NoC T → oneg (· = ℓ) (gens i ℓ) T → OOneAt (· = ℓ) T b := fun T hT h =>
    (OOneC_iff (sameLinks_C (oloc_union h.1.2 hb.2) (hT.union hc))).mp (htest T (liftTest hT h))
  have h1 := low _ (one_noC _ _ _) (negS_gensTestO (i := i) (ℓ := ℓ) plainTerm_X (unif_X _))
  obtain ⟨s, r, hS⟩ := side_of_orth (c := true) hb'.2 h1.1.1.1.choose_spec h1.1.1.2.1 h1.2
  have hne : (b r.1).isSome := by
    obtain ⟨⟨n, hn⟩⟩ := (low _ empty_noC (empty_gensTestO (i := i) (ℓ := ℓ))).2.nonempty
    unfold RawConstellation.disjointUnion at hn
    by_cases hn2 : n % 2 = 0
    · simp [hn2, emptyConstellation] at hn
    · simp only [hn2, ↓reduceIte] at hn
      rw [← hS.occ _ hn]; exact hn
  refine ⟨hc, s, r, hS, hne, fun t ht hu => ?_⟩
  have h3 := low _ (one_noC _ _ _) (negS_gensTestO ht hu)
  exact unif_of_orth (c := true) hS hne ht h3.1.1.1.choose_spec h3.2

/-- **`c`-free tests (gate 1), for `selC`**: the shape of `ProbeV0Prefix.test_side`. -/
theorem test_sideC {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : onegC (· = ℓ) (OΩC i ℓ) a) (hc : NoC a) :
    ∃ t r, Side a ℓ false t r ∧ ((a r.1).isSome → Unif (dot (idxTerm i) X) t) := by
  have ha : OU (· = ℓ) a := (OUC_iff (sameLinks_C h.1.2 hc)).mp h.1
  have low : ∀ ψ, gens i ℓ ψ → OOneAt (· = ℓ) ψ a := fun ψ hψ =>
    have H := h.2 ψ (gens_memC ψ hψ)
    (OOneC_iff (sameLinks_C H.1.2 ((gens_noC hψ).union hc))).mp H
  have h1 := low _ (.inl rfl)
  have h2 := low _ (.inr rfl)
  obtain ⟨t, r, hS⟩ := side_of_orth (c := false) ha.2 h1.1.1.1.choose_spec h1.1.1.2.1 h1.2
  exact ⟨t, r, hS, fun hr => unif_of_orth (c := false) hS hr (plainTerm_idxX i)
    h2.1.1.1.choose_spec h2.2⟩

end Members

/-! ## Gate 1 for `selC`: rejection, and realisation against `c`-free tests -/

section Axiom

variable {u v : SequentVertex}

/-- **Gluing at the axiom, for `selC`, against a `c`-free test.** -/
theorem wire_glueC (huv : u ≠ v) {i : Nat} {a b : RawConstellation signature}
    (ha : otestsC i u a) (hac : NoC a) (hb : otestsNegC i v b) :
    OOneC (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a ((wire u v).disjointUnion b) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  obtain ⟨t, ra, hA, hAu⟩ := test_sideC ha hac
  obtain ⟨hbc, s, rb, hB, hBne, hBu⟩ := member_sideC hb.1 fun c hc => hb.2 c (test_of_gensTestC hc)
  have joint : ∃ t' α μ β, Side a (.address u) false t' ra ∧
      Term.subst α t' = Term.subst μ X ∧ Term.subst μ X = Term.subst β s := by
    by_cases hr : (a ra.1).isSome
    · obtain ⟨α, β, e⟩ := hBu t hA.plain (hAu hr).symm
      exact ⟨t, α, fun _ => Term.subst α t, β, hA, rfl, e⟩
    · exact ⟨X, fun _ => Term.subst Term.var s, fun _ => Term.subst Term.var s, Term.var,
        side_empty hA hr, rfl, rfl⟩
  obtain ⟨t', α, μ, β, hA', hj⟩ := joint
  have hg := glue_oneClass (c₁ := true) (c₂ := false) hA' hB hBne hne plainTerm_X plainTerm_X
    ha.1.1.1.choose_spec hb.1.1.1.choose_spec hj
  exact (OOneC_iff (sameLinks_C hg.1.2 (hac.union ((wire_noC u v).union hbc)))).mpr hg

/-- **Gate 1 for `selC`, against every `c`-free test**: for every test `a` of `Xᵢ` at `u` with no
`c`-ray and every member `b` of `¬¬Ωᵒ⁺_i` at `v`, the wire is orthogonal to `a ⊎ (b ⊎ ∅)`. -/
theorem typed_realised_cfree (huv : u ≠ v) (i : Nat) {a b : RawConstellation signature}
    (ha : otestsC i u a) (hac : NoC a) (hb : otestsNegC i v b) :
    OOneC (placedSites [(.atom i, u), (.negAtom i, v)])
      (a.disjointUnion (b.disjointUnion (emptyConstellation signature))) (wire u v) :=
  (wire_glueC huv ha hac hb).of_equiv (axiomEquiv a b (wire u v)).symm placed_of_union

/-- **Atom discrimination for `selC`**: for `i ≠ j` the mistyped wire is rejected, failing the
`c`-free test `[−u(i·U)] ⊎ ([+v(j·V)] ⊎ ∅)`. -/
theorem mistyped_rejectedC (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    ¬ oaxiomParC i j u v (wire u v) := by
  intro h
  have ha : otestsC i u (negS (.address u) (dot (idxTerm i) X)) :=
    test_of_gensTestC (liftTest (one_noC _ _ _)
      (negS_gensTestO (plainTerm_idxX i) ⟨Term.var, Term.var, rfl⟩))
  have hb : otestsNegC j v (posS (.address v) (dot (idxTerm j) X)) :=
    PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneC.symm) (fun _ h => h.1) _
      (gens_memC _ (.inr rfl))
  have hT := h.2 _ ⟨_, _, ha, ⟨_, _, hb, rfl, rfl⟩, rfl⟩
  have hnc : NoC (((negS (.address u) (dot (idxTerm i) X)).disjointUnion
      ((posS (.address v) (dot (idxTerm j) X)).disjointUnion
        (emptyConstellation signature))).disjointUnion (wire u v)) :=
    ((one_noC _ _ _).union ((one_noC _ _ _).union empty_noC)).union (wire_noC u v)
  have hs := singleClass_of_sameLinks (RawConstellation.SameLinks.symm (sameLinks_C hT.1.2 hnc)) hT.2
  obtain ⟨D, -⟩ := RawConstellation.SingleClass.of_presentationEquiv (axiomEquiv _ _ _) hs
  exact mistyped_no_class huv hij D

end Axiom

/-! ## A test with a classless `c`-component

`K = [−c(X·0), −c(X·1)] ⊎ [+c(0·0)] ⊎ [+c(1·1)]` (`0`, `1` the ground numerals `idxTerm`). Its
two links are each unifiable but jointly inconsistent (`X = 0` and `X = 1`), so `K` has no
correct saturated class, and adding it to anything it does not link to changes no class count.
-/

section Junk

def kx (i : Nat) : Term signature := dot X (idxTerm i)
def kg (i : Nat) : Term signature := dot (idxTerm i) (idxTerm i)

theorem kx_plain (i : Nat) : PlainTerm (kx i) := plainTerm_dot plainTerm_X (plainTerm_idxTerm i)
theorem kg_plain (i : Nat) : PlainTerm (kg i) :=
  plainTerm_dot (plainTerm_idxTerm i) (plainTerm_idxTerm i)

/-- **The junk constellation** `K`. -/
def K : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (cray .c false (kx 0)) (cray .c false (kx 1)),
    unaryStar (cray .c true (kg 0)), unaryStar (cray .c true (kg 1))]

theorem ofList_ref {L : List (RawStar signature)} {n p : Nat} {x : Term signature}
    (h : (RawConstellation.ofList L).rayRef n p = some x) :
    ∃ s, L[n]? = some s ∧ ∃ hp : p < s.1, s.2 ⟨p, hp⟩ = x := by
  unfold RawConstellation.rayRef RawConstellation.ofList at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hp; exact ⟨s, hs, hp, Option.some.inj h⟩
    · cases h
  · cases h

theorem K_ref {n p : Nat} {x : Term signature} (h : K.rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = cray .c false (kx 0)) ∨ (n = 0 ∧ p = 1 ∧ x = cray .c false (kx 1)) ∨
      (n = 1 ∧ p = 0 ∧ x = cray .c true (kg 0)) ∨ (n = 2 ∧ p = 0 ∧ x = cray .c true (kg 1)) := by
  obtain ⟨s, hs, hp, rfl⟩ := ofList_ref h
  rcases n with _ | _ | _ | n
  · simp at hs
    subst hs
    have : p < 2 := hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · simp at hs
    subst hs
    have : p < 1 := hp
    obtain rfl : p = 0 := by omega
    exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · simp at hs
    subst hs
    have : p < 1 := hp
    obtain rfl : p = 0 := by omega
    exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))
  · simp at hs

theorem nu {i j : Nat} (h : Unif (kx i) (kg j)) : i = j := by
  obtain ⟨α, β, e⟩ := h
  unfold kx kg at e
  simp only [subst_dot, subst_idxTerm] at e
  exact idxTerm_injective (ProbeB2.dot_inj e).2

theorem K_allC : AllC K := fun k p x h => by
  rcases K_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨_, _, kx_plain 0, rfl⟩
  · exact ⟨_, _, kx_plain 1, rfl⟩
  · exact ⟨_, _, kg_plain 0, rfl⟩
  · exact ⟨_, _, kg_plain 1, rfl⟩

theorem K_loc (L : StableSite → Prop) : OLocated L K := fun k p x h => by
  obtain ⟨b, t, ht, rfl⟩ := K_allC k p x h
  exact .inr (.inr ⟨.c, b, t, ht, rfl⟩)

/-- **The links of `K`**: `−c(X·0)`–`+c(0·0)` and `−c(X·1)`–`+c(1·1)`. -/
theorem K_links {a b : Nat × Nat} (h : K.LinkedRefs selC a b) :
    (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) ∨
      (a = (0, 1) ∧ b = (2, 0)) ∨ (a = (2, 0) ∧ b = (0, 1)) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases K_ref hx with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    rcases K_ref hy with ⟨h1', h2', rfl⟩ | ⟨h1', h2', rfl⟩ | ⟨h1', h2', rfl⟩ | ⟨h1', h2', rfl⟩
  all_goals
    have hd' := (dual_cray_iff (by first | exact kx_plain _ | exact kg_plain _)
      (by first | exact kx_plain _ | exact kg_plain _)).mp hd
    first
    | exact absurd hd'.1 (by decide)
    | exact absurd (nu hd'.2) (by decide)
    | exact absurd (nu hd'.2.symm) (by decide)
    | exact .inl ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩
    | exact .inr (.inl ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩)
    | exact .inr (.inr (.inl ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩))
    | exact .inr (.inr (.inr ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩))

theorem K_hone : K.AtMostOnePartner selC :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
    rcases K_links ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases K_links ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
        ⟨h1', h2'⟩ <;>
      rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega

theorem K_N : K.SupportBelow 3 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn; simpa [K] using this

theorem unif_kxkg (i : Nat) : Unif (kx i) (kg i) :=
  ⟨fun _ => idxTerm i, Term.var, by
    unfold kx kg
    simp only [subst_dot, subst_idxTerm]; rfl⟩

/-- **`K` has no correct saturated class**: a class has a vertex over the star
`[−c(X·0), −c(X·1)]`, whose substitution would solve both links, `X = 0` and `X = 1`. -/
theorem K_classless (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw K) selC) : False := by
  have d1 : Dual selC (cray .c false (kx 0)) (cray .c true (kg 0)) :=
    (dual_cray_iff (kx_plain 0) (kg_plain 0)).mpr ⟨rfl, unif_kxkg 0⟩
  have d2 : Dual selC (cray .c false (kx 1)) (cray .c true (kg 1)) :=
    (dual_cray_iff (kx_plain 1) (kg_plain 1)).mpr ⟨rfl, unif_kxkg 1⟩
  have r00 : K.rayRef 0 0 = some (cray .c false (kx 0)) := rfl
  have r01 : K.rayRef 0 1 = some (cray .c false (kx 1)) := rfl
  have r10 : K.rayRef 1 0 = some (cray .c true (kg 0)) := rfl
  have r20 : K.rayRef 2 0 = some (cray .c true (kg 1)) := rfl
  have hreach : ∀ o : K.Occurrence, K.LinkReach selC o.val 0 := fun o => by
    have ho := K_N o.val o.property
    rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2) with h | h | h <;> rw [h]
    · exact .refl
    · exact .single (RawConstellation.linked_of_rayRef (a := (1, 0)) (b := (0, 0)) r10 r00 d1.symm)
    · exact .single (RawConstellation.linked_of_rayRef (a := (2, 0)) (b := (0, 1)) r20 r01 d2.symm)
  obtain ⟨α, hα⟩ := D.exists_vertexSubstitution_solving_links K_hone hreach
  obtain ⟨β₁, e₁⟩ := hα 0 _ 1 0 _ r00 r10 d1
  obtain ⟨β₂, e₂⟩ := hα 1 _ 2 0 _ r01 r20 d2
  rw [subst_underlying_cray _ _ _ (kx_plain 0), subst_underlying_cray _ _ _ (kg_plain 0)] at e₁
  rw [subst_underlying_cray _ _ _ (kx_plain 1), subst_underlying_cray _ _ _ (kg_plain 1)] at e₂
  have f₁ := congrFun (eq_of_heq (Term.app.inj e₁).2) ⟨0, Nat.zero_lt_one⟩
  have f₂ := congrFun (eq_of_heq (Term.app.inj e₂).2) ⟨0, Nat.zero_lt_one⟩
  simp only [kx, kg, subst_dot, subst_idxTerm] at f₁ f₂
  have g₁ := (ProbeB2.dot_inj f₁).1
  have g₂ := (ProbeB2.dot_inj f₂).1
  exact absurd (idxTerm_injective (g₁.symm.trans g₂)) (by decide)

/-- **`K` is a test of the generators for `selC`** (so of `Ωᵒ⁺_i`, `K_otest`): against `[+ℓ(g)]`,
the union has the generator's one class and nothing from `K`. -/
theorem K_test (i : Nat) (ℓ : StableSite) : onegC (· = ℓ) (gens i ℓ) K := by
  refine ⟨⟨⟨⟨3, K_N⟩, K_hone, ⟨[], fun D => (K_classless D).elim⟩⟩, K_loc _⟩, fun ψ hψ => ?_⟩
  have hO := gens_OUC ψ hψ
  have hψc := gens_noC hψ
  have hsc : ψ.SingleClass selC := by
    rcases hψ with rfl | rfl
    · exact singleClass_of_sameLinks (sameLinks_C hO.2 hψc) (one_single plainTerm_X)
    · exact singleClass_of_sameLinks (sameLinks_C hO.2 hψc) (one_single (plainTerm_idxX i))
  have hna : ψ.NoLinkAcross K selC := noLinkAcross_C hO.2 hψc (K_loc (· = ℓ)) K_allC
  have hU := singleClass_union_classless hna hsc K_classless
  exact ⟨⟨⟨⟨_, hO.1.1.choose_spec.disjointUnion K_N⟩,
    RawConstellation.AtMostOnePartner.disjointUnion hna hO.1.2.1 K_hone,
    finite_of_single hU⟩, oloc_union hO.2 (K_loc _)⟩, hU⟩

theorem K_otest (i : Nat) (u : SequentVertex) : otestsC i u K :=
  test_of_gensTestC (K_test i (.address u))

/-- **`K`'s stars are not reached from the generator**: in `[+ℓ(X)] ⊎ K`, star `0` (the
generator) does not reach star `1` (`K`'s first star). So a test of `Ωᵒ⁺_i` need not be
connected to the generator through links. -/
theorem K_unreached (ℓ : StableSite) :
    ¬ ((one true ℓ X).disjointUnion K).LinkReach selC 0 1 := fun h => by
  have hc := RawConstellation.LinkReach.of_linkClosed (fun n => n % 2 = 0) (fun a b hl ha => ?_) h rfl
  · simp at hc
  · obtain ⟨x, y, hx, hy, hd⟩ := hl
    rcases ref_union hx with ⟨-, hx⟩ | ⟨hao, -⟩
    · obtain ⟨-, -, rfl⟩ := unary_rayRef hx
      rcases ref_union hy with ⟨hb, -⟩ | ⟨-, hy⟩
      · exact hb
      · have hyc := K_allC _ _ _ hy
        rcases dual_selC_cases (L := (· = ℓ)) (.inl ⟨true, ℓ, X, rfl, plainTerm_X, rfl⟩)
          (K_loc (· = ℓ) _ _ _ hy) hd with ⟨-, hn, -⟩ | ⟨b, t, t', -, -, e1, -⟩
        · exact (hn hyc).elim
        · exact (ray_ne_cray e1).elim
    · exact absurd ha (by omega)

/-- **Gate 1 against the junk test**: for every member `b` of `¬¬Ωᵒ⁺_i` at `v`, the wire is
orthogonal to `K ⊎ (b ⊎ ∅)`. `W ⊎ b` has one class (the `c`-free case with the empty test), and
`K` adds none. -/
theorem realised_junk {u v : SequentVertex} (huv : u ≠ v) (i : Nat) {b : RawConstellation signature}
    (hb : otestsNegC i v b) :
    OOneC (placedSites [(.atom i, u), (.negAtom i, v)])
      (K.disjointUnion (b.disjointUnion (emptyConstellation signature))) (wire u v) := by
  let L : StableSite → Prop := fun ℓ => ℓ = .address u ∨ ℓ = .address v
  have he : otestsC i u (emptyConstellation signature) :=
    test_of_gensTestC (liftTest empty_noC empty_gensTestO)
  have h0 := wire_glueC huv he empty_noC hb
  have e := RawConstellation.disjointUnion_empty_left ((wire u v).disjointUnion b)
  have hlin := ((baseUniverse_linearConstellations selC).congr e).mp h0.1.1
  have hloc : OLocated L ((wire u v).disjointUnion b) := h0.1.2.of_presentationEquiv e
  have hsc := RawConstellation.SingleClass.of_presentationEquiv e h0.2
  have hbc := (member_sideC hb.1 fun c hc => hb.2 c (test_of_gensTestC hc)).1
  have hna : ((wire u v).disjointUnion b).NoLinkAcross K selC :=
    noLinkAcross_C hloc ((wire_noC u v).union hbc) (K_loc L) K_allC
  have hU := singleClass_union_classless hna hsc K_classless
  have hO : OOneC L ((wire u v).disjointUnion b) K :=
    ⟨⟨⟨⟨_, hlin.1.choose_spec.disjointUnion K_N⟩,
      RawConstellation.AtMostOnePartner.disjointUnion hna hlin.2.1 K_hone,
      finite_of_single hU⟩, oloc_union hloc (K_loc L)⟩, hU⟩
  exact hO.symm.of_equiv (axiomEquiv K b (wire u v)).symm placed_of_union

end Junk

/-! ## Step 3: tests of two positive atoms link to each other -/

section Par

/-- **Tests of two premises link through `c`.** `[−u(X), +c(X), +c(X)]` is a test of `Xᵢ` at `u`,
`[−v(X), −c(X), −c(X)]` one of `Xⱼ` at `v`, and in their union a `c`-ray of the first is dual
to a `c`-ray of the second. -/
theorem tests_link (i j : Nat) (u v : SequentVertex) :
    otestsC i u (Tst (.address u) true) ∧ otestsC j v (Tst (.address v) false) ∧
      ((Tst (.address u) true).disjointUnion (Tst (.address v) false)).LinkedRefs selC
        (2 * 0, 1) (2 * 0 + 1, 1) :=
  ⟨test_of_gensTestC (Tst_test i _ true), test_of_gensTestC (Tst_test j _ false),
    ⟨_, _, (ref_even _ _ 0 1).trans rfl, (ref_odd _ _ 0 1).trans rfl,
      (dual_cray_iff plainTerm_X plainTerm_X).mpr ⟨rfl, unif_X X⟩⟩⟩

/-- **The ⅋ of two positive atoms, as the orthogonal of the pretensor of their tests, is empty
for `selC`**: against `[−u(X), +c(X), +c(X)] ⊎ [−v(X), −c(X), −c(X)]` every `c`-ray has two
partners, whatever the candidate. Any sites `L`, any `i`, `j`, `u`, `v`. -/
theorem par_atoms_empty (i j : Nat) (u v : SequentVertex) (L : StableSite → Prop)
    (m : RawConstellation signature) :
    ¬ onegC L ((otestsC i u).pretensor (otestsC j v)) m := fun h => by
  obtain ⟨hA, hB, -⟩ := tests_link i j u v
  have hO := h.2 _ ⟨_, _, hA, hB, rfl⟩
  let T := (Tst (.address u) true).disjointUnion (Tst (.address v) false)
  have r1 : (T.disjointUnion m).rayRef (2 * (2 * 0)) 1 = some (cray .c true X) :=
    (ref_even _ _ _ 1).trans ((ref_even _ _ 0 1).trans rfl)
  have r2 : (T.disjointUnion m).rayRef (2 * (2 * 0 + 1)) 1 = some (cray .c false X) :=
    (ref_even _ _ _ 1).trans ((ref_odd _ _ 0 1).trans rfl)
  have r3 : (T.disjointUnion m).rayRef (2 * (2 * 0 + 1)) 2 = some (cray .c false X) :=
    (ref_even _ _ _ 2).trans ((ref_odd _ _ 0 2).trans rfl)
  have hd : Dual selC (cray .c true X) (cray .c false X) :=
    (dual_cray_iff plainTerm_X plainTerm_X).mpr ⟨rfl, unif_X X⟩
  have := RawConstellation.atMostOnePartner_iff_refs.mp hO.1.1.2.1 (2 * (2 * 0), 1)
    (2 * (2 * 0 + 1), 1) (2 * (2 * 0 + 1), 2) _ _ _ r1 r2 r3 hd hd
  simp at this

end Par

end TranscendentalSyntax.MLL.ProbeV0SelC

#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.singleClass_congr
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.linear_congr
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.orth_noC
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.member_sideC
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.test_sideC
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.typed_realised_cfree
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.mistyped_rejectedC
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.K_classless
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.K_otest
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.K_unreached
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.realised_junk
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.tests_link
#print axioms TranscendentalSyntax.MLL.ProbeV0SelC.par_atoms_empty
