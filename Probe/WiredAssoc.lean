import Probe.TwoCutsClosure
import Probe.CutWiringMembership

/-!
# Probe (research only, #58 C3): associativity of the wired frozen cut

Stage of the frozen-cut probes after W (branch `research/c3-v0-formula-associativity`). The wired
frozen cut of two members composes them through the polarised cut wiring, with the two ends of the
cut at two addresses; it is associative, up to presentation equivalence, on three members.

**The wiring and the composition.** For a formula `A` and two apart addresses `w`, `w'`, the cut
wiring `wiring A w w'` (track B's `cutWirePairs`) is a member of `⊢ A^⊥, A` with `A^⊥` at `w` and
`A` at `w'` (`placed_cutWires`). The **wired cut** of `X`, whose placement has `A` at `w`, and `Y`,
whose placement has `A^⊥` at `w'`, is the staged frozen cut (`wiredCut`): cut `X` with the wiring at
the sites of `A` at `w`, then the result with `Y` at the sites of `A` at `w'`. Both have arbitrary
contexts.

**Congruence** (`frozenCut_congr`). The frozen cut respects presentations in both arguments.

**Four members** (`four_members_assoc`). Let `X` have `B` at `b` (`placed ((B, b) :: Γ)`), `Y` have
`B^⊥` at `b` and `C` at `c`, `Z` have `C^⊥` at `c` and `D` at `d`, and `W` have `D^⊥` at `d`, with
all addresses and contexts apart. Then the two orders of the three cuts agree, up to presentation:

`((X ⋆_b Y) ⋆_c Z) ⋆_d W ≃ X ⋆_b ((Y ⋆_c Z) ⋆_d W)`,

with `⋆_ℓ` the frozen cut at the sites of the formula at `ℓ`. This is two uses of the coherence of
two frozen cuts (`two_cuts_coherent`, T3 with C7b): of `(X, Y, Z)` at `b` and `c`, and of
`(X, Y ⋆_c Z, W)` at `b` and `d`, where `Y ⋆_c Z` is a member, with `B^⊥` and `D` in its
placement, by the closure of the cut at `c` (`residual_mem`) and exchange. No tree for a chain of
four is used beyond these two.

**The wired form** (`wiredCut_assoc`). For `f` with `B` at `b`, `g` with `B^⊥` at `b'` and `C` at
`c`, `h` with `C^⊥` at `c'`, the wirings joining `b` to `b'` and `c` to `c'`:

`(f ⊙ g) ⊙ h ≃ f ⊙ (g ⊙ h)`,

as `f ⊙ g = wiredCut B b b' f g`, with the interfaces `b`, `b'`, `c`, `c'` the same in both
bracketings. Expanded, both are the five-member chain `f, K_B, g, K_C, h` cut in four places, and
the associativity is `four_members_assoc` for `X = f ⋆_b K_B`, `Y = g`, `Z = K_C`, `W = h`. The
two bracketings are members of `⊢ Γ, Δ', Δ` (`wiredCut_assoc_mem`).

**The executed form** (`exWiredCut_assoc`). The same for the model's execution of the wired
configuration, with every stable site selected, frozen at the cut's sites (`exWiredCut`): it is the
staged wired cut up to presentation (`exWiredCut_equivalent`, the general form of W), so the two
bracketings of the executed wired cuts are equivalent too.

**Not claimed.** No relocation is used, and no independence from the choice of addresses: the
interfaces `b`, `b'`, `c`, `c'` are the same in both bracketings. Associativity of composition
only: the strict identity law fails (`FrozenCutChecks.frozen_identity_fails`), so no category. The
equivalence is of presentations: a bijection of the stars and, for each star, a bijection of its
rays and a renaming of its variables. `hMGU` is used through the closure, T3, C5 and C7b.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` the only hypothesis beyond the placements.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (siteColours contracted freeze)
open LocalisedStellar.FrozenCutStages (siteOr)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenCut frozenContraction_equivalent
  frozenExecution_equivalent)
open LocalisedStellar.CutWiring (cutWirePairs placed_cutWires)

/-! ## Congruence of the frozen cut -/

section Congruence

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L : StableSite → Prop} {Φ Φ' Ψ Ψ' : RawConstellation signature}

/-- **The frozen cut respects presentations** in both arguments. -/
theorem frozenCut_congr (hΦ : Φ.PresentationEquivalent Φ') (hΨ : Ψ.PresentationEquivalent Ψ') :
    (frozenCut hMGU L Φ Ψ).PresentationEquivalent (frozenCut hMGU L Φ' Ψ') := by
  obtain ⟨e⟩ := hΦ
  obtain ⟨e'⟩ := hΨ
  exact frozenContraction_equivalent hMGU ⟨e.disjointUnion e'⟩

end Congruence

/-! ## Apartness, up to order -/

section Apartness

/-- **Apartness of a part of an apart placement, up to its order.** -/
theorem placedApart_of_perm_sublist {Θ Θ₁ Θ' : Placement} (p : Θ.Perm Θ₁)
    (s : (Θ'.map Prod.snd).Sublist (Θ₁.map Prod.snd)) (h : PlacedApart Θ) : PlacedApart Θ' :=
  placedApart_of_snd_sublist s (placedApart_perm p h)

end Apartness

/-! ## Four members: the two orders of three cuts -/

section Four

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B C D : Formula} {b c d : SequentVertex} {Γ Δ₁ Δ₂ Δ : Placement}

/-- **The two T3 configurations of the four-member chain**: `(X, Y, Z)` at `b` and `c`, and
`(X, Y ⋆_c Z, W)` at `b` and `d`. The first has the context of `Y` and, as its last context, the
rest `(D, d) :: Δ₂` of `Z`. -/
theorem four_members_configurations
    (hap : PlacedApart ((B, b) :: (C, c) :: (D, d) :: (Γ ++ (Δ₁ ++ (Δ₂ ++ Δ))))) :
    PlacedApart ((B, b) :: (C, c) :: (Γ ++ (Δ₁ ++ ((D, d) :: Δ₂)))) ∧
      PlacedApart ((B, b) :: (D, d) :: (Γ ++ ((Δ₁ ++ Δ₂) ++ Δ))) := by
  have h₁ : PlacedApart ((B, b) :: (C, c) :: (Γ ++ (Δ₁ ++ ((D, d) :: Δ₂)))) := by
    -- drop `Δ`, and move `(D, d)` between `Δ₁` and `Δ₂`
    have hq : PlacedApart ((B, b) :: (C, c) :: (D, d) :: (Γ ++ (Δ₁ ++ Δ₂))) := by
      refine placedApart_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons b (.cons_cons c (.cons_cons d ((List.Sublist.refl _).append
        ((List.Sublist.refl _).append (List.sublist_append_left _ _)))))
    refine placedApart_perm (.cons _ (.cons _ ?_)) hq
    exact (List.perm_middle (l₁ := Γ) (a := (D, d)) (l₂ := Δ₁ ++ Δ₂)).symm.trans
      ((List.perm_middle (l₁ := Δ₁) (a := (D, d)) (l₂ := Δ₂)).symm.append_left Γ)
  refine ⟨h₁, ?_⟩
  refine placedApart_of_snd_sublist ?_ hap
  simp only [List.map_cons, List.map_append, List.append_assoc]
  exact .cons_cons b (.cons c (.cons_cons d (List.Sublist.refl _)))

/-- **Associativity of three successive frozen cuts of four members**:
`((X ⋆_b Y) ⋆_c Z) ⋆_d W ≃ X ⋆_b ((Y ⋆_c Z) ⋆_d W)`. -/
theorem four_members_assoc
    (hap : PlacedApart ((B, b) :: (C, c) :: (D, d) :: (Γ ++ (Δ₁ ++ (Δ₂ ++ Δ)))))
    {X Y Z W : RawConstellation signature} (hX : placed ((B, b) :: Γ) X)
    (hY : placed ((B.dual, b) :: (C, c) :: Δ₁) Y) (hZ : placed ((C.dual, c) :: (D, d) :: Δ₂) Z)
    (hW : placed ((D.dual, d) :: Δ) W) :
    (frozenCut hMGU (formulaSites D d) (frozenCut hMGU (formulaSites C c)
      (frozenCut hMGU (formulaSites B b) X Y) Z) W).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b) X (frozenCut hMGU (formulaSites D d)
        (frozenCut hMGU (formulaSites C c) Y Z) W)) := by
  obtain ⟨hap₁, hap₂⟩ := four_members_configurations hap
  -- `Y ⋆_c Z` is a member, with `B^⊥` and `D`
  have hYZ : placed ((B.dual, b) :: (D, d) :: (Δ₁ ++ Δ₂)) (frozenCut hMGU (formulaSites C c) Y Z) :=
    placed_perm (List.Perm.cons _ List.perm_middle) (residual_mem hMGU hap₁ hY hZ)
  obtain ⟨-, -, e₁⟩ := two_cuts_coherent hMGU hap₁ hX hY hZ
  obtain ⟨-, -, e₂⟩ := two_cuts_coherent hMGU hap₂ hX hYZ hW
  obtain ⟨e₁'⟩ := frozenCut_congr hMGU (L := formulaSites D d) e₁
    ⟨RawConstellation.PresentationEquiv.refl W⟩
  obtain ⟨e₂⟩ := e₂
  exact ⟨e₁'.trans e₂⟩

end Four

/-! ## The wired composition -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {w w' b b' c c' : SequentVertex} {Γ Δ' Δ Δ₀ : Placement}

/-- **The cut wiring** between `A^⊥` at `w` and `A` at `w'`. -/
noncomputable abbrev wiring (A : Formula) (w w' : SequentVertex) : RawConstellation signature :=
  ofPairs (cutWirePairs A w w')

/-- **The wired cut** of `X`, with `A` at `w`, and `Y`, with `A^⊥` at `w'`: `X` cut with the wiring
at the sites of `A` at `w`, then with `Y` at those of `A` at `w'`. -/
noncomputable abbrev wiredCut (A : Formula) (w w' : SequentVertex)
    (X Y : RawConstellation signature) : RawConstellation signature :=
  frozenCut hMGU (formulaSites A w') (frozenCut hMGU (formulaSites A w) X (wiring A w w')) Y

/-- **The wiring is a member**, for apart addresses. -/
theorem placed_wiring (hap : PlacedApart ((A, w) :: (A, w') :: Γ)) :
    placed [(A.dual, w), (A, w')] (wiring A w w') :=
  placed_cutWires A (hap.head (A, w') List.mem_cons_self)

/-- **The closure of the wired cut**: for `X` with `A` at `w` and contexts `Γ`, and `Y` with `A^⊥`
at `w'` and contexts `Δ₀`, all apart, the wired cut lies in `⊢ Γ, Δ₀`. -/
theorem wiredCut_mem (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) :
    placed (Γ ++ Δ₀) (wiredCut hMGU A w w' X Y) := by
  have h := two_cuts_staged hMGU (Δ' := []) (by rw [List.nil_append]; exact hap) hX
    (placed_wiring hap) hY
  rwa [List.nil_append] at h

/-- **The associativity of the wired cut**, up to presentation: for `f` with `B` at `b` (contexts
`Γ`), `g` with `B^⊥` at `b'` and `C` at `c` (contexts `Δ'`), and `h` with `C^⊥` at `c'` (contexts
`Δ`), the wirings joining `b` to `b'` and `c` to `c'`, and all addresses and contexts apart,
`(f ⊙ g) ⊙ h ≃ f ⊙ (g ⊙ h)` for `⊙` the wired cut. -/
theorem wiredCut_assoc
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ' ++ Δ))))
    {f g h : RawConstellation signature} (hf : placed ((B, b) :: Γ) f)
    (hg : placed ((B.dual, b') :: (C, c) :: Δ') g) (hh : placed ((C.dual, c') :: Δ) h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
      (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have hKC : placed ((C.dual, c) :: (C, c') :: []) (wiring C c c') :=
    placed_wiring (A := C) (w := c) (w' := c') (Γ := Γ ++ (Δ' ++ Δ))
      (placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append]
        exact .cons b (.cons b' (List.Sublist.refl _))) hap)
  -- `X = f ⋆_b K_B` is a member, with `B` at `b'`
  have hKB : placed ((B.dual, b) :: [(B, b')]) (wiring B b b') :=
    placed_wiring (A := B) (w := b) (w' := b') (Γ := (C, c) :: (C, c') :: (Γ ++ (Δ' ++ Δ)))
      (placedApart_of_snd_sublist (by simp only [List.map_cons, List.map_append]
                                      exact List.Sublist.refl _) hap)
  have hX : placed ((B, b') :: Γ) (frozenCut hMGU (formulaSites B b) f (wiring B b b')) := by
    have hapL : PlacedApart ((B, b) :: Γ) := placedApart_of_snd_sublist (by
      simp only [List.map_cons, List.map_append]
      exact .cons_cons b (.cons b' (.cons c (.cons c' (List.sublist_append_left _ _))))) hap
    have hapK : PlacedApart ((B.dual, b) :: [(B, b')]) := placedApart_of_snd_sublist (by
      simp only [List.map_cons, List.map_append, List.map_nil]
      exact .cons_cons b (.cons_cons b' (List.nil_sublist _))) hap
    have hapΓ : PlacedApart (Γ ++ [(B, b')]) := placedApart_perm
      (List.perm_append_singleton (B, b') Γ).symm (placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append]
        exact .cons b (.cons_cons b' (.cons c (.cons c' (List.sublist_append_left _ _))))) hap)
    exact placed_perm (List.perm_append_singleton (B, b') Γ)
      (cut_closure hMGU (Γ := Γ) (Δ := [(B, b')]) hapL hapK hapΓ hf hKB)
  have hap₄ : PlacedApart ((B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ' ++ ([] ++ Δ)))) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons, List.map_append, List.nil_append]
      exact .cons b (List.Sublist.refl _)) hap
  exact four_members_assoc hMGU (D := C) (d := c') (Δ₂ := []) hap₄ hX hg hKC hh

/-- **The apart interfaces of the two bracketings** of the wired cuts of three members: of the first
cut of the left bracketing and of the second, and of the first cut of the right bracketing and of
the second. -/
theorem wired_interfaces
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ' ++ Δ)))) :
    PlacedApart ((B, b) :: (B, b') :: (Γ ++ (C, c) :: Δ')) ∧
      PlacedApart ((C, c) :: (C, c') :: ((Γ ++ Δ') ++ Δ)) ∧
        PlacedApart ((C, c) :: (C, c') :: ((B.dual, b') :: Δ' ++ Δ)) ∧
          PlacedApart ((B, b) :: (B, b') :: (Γ ++ (Δ' ++ Δ))) := by
  have hl : PlacedApart ((B, b) :: (B, b') :: (Γ ++ (C, c) :: Δ')) := by
    have hq : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (Γ ++ Δ')) :=
      placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append]
        exact .cons_cons b (.cons_cons b' (.cons_cons c (.cons c' ((List.Sublist.refl _).append
          (List.sublist_append_left _ _)))))) hap
    exact placedApart_perm (.cons _ (.cons _ (List.perm_middle (l₁ := Γ) (a := (C, c))
      (l₂ := Δ')).symm)) hq
  have hr : PlacedApart ((C, c) :: (C, c') :: ((B.dual, b') :: Δ' ++ Δ)) := by
    have hq : PlacedApart ((B, b') :: (C, c) :: (C, c') :: (Δ' ++ Δ)) :=
      placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append]
        exact .cons b (.cons_cons b' (.cons_cons c (.cons_cons c'
          (List.sublist_append_right _ _))))) hap
    have hp : PlacedApart ((C, c) :: (C, c') :: ((B, b') :: (Δ' ++ Δ))) :=
      placedApart_perm ((List.Perm.swap (C, c) (B, b') ((C, c') :: (Δ' ++ Δ))).trans
        (.cons _ (.swap (C, c') (B, b') (Δ' ++ Δ)))) hq
    exact placedApart_of_snd_sublist (by
      simp only [List.map_cons, List.map_append, List.cons_append]; exact List.Sublist.refl _) hp
  have hl' : PlacedApart ((C, c) :: (C, c') :: ((Γ ++ Δ') ++ Δ)) := by
    have hq : PlacedApart ((C, c) :: (C, c') :: (Γ ++ (Δ' ++ Δ))) :=
      placedApart_of_snd_sublist (by
        simp only [List.map_cons, List.map_append]
        exact .cons b (.cons b' (List.Sublist.refl _))) hap
    rwa [List.append_assoc]
  have hr' : PlacedApart ((B, b) :: (B, b') :: (Γ ++ (Δ' ++ Δ))) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons b (.cons_cons b' (.cons c (.cons c' (List.Sublist.refl _))))) hap
  exact ⟨hl, hl', hr, hr'⟩

/-- **Both bracketings of the wired cut of three members are members** of `⊢ Γ, Δ', Δ`. -/
theorem wiredCut_assoc_mem
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ' ++ Δ))))
    {f g h : RawConstellation signature} (hf : placed ((B, b) :: Γ) f)
    (hg : placed ((B.dual, b') :: (C, c) :: Δ') g) (hh : placed ((C.dual, c') :: Δ) h) :
    placed (Γ ++ (Δ' ++ Δ)) (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
      placed (Γ ++ (Δ' ++ Δ)) (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  obtain ⟨hl, hl', hr, hr'⟩ := wired_interfaces hap
  -- the left bracketing
  have h₁ : placed (Γ ++ (C, c) :: Δ') (wiredCut hMGU B b b' f g) := wiredCut_mem hMGU hl hf hg
  have h₂ : placed ((C, c) :: (Γ ++ Δ')) (wiredCut hMGU B b b' f g) :=
    placed_perm List.perm_middle h₁
  have left : placed ((Γ ++ Δ') ++ Δ) (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) :=
    wiredCut_mem hMGU hl' h₂ hh
  -- the right bracketing
  have hg' : placed ((C, c) :: (B.dual, b') :: Δ') g := placed_perm (List.Perm.swap _ _ _) hg
  have h₃ : placed ((B.dual, b') :: Δ' ++ Δ) (wiredCut hMGU C c c' g h) :=
    wiredCut_mem hMGU (Γ := (B.dual, b') :: Δ') (Δ₀ := Δ) hr hg' hh
  have right : placed (Γ ++ (Δ' ++ Δ)) (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) :=
    wiredCut_mem hMGU hr' hf h₃
  rw [List.append_assoc] at left
  exact ⟨left, right⟩

/-! ### The executed form -/

/-- **The executed wired cut** of `X` and `Y`: the model's execution, with every stable site
selected, of `X`, the wiring and `Y`, frozen at the sites of `A` at `w` and at `w'`. -/
noncomputable abbrev exWiredCut (A : Formula) (w w' : SequentVertex)
    (X Y : RawConstellation signature) : RawConstellation signature :=
  freeze (siteOr (formulaSites A w) (formulaSites A w'))
    (rayInjectiveExecutionRaw hMGU (compose X (wiring A w w') Y) selectStable)

/-- **The executed wired cut is the staged one**, up to presentation: W, at any apart addresses. -/
theorem exWiredCut_equivalent (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) :
    (exWiredCut hMGU A w w' X Y).PresentationEquivalent (wiredCut hMGU A w w' X Y) := by
  obtain ⟨e⟩ := two_cuts_staged_equivalent hMGU (Δ' := []) (by rw [List.nil_append]; exact hap) hX
    (placed_wiring hap) hY
  exact ⟨e.symm⟩

/-- **The executed wired cut respects presentations** in both arguments. -/
theorem exWiredCut_congr {X X' Y Y' : RawConstellation signature}
    (hX : X.PresentationEquivalent X') (hY : Y.PresentationEquivalent Y') :
    (exWiredCut hMGU A w w' X Y).PresentationEquivalent (exWiredCut hMGU A w w' X' Y') := by
  obtain ⟨e⟩ := hX
  obtain ⟨e'⟩ := hY
  exact frozenExecution_equivalent hMGU ⟨(e.disjointUnion
    (RawConstellation.PresentationEquiv.refl _)).disjointUnion e'⟩

/-- **The associativity of the executed wired cut**, up to presentation. -/
theorem exWiredCut_assoc
    (hap : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') :: (Γ ++ (Δ' ++ Δ))))
    {f g h : RawConstellation signature} (hf : placed ((B, b) :: Γ) f)
    (hg : placed ((B.dual, b') :: (C, c) :: Δ') g) (hh : placed ((C.dual, c') :: Δ) h) :
    (exWiredCut hMGU C c c' (exWiredCut hMGU B b b' f g) h).PresentationEquivalent
      (exWiredCut hMGU B b b' f (exWiredCut hMGU C c c' g h)) := by
  obtain ⟨hl, hl', hr, hr'⟩ := wired_interfaces hap
  have h₂ : placed ((C, c) :: (Γ ++ Δ')) (wiredCut hMGU B b b' f g) :=
    placed_perm List.perm_middle (wiredCut_mem hMGU hl hf hg)
  have hg' : placed ((C, c) :: (B.dual, b') :: Δ') g := placed_perm (List.Perm.swap _ _ _) hg
  have h₃ : placed ((B.dual, b') :: Δ' ++ Δ) (wiredCut hMGU C c c' g h) :=
    wiredCut_mem hMGU (Γ := (B.dual, b') :: Δ') (Δ₀ := Δ) hr hg' hh
  -- the two executed cuts inside, staged
  obtain ⟨e₁⟩ := exWiredCut_equivalent hMGU hl hf hg
  obtain ⟨e₂⟩ := exWiredCut_equivalent hMGU (Γ := (B.dual, b') :: Δ') (Δ₀ := Δ) hr hg' hh
  -- the outer cuts, over the staged inner ones
  obtain ⟨l₁⟩ := exWiredCut_congr hMGU (A := C) (w := c) (w' := c') (Y := h) (Y' := h) ⟨e₁⟩
    ⟨RawConstellation.PresentationEquiv.refl h⟩
  obtain ⟨l₂⟩ := exWiredCut_equivalent hMGU hl' h₂ hh
  obtain ⟨m⟩ := wiredCut_assoc hMGU hap hf hg hh
  obtain ⟨r₁⟩ := exWiredCut_congr hMGU (A := B) (w := b) (w' := b') (X := f) (X' := f)
    ⟨RawConstellation.PresentationEquiv.refl f⟩ ⟨e₂⟩
  obtain ⟨r₂⟩ := exWiredCut_equivalent hMGU hr' hf h₃
  exact ⟨l₁.trans (l₂.trans (m.trans (r₂.symm.trans r₁.symm)))⟩

/-! ### Morphisms -/

/-- **Morphisms compose associatively**, up to presentation: the case of `wiredCut_assoc` with
`f ∈ ⊢ A^⊥, B` at `a` and `b`, `g ∈ ⊢ B^⊥, C` at `b'` and `c`, `h ∈ ⊢ C^⊥, D` at `c'` and `d`, the
six addresses apart; both bracketings lie in `⊢ A^⊥, D`. This is the associativity of composition
only: the strict identity law fails (`FrozenCutChecks.frozen_identity_fails`), so no category is
claimed. -/
theorem wiredCut_assoc_morphisms {A D : Formula} {a d : SequentVertex}
    (hap : PlacedApart ((A.dual, a) :: (B, b) :: (B, b') :: (C, c) :: (C, c') :: [(D, d)]))
    {f g h : RawConstellation signature} (hf : placed [(A.dual, a), (B, b)] f)
    (hg : placed [(B.dual, b'), (C, c)] g) (hh : placed [(C.dual, c'), (D, d)] h) :
    (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h).PresentationEquivalent
        (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) ∧
      placed [(A.dual, a), (D, d)] (wiredCut hMGU C c c' (wiredCut hMGU B b b' f g) h) ∧
        placed [(A.dual, a), (D, d)] (wiredCut hMGU B b b' f (wiredCut hMGU C c c' g h)) := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') ::
      ([(A.dual, a)] ++ ([] ++ [(D, d)]))) :=
    placedApart_perm (List.perm_middle (l₁ := [(B, b), (B, b'), (C, c), (C, c')])
      (a := (A.dual, a)) (l₂ := [(D, d)])).symm hap
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf
  exact ⟨wiredCut_assoc hMGU (Γ := [(A.dual, a)]) (Δ' := []) (Δ := [(D, d)]) hap' hf' hg hh,
    wiredCut_assoc_mem hMGU (Γ := [(A.dual, a)]) (Δ' := []) (Δ := [(D, d)]) hap' hf' hg hh⟩

end Wired

end TranscendentalSyntax.MLL.ProbeFrozenCut
