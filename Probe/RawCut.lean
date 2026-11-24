import Probe.CutCoverage
import Probe.PendantStars
import Probe.ResidualStructure
import Probe.SequentLinks

/-!
# Probe (research only, #58 C3): the raw cut is the wired cut, for all members

There are two cuts of members `f` of `⊢ A, Γ` and `g` of `⊢ A^⊥, Δ`.
- The **raw cut** is the frozen cut at one address, `frozenCut hMGU (formulaSites A w) f g`, of
  members that have `A` and `A^⊥` at `w`.
- The **wired cut**, `wiredCut hMGU A w x f g`, is that of members that have `A` at `w` and `A^⊥` at
  `x`. By definition it is the raw cut at `x` of `T f` with `g`, where `T f` is the raw cut
  `frozenCut hMGU (formulaSites A w) f (wiring A w x)` of `f` with a wiring.

`Probe/AdmissibleCuts.lean` compares them, up to presentation, when one of the members is admissible
at the interface, and lists the general case as open in Lean. This file is the general case.

**(R), raw is wired** (`wiredCut_same_frozenCut`). For all members, up to the sites of plain rays
(`PlainSiteEquivalent`), the wired cut of `f` and `g` is the raw cut at `x` of `f`, its entry
relocated from `w` to `x`, with `g`: *inside a cut, a wire is a renaming*. On the other side:
`wiredCut_same_frozenCut_right`. So the raw cut of members at one address is their wired cut, with
the second moved to any apart address (`frozenCut_same_wiredCut`). The hypotheses are the membership
of the two, apartness, and `hMGU`; no admissibility.

**The pendant lemma** (`frozenCut_structAt_left`, `frozenCut_structAt_right`), up to presentation:
the raw cut of members does not see the structural form at the cut entry.

**The proof, and the facts of the model that it uses.**
1. `T f` is the structural form `structAt A w f`, relocated, as a presentation
   (`frozenCut_wiring_structural`): every star of `f` is kept whole, its wrong-sign rays at the
   entry are frozen, and one star is added for each missing leaf. It rests on the uniqueness of the
   member-sign ray at a leaf and its freedom from the rays of the other sign
   (`placed_memberSign_unique`, `placed_memberSign_free`, through `exists_covering`).
2. Freezing the wrong-sign rays before the cut changes nothing (`frozenCut_freezeBy`): they have no
   partner at the cut (`wrongSign_unlinked`). Not in their member (`placed_not_dual`); and not in
   the other, as one of the two rays would be negative at a leaf of a positive literal of its own
   formula (`placed_no_negativeRay_at_atom`).
3. The added stars are pendant stars of the cut (`addedPendants`): a leaf that the one member misses
   is covered by the other (`covered_of_missing`, from `coverage_cut`). And pendant stars contract
   to nothing new (`Pendants.frozenContraction_equivalent`, in `Probe/PendantStars.lean`), in a
   solvable forest: here that of the structural form and `g` (`cut_solvableForest`), the structural
   form being a member (`structAt_mem`, from `cut_closure`).
4. The structural form commutes with relocation, up to the sites of plain rays
   (`structAt_relocate`, from the equivariance `frozenCut_relocate_sites` of the frozen cut). This
   is the only step that is not up to presentation.

**Not used** in (R) and in the pendant lemma: the coherence of two cuts (`two_cuts_coherent`), so no
associativity; admissibility; the unit law of admissible members (`frozenCut_wiring_equivalent`);
the unification of the member-sign pairs (`cut_unifiable`).

**The laws of the raw cut** that follow.
- (a) The insertion (`frozenCut_insert_identity`): cutting `f` with the canonical identity and then
  with `g` is cutting `f`, relocated, with `g`, up to the sites of plain rays. It compares a residue
  at `w` with one at `x`, so it uses the equivariance (step 4). At one address nothing moves, and
  `N` at the cut entry does nothing inside the raw cut **up to presentation**
  (`frozenCut_normAt_left`, `frozenCut_normAt_right`).
- (b) `N` respects the raw cut (`norm_frozenCut`), up to the sites of plain rays, as for the wired
  cut (`norm_wiredCut`), from which it follows by (R); and `N` at an entry that is not cut goes
  inside it (`normAt_frozenCut_left`, `normAt_frozenCut_right`). There the equivariance is used for
  the relocations of `N` too, and the coherence of two cuts for the locality.

**Limits** (`Probe/RawCutExamples.lean`). (R) fails up to presentation
(`raw_wired_not_equivalent`), and it asks for two members (`raw_wired_not_same_empty`): the clause
"for any `g`" of the insertion for the wired cut (`insert_identity_ctx`) belongs to the wired form.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` is an argument of the cuts, and of the membership of the structural form.
-/

namespace TranscendentalSyntax.MLL.ProbeRawCut

open SourceStellar LocalisedStellar ProbeFrozenCut ProbeResidual
open LocalisedStellar.CutWiring (litNeg etaWires litNeg_dual)
open LocalisedStellar.TreeExecution (SolvableForest siteColours siteColours_le contracted freeze
  freezeRay freezeRay_of_sel hasSelectedColour_siteRay rayRef_mapRays rayRef_union_of_even
  rayRef_union_of_odd mapRays_disjointUnion)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenCut frozenContraction_equivalent
  SolvableForest.of_equivalent)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves contracted_across)
open ProbeFormulaAssociativity (placed_no_negativeRay_of_placedSign)

/-! ## Wrong-sign rays at the cut have no partner -/

section Wrong

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **A wrong-sign ray of a member at the cut has no partner.** Inside the member no ray has one
(`placed_not_dual`). The other member's ray at the site would be of the sign opposite to it, which
is the tests' sign there of the other member's formula: one of the two rays is negative at a leaf
of a positive literal of its own formula, and no member has such a ray
(`placed_no_negativeRay_of_placedSign`). -/
theorem wrongSign_unlinked (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {k p : Nat} {x : Term signature}
    (hx : Φ.rayRef k p = some x) (hw : HasSelectedColour (wrongColours A w) x) {b : Nat × Nat}
    {y : Term signature} (hy : (Φ.disjointUnion Ψ).rayRef b.1 b.2 = some y) :
    ¬ Dual (siteColours (formulaSites A w)) x y := by
  intro hd
  obtain ⟨s, ℓ, t, rfl, ht, -, hℓ⟩ := siteRay_of_selected (hΦ.1.2 _ _ _ hx) hd.1
  obtain ⟨π, hπ, rfl, rfl⟩ := (hasSelectedColour_wrongColours ht).mp hw
  rcases Nat.mod_two_eq_zero_or_one b.1 with e | e
  · rw [rayRef_union_of_even e] at hy
    exact placed_not_dual hapΦ hΦ (a := (k, p)) (b := (b.1 / 2, b.2)) hx hy
      (Dual.mono (siteColours_le _) hd)
  · rw [rayRef_union_of_odd e] at hy
    obtain ⟨s', ℓ', t', rfl, ht', -, -⟩ := siteRay_of_selected (hΨ.1.2 _ _ _ hy) hd.2.1
    obtain ⟨-, hs, rfl, -⟩ := (dual_siteColours_iff ht ht').mp hd
    have hleaf : leafSign A w (.address (w.1, w.2 ++ π)) = !litNeg A π := leafSign_route A w hπ
    cases e₁ : litNeg A π
    · -- a positive leaf of `A`: the member of `A` has no negative ray there
      rw [e₁] at hx
      refine placed_no_negativeRay_of_placedSign hapΦ hΦ ?_ hx
      rw [placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hℓ, hleaf, e₁]
      rfl
    · -- a negative leaf of `A`: the member of `A^⊥` has no negative ray there
      rw [e₁] at hs
      have hs' : s' = false := Bool.not_eq_true' s' |>.mp (by rw [← hs])
      rw [hs'] at hy
      refine placed_no_negativeRay_of_placedSign hapΨ hΨ ?_ hy
      rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
        (by rw [formulaSites_dual]; exact hℓ), leafSign_dual A w hℓ, hleaf, e₁]
      rfl

end Wrong

/-! ## Freezing the wrong-sign rays before the cut -/

section Freeze

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **The rays of `freezeBy (wrongColours A w) Φ ⊎ Ψ`** are those of `Φ ⊎ Ψ`, but for the wrong-sign
rays of `Φ`, which are colour-erased. -/
theorem freezeBy_value {i : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) i)
    (r' : IndexedRay ((freezeBy (wrongColours A w) Φ).disjointUnion Ψ) i)
    (h : r.index.val = r'.index.val) :
    r'.value = r.value ∨ ∃ k p, Φ.rayRef k p = some r.value ∧
      HasSelectedColour (wrongColours A w) r.value ∧ r'.value = Term.underlying r.value := by
  have hx := r.rayRef_eq
  have hx' := r'.rayRef_eq
  rw [← h] at hx'
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · rw [rayRef_union_of_even e] at hx hx'
    unfold freezeBy at hx'
    rw [rayRef_mapRays, hx] at hx'
    have hv : freezeSel (wrongColours A w) r.value = r'.value := Option.some.inj hx'
    by_cases hw : HasSelectedColour (wrongColours A w) r.value
    · exact .inr ⟨_, _, hx, hw, by rw [← hv, freezeSel_of_sel hw]⟩
    · exact .inl (by rw [← hv, freezeSel_of_not hw])
  · rw [rayRef_union_of_odd e] at hx hx'
    rw [hx] at hx'
    exact .inl (Option.some.inj hx').symm

/-- The colours of the wrong-sign rays at the leaves of `A` are colours of the sites of `A`. -/
theorem wrongColours_le : ∀ b f, wrongColours A w b f → siteColours (formulaSites A w) b f :=
  fun _ _ ⟨_, hπ, _, hf⟩ => ⟨_, formulaSites_of_route A w hπ, hf⟩

/-- **Freezing the wrong-sign rays of a member keeps the links of the cut.** -/
theorem linkCorrespondence_freezeBy (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (Φ.disjointUnion Ψ).LinkCorrespondence
      ((freezeBy (wrongColours A w) Φ).disjointUnion Ψ) (siteColours (formulaSites A w))
      (siteColours (formulaSites A w)) where
  shape i := by
    unfold RawConstellation.disjointUnion
    split
    · exact RawConstellation.mapRays_shape _ Φ _
    · rfl
  dual_iff r s r' s' hr hs := by
    rcases freezeBy_value r r' hr with er | ⟨k, p, hx, hw, er⟩
    · rcases freezeBy_value s s' hs with es | ⟨k, p, hx, hw, es⟩
      · rw [er, es]
      · refine ⟨fun hd => absurd hd.symm (wrongSign_unlinked hapΦ hapΨ hΦ hΨ hx hw
          (b := (_, r.index.val)) r.rayRef_eq), fun hd => ?_⟩
        rw [es] at hd
        exact absurd hd.2.1 (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _))
    · refine ⟨fun hd => absurd hd (wrongSign_unlinked hapΦ hapΨ hΦ hΨ hx hw
        (b := (_, s.index.val)) s.rayRef_eq), fun hd => ?_⟩
      rw [er] at hd
      exact absurd hd.1 (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _))
  solutions r s r' s' hr hs _ := by
    refine SameLinkSolutions.of_underlying ?_ ?_
    · rcases freezeBy_value r r' hr with er | ⟨-, -, -, -, er⟩
      · rw [er]
      · rw [er, (PlainTerm.underlying_is_plain _).underlying_eq]
    · rcases freezeBy_value s s' hs with es | ⟨-, -, -, -, es⟩
      · rw [es]
      · rw [es, (PlainTerm.underlying_is_plain _).underlying_eq]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Freezing the wrong-sign rays of a member before the cut changes nothing**, up to presentation:
they have no partner, and the cut freezes them anyway. -/
theorem frozenCut_freezeBy (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (frozenCut hMGU (formulaSites A w) (freezeBy (wrongColours A w) Φ) Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  refine contracted_across hMGU (linkCorrespondence_freezeBy hapΦ hapΨ hΦ hΨ)
    (f := freezeRay (formulaSites A w)) (g := freezeRay (formulaSites A w))
    (fun π t => FrozenCutChecks.freezeRay_rename _ π.forward t) fun r r' hr _ α hα => ?_
  rcases freezeBy_value r r' hr with er | ⟨k, p, hx, hw, er⟩
  · rw [er]
  · rw [er, freezeRay_subst hα, freezeRay_subst hα,
      FrozenCutRelocation.freezeRay_plain (PlainTerm.underlying_is_plain _),
      freezeRay_of_sel (HasSelectedColour.mono wrongColours_le hw)]

end Freeze

/-! ## The added stars of the structural form are pendant stars of the cut -/

section Structural

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **The stars that the structural form adds** to `Φ` at the entry `(A, w)`: for each missing leaf,
its wire from `w` to `w`, the first ray frozen. -/
noncomputable abbrev addedStars (A : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  (keepStars (fun q _ => ¬ Covered A w Φ q) (wiring A w w)).mapRays (freezeSel (wrongColours A w))

/-- **The structural form is the member, its wrong-sign rays frozen, beside the added stars.** -/
theorem structAt_eq (A : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    structAt A w Φ = (freezeBy (wrongColours A w) Φ).disjointUnion (addedStars A w Φ) := by
  unfold structAt freezeBy addedStars
  rw [mapRays_disjointUnion]

/-- **An added star is at a missing leaf, and has two rays**: a plain residue and the active ray of
the member sign there, with the one variable `X`. -/
theorem addedStars_facts {q : Nat} (hq : (addedStars A w Φ q).isSome) :
    ¬ Covered A w Φ q ∧ ∃ π, A.leafRoutes[q]? = some π ∧
      (addedStars A w Φ).rayRef q 0 =
        some (Term.underlying (siteRay (!litNeg A π) (.address (w.1, w.2 ++ π)) X)) ∧
      (addedStars A w Φ).rayRef q 1 =
        some (siteRay (!litNeg A π) (.address (w.1, w.2 ++ π)) X) := by
  rw [TreeExecution.isSome_mapRays] at hq
  obtain ⟨st, hst, hmiss⟩ := keepStars_isSome.mp hq
  have hwire : (wiring A w w q).isSome := by rw [hst]; rfl
  obtain ⟨π, hπ⟩ := exists_route_of_wiring hwire
  have hkeep : ∀ p, (addedStars A w Φ).rayRef q p =
      ((wiring A w w).rayRef q p).map (freezeSel (wrongColours A w)) := by
    intro p
    rw [rayRef_mapRays]
    congr 1
    unfold RawConstellation.rayRef
    rw [keepStars_of_keep (K := fun q _ => ¬ Covered A w Φ q) hst hmiss, hst]
  have hmem := List.mem_of_getElem? hπ
  refine ⟨hmiss, π, hπ, ?_, ?_⟩
  · rw [hkeep, rayRef_wiring.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩]
    show some (freezeSel _ _) = _
    rw [freezeSel_of_sel ((hasSelectedColour_wrongColours plainTerm_X).mpr ⟨π, hmem, rfl, rfl⟩)]
    rfl
  · rw [hkeep, rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩]
    show some (freezeSel _ _) = _
    rw [freezeSel_of_not fun h => ?_]
    obtain ⟨π', -, hs, hℓ⟩ := (hasSelectedColour_wrongColours plainTerm_X).mp h
    rw [← route_eq_of_address hℓ] at hs
    exact Bool.eq_not.mp hs.symm rfl

theorem addedStars_pos {q p : Nat} {x : Term signature}
    (hx : (addedStars A w Φ).rayRef q p = some x) : p = 0 ∨ p = 1 := by
  rw [rayRef_mapRays] at hx
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hx
  have : (wiring A w w).rayRef q p = some y := by
    unfold RawConstellation.rayRef at hy ⊢
    cases hk : wiring A w w q with
    | none => simp [keepStars, hk] at hy
    | some st =>
        by_cases hK : ¬ Covered A w Φ q
        · rwa [keepStars_of_keep (K := fun q _ => ¬ Covered A w Φ q) hk hK] at hy
        · simp [keepStars, hk, hK] at hy
  obtain ⟨-, -, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_wiring.mp this
  · exact .inl hp
  · exact .inr hp

/-- **A leaf that one member of a cut misses is covered by the other** (`coverage_cut`). -/
theorem covered_of_missing (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {q : Nat} {π : List Branch}
    (hπ : A.leafRoutes[q]? = some π) (hmiss : ¬ Covered A w Φ q) : Covered A.dual w Ψ q := by
  have hmem := List.mem_of_getElem? hπ
  have hℓ : formulaSites A w (.address (w.1, w.2 ++ π)) := formulaSites_of_route A w hmem
  have hsΦ : placedSign ((A, w) :: Γ) (.address (w.1, w.2 ++ π)) = !litNeg A π := by
    rw [placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hℓ, leafSign_route A w hmem]
  have hsΨ : placedSign ((A.dual, w) :: Δ) (.address (w.1, w.2 ++ π)) = !litNeg A.dual π := by
    rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
      (by rw [formulaSites_dual]; exact hℓ), leafSign_dual A w hℓ, leafSign_route A w hmem,
      litNeg_dual A hmem]
  rcases Coverage.coverage_cut hapΦ hapΨ hΦ hΨ hℓ with ⟨k, ⟨p, t, h⟩, -⟩ | ⟨k, ⟨p, t, h⟩, -⟩
  · rw [hsΦ] at h
    exact absurd ⟨π, hπ, k, p, t, h⟩ hmiss
  · rw [hsΨ] at h
    exact ⟨π, by rw [Formula.leafRoutes_dual]; exact hπ, k, p, t, h⟩

/-- **The added stars are pendant stars of the cut**: the active ray of each links with the ray of
the other member at its leaf. -/
noncomputable def addedPendants (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (E : Covering A.dual w Ψ) :
    Pendants (formulaSites A w) ((freezeBy (wrongColours A w) Φ).disjointUnion Ψ)
      (addedStars A w Φ) where
  ref q := (2 * E.star q + 1, E.pos q)
  site q := .address (w.1, w.2 ++ (A.leafRoutes[q]?).getD [])
  sign q := !litNeg A ((A.leafRoutes[q]?).getD [])
  val q := E.val q
  site_mem hq := by
    obtain ⟨-, π, hπ, -, -⟩ := addedStars_facts hq
    rw [hπ]
    exact formulaSites_of_route A w (List.mem_of_getElem? hπ)
  val_plain hq := by
    obtain ⟨hmiss, π, hπ, -, -⟩ := addedStars_facts hq
    have hcov := covered_of_missing hapΦ hapΨ hΦ hΨ hπ hmiss
    exact (hΨ.1.2.rayRef_siteRay (E.ray (by rw [Formula.leafRoutes_dual]; exact hπ) hcov)).1
  residue hq := by
    obtain ⟨-, π, hπ, h, -⟩ := addedStars_facts hq
    rw [hπ]
    exact h
  active hq := by
    obtain ⟨-, π, hπ, -, h⟩ := addedStars_facts hq
    rw [hπ]
    exact h
  pos := addedStars_pos
  ray hq := by
    obtain ⟨hmiss, π, hπ, -, -⟩ := addedStars_facts hq
    have hcov := covered_of_missing hapΦ hapΨ hΦ hΨ hπ hmiss
    have h := E.ray (by rw [Formula.leafRoutes_dual]; exact hπ) hcov
    rw [litNeg_dual A (List.mem_of_getElem? hπ)] at h
    rw [hπ, TreeExecution.rayRef_union_odd]
    exact h

end Structural

/-! ## The raw cut does not see the structural form -/

section Cut

open ProbeNormalisation (indexLt_freshIndex placedApart_fresh_two IndexLt)
open LocalisedStellar.BlockFacts (freshIndex)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **A fresh address for the formula of an entry**: a root address of an index above those of the
placement. -/
theorem placedApart_fresh {n : Nat} (hn : IndexLt n ((A, w) :: Γ))
    (hap : PlacedApart ((A, w) :: Γ)) : PlacedApart ((A, w) :: (A, (n, [])) :: Γ) :=
  placedApart_perm (List.Perm.swap _ _ _)
    ((placedApart_fresh_two A A hn hap).sublist (.cons_cons _ (.cons _ (List.Sublist.refl _))))

include hMGU in
/-- **The structural form of a member is a member**: relocated, it presents the frozen cut of the
member with a wiring (`frozenCut_wiring_structural`), which is a member (`cut_closure`). -/
theorem structAt_mem (hapΦ : PlacedApart ((A, w) :: Γ)) (hΦ : placed ((A, w) :: Γ) Φ) :
    placed ((A, w) :: Γ) (structAt A w Φ) := by
  have hap := placedApart_fresh (indexLt_freshIndex ((A, w) :: Γ)) hapΦ
  let y : SequentVertex := (freshIndex ((A, w) :: Γ), [])
  have hy : PlacedApart ((A, y) :: Γ) := hap.tail
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := (A, w) :: Γ) (Θ' := (A, y) :: Γ) rfl hapΦ hy
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := (A, y) :: Γ) (Θ' := (A, w) :: Γ) rfl hy hapΦ
  have hapK : PlacedApart ((A.dual, w) :: [(A, y)]) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_nil]
    exact .cons_cons w (.cons_cons y (List.nil_sublist _))) hap
  have hT : placed ((A, y) :: Γ) (frozenCut hMGU (formulaSites A w) Φ (wiring A w y)) :=
    placed_perm (List.perm_append_singleton (A, y) Γ) (cut_closure hMGU hapΦ hapK
      (placedApart_perm (List.perm_append_singleton (A, y) Γ).symm hy) hΦ (placed_wiring hap))
  obtain ⟨e⟩ := frozenCut_wiring_structural hMGU hap hΦ hρ
  have hS := hσ.placed_iff.mpr (placed_of_equiv hT e)
  rwa [relocate_back hρ hσ (located_structAt hΦ.1.2)] at hS

/-- **The pendant lemma**: for members `Φ` of `⊢ A, Γ` and `Ψ` of `⊢ A^⊥, Δ`, with `A` and `A^⊥` at
one address, the raw cut of the structural form of `Φ` at the entry with `Ψ` is that of `Φ`, up to
presentation. -/
theorem frozenCut_structAt_left (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (frozenCut hMGU (formulaSites A w) (structAt A w Φ) Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  obtain ⟨E⟩ := exists_covering hapΨ hΨ (List.mem_cons_self (a := (A.dual, w)))
  -- the configuration, with the added stars put last
  let Φ' := freezeBy (wrongColours A w) Φ
  let P := addedStars A w Φ
  have e : ((structAt A w Φ).disjointUnion Ψ).PresentationEquiv
      ((Φ'.disjointUnion Ψ).disjointUnion P) := by
    rw [structAt_eq]
    exact (RawConstellation.disjointUnion_assoc Φ' P Ψ).trans
      (((RawConstellation.PresentationEquiv.refl Φ').disjointUnion
        (RawConstellation.disjointUnion_comm P Ψ)).trans
          (RawConstellation.disjointUnion_assoc Φ' Ψ P).symm)
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hapΦ hapΨ hap (structAt_mem hMGU hapΦ hΦ) hΨ
  obtain ⟨M, H'⟩ := SolvableForest.of_equivalent ⟨e⟩ H
  obtain ⟨e₁⟩ := frozenContraction_equivalent hMGU (L := formulaSites A w) ⟨e⟩
  obtain ⟨e₂⟩ := (addedPendants hapΦ hapΨ hΦ hΨ E).frozenContraction_equivalent hMGU H'
  obtain ⟨e₃⟩ := frozenCut_freezeBy hMGU hapΦ hapΨ hΦ hΨ
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **The pendant lemma, on the other side.** -/
theorem frozenCut_structAt_right (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    (frozenCut hMGU (formulaSites A w) Φ (structAt A.dual w Ψ)).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ Ψ) := by
  have hapΦ' : PlacedApart ((A.dual.dual, w) :: Γ) := by rw [Formula.dual_dual]; exact hapΦ
  have hΦ' : placed ((A.dual.dual, w) :: Γ) Φ := by rw [Formula.dual_dual]; exact hΦ
  obtain ⟨e₁⟩ := frozenCut_comm hMGU (formulaSites A w) Φ (structAt A.dual w Ψ)
  obtain ⟨e₂⟩ := frozenCut_structAt_left hMGU hapΨ hapΦ'
    (placedApart_perm List.perm_append_comm hap) hΨ hΦ'
  rw [formulaSites_dual] at e₂
  obtain ⟨e₃⟩ := frozenCut_comm hMGU (formulaSites A w) Ψ Φ
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Cut

/-! ## The wired cut is the raw cut -/

section Wired

open ProbeNormalisation (indexLt_freshIndex)
open ProbeMultiplicative (IsArrow map_fst_of_moves moves_append_inv)
open LocalisedStellar.BlockFacts (freshIndex)
open LocalisedStellar.FrozenCutRelocation (frozenCut_relocate_sites relocate_cutWires)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w x : SequentVertex} {Γ Γ' Δ : Placement} {f g : RawConstellation signature}
  {ρ : SiteRelocation}

include hMGU in
/-- **The structural form at an entry commutes with relocation**, up to the sites of plain rays: the
residues that it adds are at the sites of the entry. Both forms, moved to one fresh address, present
the frozen cut with a wiring to it (`frozenCut_wiring_structural`), and that cut commutes with
relocation (`frozenCut_relocate_sites`). -/
theorem structAt_relocate (hf : IsArrow ((A, w) :: Γ) f)
    (hρ : Moves ρ ((A, w) :: Γ) ((A, x) :: Γ')) :
    PlainSiteEquivalent (structAt A x (ρ.relocate f)) (ρ.relocate (structAt A w f)) := by
  have hρf := hf.relocate hρ
  -- one fresh address for the two placements
  let n := max (freshIndex ((A, w) :: Γ)) (freshIndex ((A, x) :: Γ'))
  let y : SequentVertex := (n, [])
  have hap : PlacedApart ((A, w) :: (A, y) :: Γ) := placedApart_fresh
    (fun c hc => Nat.lt_of_lt_of_le (indexLt_freshIndex _ c hc) (Nat.le_max_left _ _)) hf.apart
  have hap' : PlacedApart ((A, x) :: (A, y) :: Γ') := placedApart_fresh
    (fun c hc => Nat.lt_of_lt_of_le (indexLt_freshIndex _ c hc) (Nat.le_max_right _ _)) hρf.apart
  have hΓ : Γ.map Prod.fst = Γ'.map Prod.fst := by
    have := map_fst_of_moves hρ
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := (A, w) :: Γ) (Θ' := (A, y) :: Γ) rfl hf.apart hap.tail
  obtain ⟨σ', hσ'⟩ := exists_moves (Θ := (A, x) :: Γ') (Θ' := (A, y) :: Γ') rfl hρf.apart hap'.tail
  obtain ⟨δ, hδ⟩ := exists_moves (Θ := (A, y) :: Γ') (Θ' := (A, x) :: Γ') rfl hap'.tail hρf.apart
  obtain ⟨κ, hκ⟩ := exists_moves (Θ := (A, w) :: Γ) (Θ' := (A, y) :: Γ')
    (by simp only [List.map_cons, hΓ]) hf.apart hap'.tail
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := (A, w) :: (A, y) :: Γ) (Θ' := (A, x) :: (A, y) :: Γ')
    (by simp only [List.map_cons, hΓ]) hap hap'
  cases hτ with
  | cons _ hτw t =>
    cases t with
    | cons _ hτy tΓ =>
      have e₁ := PlainSiteEquivalent.of_equivalent (frozenCut_wiring_structural hMGU hap hf.mem hσ)
      have e₂ := PlainSiteEquivalent.of_equivalent
        (frozenCut_wiring_structural hMGU hap' hρf.mem hσ')
      have e₃ := frozenCut_relocate_sites hMGU (ρ := τ) (L := formulaSites A w) hf.mem.1.2
        (placed_wiring hap).1.2
      rw [SiteRelocation.imageSites_formulaSites A hτw, relocate_cutWires A hτw hτy,
        hf.relocate_congr (.cons A hτw tΓ) hρ] at e₃
      have e := ((e₂.symm.trans e₃).trans (e₁.relocate τ)).relocate δ
      have hloc := located_structAt hf.mem.1.2
      rw [relocate_back hσ' hδ (located_structAt hρf.mem.1.2),
        relocate_eq_of_moves hσ (.cons A hτy tΓ) hκ hloc, relocate_eq_of_moves hκ hδ hρ hloc] at e
      exact e

/-- **The wired cut, by definition**: the raw cut at `x`, with `g`, of the raw cut at `w` of `f`
with the wiring from `w` to `x`. -/
theorem wiredCut_eq (A : Formula) (w x : SequentVertex) (f g : RawConstellation signature) :
    wiredCut hMGU A w x f g = frozenCut hMGU (formulaSites A x)
      (frozenCut hMGU (formulaSites A w) f (wiring A w x)) g := rfl

/-- **(R) The wired cut is the raw cut**, for all members, up to the sites of plain rays: inside a
cut, a wire is a renaming. For `f` over `(A, w), Γ` and `g` over `(A^⊥, x), Δ`, the wired cut
`wiredCut A w x f g` (`wiredCut_eq`) is the raw cut at `x` of `f`, its entry relocated from `w` to
`x`, with `g`. -/
theorem wiredCut_same_frozenCut (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, x) :: Δ) g)
    (hρ : Moves ρ ((A, w) :: Γ) ((A, x) :: Γ)) :
    PlainSiteEquivalent (wiredCut hMGU A w x f g)
      (frozenCut hMGU (formulaSites A x) (ρ.relocate f) g) := by
  have hap₁ : PlacedApart ((A, w) :: (A, x) :: Γ) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (List.sublist_append_left _ _)))
  have hapf : PlacedApart ((A, w) :: Γ) :=
    hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have hapg : PlacedApart ((A.dual, x) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hap
  have hfa : IsArrow ((A, w) :: Γ) f := ⟨hapf, hf⟩
  have hρf := hfa.relocate hρ
  have e₁ := frozenCut_congr hMGU (L := formulaSites A x)
    (frozenCut_wiring_structural hMGU hap₁ hf hρ) ⟨RawConstellation.PresentationEquiv.refl g⟩
  have e₂ := PlainSiteEquivalent.frozenCut hMGU (L := formulaSites A x)
    (structAt_relocate hMGU hfa hρ) (PlainSiteEquivalent.refl g)
  have e₃ := frozenCut_structAt_left hMGU hρf.apart hapg hap.tail.tail hρf.mem hg
  exact ((PlainSiteEquivalent.of_equivalent e₁).trans e₂.symm).trans
    (PlainSiteEquivalent.of_equivalent e₃)

/-- **The raw cut of arrows is an arrow.** -/
theorem frozenCut_isArrow (hap : PlacedApart (Γ ++ Δ)) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) :
    IsArrow (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) f g) :=
  ⟨hap, cut_closure hMGU hf.apart hg.apart hap hf.mem hg.mem⟩

/-- **The raw cut does not depend on its address**, up to the sites of plain rays. -/
theorem frozenCut_address (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hap' : PlacedApart ((A, x) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) {ρ₁ ρ₂ : SiteRelocation}
    (h₁ : Moves ρ₁ ((A, w) :: Γ) ((A, x) :: Γ))
    (h₂ : Moves ρ₂ ((A.dual, w) :: Δ) ((A.dual, x) :: Δ)) :
    PlainSiteEquivalent (frozenCut hMGU (formulaSites A x) (ρ₁.relocate f) (ρ₂.relocate g))
      (frozenCut hMGU (formulaSites A w) f g) := by
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := (A, w) :: (Γ ++ Δ)) (Θ' := (A, x) :: (Γ ++ Δ)) rfl hap hap'
  cases hτ with
  | cons _ hτw t =>
    obtain ⟨tΓ, tΔ⟩ := moves_append_inv t rfl
    have e := frozenCut_relocate_sites hMGU (ρ := τ) (L := formulaSites A w) hf.mem.1.2 hg.mem.1.2
    rwa [SiteRelocation.imageSites_formulaSites A hτw, hf.relocate_congr (.cons A hτw tΓ) h₁,
      hg.relocate_congr (.cons A.dual hτw tΔ) h₂,
      (frozenCut_isArrow hMGU hap.tail hf hg).relocate_self t] at e

/-- **(R), on the other side**: the wired cut is the raw cut at `w` of `f` with `g`, its entry
relocated from `x` to `w`. From (R), as the raw cut does not depend on its address. -/
theorem wiredCut_same_frozenCut_right (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, x) :: Δ) g)
    (hρ : Moves ρ ((A.dual, x) :: Δ) ((A.dual, w) :: Δ)) :
    PlainSiteEquivalent (wiredCut hMGU A w x f g)
      (frozenCut hMGU (formulaSites A w) f (ρ.relocate g)) := by
  have hapw : PlacedApart ((A, w) :: (Γ ++ Δ)) :=
    hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have hapf : PlacedApart ((A, w) :: Γ) :=
    hapw.sublist (.cons_cons _ (List.sublist_append_left _ _))
  have hapf' : PlacedApart ((A, x) :: Γ) :=
    hap.tail.sublist (.cons_cons _ (List.sublist_append_left _ _))
  have hapg : PlacedApart ((A.dual, x) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))) hap
  have hapg' : PlacedApart ((A.dual, w) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons _ (.cons _ (List.sublist_append_right _ _))) hap
  have hga : IsArrow ((A.dual, x) :: Δ) g := ⟨hapg, hg⟩
  obtain ⟨ρ₁, h₁⟩ := exists_moves (Θ := (A, w) :: Γ) (Θ' := (A, x) :: Γ) rfl hapf hapf'
  obtain ⟨ρ₂, h₂⟩ := exists_moves (Θ := (A.dual, w) :: Δ) (Θ' := (A.dual, x) :: Δ) rfl hapg' hapg
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) ((A.dual, x) :: Δ)
      ((A.dual, x) :: Δ) := Moves.of_fixed fun _ _ _ => rfl
  have e₁ := wiredCut_same_frozenCut hMGU hap hf hg h₁
  have e₂ := frozenCut_address hMGU hapw hap.tail ⟨hapf, hf⟩ (hga.relocate hρ) h₁ h₂
  rw [hga.relocate_relocate hρ h₂ hid, hga.relocate_self hid] at e₂
  exact e₁.trans e₂

/-- **The raw cut of members at one address is their wired cut**, the entry of the second moved to
an apart address, up to the sites of plain rays. -/
theorem frozenCut_same_wiredCut (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, w) :: Δ) g)
    (hρ : Moves ρ ((A.dual, w) :: Δ) ((A.dual, x) :: Δ)) :
    PlainSiteEquivalent (frozenCut hMGU (formulaSites A w) f g)
      (wiredCut hMGU A w x f (ρ.relocate g)) := by
  have hapg : PlacedApart ((A.dual, w) :: Δ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons _ (.cons _ (List.sublist_append_right _ _))) hap
  have hga : IsArrow ((A.dual, w) :: Δ) g := ⟨hapg, hg⟩
  have hρg := hga.relocate hρ
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := (A.dual, x) :: Δ) (Θ' := (A.dual, w) :: Δ)
    (by simp only [List.map_cons]) hρg.apart hapg
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) ((A.dual, w) :: Δ)
      ((A.dual, w) :: Δ) := Moves.of_fixed fun _ _ _ => rfl
  have e := wiredCut_same_frozenCut_right hMGU hap hf hρg.mem hσ
  rw [hga.relocate_relocate hρ hσ hid, hga.relocate_self hid] at e
  exact e.symm

end Wired

/-! ## The insertion and the normalisation, for the raw cut -/

section Laws

open ProbeNormalisation (normAt norm normAt_isArrow normAt_level normAt_congr
  normAt_wiredCut_left indexLt_freshIndex IndexLt norm_isArrow norm_congr norm_relocate
  norm_wiredCut placedApart_fresh_two)
open ProbeMultiplicative (IsArrow)
open LocalisedStellar.BlockFacts (freshIndex)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A C : Formula} {w x u : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}
  {ρ : SiteRelocation} {n : Nat}

/-- **(a) The insertion, for the raw cut**: cutting a member `f` at `w` with the canonical identity
from `w` to `x`, and then with a member `g` at `x`, is cutting `f`, its entry relocated to `x`, with
`g`, up to the sites of plain rays. Both `f` and `g` are members. -/
theorem frozenCut_insert_identity (hap : PlacedApart ((A, w) :: (A, x) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, x) :: Δ) g)
    (hρ : Moves ρ ((A, w) :: Γ) ((A, x) :: Γ)) :
    PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A x)
        (frozenCut hMGU (formulaSites A w) f (etaWires A.dual w x)) g)
      (frozenCut hMGU (formulaSites A x) (ρ.relocate f) g) := by
  have e := frozenCut_congr hMGU (L := formulaSites A x)
    (frozenCut_congr hMGU (L := formulaSites A w) ⟨RawConstellation.PresentationEquiv.refl f⟩
      (canonicalIdentity_equivalent_wiring A w x)) ⟨RawConstellation.PresentationEquiv.refl g⟩
  exact (PlainSiteEquivalent.of_equivalent e).trans
    (wiredCut_same_frozenCut hMGU hap hf hg hρ)

/-- **(a) at one address: `N` at the cut entry does nothing inside the raw cut**, up to
presentation. Here nothing moves, and no relocation is compared: `N` at the entry leaves its
residues at the sites of the entry, where the cut leaves them. -/
theorem frozenCut_normAt_left (hn : IndexLt n ((A, w) :: Γ)) (hap : PlacedApart (Γ ++ Δ))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, w) :: Δ) g) :
    (frozenCut hMGU (formulaSites A w) (normAt hMGU n A w f) g).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) f g) := by
  obtain ⟨e₁⟩ := frozenCut_congr hMGU (L := formulaSites A w) (normAt_structural hMGU hn hf)
    ⟨RawConstellation.PresentationEquiv.refl g⟩
  obtain ⟨e₂⟩ := frozenCut_structAt_left hMGU hf.apart hg.apart hap hf.mem hg.mem
  exact ⟨e₁.trans e₂⟩

/-- **And for the other member.** -/
theorem frozenCut_normAt_right (hn : IndexLt n ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, w) :: Δ) g) :
    (frozenCut hMGU (formulaSites A w) f (normAt hMGU n A.dual w g)).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) f g) := by
  obtain ⟨e₁⟩ := frozenCut_congr hMGU (L := formulaSites A w)
    ⟨RawConstellation.PresentationEquiv.refl f⟩ (normAt_structural hMGU hn hg)
  obtain ⟨e₂⟩ := frozenCut_structAt_right hMGU hf.apart hg.apart hap hf.mem hg.mem
  exact ⟨e₁.trans e₂⟩

/-- **A fresh address for the second member of a raw cut**, and a relocation to it. -/
theorem exists_fresh_moves (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    (hg : PlacedApart ((A.dual, w) :: Δ)) :
    PlacedApart ((A, w) :: (A, (freshIndex ((A, w) :: (Γ ++ Δ)), [])) :: (Γ ++ Δ)) ∧
      ∃ ρ : SiteRelocation, Moves ρ ((A.dual, w) :: Δ)
        ((A.dual, (freshIndex ((A, w) :: (Γ ++ Δ)), [])) :: Δ) := by
  have h₂ := placedApart_fresh_two A A (indexLt_freshIndex ((A, w) :: (Γ ++ Δ))) hap
  have h₁ : PlacedApart ((A, w) :: (A, (freshIndex ((A, w) :: (Γ ++ Δ)), [])) :: (Γ ++ Δ)) :=
    placedApart_perm (List.Perm.swap _ _ _)
      (h₂.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _))))
  refine ⟨h₁, exists_moves (by simp only [List.map_cons]) hg ?_⟩
  refine placedApart_of_snd_sublist ?_ h₁
  simp only [List.map_cons, List.map_append]
  exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))

/-- **(b) `N` respects the raw cut**, up to the sites of plain rays, for all members. From the same
for the wired cut (`norm_wiredCut`) and (R). -/
theorem norm_frozenCut (hap : PlacedApart ((A, w) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) :
    PlainSiteEquivalent (norm hMGU (Γ ++ Δ) (frozenCut hMGU (formulaSites A w) f g))
      (frozenCut hMGU (formulaSites A w) (norm hMGU ((A, w) :: Γ) f)
        (norm hMGU ((A.dual, w) :: Δ) g)) := by
  obtain ⟨hap₂, ρ, hρ⟩ := exists_fresh_moves hap hg.apart
  have e₁ := norm_congr hMGU (Θ := Γ ++ Δ) (frozenCut_same_wiredCut hMGU hap₂ hf.mem hg.mem hρ)
  have e₂ := norm_wiredCut hMGU hap₂ hf (hg.relocate hρ)
  have e₃ := comp_congr hMGU (B := A) (b := w) (b' := (freshIndex ((A, w) :: (Γ ++ Δ)), []))
    (PlainSiteEquivalent.refl (norm hMGU ((A, w) :: Γ) f)) (norm_relocate hMGU hg hρ)
  have e₄ := frozenCut_same_wiredCut hMGU hap₂ (norm_isArrow hMGU hf).mem
    (norm_isArrow hMGU hg).mem hρ
  exact e₁.trans (e₂.trans (e₃.trans e₄.symm))

/-- **`N` at an entry of the first member that is not cut goes inside the raw cut**, up to the sites
of plain rays. -/
theorem normAt_frozenCut_left (hap : PlacedApart ((A, w) :: (C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (C, u) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: (C, u) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n C u (frozenCut hMGU (formulaSites A w) f g))
      (frozenCut hMGU (formulaSites A w) (normAt hMGU n C u f) g) := by
  obtain ⟨hap₂, ρ, hρ⟩ := exists_fresh_moves (Γ := (C, u) :: Γ) hap hg.apart
  -- a level above the fresh address
  let m := freshIndex ((A, w) :: ((C, u) :: Γ ++ Δ))
  let k := max n (m + 1)
  have hk : IndexLt k ((A, w) :: (A, (m, [])) :: (C, u) :: (Γ ++ Δ)) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | rfl | h | h
    · exact Nat.lt_of_lt_of_le (hn _ (by simp)) (Nat.le_max_left _ _)
    · show m < k
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (hn _ (by simp)) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn c (by simp [h])) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn c (by simp [h])) (Nat.le_max_left _ _)
  have hcut : IsArrow ((C, u) :: (Γ ++ Δ)) (frozenCut hMGU (formulaSites A w) f g) :=
    frozenCut_isArrow hMGU (Γ := (C, u) :: Γ) hap.tail hf hg
  have hf' : IsArrow ((C, u) :: (A, w) :: Γ) f := hf.perm (List.Perm.swap _ _ _)
  have hnc : ∀ {j : Nat}, IndexLt j ((A, w) :: (C, u) :: (Γ ++ Δ)) →
      IndexLt j ((C, u) :: (Γ ++ Δ)) := fun h => h.mono fun c hc => List.mem_cons_of_mem _ hc
  have hnf : ∀ {j : Nat}, IndexLt j ((A, w) :: (C, u) :: (Γ ++ Δ)) →
      IndexLt j ((C, u) :: (A, w) :: Γ) := fun h => h.mono fun c hc => by
    simp only [List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
  have hk' : IndexLt k ((A, w) :: (C, u) :: (Γ ++ Δ)) := hk.mono fun c hc => by
    simp only [List.mem_cons] at hc ⊢
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr h)
  have e₁ := normAt_level hMGU (hnc hk') (hnc hn) hcut
  have e₂ := normAt_congr hMGU (n := k) (C := C) (w := u)
    (frozenCut_same_wiredCut hMGU (Γ := (C, u) :: Γ) hap₂ hf.mem hg.mem hρ)
  have e₃ := normAt_wiredCut_left hMGU hap₂ hk hf (hg.relocate hρ)
  have hNf : IsArrow ((A, w) :: (C, u) :: Γ) (normAt hMGU k C u f) :=
    (normAt_isArrow hMGU (hnf hk') hf').perm (List.Perm.swap _ _ _)
  have e₄ := frozenCut_same_wiredCut hMGU (Γ := (C, u) :: Γ) hap₂ hNf.mem hg.mem hρ
  have e₅ := PlainSiteEquivalent.frozenCut hMGU (L := formulaSites A w)
    (normAt_level hMGU (hnf hn) (hnf hk') hf') (PlainSiteEquivalent.refl g)
  exact e₁.trans (e₂.trans (e₃.trans (e₄.symm.trans e₅)))

/-- **And at an entry of the second member.** By the symmetry of the raw cut. -/
theorem normAt_frozenCut_right (hap : PlacedApart ((A, w) :: (C, u) :: (Γ ++ Δ)))
    (hn : IndexLt n ((A, w) :: (C, u) :: (Γ ++ Δ))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, w) :: (C, u) :: Δ) g) :
    PlainSiteEquivalent (normAt hMGU n C u (frozenCut hMGU (formulaSites A w) f g))
      (frozenCut hMGU (formulaSites A w) f (normAt hMGU n C u g)) := by
  have hf' : IsArrow ((A.dual.dual, w) :: Γ) f := by
    rw [Formula.dual_dual]
    exact hf
  have hap' : PlacedApart ((A.dual, w) :: (C, u) :: (Δ ++ Γ)) :=
    placedApart_of_snd_sublist (by
      simp only [List.map_cons]
      exact List.Sublist.refl _)
      (placedApart_perm ((List.perm_append_comm.cons (C, u)).cons (A, w)) hap)
  have hn' : IndexLt n ((A.dual, w) :: (C, u) :: (Δ ++ Γ)) := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | h | h
    · exact hn (A, w) (by simp)
    · exact hn _ (by simp)
    · exact hn c (by simp [h])
    · exact hn c (by simp [h])
  have e₁ := normAt_congr hMGU (n := n) (C := C) (w := u)
    (PlainSiteEquivalent.of_equivalent (frozenCut_swap hMGU A w f g))
  have e₂ := normAt_frozenCut_left hMGU hap' hn' hg hf'
  have e₃ := PlainSiteEquivalent.of_equivalent (frozenCut_swap hMGU A w f (normAt hMGU n C u g))
  exact e₁.trans (e₂.trans e₃.symm)

end Laws

end TranscendentalSyntax.MLL.ProbeRawCut
