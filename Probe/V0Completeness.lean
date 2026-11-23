import Probe.V0SequentSoundness
import Probe.V0Associativity

/-!
# Probe (experiment only, #58 C3): typed proof-like completeness for (V0)

A scoping study of completeness for linking vehicles in (V0) (`research/c3/notes/v0-specification.md`,
open gate 4), answering P1–P3 of `research/c3/notes/c3-v0-completeness.md`. The vehicle of a linking
`L` of `⊢ Γ` is its polarised vehicle `oneLinkingVehicle L`, `[+s_u(X), −s_v(X)]` for each pair
`(u, v)`; the sequent interpretation is `osequent`.

**A. The adapted switching test is a (V0) test** (`vtest_mem`, `vtestT_mem`, `vseq_mem`,
`vseqT_mem`). #307's located switching test, flipped at the negative leaves and with one variable
per ray, built as `fuse` and `⊎` of one-ray stars (`vtestP`). It is a generic witness of the dual
formula's interaction interface (`wit_vtest`: Probe-prev `WitF`, fusions at `⅋` of `C^⊥`, unions at
`⊗`), so a member of `⟦C^⊥⟧ = oitests C` (Probe-prev `iface_allF`, `ointerp_dual`). With payloads
`i·Y` at the leaves of index `i` it is a typed witness, and a test too. No junk member can break
these tests: they are members of the dual, and every test–member union is a spanning tree.
- **One variable per star is not a test** (`shared_not_test`): `[−u₀(X), −u₁(X)]` fails
  `[+u₀(0·Y)] ⊎ [+u₁(1·Y)]`, through Probe-prev `mistyped_no_class` after a flip.

**B. Polarity is not recovered** (`osequent_Cnn`). For `⊢ X₀^⊥ ⊗ X₀^⊥`, the vehicle
`[+u(X), −v(X)]` of its only linking is a member, though the linking joins no dual atoms
(`Lnn_not_joinsDual`) and its structure is not `CorrectMLL` (`Lnn_not_correctMLL`). Its ray `+u(X)`
is free: no test of the tensor carries a negative ray at the negative leaf `u` (Probe-prev
`nf_all`), and the rest is the member `[−v(X)]` (`oneClass_addFree`).

**C–D. Typing under polarity** (`joinsDual_of_osequent`). For a linking whose pairs join a positive
leaf, first, to a negative one (`Polarised`), membership forces matching indices: Probe-prev
`bridge`, over the generic test, solves the typed test's union with one substitution per star, and
the vehicle's star `[+u(X), −v(X)]` equates `i·_` with `j·_` (`vtestT_ray`).

**E–G. Switching correctness under polarity** (`strictOneP_of_osequent`, `correctMLL_of_osequent`).
The adapted test and the library's polarised switching test have one star partition
(`blocks_tests`, from `blocks_vtest` and `blocks_locatedTest`, the switching partition `swP`).
Against the adapted test the union is a tree (Probe-prev `gen_tree`); the tree goes up to the
partitions and down to the library's test (Probe-prev `TwoSided`), whose payloads are all `X`. So the
vehicle is in #356's `StrictOneP`, and #356's `correctMLL_iff_strictOneP_of_linking` gives
`CorrectMLL`.

**P3** (`completeness`, `osequent_iff`, `polarised_of_mixed`, `completeness_mixed`). With the
library's MLL sequentialisation, a polarised (or mixed: one positive and one negative leaf per pair,
either order) linking vehicle in `⟦⊢ Γ⟧ᵒ` presents the polarised vehicle of a MIX-free derivation of
`⊢ Γ` with that linking. For mixed pairs the orientation is recovered: a pair with its negative leaf
first gives a star with no partner against the adapted test.

**H. Balanced sequents** (`no_neg_at_pos`, `polarised_of_balanced`, `completeness_balanced`). A
member carries no negative ray at a positive leaf (the sequent form of Probe-prev `nf_all`, through
Probe-prev `no_wrong_ray` with one-off sequent tests, `seq_oneoff`). On a sequent with as many
positive as negative leaves (`Balanced`; every sequent with a typed linking is,
`balanced_of_joinsDual`) a count then recovers the polarity: P3 holds there with no hypothesis on
the linking beyond `IsLinking`. Calibration: `Γp_rejected`.

Scope: the reconstructed `OU`; counting classes; the library's ray-injective execution; stable
sites; not ES2022 as printed (not Thm 6.11 or 6.14, not Def 6.9's proof-likeness). (V0) is
experimental; (c), with syntactic typing under `JoinsDual`, stays the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Completeness

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident ProbeV0Contraction ProbeV0Partitions
  ProbeV0Coverage ProbeV0SoundnessScope ProbeV0SequentSoundness LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples
open ProofLikeStructure (JoinsDual)

section Tests

/-- The star of the adapted test holding the root of the switched tree. -/
def vroot (ϕ : Switching) : Formula → SequentVertex → Nat
  | .atom _, _ => 0
  | .negAtom _, _ => 0
  | .tensor a _, w => 2 * vroot ϕ a (child w .left)
  | .par a b, w =>
      if ϕ w then 2 * vroot ϕ b (child w .right) + 1 else 2 * vroot ϕ a (child w .left)

/-- The adapted switching test, payload `pay i` at a leaf of index `i`. -/
def vtestP (pay : Nat → Term signature) (ϕ : Switching) :
    Formula → SequentVertex → RawConstellation signature
  | .atom i, w => one false (.address w) (pay i)
  | .negAtom i, w => one true (.address w) (pay i)
  | .tensor a b, w => fuse (vtestP pay ϕ a (child w .left)) (vroot ϕ a (child w .left))
      (vtestP pay ϕ b (child w .right)) (vroot ϕ b (child w .right))
  | .par a b, w => (vtestP pay ϕ a (child w .left)).disjointUnion (vtestP pay ϕ b (child w .right))

abbrev vtest (ϕ : Switching) := vtestP (fun _ => X) ϕ
abbrev vtestT (ϕ : Switching) := vtestP (fun i => dot (idxTerm i) X) ϕ

theorem vroot_occ (pay : Nat → Term signature) (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex), ((vtestP pay ϕ C w) (vroot ϕ C w)).isSome
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      have ha := vroot_occ pay ϕ a (child w .left)
      have hb := vroot_occ pay ϕ b (child w .right)
      obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨s₂, h₂⟩ := Option.isSome_iff_exists.mp hb
      show (fuse _ _ _ _ (2 * vroot ϕ a (child w .left))).isSome
      unfold fuse
      simp only [↓reduceIte, h₁, h₂, fuseOpt, Option.isSome_some]
  | .par a b, w => by
      show ((vtestP pay ϕ a (child w .left)).disjointUnion (vtestP pay ϕ b (child w .right))
        (vroot ϕ (.par a b) w)).isSome
      unfold vroot
      split
      · rw [occ_odd]; exact vroot_occ pay ϕ b _
      · rw [occ_even]; exact vroot_occ pay ϕ a _

/-- **The adapted test is a witness of the dual**: typed payloads over the generic twin. -/
theorem wit_vtest (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex), WitF C.dual w (vtestT ϕ C w) (vtest ϕ C w)
  | .atom i, _ => ⟨rfl, _, plainTerm_idxX i,
      negS_testO (plainTerm_idxX i) ⟨Term.var, Term.var, rfl⟩, rfl⟩
  | .negAtom i, _ => ⟨rfl, _, plainTerm_idxX i, gens_memO _ (.inr rfl), rfl⟩
  | .tensor a b, _ => ⟨_, _, _, _, _, _, wit_vtest ϕ a _, wit_vtest ϕ b _,
      vroot_occ _ ϕ a _, vroot_occ _ ϕ b _, rfl, rfl⟩
  | .par a b, _ => ⟨_, _, _, _, wit_vtest ϕ a _, wit_vtest ϕ b _, rfl, rfl⟩

theorem vtest_mem (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    oitests C w (vtest ϕ C w) := by
  have h := ((iface_allF C.dual w (polOK_dual C w)).gen (wit_vtest ϕ C w)).1
  rwa [ointerp_dual] at h

theorem vtestT_mem (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    oitests C w (vtestT ϕ C w) := by
  have h := ((iface_allF C.dual w (polOK_dual C w)).mem (wit_vtest ϕ C w)).1
  rwa [ointerp_dual] at h

end Tests


section Free

/-- **Presentation invariance of an orthogonal.** -/
theorem oneg_of_equiv {L : StableSite → Prop} {A : PreBehaviour signature}
    {Φ Φ' : RawConstellation signature} (h : oneg L A Φ) (e : Φ.PresentationEquiv Φ') :
    oneg L A Φ' :=
  ⟨h.1.of_equiv (fun _ h => h) e, fun T hT =>
    (h.2 T hT).of_equiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion e) fun _ h => h⟩

/-- **A free extra ray keeps one class**, given the tree: if `W ⊎ T` is one class in `𝒰ᵒ_S`, acyclic,
with every star reaching every star, and the ray `x` appended to a star of `W` is objective at `S`
and dual to no ray of the result, then the result is one class in `𝒰ᵒ_S`. -/
theorem oneClass_addFree {S : StableSite → Prop} {W T : RawConstellation signature} {k : Nat}
    {x : Term signature} (hO : OOneAt S W T) (hac : DependencyAcyclic (Gl W T) selectStable)
    (hreach : ∀ o o' : (Gl W T).Occurrence, (Gl W T).LinkReach selectStable o.val o'.val)
    (hf : FreeNew W T k x) (hx : ObjAt S x) : OOneAt S (addRay W k x) T := by
  obtain ⟨N, hN⟩ := hO.1.1.1
  have hone : (Gl W T).AtMostOnePartner selectStable := hO.1.1.2.1
  obtain ⟨κ, hκ⟩ := class_solution hN hone hac hO.2 hreach
  have hN' : (Gl (addRay W k x) T).SupportBelow N := fun n hn => hN n ((glAdd_occ n).mp hn)
  have hone' : (Gl (addRay W k x) T).AtMostOnePartner selectStable := hf.atMostOnePartner hone
  obtain ⟨⟨o, ho⟩⟩ := hO.2.nonempty
  obtain ⟨hsc, hfin⟩ := tree_singleClass hN' hone' (hf.solved hκ) (hf.acyclic hac)
    ((glAdd_occ o).mpr ho) (fun o' => reach_mono (fun i j h => linked_up h)
      (hreach ⟨o, ho⟩ ⟨o'.val, (glAdd_occ o'.val).mp o'.property⟩))
  refine ⟨⟨⟨⟨N, hN'⟩, hone', hfin⟩, fun n p y hy => ?_⟩, hsc⟩
  rcases glAdd_ref hy with hy | ⟨-, -, -, rfl⟩
  · exact hO.1.2 n p y hy
  · exact hx

/-- **Adaptation 2 is needed**: the switching test of `X₀ ⊗ X₁` with one variable shared by its
star, `[−u₀(X), −u₁(X)]`, is not a test in (V0). Against the member `[+u₀(0·Y)] ⊎ [+u₁(1·Y)]` (two
generators) it forces `0·Y₁ = X = 1·Y₂`; flipped at `u₀`, the union is the mistyped axiom's
(Probe-prev `mistyped_no_class`), with no class. -/
theorem shared_not_test : ¬ oitests (.tensor (.atom 0) (.atom 1)) r₀ (tensorTest X X) := by
  intro hT
  have hU : OU (formulaSites (.tensor (.atom 0) (.atom 1)) r₀)
      ((posS (.address lu₀) (dot (idxTerm 0) X)).disjointUnion
        (posS (.address lu₁) (dot (idxTerm 1) X))) :=
    OU_disjointUnion (gens_OU _ (.inr rfl)) (gens_OU _ (.inr rfl)) fun ℓ h₁ h₂ =>
      lu_ne (h₁.symm.trans h₂)
  have hM : ointerp (.tensor (.atom 0) (.atom 1)) r₀
      ((posS (.address lu₀) (dot (idxTerm 0) X)).disjointUnion
        (posS (.address lu₁) (dot (idxTerm 1) X))) :=
    mem_biorthO hU ⟨_, _, gens_memO _ (.inr rfl), gens_memO _ (.inr rfl), rfl⟩
  have h1 := singleClass_flipAt_iff (M := (· = StableSite.address lu₀)).mpr (hT.2 _ hM).2
  have hflip : ∀ (b : Bool) (ℓ : StableSite) (t : Term signature),
      flipRay (· = StableSite.address lu₀) (ray b ℓ t) =
        ray (if ℓ = .address lu₀ then !b else b) ℓ t := fun b ℓ t => by
    show colouredBy _ _ (flipPolarity _ _ b) t = _
    by_cases hℓ : ℓ = .address lu₀
    · rw [flipPolarity_of_mem (M := fun x => x = StableSite.address lu₀) hℓ]
      simp only [hℓ, ↓reduceIte]
      rfl
    · rw [flipPolarity_of_not_mem (M := fun x => x = StableSite.address lu₀) hℓ]
      simp only [hℓ, ↓reduceIte]
      rfl
  have e : flipAt (· = StableSite.address lu₀)
      (((posS (.address lu₀) (dot (idxTerm 0) X)).disjointUnion
        (posS (.address lu₁) (dot (idxTerm 1) X))).disjointUnion (tensorTest X X)) =
      ((negS (.address lu₀) (dot (idxTerm 0) X)).disjointUnion
        (posS (.address lu₁) (dot (idxTerm 1) X))).disjointUnion (wire lu₀ lu₁) := by
    simp only [flipAt_disjointUnion]
    congr 1
    · congr 1
      · show RawConstellation.mapRays _ (RawConstellation.ofList _) = _
        rw [RawConstellation.mapRays_ofList]
        simp only [List.map_cons, List.map_nil, RawStar.mapRays, unaryStar, hflip, ↓reduceIte,
          Bool.not_true, negS]
      · show RawConstellation.mapRays _ (RawConstellation.ofList _) = _
        rw [RawConstellation.mapRays_ofList]
        have hne : StableSite.address lu₁ ≠ .address lu₀ := fun h => lu_ne h.symm
        simp only [List.map_cons, List.map_nil, RawStar.mapRays, unaryStar, hflip, hne,
          ↓reduceIte, posS]
    · show RawConstellation.mapRays _ (RawConstellation.ofList _) = _
      rw [RawConstellation.mapRays_ofList, listStar_two]
      simp only [List.map_cons, List.map_nil, wire, oneLinkingVehicle, oneLinkStar]
      congr 2
      unfold RawStar.mapRays binaryStar
      congr 1
      funext k
      have hne : StableSite.address lu₁ ≠ .address lu₀ := fun h => lu_ne h.symm
      dsimp only
      by_cases hk : (k : Nat) = 0
      · simp only [hk, ↓reduceIte, hflip, Bool.not_false]; rfl
      · simp only [hk, ↓reduceIte, hflip, hne]; rfl
  rw [e] at h1
  obtain ⟨D, -⟩ := h1.of_presentationEquiv
    ((RawConstellation.disjointUnion_assoc _ _ _).trans
      ((RawConstellation.PresentationEquiv.refl _).disjointUnion
        (RawConstellation.disjointUnion_comm _ _)))
  exact mistyped_no_class (by decide) (by decide : (0 : Nat) ≠ 1) D

end Free

/-! ## B. Polarity is not recovered: `⊢ X₀^⊥ ⊗ X₀^⊥` -/

section Counterexample

/-- `X₀^⊥ ⊗ X₀^⊥`: two negative leaves under a tensor. -/
abbrev Cnn : Formula := .tensor (.negAtom 0) (.negAtom 0)
abbrev nu : SequentVertex := (0, [.left])
abbrev nv : SequentVertex := (0, [.right])
/-- Its only linking, the pair `(u, v)`. -/
abbrev Lnn : Links := [(nu, nv)]

theorem Lnn_linking : IsLinking [Cnn] Lnn := by unfold IsLinking; decide

theorem Lnn_not_joinsDual : ¬ JoinsDual [Cnn] Lnn := by
  intro h
  obtain ⟨C, ⟨B, hB, hC⟩, -, ⟨B', hB', hC'⟩⟩ := h (nu, nv) (List.mem_singleton.mpr rfl)
  cases hB; cases hB'; cases hC; cases hC'

theorem Lnn_not_correctMLL : (structureOf [Cnn] Lnn).CorrectMLL = false := by decide


/-- The comparison member `[−v(X)]`: `∅ ⊎ [−v(X)]` is in the pre-tensor of `⟦X₀^⊥⟧_u` and
`⟦X₀^⊥⟧_v`, so in its closure, up to presentation. -/
theorem base_mem : ointerp Cnn (0, []) (one false (.address nv) X) := by
  have hU : OU (formulaSites Cnn (0, []))
      ((emptyConstellation signature).disjointUnion (one false (.address nv) X)) :=
    OU_disjointUnion (empty_OU _) (one_OU plainTerm_X) fun ℓ h₁ h₂ => by
      have e : StableSite.address nu = .address nv := h₁.symm.trans h₂
      exact absurd (StableSite.address.inj e) (by decide)
  have h : oitensor (formulaSites (.negAtom 0) (child (0, []) .left))
      (formulaSites (.negAtom 0) (child (0, []) .right)) (ointerp (.negAtom 0) (child (0, []) .left))
      (ointerp (.negAtom 0) (child (0, []) .right))
      ((emptyConstellation signature).disjointUnion (one false (.address nv) X)) :=
    mem_biorthO hU ⟨_, _, (negAtom_empty_member 0 _).1,
      negS_testO (ℓ := .address nv) (i := 0) plainTerm_X (unif_X _), rfl⟩
  exact oneg_of_equiv h (RawConstellation.disjointUnion_empty_left _)

/-- `+u(X)` appended to `[−v(X)]` is the vehicle `[+u(X), −v(X)]`, its rays swapped. -/
theorem addRay_base :
    addRay (one false (.address nv) X) 0 (ray true (.address nu) X) =
      RawConstellation.ofList [binaryStar (ray false (.address nv) X) (ray true (.address nu) X)] := by
  funext j
  unfold addRay
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    show (some (unaryStar (ray false (.address nv) X))).map _ = some _
    simp only [Option.map_some, unaryStar, binaryStar, Option.some.injEq]
    congr 1
    funext i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi, show ¬ i.val < 1 by omega]
  · simp only [hj, ↓reduceIte]
    show ([unaryStar _] : List (RawStar signature))[j]? = ([binaryStar _ _] : List (RawStar signature))[j]?
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

noncomputable def base_equiv :
    (addRay (one false (.address nv) X) 0 (ray true (.address nu) X)).PresentationEquiv
      (oneLinkingVehicle Lnn) := by
  rw [addRay_base]
  exact ofList_moveToEnd [] [] (binaryStar_swap _ _)

/-- **The vehicle passes every test of `X₀^⊥ ⊗ X₀^⊥`**: its ray `+u(X)` is free, since no test of
the tensor carries a negative ray at the negative leaf `u` (Probe-prev `nf_all`), and the rest is
the member `[−v(X)]`. -/
theorem vehicle_passes {T : RawConstellation signature} (hT : oitests Cnn (0, []) T) :
    OOneAt (formulaSites Cnn (0, [])) (oneLinkingVehicle Lnn) T := by
  have hM := base_mem
  obtain ⟨hac, hreach⟩ := tree_glue Cnn (0, []) hT hM
  have hnf : NFAt (oitests Cnn (0, [])) (.address nu) :=
    ((nf_all Cnn).1 (0, [])).2 _ (.inl rfl) (by decide)
  have hf : FreeNew (one false (.address nv) X) T 0 (ray true (.address nu) X) := by
    intro b y hy hd
    have hloc : OLocated (formulaSites Cnn (0, [])) T := hT.1.2
    rcases glAdd_ref hy with hy | ⟨-, -, -, rfl⟩
    · rcases gl_ref (V := one false (.address nv) X) (T := T) hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨-, -, rfl⟩ := unary_rayRef hy
        obtain ⟨-, e, -⟩ := (dual_ray_iff plainTerm_X plainTerm_X).mp hd
        exact absurd (StableSite.address.inj e) (by decide)
      · obtain ⟨c, ℓ, t, s, -, -, -, -, e1, rfl, -⟩ :=
          dual_obj (L := formulaSites Cnn (0, [])) (.inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩)
            (hloc _ _ _ hy) hd
        obtain ⟨rfl, rfl, -⟩ := ray_inj e1
        exact hnf T hT _ _ _ hy
    · exact not_dual_self _ _ hd
  have h := oneClass_addFree (hT.2 _ hM) hac hreach hf
    (.inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩)
  exact h.of_equiv (base_equiv.disjointUnion (.refl T)) fun _ h => h

/-- **The counterexample.** The polarised vehicle `[+u(X), −v(X)]` of the only linking of
`⊢ X₀^⊥ ⊗ X₀^⊥` lies in `⟦⊢ X₀^⊥ ⊗ X₀^⊥⟧ᵒ`, though the linking does not join dual atoms and its
structure is not `CorrectMLL`. -/
theorem osequent_Cnn : osequent [Cnn] (oneLinkingVehicle Lnn) := by
  have hsites : ∀ ℓ, formulaSites Cnn (0, []) ℓ → placedSites (rootPlacement [Cnn] 0) ℓ :=
    fun ℓ h => ⟨(Cnn, (0, [])), List.mem_singleton.mpr rfl, h⟩
  refine ⟨?_, ?_⟩
  · have h := (vehicle_passes (vtest_mem (fun _ => false) Cnn (0, []))).1
    have hV : OU (formulaSites Cnn (0, [])) (oneLinkingVehicle Lnn) := by
      refine ⟨(noLinks_facts (oneVehicle_support Lnn) fun a b x y hx hy hd => ?_).1,
        fun k p x hx => h.2 (2 * k) p x ((gl_refV k p).trans hx)⟩
      obtain ⟨hk, H⟩ := oneVehicle_ray hx
      obtain ⟨hk', H'⟩ := oneVehicle_ray hy
      have h0 : a.1 = 0 := by simpa using hk
      have h0' : b.1 = 0 := by simpa using hk'
      simp only [h0, h0', List.getElem_cons_zero] at H H'
      rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases H' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        obtain ⟨e1, e2, -⟩ := (dual_ray_iff plainTerm_X plainTerm_X).mp hd
      · exact absurd e1 (by decide)
      · exact absurd (StableSite.address.inj e2) (by decide)
      · exact absurd (StableSite.address.inj e2) (by decide)
      · exact absurd e1 (by decide)
    exact hV.of_equiv hsites (.refl _)
  · rintro _ ⟨T₁, _, hT₁, rfl, rfl⟩
    exact (vehicle_passes hT₁).of_equiv
      ((RawConstellation.disjointUnion_comm _ _).trans
        ((RawConstellation.disjointUnion_empty_right T₁).symm.disjointUnion (.refl _))) hsites

end Counterexample


/-! ## C. The tests of a sequent, and the vehicle as a test side -/

section Sequent

/-- **The adapted switching test of a placement**: one adapted test per formula, then `∅`. -/
def vseqP (pay : Nat → Term signature) (ϕ : Switching) : Placement → RawConstellation signature
  | [] => emptyConstellation signature
  | (C, w) :: Θ => (vtestP pay ϕ C w).disjointUnion (vseqP pay ϕ Θ)

abbrev vseq (ϕ : Switching) := vseqP (fun _ => X) ϕ
abbrev vseqT (ϕ : Switching) := vseqP (fun i => dot (idxTerm i) X) ϕ

/-- **The adapted switching test of a sequent is a test of it**, generic payloads. -/
theorem vseq_mem (ϕ : Switching) : ∀ Θ : Placement, oplacedTests Θ (vseq ϕ Θ)
  | [] => rfl
  | (C, w) :: Θ => ⟨_, _, vtest_mem ϕ C w, vseq_mem ϕ Θ, rfl⟩

/-- **And with typed payloads.** -/
theorem vseqT_mem (ϕ : Switching) : ∀ Θ : Placement, oplacedTests Θ (vseqT ϕ Θ)
  | [] => rfl
  | (C, w) :: Θ => ⟨_, _, vtestT_mem ϕ C w, vseqT_mem ϕ Θ, rfl⟩

theorem vside_congr {V : RawConstellation signature} {S : StableSite → Prop}
    {σ σ' : StableSite → Bool} (h : VSide V S σ) (hσ : ∀ ℓ, S ℓ → σ ℓ = σ' ℓ) : VSide V S σ' := by
  refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} h1 h2 => ?_⟩
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := h.isRay hx
    exact ⟨ℓ, w, hℓ, hw, by rw [hσ ℓ hℓ]⟩
  · obtain ⟨ℓ₁, w₁, hℓ₁, -, e⟩ := h.isRay h1
    obtain ⟨-, rfl, -⟩ := ray_inj e
    rw [← hσ ℓ hℓ₁] at h1 h2
    exact h.uniq h1 h2

theorem genSide_congr {G : RawConstellation signature} {S : StableSite → Prop}
    {σ σ' : StableSite → Bool} (h : GenSide G S σ) (hσ : ∀ ℓ, S ℓ → σ ℓ = σ' ℓ) :
    GenSide G S σ' := by
  refine ⟨vside_congr h.vside hσ, fun {k p x} hx => ?_, fun {k p p' v ℓ ℓ'} h1 h2 => ?_,
    fun ℓ hℓ => ?_⟩
  · obtain ⟨ℓ, v, rfl⟩ := h.var hx
    exact ⟨ℓ, v, by rw [hσ ℓ (vray_plain h.vside hx).2.1]⟩
  · obtain ⟨-, hℓ, -⟩ := vray_plain (vside_congr h.vside hσ) h1
    obtain ⟨-, hℓ', -⟩ := vray_plain (vside_congr h.vside hσ) h2
    rw [← hσ ℓ hℓ] at h1
    rw [← hσ ℓ' hℓ'] at h2
    exact h.lin h1 h2
  · obtain ⟨k, p, v, hv⟩ := h.cover ℓ hℓ
    exact ⟨k, p, v, by rw [← hσ ℓ hℓ]; exact hv⟩

/-- **The sides of a placement's adapted tests**: the generic test is a generic side, the typed
one a vehicle side and its twin, with the test signs of the placement. -/
theorem vseq_sides (ϕ : Switching) : ∀ Θ : Placement, PlacedApart Θ →
    GenSide (vseq ϕ Θ) (placedSites Θ) (fun ℓ => !psg Θ ℓ) ∧
      VSide (vseqT ϕ Θ) (placedSites Θ) (fun ℓ => !psg Θ ℓ) ∧ Twin (vseqT ϕ Θ) (vseq ϕ Θ)
  | [], _ => by
      have noS : ∀ ℓ, ¬ placedSites [] ℓ := fun ℓ ⟨c, hc, _⟩ => by cases hc
      have vE : ∀ σ : StableSite → Bool, VSide (emptyConstellation signature) (placedSites []) σ :=
        fun σ => ⟨fun h => absurd (empty_ref.symm.trans h) (by simp),
          fun h => absurd (empty_ref.symm.trans h) (by simp)⟩
      exact ⟨⟨vE _, fun h => absurd (empty_ref.symm.trans h) (by simp),
        fun h => absurd (empty_ref.symm.trans h) (by simp), fun ℓ hℓ => (noS ℓ hℓ).elim⟩,
        vE _, Twin.refl⟩
  | (C, w) :: Θ, h => by
      obtain ⟨g', v', t'⟩ := vseq_sides ϕ Θ h.tail
      have I := iface_allF C.dual w (polOK_dual C w)
      obtain ⟨-, gC⟩ := I.gen (wit_vtest ϕ C w)
      obtain ⟨-, vC, tC⟩ := I.mem (wit_vtest ϕ C w)
      rw [formulaSites_dual] at gC vC
      have apart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C w ℓ → (!sg C w ℓ) = !psg ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [psg_at h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!psg Θ ℓ) = !psg ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [psg_tail h hℓ]
      rw [placedSites_cons]
      exact ⟨(genSide_congr gC s₁).union (genSide_congr g' s') apart,
        vside_union (vside_congr vC s₁) (vside_congr v' s') apart, tC.union t'⟩

/-- **A site of a linking vehicle has one ray**: two rays at one site are one ray. -/
theorem vehicle_site_unique {L : Links} (hnd : (L.flatMap fun e => [e.1, e.2]).Nodup)
    {k p k' p' : Nat} {b b' : Bool} {ℓ : StableSite} {w w' : Term signature}
    (hx : (oneLinkingVehicle L).rayRef k p = some (ray b ℓ w))
    (hx' : (oneLinkingVehicle L).rayRef k' p' = some (ray b' ℓ w')) : (k, p) = (k', p') := by
  obtain ⟨hk, H⟩ := oneVehicle_ray hx
  obtain ⟨hk', H'⟩ := oneVehicle_ray hx'
  have e₁ : (p = 0 ∧ ℓ = .address L[k].1) ∨ (p = 1 ∧ ℓ = .address L[k].2) :=
    H.imp (fun ⟨a, b⟩ => ⟨a, (ray_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (ray_inj b).2.1⟩)
  have e₂ : (p' = 0 ∧ ℓ = .address L[k'].1) ∨ (p' = 1 ∧ ℓ = .address L[k'].2) :=
    H'.imp (fun ⟨a, b⟩ => ⟨a, (ray_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (ray_inj b).2.1⟩)
  have key : ∀ {a a' : SequentVertex}, ℓ = .address a → ℓ = .address a' → a = a' :=
    fun h h' => StableSite.address.inj (h.symm.trans h')
  obtain rfl : k = k' := by
    rcases e₁ with ⟨-, h₁⟩ | ⟨-, h₁⟩ <;> rcases e₂ with ⟨-, h₂⟩ | ⟨-, h₂⟩
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inl rfl) (.inl (key h₁ h₂))
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inl rfl) (.inr (key h₁ h₂))
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inr rfl) (.inl (key h₁ h₂))
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inr rfl) (.inr (key h₁ h₂))
  have hne := ProofLikeStructure.ne_of_nodup_ends _ hnd (List.getElem_mem hk)
  rcases e₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases e₂ with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
  · rfl
  · exact absurd (key h₁ h₂) hne
  · exact absurd (key h₂ h₁) hne
  · rfl

/-- **The vehicle of a linking is a test side** for any signs: located at the leaves, one ray at
each site. No polarity is assumed. -/
theorem vehicle_preTest {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (σ : StableSite → Bool) :
    PreTest (oneLinkingVehicle L) (placedSites (rootPlacement Γ 0)) σ := by
  have hnd : (L.flatMap fun e => [e.1, e.2]).Nodup :=
    hL.nodup_iff.mpr (ProofLikeStructure.leafVertices_nodup Γ 0)
  refine ⟨fun k p x hx => ?_, fun h h' => vehicle_site_unique hnd h h', fun h h' _ => ?_⟩
  · obtain ⟨hk, H⟩ := oneVehicle_ray hx
    have hm := ProofLikeStructure.mem_leafVertices hL (List.getElem_mem hk)
    rw [placedSites_rootPlacement]
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨_, _, _, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.1, rfl⟩,
        plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.2, rfl⟩,
        plainTerm_X, rfl⟩
  · have e := vehicle_site_unique hnd h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h] at h'
    exact bool_ne_not _ (ray_inj (Option.some.inj h')).1.symm

end Sequent


/-! ## D. Typing: membership forces matching indices, given the polarity -/

section Typing

theorem ren_idx (f : Nat → Nat) (i : Nat) (s : Term signature) :
    ren f (dot (idxTerm i) s) = dot (idxTerm i) (ren f s) := by
  unfold ren; rw [subst_dot, subst_idxTerm]

/-- **The rays of the typed adapted test**: at a leaf of `C` with literal `Xᵢ` or `Xᵢ^⊥`, the
payload is `i·s`. -/
theorem vtestT_ray (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {k p : Nat}
    {x : Term signature}, (vtestT ϕ C w).rayRef k p = some x →
    ∃ (b : Bool) (π : List Branch) (i : Nat) (s : Term signature),
      x = ray b (.address (w.1, w.2 ++ π)) (dot (idxTerm i) s) ∧
      (C.at? π = some (.atom i) ∨ C.at? π = some (.negAtom i))
  | .atom i, w, _, _, _, h => by
      obtain ⟨-, -, rfl⟩ := unary_rayRef h
      exact ⟨false, [], i, X, by rw [List.append_nil], .inl rfl⟩
  | .negAtom i, w, _, _, _, h => by
      obtain ⟨-, -, rfl⟩ := unary_rayRef h
      exact ⟨true, [], i, X, by rw [List.append_nil], .inr rfl⟩
  | .tensor a b, w, _, _, _, h => by
      rcases fuse_ref_cases h with ⟨k', x₀, h₀, -, rfl⟩ | ⟨k', q, y₀, h₀, H⟩
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := vtestT_ray ϕ a _ h₀
        by_cases hk : k' = vroot ϕ a (child w .left)
        · refine ⟨c, .left :: π, i, ren evn s, ?_, hπ⟩
          simp only [hk, ↓reduceIte, ren_ray, ren_idx]
          simp only [child, List.append_assoc, List.singleton_append]
        · refine ⟨c, .left :: π, i, s, ?_, hπ⟩
          simp only [hk, ↓reduceIte]
          simp only [child, List.append_assoc, List.singleton_append]
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := vtestT_ray ϕ b _ h₀
        rcases H with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
        · refine ⟨c, .right :: π, i, ren odd s, ?_, hπ⟩
          simp only [child, List.append_assoc, List.singleton_append]
          rw [ren_ray, ren_idx]
        · refine ⟨c, .right :: π, i, s, ?_, hπ⟩
          simp only [child, List.append_assoc, List.singleton_append]
  | .par a b, w, _, _, _, h => by
      rcases gl_ref (V := vtestT ϕ a (child w .left)) (T := vtestT ϕ b (child w .right)) h with
        ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := vtestT_ray ϕ a _ h
        refine ⟨c, .left :: π, i, s, ?_, hπ⟩
        simp only [child, List.append_assoc, List.singleton_append]
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := vtestT_ray ϕ b _ h
        refine ⟨c, .right :: π, i, s, ?_, hπ⟩
        simp only [child, List.append_assoc, List.singleton_append]

/-- **The rays of the typed adapted test of a sequent**, conclusion by conclusion. -/
theorem vseqT_ray (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat) {k p : Nat}
    {x : Term signature}, (vseqT ϕ (rootPlacement Γ m)).rayRef k p = some x →
    ∃ (b : Bool) (j : Nat) (π : List Branch) (i : Nat) (s : Term signature) (C : Formula),
      x = ray b (.address (m + j, π)) (dot (idxTerm i) s) ∧ Γ[j]? = some C ∧
      (C.at? π = some (.atom i) ∨ C.at? π = some (.negAtom i))
  | [], _, _, _, _, h => absurd (empty_ref.symm.trans h) (by simp)
  | C :: Γ, m, _, _, _, h => by
      rcases gl_ref (V := vtestT ϕ C (m, [])) (T := vseqT ϕ (rootPlacement Γ (m + 1))) h with
        ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := vtestT_ray ϕ C _ h
        exact ⟨c, 0, π, i, s, C, by simp, rfl, hπ⟩
      · obtain ⟨c, j, π, i, s, D, rfl, hj, hπ⟩ := vseqT_ray ϕ Γ (m + 1) h
        exact ⟨c, j + 1, π, i, s, D, by rw [show m + 1 + j = m + (j + 1) by omega], hj, hπ⟩

/-- **Proof-like with polarity**: each pair of the linking joins a leaf of a positive literal,
first, to a leaf of a negative one. Indices are not compared. -/
def Polarised (Γ : List Formula) (L : Links) : Prop :=
  ∀ e ∈ L, (∃ i, IsVertex Γ e.1 (.atom i)) ∧ ∃ j, IsVertex Γ e.2 (.negAtom j)

theorem isVertex_of_site {Γ : List Formula} {x : SequentVertex} {j : Nat} {π : List Branch}
    {C D : Formula} (e : StableSite.address x = .address (0 + j, π)) (hj : Γ[j]? = some C)
    (hπ : C.at? π = some D) : IsVertex Γ x D := by
  obtain rfl := StableSite.address.inj e
  exact ⟨C, by simpa using hj, hπ⟩

theorem leafSite {Γ : List Formula} {x : SequentVertex} {D : Formula} (h : IsVertex Γ x D)
    (hD : D.IsAtomic = true) : placedSites (rootPlacement Γ 0) (.address x) := by
  rw [placedSites_rootPlacement]
  exact ⟨x, ⟨D, h, hD⟩, rfl⟩

theorem litAt_of_at : ∀ (C : Formula) (w : SequentVertex) (π : List Branch) {L : Formula},
    C.at? π = some L → L.IsAtomic = true →
      LitAt C w (.address (w.1, w.2 ++ π)) L (w.1, w.2 ++ π)
  | .atom _, w, [], _, h, _ => by
      cases h; exact ⟨rfl, by simp, by simp⟩
  | .negAtom _, w, [], _, h, _ => by
      cases h; exact ⟨rfl, by simp, by simp⟩
  | .tensor _ _, _, [], _, h, hL => by cases h; cases hL
  | .par _ _, _, [], _, h, hL => by cases h; cases hL
  | .atom _, _, _ :: _, _, h, _ => by cases h
  | .negAtom _, _, _ :: _, _, h, _ => by cases h
  | .tensor a _, w, .left :: π, _, h, hL => .inl (by
      simpa [child, List.append_assoc] using litAt_of_at a (child w .left) π h hL)
  | .tensor _ b, w, .right :: π, _, h, hL => .inr (by
      simpa [child, List.append_assoc] using litAt_of_at b (child w .right) π h hL)
  | .par a _, w, .left :: π, _, h, hL => .inl (by
      simpa [child, List.append_assoc] using litAt_of_at a (child w .left) π h hL)
  | .par _ b, w, .right :: π, _, h, hL => .inr (by
      simpa [child, List.append_assoc] using litAt_of_at b (child w .right) π h hL)

/-- **A leaf of `⊢ Γ` carries its literal in the root placement.** -/
theorem plit_of_isVertex {Γ : List Formula} {x : SequentVertex} {L : Formula}
    (h : IsVertex Γ x L) (hL : L.IsAtomic = true) : PLit (rootPlacement Γ 0) (.address x) L := by
  obtain ⟨B, hB, hx⟩ := h
  have hc := mem_rootPlacement_of (Γ := Γ) 0 x.1 hB
  rw [Nat.zero_add] at hc
  have := litAt_of_at B (x.1, []) x.2 hx hL
  simp only [List.nil_append] at this
  exact ⟨_, hc, _, this⟩

theorem psg_pos {Γ : List Formula} {x : SequentVertex} {i : Nat} (h : IsVertex Γ x (.atom i)) :
    psg (rootPlacement Γ 0) (.address x) = true :=
  psg_lit (rootPlacement_apart Γ 0) (plit_of_isVertex h rfl)

theorem psg_neg {Γ : List Formula} {x : SequentVertex} {i : Nat}
    (h : IsVertex Γ x (.negAtom i)) : psg (rootPlacement Γ 0) (.address x) = false :=
  psg_lit (rootPlacement_apart Γ 0) (plit_of_isVertex h rfl)

/-- **P2, typing.** For a linking of `⊢ Γ` whose pairs join a positive leaf, first, to a negative
one, membership of its polarised vehicle in `⟦⊢ Γ⟧ᵒ` forces the indices to match: the linking joins
dual atoms. Against the adapted switching test with typed payloads `i·Y` (a test, `vseqT_mem`), the
bridge (Probe-prev `bridge`, over the generic test, also a test) gives one substitution per star;
at the vehicle's star `[+u(X), −v(X)]` it equates `i·_` with `j·_`. -/
theorem joinsDual_of_osequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) (h : osequent Γ (oneLinkingVehicle L)) : JoinsDual Γ L := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨gG, vW, tw⟩ := vseq_sides (fun _ => false) (rootPlacement Γ 0) hΘ
  have pV := vehicle_preTest hL (fun ℓ => !psg (rootPlacement Γ 0) ℓ)
  have hGV := h.2 _ (vseq_mem (fun _ => false) (rootPlacement Γ 0))
  have hWV := h.2 _ (vseqT_mem (fun _ => false) (rootPlacement Γ 0))
  have hty : Typed (vseqT (fun _ => false) (rootPlacement Γ 0)) (oneLinkingVehicle L)
      (fun ℓ => !psg (rootPlacement Γ 0) ℓ) := fun {ℓ k p k' p' w t} _ ht => by
    obtain ⟨hk, H⟩ := oneVehicle_ray ht
    rcases H with ⟨-, e⟩ | ⟨-, e⟩ <;> obtain ⟨-, -, rfl⟩ := ray_inj e <;> exact (unif_X w).symm
  obtain ⟨κ, hκ⟩ := (bridge vW gG tw pV hGV hty).mp hWV
  have idx : ∀ {x : SequentVertex} {L' : Formula} {i : Nat}, IsVertex Γ x L' →
      (L' = .atom i ∨ L' = .negAtom i) → ∃ k p s,
        (vseqT (fun _ => false) (rootPlacement Γ 0)).rayRef k p =
          some (ray (!psg (rootPlacement Γ 0) (.address x)) (.address x) (dot (idxTerm i) s)) := by
    intro x L' i hx hL'
    have hS : placedSites (rootPlacement Γ 0) (.address x) :=
      leafSite hx (by rcases hL' with rfl | rfl <;> rfl)
    obtain ⟨k, p, v, hg⟩ := gG.cover _ hS
    obtain ⟨w', hw'⟩ := tw.bwd hg
    obtain ⟨c, j, π, i', s, C, e, hj, hπ⟩ := vseqT_ray (fun _ => false) Γ 0 hw'
    obtain ⟨-, e2, rfl⟩ := ray_inj e
    have hD : ∀ D, C.at? π = some D → L' = D := fun D hD =>
      isVertex_functional hx (isVertex_of_site e2 hj hD)
    have hii : i' = i := by
      rcases hπ with hπ | hπ <;> rcases hL' with rfl | rfl
      · cases hD _ hπ; rfl
      · cases hD _ hπ
      · cases hD _ hπ
      · cases hD _ hπ; rfl
    subst hii
    exact ⟨k, p, s, hw'⟩
  intro e he
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hp _ he
  obtain ⟨k₁, p₁, s₁, h₁⟩ := idx hi (.inl rfl)
  obtain ⟨k₂, p₂, s₂, h₂⟩ := idx hj (.inr rfl)
  have v₁ : (oneLinkingVehicle L).rayRef n 0 =
      some (ray (!(!psg (rootPlacement Γ 0) (.address L[n].1))) (.address L[n].1) X) := by
    rw [Bool.not_not, psg_pos hi]; exact oneVehicle_ref0 L hn
  have v₂ : (oneLinkingVehicle L).rayRef n 1 =
      some (ray (!(!psg (rootPlacement Γ 0) (.address L[n].2))) (.address L[n].2) X) := by
    rw [Bool.not_not, psg_neg hj]; exact oneVehicle_ref1 L hn
  have e₁ := hκ _ _ _ _ _ _ _ h₁ v₁
  have e₂ := hκ _ _ _ _ _ _ _ h₂ v₂
  rw [subst_dot, subst_idxTerm] at e₁ e₂
  obtain rfl := idxTerm_injective (dot_inj (e₁.trans e₂.symm)).1
  exact ⟨.atom i, hi, rfl, hj⟩

end Typing


/-! ## E. The switching partition, from both tests -/

section Partitions

open ProbeMLLPartitions (Part)

/-- **One block**, `R × R`. -/
def blk (R : StableSite → Prop) : Part := fun x y => R x ∧ R y

/-- **The root block of the switching**: the leaves the switching keeps joined to the root. -/
def rootS (ϕ : Switching) : Formula → SequentVertex → StableSite → Prop
  | .atom _, w => fun ℓ => ℓ = .address w
  | .negAtom _, w => fun ℓ => ℓ = .address w
  | .tensor a b, w => fun ℓ => rootS ϕ a (child w .left) ℓ ∨ rootS ϕ b (child w .right) ℓ
  | .par a b, w => if ϕ w then rootS ϕ b (child w .right) else rootS ϕ a (child w .left)

/-- **The other blocks**: a par cuts off the premise its switching drops. -/
def restP (ϕ : Switching) : Formula → SequentVertex → Part
  | .atom _, _ => ProbeMLLSequentPartitions.empty
  | .negAtom _, _ => ProbeMLLSequentPartitions.empty
  | .tensor a b, w =>
      ProbeMLLPartitions.union (restP ϕ a (child w .left)) (restP ϕ b (child w .right))
  | .par a b, w =>
      if ϕ w then
        ProbeMLLPartitions.union
          (ProbeMLLPartitions.union (blk (rootS ϕ a (child w .left))) (restP ϕ a (child w .left)))
          (restP ϕ b (child w .right))
      else
        ProbeMLLPartitions.union (restP ϕ a (child w .left))
          (ProbeMLLPartitions.union (blk (rootS ϕ b (child w .right))) (restP ϕ b (child w .right)))

/-- **The switching partition** of the leaves of `C` at `w`: one block per component of the
switched syntax tree. -/
def swP (ϕ : Switching) (C : Formula) (w : SequentVertex) : Part :=
  ProbeMLLPartitions.union (blk (rootS ϕ C w)) (restP ϕ C w)

theorem rootS_par (ϕ : Switching) (a b : Formula) (w : SequentVertex) :
    rootS ϕ (.par a b) w =
      if ϕ w then rootS ϕ b (child w .right) else rootS ϕ a (child w .left) := rfl

theorem restP_par (ϕ : Switching) (a b : Formula) (w : SequentVertex) :
    restP ϕ (.par a b) w =
      if ϕ w then
        ProbeMLLPartitions.union
          (ProbeMLLPartitions.union (blk (rootS ϕ a (child w .left))) (restP ϕ a (child w .left)))
          (restP ϕ b (child w .right))
      else
        ProbeMLLPartitions.union (restP ϕ a (child w .left))
          (ProbeMLLPartitions.union (blk (rootS ϕ b (child w .right)))
            (restP ϕ b (child w .right))) := rfl

theorem rootS_sites (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite},
    rootS ϕ C w ℓ → formulaSites C w ℓ
  | .atom _, _, _, h => h
  | .negAtom _, _, _, h => h
  | .tensor a b, w, _, h => h.elim (fun h => .inl (rootS_sites ϕ a _ h))
      (fun h => .inr (rootS_sites ϕ b _ h))
  | .par a b, w, ℓ, h => by
      unfold rootS at h
      split at h
      · exact .inr (rootS_sites ϕ b _ h)
      · exact .inl (rootS_sites ϕ a _ h)

theorem rootS_ne (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex), ∃ ℓ, rootS ϕ C w ℓ
  | .atom _, w => ⟨.address w, rfl⟩
  | .negAtom _, w => ⟨.address w, rfl⟩
  | .tensor a _, w => let ⟨ℓ, h⟩ := rootS_ne ϕ a (child w .left); ⟨ℓ, .inl h⟩
  | .par a b, w => by
      unfold rootS
      split
      · exact rootS_ne ϕ b _
      · exact rootS_ne ϕ a _

/-- **The other blocks lie in the formula's sites, off the root block.** -/
theorem restP_facts (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {x y : StableSite},
    restP ϕ C w x y → formulaSites C w x ∧ formulaSites C w y ∧ ¬ rootS ϕ C w x ∧ ¬ rootS ϕ C w y
  | .atom _, _, _, _, h => h.elim
  | .negAtom _, _, _, _, h => h.elim
  | .tensor a b, w, x, y, h => by
      have ap := formulaSites_apart a b w
      rcases h with h | h
      · obtain ⟨hx, hy, nx, ny⟩ := restP_facts ϕ a _ h
        exact ⟨.inl hx, .inl hy, fun h => h.elim nx fun h => ap x hx (rootS_sites ϕ b _ h),
          fun h => h.elim ny fun h => ap y hy (rootS_sites ϕ b _ h)⟩
      · obtain ⟨hx, hy, nx, ny⟩ := restP_facts ϕ b _ h
        exact ⟨.inr hx, .inr hy, fun h => h.elim (fun h => ap x (rootS_sites ϕ a _ h) hx) nx,
          fun h => h.elim (fun h => ap y (rootS_sites ϕ a _ h) hy) ny⟩
  | .par a b, w, x, y, h => by
      have ap := formulaSites_apart a b w
      unfold restP at h
      unfold rootS
      split at h
      · simp only [↓reduceIte, *]
        rcases h with (⟨hx, hy⟩ | h) | h
        · exact ⟨.inl (rootS_sites ϕ a _ hx), .inl (rootS_sites ϕ a _ hy),
            fun h => ap x (rootS_sites ϕ a _ hx) (rootS_sites ϕ b _ h),
            fun h => ap y (rootS_sites ϕ a _ hy) (rootS_sites ϕ b _ h)⟩
        · obtain ⟨hx, hy, -, -⟩ := restP_facts ϕ a _ h
          exact ⟨.inl hx, .inl hy, fun h => ap x hx (rootS_sites ϕ b _ h),
            fun h => ap y hy (rootS_sites ϕ b _ h)⟩
        · obtain ⟨hx, hy, nx, ny⟩ := restP_facts ϕ b _ h
          exact ⟨.inr hx, .inr hy, nx, ny⟩
      · simp only [*]
        rcases h with h | (⟨hx, hy⟩ | h)
        · obtain ⟨hx, hy, nx, ny⟩ := restP_facts ϕ a _ h
          exact ⟨.inl hx, .inl hy, nx, ny⟩
        · exact ⟨.inr (rootS_sites ϕ b _ hx), .inr (rootS_sites ϕ b _ hy),
            fun h => ap x (rootS_sites ϕ a _ h) (rootS_sites ϕ b _ hx),
            fun h => ap y (rootS_sites ϕ a _ h) (rootS_sites ϕ b _ hy)⟩
        · obtain ⟨hx, hy, -, -⟩ := restP_facts ϕ b _ h
          exact ⟨.inr hx, .inr hy, fun h => ap x (rootS_sites ϕ a _ h) hx,
            fun h => ap y (rootS_sites ϕ a _ h) hy⟩

/-- **Fusing two root blocks.** -/
theorem fuse_roots {Ra Rb : StableSite → Prop} {Pa Pb : Part} {x₀ y₀ : StableSite}
    (hx : Ra x₀) (hy : Rb y₀) (hPa : ∀ {x y}, Pa x y → ¬ Ra x ∧ ¬ Ra y)
    (hPb : ∀ {x y}, Pb x y → ¬ Rb x ∧ ¬ Rb y) :
    ProbeMLLPartitions.fuse (ProbeMLLPartitions.union (blk Ra) Pa)
        (ProbeMLLPartitions.union (blk Rb) Pb) x₀ y₀ =
      ProbeMLLPartitions.union (blk fun ℓ => Ra ℓ ∨ Rb ℓ) (ProbeMLLPartitions.union Pa Pb) := by
  have ea : ∀ x, ProbeMLLPartitions.union (blk Ra) Pa x x₀ ↔ Ra x := fun x =>
    ⟨fun h => h.elim (·.1) fun h => absurd hx (hPa h).2, fun h => .inl ⟨h, hx⟩⟩
  have eb : ∀ y, ProbeMLLPartitions.union (blk Rb) Pb y y₀ ↔ Rb y := fun y =>
    ⟨fun h => h.elim (·.1) fun h => absurd hy (hPb h).2, fun h => .inl ⟨h, hy⟩⟩
  funext x y
  apply propext
  unfold ProbeMLLPartitions.fuse
  rw [ea, ea, eb, eb]
  unfold ProbeMLLPartitions.union blk
  constructor
  · rintro ((⟨h1, h2⟩ | h) | (⟨h1, h2⟩ | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨.inl h1, .inl h2⟩
    · exact .inr (.inl h)
    · exact .inl ⟨.inr h1, .inr h2⟩
    · exact .inr (.inr h)
    · exact .inl ⟨.inl h1, .inr h2⟩
    · exact .inl ⟨.inr h1, .inl h2⟩
  · rintro (⟨h1 | h1, h2 | h2⟩ | h | h)
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact .inr (.inr (.inl ⟨h1, h2⟩))
    · exact .inr (.inr (.inr ⟨h1, h2⟩))
    · exact .inr (.inl (.inl ⟨h1, h2⟩))
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))

theorem negLeaf_left {a b : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : formulaSites a (child w .left) ℓ) :
    negLeaf (.tensor a b) w ℓ = negLeaf a (child w .left) ℓ ∧
      negLeaf (.par a b) w ℓ = negLeaf a (child w .left) ℓ := by
  have h' := negLeaf_off b (child w .right) ℓ fun h' => formulaSites_apart a b w ℓ h h'
  simp only [negLeaf, h', Bool.or_false, and_self]

theorem negLeaf_right {a b : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : formulaSites b (child w .right) ℓ) :
    negLeaf (.tensor a b) w ℓ = negLeaf b (child w .right) ℓ ∧
      negLeaf (.par a b) w ℓ = negLeaf b (child w .right) ℓ := by
  have h' := negLeaf_off a (child w .left) ℓ fun h' => formulaSites_apart a b w ℓ h' h
  simp only [negLeaf, h', Bool.false_or, and_self]

/-- **The adapted test is a vehicle side** with the test signs (`negLeaf`). -/
theorem vtest_vside (ϕ : Switching) (C : Formula) (w : SequentVertex) {σ : StableSite → Bool}
    (hσ : ∀ ℓ, formulaSites C w ℓ → σ ℓ = negLeaf C w ℓ) :
    VSide (vtest ϕ C w) (formulaSites C w) σ := by
  have h := ((iface_allF C.dual w (polOK_dual C w)).gen (wit_vtest ϕ C w)).2.vside
  rw [formulaSites_dual] at h
  exact vside_congr h fun ℓ hℓ => by simp only [sg, Bool.not_not, hσ ℓ hℓ]

/-- **The root star of the adapted test holds the root block.** -/
theorem vroot_holds (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {σ : StableSite → Bool},
    (∀ ℓ, formulaSites C w ℓ → σ ℓ = negLeaf C w ℓ) → ∀ {ℓ : StableSite}, rootS ϕ C w ℓ →
      Holds (vtest ϕ C w) σ (vroot ϕ C w) ℓ
  | .atom _, w, σ, hσ, _, rfl => ⟨0, X, by rw [hσ _ rfl]; simp [negLeaf]; rfl⟩
  | .negAtom _, w, σ, hσ, _, rfl => ⟨0, X, by rw [hσ _ rfl]; simp [negLeaf]; rfl⟩
  | .tensor a b, w, σ, hσ, ℓ, h => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ → σ ℓ = negLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (negLeaf_left hℓ).1
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ → σ ℓ = negLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (negLeaf_right hℓ).1
      have oa := vroot_occ (fun _ => X) ϕ a (child w .left)
      have ob := vroot_occ (fun _ => X) ϕ b (child w .right)
      show Holds (fuse (vtest ϕ a (child w .left)) (vroot ϕ a (child w .left))
        (vtest ϕ b (child w .right)) (vroot ϕ b (child w .right))) σ
        (2 * vroot ϕ a (child w .left)) ℓ
      rcases h with h | h
      · obtain ⟨p, t, ht⟩ := vroot_holds ϕ a _ hσa h
        exact ⟨p, ren evn t, by rw [fuse_refXa ob ht, ren_ray]⟩
      · obtain ⟨q, t, ht⟩ := vroot_holds ϕ b _ hσb h
        exact ⟨sz (vtest ϕ a (child w .left)) (vroot ϕ a (child w .left)) + q, ren odd t, by
          rw [fuse_refYb oa ht, ren_ray]⟩
  | .par a b, w, σ, hσ, ℓ, h => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ → σ ℓ = negLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (negLeaf_left hℓ).2
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ → σ ℓ = negLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (negLeaf_right hℓ).2
      show Holds ((vtest ϕ a (child w .left)).disjointUnion (vtest ϕ b (child w .right))) σ
        (vroot ϕ (.par a b) w) ℓ
      unfold rootS at h
      unfold vroot
      split at h
      · simp only [*, ↓reduceIte]
        exact holds_odd.mpr (vroot_holds ϕ b _ hσb h)
      · simp only [*]
        exact holds_even.mpr (vroot_holds ϕ a _ hσa h)

/-- **The star partition of the adapted test is the switching partition.** -/
theorem blocks_vtest (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {σ : StableSite → Bool},
    (∀ ℓ, formulaSites C w ℓ → σ ℓ = negLeaf C w ℓ) → blocks (vtest ϕ C w) σ = swP ϕ C w
  | .atom _, w, σ, hσ => by
      show blocks (one false (.address w) X) σ = _
      rw [blocks_one (by rw [hσ _ rfl]; simp [negLeaf])]
      funext x y
      exact propext ⟨fun h => .inl h, fun h => h.elim id False.elim⟩
  | .negAtom _, w, σ, hσ => by
      show blocks (one true (.address w) X) σ = _
      rw [blocks_one (by rw [hσ _ rfl]; simp [negLeaf])]
      funext x y
      exact propext ⟨fun h => .inl h, fun h => h.elim id False.elim⟩
  | .tensor a b, w, σ, hσ => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ → σ ℓ = negLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (negLeaf_left hℓ).1
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ → σ ℓ = negLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (negLeaf_right hℓ).1
      obtain ⟨x, hx⟩ := rootS_ne ϕ a (child w .left)
      obtain ⟨y, hy⟩ := rootS_ne ϕ b (child w .right)
      show blocks (fuse _ _ _ _) σ = _
      rw [blocks_fuse (vtest_vside ϕ a _ hσa) (vtest_vside ϕ b _ hσb) (vroot_holds ϕ a _ hσa hx)
        (vroot_holds ϕ b _ hσb hy), blocks_vtest ϕ a _ hσa, blocks_vtest ϕ b _ hσb]
      exact fuse_roots hx hy (fun h => (restP_facts ϕ a _ h).2.2)
        (fun h => (restP_facts ϕ b _ h).2.2)
  | .par a b, w, σ, hσ => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ → σ ℓ = negLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (negLeaf_left hℓ).2
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ → σ ℓ = negLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (negLeaf_right hℓ).2
      show blocks ((vtest ϕ a (child w .left)).disjointUnion (vtest ϕ b (child w .right))) σ = _
      rw [blocks_union, blocks_vtest ϕ a _ hσa, blocks_vtest ϕ b _ hσb]
      funext x y
      apply propext
      show ((_ ∨ _) ∨ (_ ∨ _)) ↔ (blk (rootS ϕ (.par a b) w) x y ∨ restP ϕ (.par a b) w x y)
      rw [rootS_par, restP_par]
      cases ϕ w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        show _ ↔ (_ ∨ (_ ∨ (_ ∨ _)))
        constructor
        · rintro ((h | h) | (h | h))
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · rintro (h | h | h | h)
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inl h)
          · exact .inr (.inr h)
      · simp only [↓reduceIte]
        show _ ↔ (_ ∨ ((_ ∨ _) ∨ _))
        constructor
        · rintro ((h | h) | (h | h))
          · exact .inr (.inl (.inl h))
          · exact .inr (.inl (.inr h))
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | (h | h) | h)
          · exact .inr (.inl h)
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inr h)

/-- **A one-star constellation holds the sites of its rays.** -/
theorem holds_listStar {l : List (Term signature)} {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} :
    Holds (RawConstellation.ofList [listStar l]) s k ℓ ↔ k = 0 ∧ ∃ t, ray (s ℓ) ℓ t ∈ l := by
  unfold Holds
  simp only [rayRef_ofList_listStar]
  constructor
  · rintro ⟨p, t, h⟩
    split at h
    · exact ⟨by assumption, t, List.mem_iff_getElem?.mpr ⟨p, h⟩⟩
    · cases h
  · rintro ⟨rfl, t, h⟩
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp h
    exact ⟨p, t, by simpa using hp⟩

theorem root_mem (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite},
    (∃ t, ray false ℓ t ∈ testRoot ϕ C w) ↔ rootS ϕ C w ℓ
  | .atom _, w, ℓ => ⟨fun ⟨t, h⟩ => ((ray_inj (List.mem_singleton.mp h)).2.1),
      fun h => ⟨X, by rw [h]; exact List.mem_singleton.mpr rfl⟩⟩
  | .negAtom _, w, ℓ => ⟨fun ⟨t, h⟩ => ((ray_inj (List.mem_singleton.mp h)).2.1),
      fun h => ⟨X, by rw [h]; exact List.mem_singleton.mpr rfl⟩⟩
  | .tensor a b, w, ℓ => by
      simp only [testRoot, List.mem_append, exists_or, root_mem ϕ a, root_mem ϕ b]
      rfl
  | .par a b, w, ℓ => by
      unfold testRoot rootS
      split
      · exact root_mem ϕ b _
      · exact root_mem ϕ a _

theorem blocks_root (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    blocks (RawConstellation.ofList [listStar (testRoot ϕ C w)]) (fun _ => false) =
      blk (rootS ϕ C w) := by
  funext x y
  apply propext
  unfold blocks
  simp only [holds_listStar]
  constructor
  · rintro ⟨k, ⟨-, hx⟩, ⟨-, hy⟩⟩
    exact ⟨(root_mem ϕ C w).mp hx, (root_mem ϕ C w).mp hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨0, ⟨rfl, (root_mem ϕ C w).mpr hx⟩, ⟨rfl, (root_mem ϕ C w).mpr hy⟩⟩

theorem blocks_testRest (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex),
    blocks (testRest ϕ C w) (fun _ => false) = restP ϕ C w
  | .atom _, _ => blocks_empty _
  | .negAtom _, _ => blocks_empty _
  | .tensor a b, w => by
      show blocks ((testRest ϕ a _).disjointUnion (testRest ϕ b _)) _ = _
      rw [blocks_union, blocks_testRest ϕ a, blocks_testRest ϕ b]
      rfl
  | .par a b, w => by
      unfold testRest restP
      split
      · rw [blocks_union, blocks_union, blocks_root, blocks_testRest ϕ a, blocks_testRest ϕ b]
      · rw [blocks_union, blocks_union, blocks_root, blocks_testRest ϕ a, blocks_testRest ϕ b]

/-- **The star partition of the library's located test is the switching partition.** -/
theorem blocks_locatedTest (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    blocks (locatedTest ϕ C w) (fun _ => false) = swP ϕ C w := by
  unfold locatedTest
  rw [blocks_union, blocks_root, blocks_testRest]
  rfl

end Partitions


/-! ## F. Switching correctness under polarity -/

section Correctness

open ProbeMLLPartitions (Part)

/-- **The switching partition of a sequent's leaves**, its formulas at their roots from `m`. -/
def seqP (ϕ : Switching) : List Formula → Nat → Part
  | [], _ => ProbeMLLSequentPartitions.empty
  | C :: Γ, m => ProbeMLLPartitions.union (swP ϕ C (m, [])) (seqP ϕ Γ (m + 1))

theorem blocks_vseq (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat) {σ : StableSite → Bool},
    (∀ c ∈ rootPlacement Γ m, ∀ ℓ, formulaSites c.1 c.2 ℓ → σ ℓ = negLeaf c.1 c.2 ℓ) →
    blocks (vseq ϕ (rootPlacement Γ m)) σ = seqP ϕ Γ m
  | [], _, _, _ => blocks_empty _
  | C :: Γ, m, σ, hσ => by
      show blocks ((vtest ϕ C (m, [])).disjointUnion (vseq ϕ (rootPlacement Γ (m + 1)))) σ = _
      rw [blocks_union, blocks_vtest ϕ C _ (hσ _ List.mem_cons_self),
        blocks_vseq ϕ Γ (m + 1) fun c hc => hσ c (List.mem_cons_of_mem _ hc)]
      rfl

theorem blocks_conclusionsTest (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat),
    blocks (conclusionsTest ϕ (LocatedBasis.indexed Γ m)) (fun _ => false) = seqP ϕ Γ m
  | [], _ => blocks_empty _
  | C :: Γ, m => by
      show blocks ((locatedTest ϕ C (m, [])).disjointUnion
        (conclusionsTest ϕ (LocatedBasis.indexed Γ (m + 1)))) _ = _
      rw [blocks_union, blocks_locatedTest, blocks_conclusionsTest ϕ Γ (m + 1)]
      rfl

/-- **The flip moves the signs of the star partition.** -/
theorem holds_flipAt {N : StableSite → Prop} {Φ : RawConstellation signature}
    {σ : StableSite → Bool} {k : Nat} {ℓ : StableSite} :
    Holds (flipAt N Φ) σ k ℓ ↔ Holds Φ (fun ℓ => flipPolarity N ℓ.colour (σ ℓ)) k ℓ := by
  unfold Holds
  simp only [RawConstellation.rayRef_mapRays]
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
    refine ⟨p, t, ?_⟩
    rw [hx, ← flipRay_flipRay (M := N) x, e]
    rfl
  · rintro ⟨p, t, h⟩
    refine ⟨p, t, ?_⟩
    rw [h]
    show some (flipRay N (colouredBy _ _ _ t)) = some (colouredBy _ _ _ t)
    rw [flipRay_colouredBy, flipPolarity_flipPolarity]

theorem blocks_flipAt (N : StableSite → Prop) (Φ : RawConstellation signature)
    (σ : StableSite → Bool) :
    blocks (flipAt N Φ) σ = blocks Φ (fun ℓ => flipPolarity N ℓ.colour (σ ℓ)) := by
  funext x y
  exact propext ⟨fun ⟨k, hx, hy⟩ => ⟨k, holds_flipAt.mp hx, holds_flipAt.mp hy⟩,
    fun ⟨k, hx, hy⟩ => ⟨k, holds_flipAt.mpr hx, holds_flipAt.mpr hy⟩⟩

/-- **At a leaf, the polarised test's sign is the test sign**: `−` at a leaf of `Xᵢ`, `+` at one
of `Xᵢ^⊥`, flipping back to `−`. -/
theorem flip_testSign {Γ : List Formula} {x : SequentVertex} (hx : IsLeaf Γ x) :
    flipPolarity (negLeafSites Γ) (StableSite.address x).colour
      (!psg (rootPlacement Γ 0) (.address x)) = false := by
  obtain ⟨C, hC, hCa⟩ := hx
  cases C with
  | atom i =>
      have hn : ¬ negLeafSites Γ (.address x) := fun ⟨x', j, hx', e⟩ => by
        cases StableSite.address.inj e
        cases isVertex_functional hC hx'
      rw [psg_pos hC, flipPolarity_of_not_mem hn]
      rfl
  | negAtom i =>
      rw [psg_neg hC, flipPolarity_of_mem ⟨x, i, hC, rfl⟩]
      rfl
  | tensor _ _ => cases hCa
  | par _ _ => cases hCa

/-- **The rays of the library's polarised switching test**: one at each leaf, of the test sign,
where `seqStar` and `seqPos` put it. -/
theorem polarisedTest_ray {Γ : List Formula} {ϕ : Switching} {k p : Nat} {x : Term signature}
    (h : (polarisedTest Γ ϕ).rayRef k p = some x) :
    ∃ y, IsLeaf Γ y ∧ x = ray (!psg (rootPlacement Γ 0) (.address y)) (.address y) X ∧
      seqStar ϕ (LocatedBasis.indexed Γ 0) y = k ∧ seqPos ϕ (LocatedBasis.indexed Γ 0) y = p := by
  unfold polarisedTest at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨x₀, hx₀, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y, hy, rfl, h1, h2⟩ := switchingTest_ref ϕ hx₀
  refine ⟨y, hy, ?_, h1, h2⟩
  show flipRay _ (colouredBy _ _ false X) = colouredBy _ _ _ X
  rw [flipRay_colouredBy]
  congr 1
  have e := flip_testSign hy
  calc flipPolarity (negLeafSites Γ) (StableSite.address y).colour false
      = flipPolarity (negLeafSites Γ) (StableSite.address y).colour
          (flipPolarity (negLeafSites Γ) (StableSite.address y).colour
            (!psg (rootPlacement Γ 0) (.address y))) := by rw [e]
    _ = !psg (rootPlacement Γ 0) (.address y) := flipPolarity_flipPolarity _ _

/-- **The two tests have one star partition**: the adapted test and the library's polarised
switching test, both with the test signs. -/
theorem blocks_tests (Γ : List Formula) (ϕ : Switching) :
    blocks (vseq ϕ (rootPlacement Γ 0)) (fun ℓ => !psg (rootPlacement Γ 0) ℓ) =
      blocks (polarisedTest Γ ϕ) (fun ℓ => !psg (rootPlacement Γ 0) ℓ) := by
  rw [blocks_vseq ϕ Γ 0 fun c hc ℓ hℓ => by
    rw [psg_at (rootPlacement_apart Γ 0) hc hℓ]; simp [sg]]
  unfold polarisedTest
  rw [blocks_flipAt, ← blocks_conclusionsTest ϕ Γ 0]
  symm
  apply blocks_congr (S := leafSites Γ)
  · intro k p x hx
    obtain ⟨y, hy, rfl, -, -⟩ := switchingTest_ref ϕ hx
    exact .inl ⟨false, .address y, X, ⟨y, hy, rfl⟩, plainTerm_X, rfl⟩
  · rintro ℓ ⟨y, hy, rfl⟩
    exact flip_testSign hy

end Correctness


/-! ## G. P1: switching correctness, and P3: the combined theorem -/

section Completeness

theorem routes_ne_nil : ∀ A : Formula, ProofLikeStructure.routes A ≠ []
  | .atom _ => by simp [ProofLikeStructure.routes]
  | .negAtom _ => by simp [ProofLikeStructure.routes]
  | .tensor a _ => by
      simp only [ProofLikeStructure.routes, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
      exact fun h => routes_ne_nil a h.1
  | .par a _ => by
      simp only [ProofLikeStructure.routes, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
      exact fun h => routes_ne_nil a h.1

/-- **A member linking vehicle has a link**: an empty linking is that of the empty sequent, whose
only test is `∅`, and `∅ ⊎ ∅` has no class. -/
theorem linking_ne_nil {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (h : osequent Γ (oneLinkingVehicle L)) : L ≠ [] := by
  rintro rfl
  have hΓ : Γ = [] := by
    cases Γ with
    | nil => rfl
    | cons C Γ' =>
      exfalso
      have e : ProofLikeStructure.leafVertices (C :: Γ') 0 = [] := by
        unfold IsLinking at hL
        simpa using hL.symm
      simp only [ProofLikeStructure.leafVertices, List.append_eq_nil_iff, List.map_eq_nil_iff]
        at e
      exact routes_ne_nil C e.1
  subst hΓ
  obtain ⟨⟨n, hn⟩⟩ := (h.2 _ (vseq_mem (fun _ => false) (rootPlacement [] 0))).2.nonempty
  rcases gl_occ hn with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact absurd h' (by simp [rootPlacement, vseqP, emptyConstellation])
  · exact absurd h' (by simp [oneLinkingVehicle, RawConstellation.ofList])

/-- **With polarity, the vehicle is a vehicle side** with the member signs. -/
theorem vehicle_vside_pol {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) :
    VSide (oneLinkingVehicle L) (placedSites (rootPlacement Γ 0)) (psg (rootPlacement Γ 0)) := by
  have hnd : (L.flatMap fun e => [e.1, e.2]).Nodup :=
    hL.nodup_iff.mpr (ProofLikeStructure.leafVertices_nodup Γ 0)
  refine ⟨fun {k p x} hx => ?_, fun h h' => vehicle_site_unique hnd h h'⟩
  obtain ⟨hk, H⟩ := oneVehicle_ray hx
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hp _ (List.getElem_mem hk)
  rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨_, X, leafSite hi rfl, plainTerm_X, by rw [psg_pos hi]⟩
  · exact ⟨_, X, leafSite hj rfl, plainTerm_X, by rw [psg_neg hj]⟩

/-- **The library's polarised switching test is a test side** with the member signs. -/
theorem polarisedTest_preTest (Γ : List Formula) (ϕ : Switching) :
    PreTest (polarisedTest Γ ϕ) (placedSites (rootPlacement Γ 0)) (psg (rootPlacement Γ 0)) := by
  refine ⟨fun k p x hx => ?_, fun {ℓ k p k' p' t t'} h h' => ?_,
    fun {ℓ k p k' p' t s} _ h' => ?_⟩
  · obtain ⟨y, hy, rfl, -, -⟩ := polarisedTest_ray hx
    rw [placedSites_rootPlacement]
    exact .inl ⟨_, _, _, ⟨y, hy, rfl⟩, plainTerm_X, rfl⟩
  · obtain ⟨y, -, e, rfl, rfl⟩ := polarisedTest_ray h
    obtain ⟨y', -, e', rfl, rfl⟩ := polarisedTest_ray h'
    obtain ⟨-, rfl, -⟩ := ray_inj e
    obtain ⟨-, e2, -⟩ := ray_inj e'
    cases StableSite.address.inj e2
    rfl
  · obtain ⟨y, -, e, -, -⟩ := polarisedTest_ray h'
    obtain ⟨e1, rfl, -⟩ := ray_inj e
    exact absurd e1 (bool_ne_not _)

/-- **P1 in the polarised strict form.** For a linking of `⊢ Γ` whose pairs join a positive leaf,
first, to a negative one, membership of its polarised vehicle in `⟦⊢ Γ⟧ᵒ` puts it in #356's
`StrictOneP`: one class against every polarised switching test of the library. The adapted
switching test (`vseq`, an admissible test of (V0)) has the library's test's star partition
(`blocks_tests`); against it the union is a tree (`gen_tree`), hence a forest and connected at the
partition level (`TwoSided`), hence so is the union with the library's test, where every payload
is `X`. -/
theorem strictOneP_of_osequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) (h : osequent Γ (oneLinkingVehicle L)) :
    StrictOneP Γ (oneLinkingVehicle L) := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨N, hN⟩ := ProbeMLLSequentPartitions.placed_keys_bounded (rootPlacement Γ 0)
  have hV := vehicle_vside_pol hL hp
  have hX : ∀ {k p : Nat} {x : Term signature}, (oneLinkingVehicle L).rayRef k p = some x →
      ∃ b ℓ, x = ray b ℓ X := fun hx => by
    obtain ⟨hk, H⟩ := oneVehicle_ray hx
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  refine ⟨⟨h.1.1, Locations.locatedAt_iff_refs.mpr fun a v ha _ => ?_⟩, fun ϕ => ?_⟩
  · obtain ⟨hk, H⟩ := oneVehicle_ray ha
    have hm := ProofLikeStructure.mem_leafVertices hL (List.getElem_mem hk)
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.1, rfl⟩, stableRay_at true _⟩
    · exact ⟨_, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.2, rfl⟩, stableRay_at false _⟩
  obtain ⟨gG, -, -⟩ := vseq_sides ϕ (rootPlacement Γ 0) hΘ
  have pV := vehicle_preTest hL (fun ℓ => !psg (rootPlacement Γ 0) ℓ)
  have hO := h.2 _ (vseq_mem ϕ (rootPlacement Γ 0))
  obtain ⟨hac, hreach⟩ := gen_tree gG pV hO
  have H₁ := twoSided_gen gG pV hN
  have hf := H₁.forest hac
  have hc := H₁.conn hreach
  rw [blocks_tests] at hf hc
  have e : (fun ℓ => !(fun ℓ => !psg (rootPlacement Γ 0) ℓ) ℓ) = psg (rootPlacement Γ 0) :=
    funext fun ℓ => Bool.not_not _
  rw [e] at hf hc
  have hT := polarisedTest_preTest Γ ϕ
  have H₂ := twoSided_vt hV hX hT hN
  have hac₂ := H₂.acyclic (ProbeMLLPartitions.forest_symm hf)
  have hA : ∀ k, ((oneLinkingVehicle L) k).isSome →
      ∃ ℓ, Holds (oneLinkingVehicle L) (psg (rootPlacement Γ 0)) k ℓ := fun k hk => by
    have hk' := (oneVehicle_occ L k).mp hk
    obtain ⟨⟨i, hi⟩, -⟩ := hp _ (List.getElem_mem hk')
    exact ⟨_, 0, X, by rw [psg_pos hi]; exact oneVehicle_ref0 L hk'⟩
  have hB : ∀ k, ((polarisedTest Γ ϕ) k).isSome →
      ∃ ℓ, Holds (polarisedTest Γ ϕ) (fun ℓ => !psg (rootPlacement Γ 0) ℓ) k ℓ := fun k hk => by
    have hk' : ((switchingTest Γ ϕ) k).isSome := by
      simpa [polarisedTest, RawConstellation.mapRays] using hk
    obtain ⟨v, hv⟩ := switchingTest_rayZero Γ ϕ k hk'
    have hv' : (polarisedTest Γ ϕ).rayRef k 0 = some (flipRay (negLeafSites Γ) v) := by
      unfold polarisedTest; rw [RawConstellation.rayRef_mapRays, hv]; rfl
    obtain ⟨y, -, e, -, -⟩ := polarisedTest_ray hv'
    exact ⟨_, 0, X, hv'.trans (congrArg some e)⟩
  have hreach₂ := H₂.reach (ProbeMLLPartitions.connected_symm hc) hA hB
  have hone : (Gl (oneLinkingVehicle L) (polarisedTest Γ ϕ)).AtMostOnePartner selectStable :=
    gl_partner hV hT
  obtain ⟨NT, hNT⟩ := conclusionsTest_supportBelow ϕ (LocatedBasis.indexed Γ 0)
  have hNpT : (polarisedTest Γ ϕ).SupportBelow NT := fun n hn =>
    hNT n (by simpa [polarisedTest, RawConstellation.mapRays, switchingTest] using hn)
  have hNU := supp_union (oneVehicle_support L) hNpT
  have allX : ∀ (a : Nat × Nat) (x : Term signature),
      (Gl (oneLinkingVehicle L) (polarisedTest Γ ϕ)).rayRef a.1 a.2 = some x →
        ∃ b ℓ, x = ray b ℓ X := fun a x hx => by
    rcases gl_ref hx with ⟨-, hx⟩ | ⟨-, hx⟩
    · exact hX hx
    · obtain ⟨y, -, rfl, -, -⟩ := polarisedTest_ray hx
      exact ⟨_, _, rfl⟩
  have hκ : LinksSolvedByS (Gl (oneLinkingVehicle L) (polarisedTest Γ ϕ)) selectStable
      (fun _ _ => X) := by
    intro i j r s hd
    obtain ⟨b, ℓ, er⟩ := allX (i, r.index.val) r.value r.rayRef_eq
    obtain ⟨b', ℓ', es⟩ := allX (j, s.index.val) s.value s.rayRef_eq
    rw [er, es] at hd ⊢
    obtain ⟨-, rfl, -⟩ := (dual_ray_iff plainTerm_X plainTerm_X).mp hd
    rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ plainTerm_X]
  show (Gl (oneLinkingVehicle L) (polarisedTest Γ ϕ)).SingleClass selectStable
  rw [singleClass_iffS hNU hone hκ hac₂]
  refine ⟨?_, hreach₂⟩
  obtain ⟨e₀, L', rfl⟩ : ∃ e₀ L', L = e₀ :: L' := by
    cases hL' : L with
    | nil => exact absurd hL' (linking_ne_nil hL h)
    | cons e₀ L' => exact ⟨e₀, L', rfl⟩
  exact ⟨⟨0, gl_occV ((oneVehicle_occ _ 0).mpr (by simp))⟩⟩

/-- **P1, switching correctness.** For a linking of `⊢ Γ` whose pairs join a positive leaf, first,
to a negative one, membership of its polarised vehicle in `⟦⊢ Γ⟧ᵒ` makes its structure
`CorrectMLL`: through `StrictOneP` (#356's `correctMLL_iff_strictOneP_of_linking`), the typing of
P2 supplying `JoinsDual`. -/
theorem correctMLL_of_osequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) (h : osequent Γ (oneLinkingVehicle L)) :
    (structureOf Γ L).CorrectMLL = true := by
  have hd := joinsDual_of_osequent hL hp h
  have ho : orient Γ L = L := orient_eq_self fun e he => (hp e he).1
  have key := (correctMLL_iff_strictOneP_of_linking hL hd).mpr
  rw [ho] at key
  exact key (strictOneP_of_osequent hL hp h)

/-- **P3, the combined theorem.** Let `V` present the polarised vehicle of a linking `L` of `⊢ Γ`
whose pairs join a positive leaf, first, to a negative one. If `V ∈ ⟦⊢ Γ⟧ᵒ`, then `L` joins dual
atoms, its structure is `CorrectMLL`, and some MIX-free derivation of `⊢ Γ` has the linking `L` up
to orientation and order, its polarised vehicle presenting `V`. -/
theorem completeness {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hp : Polarised Γ L) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : osequent Γ V) :
    JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle := by
  obtain ⟨eV⟩ := hV
  have h' := osequent_of_equiv h eV
  have hd := joinsDual_of_osequent hL hp h'
  have hc := correctMLL_of_osequent hL hp h'
  have hne : Γ ≠ [] := by
    rintro rfl
    have e := linking_ne_nil hL h'
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil L e
    have := (ProofLikeStructure.mem_leafVertices hL he₀).1
    simp [ProofLikeStructure.leafVertices] at this
  obtain ⟨d, hm, hdL⟩ := exists_mixFree_derivation_of_correctMLL hne hL hd hc
  obtain ⟨e⟩ := d.oneVehicle_orient hdL
  rw [orient_eq_self fun e he => (hp e he).1] at e
  exact ⟨hd, hc, d, hm, hdL, ⟨eV.trans e.symm⟩⟩

/-- **With soundness, an equivalence**: for a linking of a nonempty `⊢ Γ` whose pairs join a
positive leaf, first, to a negative one, its polarised vehicle is in `⟦⊢ Γ⟧ᵒ` exactly when it joins
dual atoms and its structure is `CorrectMLL`. -/
theorem osequent_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hp : Polarised Γ L) :
    osequent Γ (oneLinkingVehicle L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true := by
  refine ⟨fun h => ⟨joinsDual_of_osequent hL hp h, correctMLL_of_osequent hL hp h⟩,
    fun ⟨hd, hc⟩ => ?_⟩
  have := correctMLL_osequent hne hL hd hc
  rwa [orient_eq_self fun e he => (hp e he).1] at this

/-- **Mixed pairs**: each pair joins a leaf of a positive literal and a leaf of a negative one, in
either order. The shape of a linking that joins dual atoms, indices and orientation aside. -/
def Mixed (Γ : List Formula) (L : Links) : Prop :=
  ∀ e ∈ L, ((∃ i, IsVertex Γ e.1 (.atom i)) ∧ ∃ j, IsVertex Γ e.2 (.negAtom j)) ∨
    ((∃ j, IsVertex Γ e.1 (.negAtom j)) ∧ ∃ i, IsVertex Γ e.2 (.atom i))

/-- **The orientation is recovered** for mixed pairs: a pair with its negative leaf first gives the
star `[+v(X), −u(X)]`, `+` at a negative leaf and `−` at a positive one, so neither ray has a
partner against the adapted switching test; the star is isolated, against the tree of `gen_tree`. -/
theorem polarised_of_mixed {Γ : List Formula} {L : Links} (hL : IsLinking Γ L) (hm : Mixed Γ L)
    (h : osequent Γ (oneLinkingVehicle L)) : Polarised Γ L := by
  intro e he
  rcases hm e he with h1 | ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
  · exact h1
  exfalso
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨gG, -, -⟩ := vseq_sides (fun _ => false) (rootPlacement Γ 0) hΘ
  have pV := vehicle_preTest hL (fun ℓ => !psg (rootPlacement Γ 0) ℓ)
  have hO := h.2 _ (vseq_mem (fun _ => false) (rootPlacement Γ 0))
  obtain ⟨-, hreach⟩ := gen_tree gG pV hO
  obtain ⟨k, p, v, hg⟩ := gG.cover (.address L[n].1) (leafSite hj rfl)
  have r := hreach ⟨2 * k, gl_occV (occ_of_rayRef hg)⟩
    ⟨2 * n + 1, gl_occT ((oneVehicle_occ L n).mpr hn)⟩
  obtain ⟨i', rr, ss, hd⟩ := last_link r (by simp only; omega)
  rcases gl_links gG.vside pV (a := (i', rr.index.val)) (b := (2 * n + 1, ss.index.val))
      ⟨_, _, rr.rayRef_eq, ss.rayRef_eq, hd⟩ with
    ⟨ℓ, k₁, p₁, k₂, p₂, w, t, -, h2, -, -, e⟩ | ⟨ℓ, k₁, p₁, k₂, p₂, w, t, -, -, -, e, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, rfl⟩ := e
    obtain rfl : k₂ = n := by omega
    obtain ⟨hk₂, H⟩ := oneVehicle_ray h2
    rcases H with ⟨-, e'⟩ | ⟨-, e'⟩ <;> obtain ⟨es, rfl, -⟩ := ray_inj e'
    · rw [Bool.not_not, psg_neg hj] at es; cases es
    · rw [Bool.not_not, psg_pos hi] at es; cases es
  · simp only [Prod.mk.injEq] at e
    omega

/-- **P3 with mixed pairs**: the orientation is part of the conclusion. For a linking `L` of `⊢ Γ`
with mixed pairs and `V` presenting its polarised vehicle, `V ∈ ⟦⊢ Γ⟧ᵒ` forces the positive-first
orientation (`orient Γ L = L`), dual atoms, `CorrectMLL`, and a MIX-free derivation of `⊢ Γ` with
linking `L` up to orientation and order, whose polarised vehicle presents `V`. -/
theorem completeness_mixed {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hm : Mixed Γ L) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : osequent Γ V) :
    orient Γ L = L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle := by
  obtain ⟨eV⟩ := hV
  have hp := polarised_of_mixed hL hm (osequent_of_equiv h eV)
  exact ⟨orient_eq_self fun e he => (hp e he).1, completeness hL hp ⟨eV⟩ h⟩

end Completeness


/-! ## H. Balanced sequents: the polarity is recovered

A member of `⟦⊢ Γ⟧ᵒ` carries no negative ray at a positive leaf (`no_neg_at_pos`, the sequent form
of Probe-prev `nf_all`, by Probe-prev `no_wrong_ray`). For a linking vehicle that puts every
pair's negative end at a negative leaf; if `⊢ Γ` has as many positive as negative leaves
(`Balanced`, true of every sequent with a typed linking, `balanced_of_joinsDual`), a count puts
every positive end at a positive leaf (`polarised_of_balanced`). -/

section Balanced

theorem oneOff_congr {W G : RawConstellation signature} {σ σ' : StableSite → Bool} {k p : Nat}
    {ℓ : StableSite} {w : Term signature} (h : OneOff W G σ k p ℓ w) (e : σ ℓ = σ' ℓ) :
    OneOff W G σ' k p ℓ w :=
  ⟨h.occ, by rw [← e]; exact h.at₀, by rw [← e]; exact h.siteG, h.other⟩

/-- **A one-off test of a formula, and its extensions** (the body of Probe-prev `nf_force`, for
the tests of `C`): at a positive leaf `v` of `C` of index `i`, a generic test `G`, its one-off `W`
with the ground payload `i·c` at `v`, and `W` with a ground ray `+v(q')`, `q' ≠ i·c`, appended to
the one-off star, are tests of `C`. -/
theorem formula_oneoff (C : Formula) (w : SequentVertex) {v : StableSite} {i : Nat}
    (hi : NegAt C.dual w v i) {c : Term signature} (gc : Ground c) (pc : PlainTerm c) :
    ∃ G W k p, oitests C w G ∧ GenSide G (formulaSites C w) (fun ℓ => !sg C w ℓ) ∧
      oitests C w W ∧ VSide W (formulaSites C w) (fun ℓ => !sg C w ℓ) ∧
      OneOff W G (fun ℓ => !sg C w ℓ) k p v (dot (idxTerm i) c) ∧
      ∀ q', PlainTerm q' → Ground q' → q' ≠ dot (idxTerm i) c →
        oitests C w (addRay W k (ray true v q')) := by
  obtain ⟨G, W, k, p, mG, gG, mW, vW, oW⟩ := oneoff_ground C.dual w (polOK_dual C w) hi gc pc
  rw [ointerp_dual] at mG mW
  rw [formulaSites_dual] at gG vW
  have hv : formulaSites C w v := by rw [← formulaSites_dual]; exact negAt_sites hi
  have hσv : (!sg C w v) = false := by
    have := polOK_negAt C.dual w (polOK_dual C w) v i hi
    exact this
  obtain ⟨N, hN⟩ := keys_bounded C w
  refine ⟨G, W, k, p, mG, gG, mW, vW, oW, fun q' pq' gq' hne' => ?_⟩
  have hZ : ∀ Y, ointerp C w Y → PreTest Y (formulaSites C w) (fun ℓ => !sg C w ℓ) ∧
      ∀ k p s, Y.rayRef k p ≠ some (ray ((fun ℓ => !sg C w ℓ) v) v s) := fun Y hY => by
    refine ⟨(member_facts hY hN).1, fun k p s => ?_⟩
    show Y.rayRef k p ≠ some (ray (!sg C w v) v s)
    rw [hσv]
    have hpos : negLeaf C w v = false := by
      simpa [sg] using hσv
    exact ((nf_all C).1 w).1 v hv hpos Y hY k p s
  have key := closure_mem (Z := ointerp C w) (k := k) vW gG oW.twin mG mW hZ
    (fun Y hY => oneoff_typed gG (hZ Y hY).1 (mG.2 Y hY).symm vW oW (mW.2 Y hY).symm) hv pq'
    (fun k' p' m' h => by
      have e := vW.uniq h oW.at₀
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [oW.at₀] at h
      obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h)
      exact not_unif_ground gq' (ground_idx i gc) hne')
  have hneg : negLeaf C w v = false := by simpa [sg] using hσv
  simp only [Bool.not_not, hneg, Bool.not_false] at key
  exact key

theorem negAt_dual_of_at : ∀ (C : Formula) (w : SequentVertex) (π : List Branch) {i : Nat},
    C.at? π = some (.atom i) → NegAt C.dual w (.address (w.1, w.2 ++ π)) i
  | .atom _, w, [], _, h => by cases h; exact ⟨by simp, rfl⟩
  | .negAtom _, _, [], _, h => by cases h
  | .tensor _ _, _, [], _, h => by cases h
  | .par _ _, _, [], _, h => by cases h
  | .atom _, _, _ :: _, _, h => by cases h
  | .negAtom _, _, _ :: _, _, h => by cases h
  | .tensor a _, w, .left :: π, _, h => .inl (by
      simpa [child, List.append_assoc] using negAt_dual_of_at a (child w .left) π h)
  | .tensor _ b, w, .right :: π, _, h => .inr (by
      simpa [child, List.append_assoc] using negAt_dual_of_at b (child w .right) π h)
  | .par a _, w, .left :: π, _, h => .inl (by
      simpa [child, List.append_assoc] using negAt_dual_of_at a (child w .left) π h)
  | .par _ b, w, .right :: π, _, h => .inr (by
      simpa [child, List.append_assoc] using negAt_dual_of_at b (child w .right) π h)

/-- **One-off tests of a sequent**: the formula's one-off, beside generic tests of the other
formulas. -/
theorem seq_oneoff : ∀ (Θ : Placement), PlacedApart Θ → ∀ {C : Formula} {w : SequentVertex}
    {v : StableSite} {i : Nat}, (C, w) ∈ Θ → NegAt C.dual w v i → ∀ {c : Term signature},
    Ground c → PlainTerm c →
    ∃ G W k p, oplacedTests Θ G ∧ GenSide G (placedSites Θ) (fun ℓ => !psg Θ ℓ) ∧
      oplacedTests Θ W ∧ VSide W (placedSites Θ) (fun ℓ => !psg Θ ℓ) ∧
      OneOff W G (fun ℓ => !psg Θ ℓ) k p v (dot (idxTerm i) c) ∧
      ∀ q', PlainTerm q' → Ground q' → q' ≠ dot (idxTerm i) c →
        oplacedTests Θ (addRay W k (ray true v q'))
  | [], _, _, _, _, _, hc, _, _, _, _ => by cases hc
  | (C', w') :: Θ, h, C, w, v, i, hc, hi, c, gc, pc => by
      obtain ⟨g', -, -⟩ := vseq_sides (fun _ => false) Θ h.tail
      have apart : ∀ ℓ, formulaSites C' w' ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C' w' ℓ → (!sg C' w' ℓ) = !psg ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [psg_at h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!psg Θ ℓ) = !psg ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [psg_tail h hℓ]
      rcases List.mem_cons.mp hc with e | hc
      · cases e
        obtain ⟨G, W, k, p, mG, gG, mW, vW, oW, ext⟩ := formula_oneoff _ _ hi gc pc
        have hv := negAt_sites hi
        rw [formulaSites_dual] at hv
        refine ⟨G.disjointUnion (vseq (fun _ => false) Θ), W.disjointUnion (vseq (fun _ => false) Θ),
          2 * k, p, ⟨_, _, mG, vseq_mem _ Θ, rfl⟩, ?_, ⟨_, _, mW, vseq_mem _ Θ, rfl⟩, ?_, ?_,
          fun q' pq' gq' hne' => ?_⟩
        · rw [placedSites_cons]
          exact (genSide_congr gG s₁).union (genSide_congr g' s') apart
        · rw [placedSites_cons]
          exact vside_union (vside_congr vW s₁) (vside_congr g'.vside s') apart
        · exact oneOff_congr oW.unionL (s₁ v hv)
        · rw [addRay_union]
          exact ⟨_, _, ext q' pq' gq' hne', vseq_mem _ Θ, rfl⟩
      · obtain ⟨G, W, k, p, mG, gG, mW, vW, oW, ext⟩ := seq_oneoff Θ h.tail hc hi gc pc
        have hv : placedSites Θ v :=
          ⟨(C, w), hc, by rw [← formulaSites_dual]; exact negAt_sites hi⟩
        obtain ⟨gC, -, -⟩ := vseq_sides (fun _ => false) [(C', w')]
          (List.pairwise_singleton _ _)
        have gC' : GenSide (vtest (fun _ => false) C' w') (formulaSites C' w')
            (fun ℓ => !sg C' w' ℓ) := by
          have := ((iface_allF C'.dual w' (polOK_dual C' w')).gen
            (wit_vtest (fun _ => false) C' w')).2
          rwa [formulaSites_dual] at this
        refine ⟨(vtest (fun _ => false) C' w').disjointUnion G,
          (vtest (fun _ => false) C' w').disjointUnion W, 2 * k + 1, p,
          ⟨_, _, vtest_mem _ C' w', mG, rfl⟩, ?_, ⟨_, _, vtest_mem _ C' w', mW, rfl⟩, ?_, ?_,
          fun q' pq' gq' hne' => ?_⟩
        · rw [placedSites_cons]
          exact (genSide_congr gC' s₁).union (genSide_congr gG s') apart
        · rw [placedSites_cons]
          exact vside_union (vside_congr gC'.vside s₁) (vside_congr vW s') apart
        · exact oneOff_congr oW.unionR (s' v hv)
        · rw [addRay_union_odd]
          exact ⟨_, _, vtest_mem _ C' w', ext q' pq' gq' hne', rfl⟩

/-- **No negative ray at a positive leaf**, in a member of `⟦⊢ Γ⟧ᵒ` that is a linking vehicle:
Probe-prev `no_wrong_ray`, with the generic sequent tests, their one-offs at the leaf and their
extensions as the family. -/
theorem no_neg_at_pos {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (h : osequent Γ (oneLinkingVehicle L)) {x : SequentVertex} {i : Nat}
    (hx : IsVertex Γ x (.atom i)) {k p : Nat} {q : Term signature}
    (hq : (oneLinkingVehicle L).rayRef k p = some (ray false (.address x) q)) : False := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨B, hB, hat⟩ := hx
  have hc := mem_rootPlacement_of (Γ := Γ) 0 x.1 hB
  rw [Nat.zero_add] at hc
  have hi : NegAt B.dual (x.1, []) (.address x) i := by
    have := negAt_dual_of_at B (x.1, []) x.2 hat
    simpa using this
  have hσ : (!psg (rootPlacement Γ 0) (.address x)) = false := by
    rw [psg_pos ⟨B, hB, hat⟩]; rfl
  refine no_wrong_ray (S := placedSites (rootPlacement Γ 0))
    (σ := fun ℓ => !psg (rootPlacement Γ 0) ℓ) (vehicle_preTest hL _)
    (ground_idx i (ground_idxTerm 0)) (ground_idx i (ground_idxTerm 1))
    (plain_idx i (plainTerm_idxTerm 0)) (plain_idx i (plainTerm_idxTerm 1)) (two_payloads i)
    (fun m hm => ?_) (show _ = some (ray ((fun ℓ => !psg (rootPlacement Γ 0) ℓ) (.address x))
      (.address x) q) by
        show _ = some (ray (!psg (rootPlacement Γ 0) (.address x)) (.address x) q)
        rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := payload_cases hm
  obtain ⟨G, W, k₀, p₀, mG, gG, mW, vW, oW, ext⟩ := seq_oneoff _ hΘ hc hi gc pc
  have hsign : (!(fun ℓ => !psg (rootPlacement Γ 0) ℓ) (.address x)) = true := by
    simp only [hσ, Bool.not_false]
  refine ⟨G, W, k₀, p₀, gG, h.2 _ mG, vW, oW, h.2 _ mW, fun q' pq' gq' hne' => ?_⟩
  rw [hsign]
  exact h.2 _ (ext q' pq' gq' hne')

/-- **A balanced sequent**: as many leaves of positive literals as of negative ones. -/
def Balanced (Γ : List Formula) : Prop :=
  2 * (ProofLikeStructure.leafVertices Γ 0).countP (fun x => (leafLabel Γ x).IsPositiveAtom) =
    (ProofLikeStructure.leafVertices Γ 0).length

theorem ends_length (L : Links) : (L.flatMap fun e => [e.1, e.2]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
      omega

theorem ends_countP (p : SequentVertex → Bool) (L : Links) :
    (L.flatMap fun e => [e.1, e.2]).countP p =
      L.countP (fun e => p e.1) + L.countP (fun e => p e.2) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_nil]
      omega

theorem leaf_cases {Γ : List Formula} {x : SequentVertex} (hx : IsLeaf Γ x) :
    ((leafLabel Γ x).IsPositiveAtom = true ∧ ∃ i, IsVertex Γ x (.atom i)) ∨
      ((leafLabel Γ x).IsPositiveAtom = false ∧ ∃ j, IsVertex Γ x (.negAtom j)) := by
  obtain ⟨C, hC, hCa⟩ := hx
  rw [leafLabel_of_isVertex hC]
  cases C with
  | atom i => exact .inl ⟨rfl, i, hC⟩
  | negAtom j => exact .inr ⟨rfl, j, hC⟩
  | tensor _ _ => cases hCa
  | par _ _ => cases hCa

/-- **On a balanced sequent the polarity is recovered**: every negative end is at a negative leaf
(`no_neg_at_pos`), so the positive leaves are among the positive ends, as many as the pairs. -/
theorem polarised_of_balanced {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hb : Balanced Γ) (h : osequent Γ (oneLinkingVehicle L)) : Polarised Γ L := by
  let pos : SequentVertex → Bool := fun x => (leafLabel Γ x).IsPositiveAtom
  have leaf : ∀ {x}, x ∈ (L.flatMap fun e => [e.1, e.2]) → IsLeaf Γ x := fun hx =>
    ProofLikeStructure.mem_leafVertices_iff.mp (hL.mem_iff.mp hx)
  have neg₂ : ∀ e ∈ L, pos e.2 = false ∧ ∃ j, IsVertex Γ e.2 (.negAtom j) := fun e he => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    rcases leaf_cases (leaf (List.mem_flatMap.mpr ⟨_, he, by simp⟩) : IsLeaf Γ L[n].2) with
      ⟨-, i, hi⟩ | H
    · exact (no_neg_at_pos hL h hi (oneVehicle_ref1 L hn)).elim
    · exact H
  have hcount := ends_countP pos L
  have h0 : L.countP (fun e => pos e.2) = 0 :=
    List.countP_eq_zero.mpr fun e he => by simp [(neg₂ e he).1]
  rw [h0, Nat.add_zero, List.Perm.countP_eq pos hL] at hcount
  have hlen : (ProofLikeStructure.leafVertices Γ 0).length = 2 * L.length := by
    rw [← hL.length_eq, ends_length]
  have hall : L.countP (fun e => pos e.1) = L.length := by
    have := hb
    unfold Balanced at this
    rw [hlen] at this
    change 2 * (ProofLikeStructure.leafVertices Γ 0).countP pos = _ at this
    omega
  intro e he
  refine ⟨?_, (neg₂ e he).2⟩
  rcases leaf_cases (leaf (List.mem_flatMap.mpr ⟨_, he, by simp⟩) : IsLeaf Γ e.1) with
    ⟨-, H⟩ | ⟨hf, -⟩
  · exact H
  · have := List.countP_eq_length.mp hall e he
    simp only [pos] at this
    rw [hf] at this
    cases this

/-- **Every sequent with a typed linking is balanced**, in particular every provable one: each pair
joins one positive and one negative leaf. -/
theorem balanced_of_joinsDual {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) : Balanced Γ := by
  let pos : SequentVertex → Bool := fun x => (leafLabel Γ x).IsPositiveAtom
  have one : ∀ e ∈ L, (pos e.1 = true ∧ pos e.2 = false) ∨ (pos e.1 = false ∧ pos e.2 = true) :=
    fun e he => by
      obtain ⟨C, h₁, hC, h₂⟩ := hd e he
      simp only [pos, leafLabel_of_isVertex h₁, leafLabel_of_isVertex h₂]
      cases C with
      | atom i => exact .inl ⟨rfl, rfl⟩
      | negAtom i => exact .inr ⟨rfl, rfl⟩
      | tensor _ _ => cases hC
      | par _ _ => cases hC
  have hsum : ∀ M : Links, (∀ e ∈ M, (pos e.1 = true ∧ pos e.2 = false) ∨
      (pos e.1 = false ∧ pos e.2 = true)) →
      M.countP (fun e => pos e.1) + M.countP (fun e => pos e.2) = M.length := by
    intro M hM
    induction M with
    | nil => rfl
    | cons e M ih =>
        simp only [List.countP_cons, List.length_cons]
        have := ih fun e' he' => hM e' (List.mem_cons_of_mem _ he')
        rcases hM e List.mem_cons_self with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> omega
  unfold Balanced
  rw [← (List.Perm.countP_eq pos hL), ends_countP, hsum L one, ← hL.length_eq, ends_length]

/-- **P3 for balanced sequents, with no hypothesis on the linking's polarity.** For a linking `L`
of a balanced `⊢ Γ` and `V` presenting its polarised vehicle, `V ∈ ⟦⊢ Γ⟧ᵒ` forces the
positive-first orientation, dual atoms, `CorrectMLL`, and a MIX-free derivation of `⊢ Γ` with
linking `L` up to orientation and order, whose polarised vehicle presents `V`. Every sequent with a
typed linking is balanced (`balanced_of_joinsDual`). -/
theorem completeness_balanced {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hb : Balanced Γ) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : osequent Γ V) :
    orient Γ L = L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle := by
  obtain ⟨eV⟩ := hV
  have hp := polarised_of_balanced hL hb (osequent_of_equiv h eV)
  exact ⟨orient_eq_self fun e he => (hp e he).1, completeness hL hp ⟨eV⟩ h⟩

/-- `Γp = ⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀`, the earlier study's polarity case, balanced. -/
abbrev Γp : List Formula := [.tensor (.atom 0) (.negAtom 0), .par (.negAtom 0) (.atom 0)]

theorem Γp_balanced : Balanced Γp := by unfold Balanced; decide

/-- **Calibration: (V0) rejects every linking of `Γp` that pairs its two leaves `X₀`**, in any
orientation, though #337's `StrictOne` accepts the crossed one (the earlier study's
`Lx_strictOne_p`, `Lx_untyped_p`): a member would join dual atoms (`completeness_balanced`). -/
theorem Γp_rejected {L : Links} (hL : IsLinking Γp L)
    (he : ((0, [.left]), (1, [.right])) ∈ L ∨ ((1, [.right]), (0, [.left])) ∈ L) :
    ¬ osequent Γp (oneLinkingVehicle L) := fun h => by
  obtain ⟨-, hd, -⟩ := completeness_balanced hL Γp_balanced ⟨.refl _⟩ h
  rcases he with he | he <;>
    obtain ⟨C, ⟨B, hB, hC⟩, -, ⟨B', hB', hC'⟩⟩ := hd _ he <;>
    cases hB <;> cases hB' <;> cases hC <;> cases hC'

end Balanced

end TranscendentalSyntax.MLL.ProbeV0Completeness
