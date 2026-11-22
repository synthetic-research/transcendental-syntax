import Probe.V0SoundnessScope
import Probe.MLLSequentPartitions
import Probe.OrientedSolving

/-!
# Probe (experiment only, #58 C3): cut-free MLL soundness in `𝒰ᵒ`

For every MIX-free cut-free derivation `d : Derivation Γ` of the library's calculus, its polarised
vehicle (`Derivation.oneVehicle`, one wire `[+s_u(X), −s_v(X)]` for each axiom link) lies in
`⟦⊢ Γ⟧ᵒ` (`osequent`), in the reconstructed objective-instance universe `𝒰ᵒ`
(`sequent_osequent`). This is route (a′) of `research/c3/notes/c3-v0-soundness-scope.md`: a
partition half, a payload half, and the class count.

**G2, the sequent frame** (`twoSided_vt`, `seqTest_facts`, `vehicle_vside`). For a test `T` of
`⊢ Γ` (a pretensor of one test of each formula, `oplacedTests`), `V ⊎ T` is two-sided in the sense
of `ProbeV0Partitions.TwoSided`:
- `V` is a vehicle side at the leaf sites of `⊢ Γ` with the member signs of the placement (`psg`):
  each link `(u, v)` joins a positive leaf `u` of `Xᵢ` to a negative leaf `v` of `Xᵢ^⊥`
  (`links_lit`), and the ends of the linking are distinct (#315's `IsLinking`);
- `T` is a test side there (`PreTest`, one formula at a time, the formulas' sites apart);
- no link inside `T` (`PreTest.free`), none inside `V`, and every vehicle payload is the variable
  `X`, which unifies with every payload.
So the link graph of `V ⊎ T` is the bipartite multigraph of `V`'s star partition, the axiom
partition (`vehicle_blocks`), and `T`'s, a union of one partition in `W(Cᵢ)^⊥` for each formula
(`test_orth`, `blocks_union`): a test partition of the placement (`TestFamily`).

**The partition half** is `ProbeMLLSequentPartitions.linking_tree` (G1): the two partitions form
a tree, so `V ⊎ T` is acyclic and every star reaches every star (`TwoSided.acyclic`,
`TwoSided.reach`, every star holding a site: `test_holds`).

**The payload half** is `ProbeOrientedSolving.solve_oriented` (G4), with the positive rays as
inputs and, as admissible values at a leaf of `Xᵢ` or `Xᵢ^⊥`, the ground plain `i·g`:
- a test star is free at its positive rays (`test_free`): `free_seq`, from each formula's
  `free_test_ground` (G3), at a global ground assignment `g` that extends the values the star
  receives (different stars use different `g`), and these values agree at a site, the test side
  having one ray of each sign per site;
- a wire `[+u(X), −v(X)]` passes the value it receives at `u` to `v`, the link being typed
  (`wire_free`);
- every link joins a positive ray to a negative one (`posRef_orient`), at one site
  (`admRef_trans`).

**G5, the class count** (`union_oneClass`): `tree_singleClass` gives exactly one class, so
`V ⊎ T ∈ 𝒰ᵒ` with one class, and `V ∈ ⟦⊢ Γ⟧ᵒ`.

**Checks** (§G). Membership is invariant under presentation (`osequent_of_equiv`).
- `ProbeV0Tree.typed_osequent` and `ProbeV0Nested.nested_osequent` are the theorem at `dc` and `dN`
  (`typed_osequent_seq`, `nested_osequent_seq`).
- G6: the η-expanded derivation of `⊢ C, C^⊥` (`etaDer`) has a vehicle presenting
  `idVehicle C r₀ (swapRel 0 1)` (`eta_vehicle`: star by star in leaf order, a wire's rays
  exchanged at the negative leaves), so identity soundness for every `C` is an instance
  (`identity_osequent_seq`).
- G7, proof nets (`correctMLL_osequent`): a linking of a nonempty `⊢ Γ` joining dual atoms whose
  structure is `CorrectMLL` has its oriented polarised vehicle in `⟦⊢ Γ⟧ᵒ`, through the library's
  MLL sequentialisation (`exists_mixFree_derivation_of_correctMLL`).

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`) with a site-only
selection, narrower than ES2022's objective fragment after Def 2.2; counting classes, the library's
ray-injective execution, #292's linear base, stable sites. Cut-free, MIX-free MLL without units;
soundness only. Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0) is experimental; (c),
syntactic typing under `JoinsDual`, stays the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0SequentSoundness

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident ProbeV0Contraction ProbeV0Partitions
  ProbeV0SoundnessScope LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples
open ProbeMLLPartitions (Part IsPart Tree Forest Connected Orth Wit)
open ProbeMLLSequentPartitions (linkPart TestFamily linking_tree placed_keys_bounded)
open ProbeOrientedSolving (HasPartner Solves solve_oriented)

/-! ## A. Signs and literals of a placement -/

section Placement

/-- **The member signs of a placement**: `+` at the positive leaves, `−` at the negative ones
(`sg` of each formula; `true` off the sites). -/
def psg : Placement → StableSite → Bool
  | [] => fun _ => true
  | (C, w) :: Θ => fun ℓ => sg C w ℓ && psg Θ ℓ

/-- **The literal at a site of a placement.** -/
def PLit (Θ : Placement) (ℓ : StableSite) (L : Formula) : Prop :=
  ∃ c ∈ Θ, ∃ v, LitAt c.1 c.2 ℓ L v

/-- **The atom index at a site of a placement**: the site is a leaf of `Xᵢ` or of `Xᵢ^⊥`. -/
def AtomAt (Θ : Placement) (ℓ : StableSite) (i : Nat) : Prop :=
  PLit Θ ℓ (.atom i) ∨ PLit Θ ℓ (.negAtom i)

theorem sg_off {C : Formula} {w : SequentVertex} {ℓ : StableSite} (h : ¬ formulaSites C w ℓ) :
    sg C w ℓ = true := by
  simp only [sg, negLeaf_off C w ℓ h, Bool.not_false]

theorem psg_off : ∀ (Θ : Placement) {ℓ : StableSite}, ¬ placedSites Θ ℓ → psg Θ ℓ = true
  | [], _, _ => rfl
  | (C, w) :: Θ, ℓ, h => by
      rw [placedSites_cons] at h
      show (sg C w ℓ && psg Θ ℓ) = true
      rw [sg_off fun h' => h (.inl h'), psg_off Θ fun h' => h (.inr h'), Bool.true_and]

/-- **The member sign of a placement at a site is its formula's.** -/
theorem psg_at : ∀ {Θ : Placement}, PlacedApart Θ → ∀ {c : Formula × SequentVertex}
    {ℓ : StableSite}, c ∈ Θ → formulaSites c.1 c.2 ℓ → psg Θ ℓ = sg c.1 c.2 ℓ
  | [], _, _, _, hc, _ => by cases hc
  | (C, w) :: Θ, h, c, ℓ, hc, hl => by
      show (sg C w ℓ && psg Θ ℓ) = _
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [psg_off Θ fun ⟨d, hd, hl'⟩ => h.head d hd ℓ (formulaSites_below _ _ hl)
          (formulaSites_below _ _ hl'), Bool.and_true]
      · rw [sg_off fun h' => h.head c hc ℓ (formulaSites_below _ _ h') (formulaSites_below _ _ hl),
          Bool.true_and]
        exact psg_at h.tail hc hl

/-- **On the sites of the tail, the sign is the tail's.** -/
theorem psg_tail {C : Formula} {w : SequentVertex} {Θ : Placement} (h : PlacedApart ((C, w) :: Θ))
    {ℓ : StableSite} (hl : placedSites Θ ℓ) : psg ((C, w) :: Θ) ℓ = psg Θ ℓ := by
  show (sg C w ℓ && psg Θ ℓ) = psg Θ ℓ
  obtain ⟨d, hd, hl'⟩ := hl
  rw [sg_off fun h' => h.head d hd ℓ (formulaSites_below _ _ h') (formulaSites_below _ _ hl'),
    Bool.true_and]

/-- **At most one entry of an apart placement holds a site.** -/
theorem entry_unique : ∀ {Θ : Placement}, PlacedApart Θ → ∀ {c c' : Formula × SequentVertex}
    {ℓ : StableSite}, c ∈ Θ → c' ∈ Θ → formulaSites c.1 c.2 ℓ → formulaSites c'.1 c'.2 ℓ → c = c'
  | [], _, _, _, _, hc, _, _, _ => by cases hc
  | d :: Θ, h, c, c', ℓ, hc, hc', hl, hl' => by
      have hd := h.head
      rcases List.mem_cons.mp hc with e | m
      · rcases List.mem_cons.mp hc' with e' | m'
        · exact e.trans e'.symm
        · subst e
          exact (hd c' m' ℓ (formulaSites_below _ _ hl) (formulaSites_below _ _ hl')).elim
      · rcases List.mem_cons.mp hc' with e' | m'
        · subst e'
          exact (hd c m ℓ (formulaSites_below _ _ hl') (formulaSites_below _ _ hl)).elim
        · exact entry_unique h.tail m m' hl hl'

/-- **A leaf carries one literal.** -/
theorem litAt_unique : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L L' : Formula}
    {v v' : SequentVertex}, LitAt C w ℓ L v → LitAt C w ℓ L' v' → L = L'
  | .atom _, _, _, _, _, _, _, ⟨rfl, _, _⟩, ⟨rfl, _, _⟩ => rfl
  | .negAtom _, _, _, _, _, _, _, ⟨rfl, _, _⟩, ⟨rfl, _, _⟩ => rfl
  | .tensor a b, w, ℓ, _, _, _, _, h, h' => by
      rcases h with h | h <;> rcases h' with h' | h'
      · exact litAt_unique h h'
      · exact (formulaSites_apart a b w ℓ (litAt_sites h) (litAt_sites h')).elim
      · exact (formulaSites_apart a b w ℓ (litAt_sites h') (litAt_sites h)).elim
      · exact litAt_unique h h'
  | .par a b, w, ℓ, _, _, _, _, h, h' => by
      rcases h with h | h <;> rcases h' with h' | h'
      · exact litAt_unique h h'
      · exact (formulaSites_apart a b w ℓ (litAt_sites h) (litAt_sites h')).elim
      · exact (formulaSites_apart a b w ℓ (litAt_sites h') (litAt_sites h)).elim
      · exact litAt_unique h h'

theorem plit_unique {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite} {L L' : Formula}
    (h : PLit Θ ℓ L) (h' : PLit Θ ℓ L') : L = L' := by
  obtain ⟨c, hc, v, hl⟩ := h
  obtain ⟨c', hc', v', hl'⟩ := h'
  obtain rfl : c = c' := entry_unique hΘ hc hc' (litAt_sites hl) (litAt_sites hl')
  exact litAt_unique hl hl'

theorem atomAt_unique {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite} {i i' : Nat}
    (h : AtomAt Θ ℓ i) (h' : AtomAt Θ ℓ i') : i = i' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · cases plit_unique hΘ h h'; rfl
  · cases plit_unique hΘ h h'
  · cases plit_unique hΘ h h'
  · cases plit_unique hΘ h h'; rfl

theorem plit_sites {Θ : Placement} {ℓ : StableSite} {L : Formula} (h : PLit Θ ℓ L) :
    placedSites Θ ℓ :=
  let ⟨c, hc, _, hl⟩ := h
  ⟨c, hc, litAt_sites hl⟩

/-- **The member sign at a leaf is its literal's.** -/
theorem psg_lit {Θ : Placement} (hΘ : PlacedApart Θ) {ℓ : StableSite} {L : Formula}
    (h : PLit Θ ℓ L) : psg Θ ℓ = litSign L := by
  obtain ⟨c, hc, v, hl⟩ := h
  rw [psg_at hΘ hc (litAt_sites hl), sg, litAt_negLeaf hl, Bool.not_not]

theorem plit_mono {Θ Θ' : Placement} (hs : ∀ c ∈ Θ, c ∈ Θ') {ℓ : StableSite} {L : Formula}
    (h : PLit Θ ℓ L) : PLit Θ' ℓ L :=
  let ⟨c, hc, v, hl⟩ := h
  ⟨c, hs c hc, v, hl⟩

theorem plit_children {A B C : Formula} {w : SequentVertex} {Θ : Placement}
    (hC : C = .par A B ∨ C = .tensor A B) {ℓ : StableSite} {L : Formula}
    (h : PLit ((A, child w .left) :: (B, child w .right) :: Θ) ℓ L) :
    PLit ((C, w) :: Θ) ℓ L := by
  obtain ⟨c, hc, v, hl⟩ := h
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · exact ⟨(C, w), List.mem_cons_self, v, by rcases hC with rfl | rfl <;> exact .inl hl⟩
  · exact ⟨(C, w), List.mem_cons_self, v, by rcases hC with rfl | rfl <;> exact .inr hl⟩
  · exact ⟨c, List.mem_cons_of_mem _ hc, v, hl⟩

/-- **Each axiom link joins a positive leaf of `Xᵢ` to a negative leaf of `Xᵢ^⊥`**, at sites of
the placement. By induction on the derivation (cf. #321's `links_typed` and `links_first_atom`). -/
theorem links_lit : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ e ∈ d.links Θ,
      ∃ i, PLit Θ (.address e.1) (.atom i) ∧ PLit Θ (.address e.2) (.negAtom i)
  | _, .ax i, Θ, hΘ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        intro e he
        simp only [Derivation.links, List.mem_singleton] at he
        subst he
        exact ⟨i, ⟨_, List.mem_cons_self, u, rfl, rfl, rfl⟩,
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, v, rfl, rfl, rfl⟩⟩
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        obtain ⟨i, h₁, h₂⟩ := links_lit d _ (by simp [hΘ]) e he
        exact ⟨i, plit_children (.inl rfl) h₁, plit_children (.inl rfl) h₂⟩
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        have sub₁ : ∀ c ∈ (A, child w .left) :: Θ.take Γ.length,
            c ∈ (A, child w .left) :: (B, child w .right) :: Θ := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hc))
        have sub₂ : ∀ c ∈ (B, child w .right) :: Θ.drop Γ.length,
            c ∈ (A, child w .left) :: (B, child w .right) :: Θ := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_drop hc))
        rcases List.mem_append.mp he with he | he
        · obtain ⟨i, h₁, h₂⟩ := links_lit d₁ _
            (by simp only [List.map_cons, map_fst_take hΘ]) e he
          exact ⟨i, plit_children (.inr rfl) (plit_mono sub₁ h₁),
            plit_children (.inr rfl) (plit_mono sub₁ h₂)⟩
        · obtain ⟨i, h₁, h₂⟩ := links_lit d₂ _
            (by simp only [List.map_cons, map_fst_drop hΘ]) e he
          exact ⟨i, plit_children (.inr rfl) (plit_mono sub₂ h₁),
            plit_children (.inr rfl) (plit_mono sub₂ h₂)⟩
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ => by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, h₁, h₂⟩ := links_lit d₁ _ (map_fst_take hΘ) e he
        exact ⟨i, plit_mono (fun _ => List.mem_of_mem_take) h₁,
          plit_mono (fun _ => List.mem_of_mem_take) h₂⟩
      · obtain ⟨i, h₁, h₂⟩ := links_lit d₂ _ (map_fst_drop hΘ) e he
        exact ⟨i, plit_mono (fun _ => List.mem_of_mem_drop) h₁,
          plit_mono (fun _ => List.mem_of_mem_drop) h₂⟩
  | _, .exch Γ d, Θ, hΘ => fun e he => by
      obtain ⟨i, h₁, h₂⟩ := links_lit d _ (by rw [map_swapAt, hΘ, swapAt_append]) e he
      have hs : ∀ c ∈ swapAt Γ.length Θ, c ∈ Θ := fun c => (swapAt_perm Γ.length Θ).mem_iff.mp
      exact ⟨i, plit_mono hs h₁, plit_mono hs h₂⟩

end Placement

/-! ## B. The tests of a placement -/

section Tests

theorem blocks_empty (s : StableSite → Bool) :
    blocks (emptyConstellation signature) s = ProbeMLLSequentPartitions.empty :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨_, ⟨_, _, h⟩, _⟩ => by simp [empty_ref] at h, False.elim⟩

/-- **A test of a placement is located at its sites.** -/
theorem seqTest_loc : ∀ (Θ : Placement) {T : RawConstellation signature}, oplacedTests Θ T →
    OLocated (placedSites Θ) T
  | [], _, rfl => fun _ _ _ h => by simp [empty_ref] at h
  | (C, w) :: Θ, _, ⟨T₁, T', hT₁, hT', rfl⟩ => fun n p x hx => by
      rcases gl_ref (V := T₁) (T := T') hx with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact (hT₁.1.2 _ _ _ hx).mono fun ℓ h => ⟨(C, w), List.mem_cons_self, h⟩
      · exact (seqTest_loc Θ hT' _ _ _ hx).mono
          (placedSites_mono fun _ hc => List.mem_cons_of_mem _ hc)

/-- **The tests of a placement** (G2): a test `T` of `⊢ Θ`, a pretensor of one test of each
formula, is a test side at the placement's sites with its member signs (`PreTest`, from each
formula's by `Iface.tests`, the formulas' sites apart); it is in `𝒰ᵒ`; its partition of the
test-sign rays is a test partition of the placement (`TestFamily`: each formula's in `W(C)^⊥` by
`test_orth`, `blocks_union`); and each of its stars holds a test-sign ray (`test_holds`). -/
theorem seqTest_facts {N : Nat} : ∀ (Θ : Placement) {T : RawConstellation signature},
    PlacedApart Θ → (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → oplacedTests Θ T →
      PreTest T (placedSites Θ) (psg Θ) ∧ OU (placedSites Θ) T ∧
        TestFamily N Θ (blocks T fun ℓ => !psg Θ ℓ) ∧
        ∀ k, (T k).isSome → ∃ ℓ, Holds T (fun ℓ => !psg Θ ℓ) k ℓ
  | [], _, _, _, rfl => by
      refine ⟨preTest_empty, empty_OU _, blocks_empty _, fun k hk => ?_⟩
      simp [emptyConstellation] at hk
  | (C, w) :: Θ, _, h, hN, ⟨T₁, T', hT₁, hT', rfl⟩ => by
      obtain ⟨pT', uT', fT', sT'⟩ :=
        seqTest_facts Θ h.tail (fun ℓ hℓ => hN ℓ (placedSites_mono
          (fun _ hc => List.mem_cons_of_mem _ hc) ℓ hℓ)) hT'
      have hσ : PolOK (sg C w) C w := polOK_aux _ C w fun _ _ => rfl
      have pT₁ : PreTest T₁ (formulaSites C w) (sg C w) := ((ifaceC C w).tests hT₁).1
      have apart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C w ℓ → psg ((C, w) :: Θ) ℓ = sg C w ℓ :=
        fun _ hℓ => psg_at h List.mem_cons_self hℓ
      have s' : ∀ ℓ, placedSites Θ ℓ → psg ((C, w) :: Θ) ℓ = psg Θ ℓ :=
        fun _ hℓ => psg_tail h hℓ
      have hNC : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N :=
        fun ℓ hℓ => hN ℓ ⟨(C, w), List.mem_cons_self, hℓ⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact PreTest.union (preTest_congr pT₁ s₁) (preTest_congr pT' s') apart
          fun ℓ hℓ => by rw [placedSites_cons]; exact hℓ
      · rw [placedSites_cons]
        exact OU_disjointUnion hT₁.1 uT' apart
      · rw [blocks_union, blocks_congr pT₁.loc (s := fun ℓ => !psg ((C, w) :: Θ) ℓ)
            (s' := fun ℓ => !sg C w ℓ) (fun ℓ hℓ => congrArg (!·) (s₁ ℓ hℓ)),
          blocks_congr pT'.loc (s := fun ℓ => !psg ((C, w) :: Θ) ℓ) (s' := fun ℓ => !psg Θ ℓ)
            (fun ℓ hℓ => congrArg (!·) (s' ℓ hℓ))]
        exact ⟨_, _, isPart_blocks ⟨pT₁.uniq⟩, fun ℓ hℓ => blocks_loc pT₁.loc hℓ,
          test_orth hσ hNC hT₁, fT', rfl⟩
      · intro k hk
        rcases gl_occ (V := T₁) (T := T') hk with ⟨e, hk⟩ | ⟨e, hk⟩
        · obtain ⟨ℓ, p, t, ht⟩ := test_holds hσ hT₁ hk
          refine ⟨ℓ, p, t, ?_⟩
          rw [show k = 2 * (k / 2) by omega, gl_refV]
          show _ = some (ray (!psg _ ℓ) ℓ t)
          rw [s₁ ℓ (loc_ray pT₁.loc ht).2]
          exact ht
        · obtain ⟨ℓ, p, t, ht⟩ := sT' _ hk
          refine ⟨ℓ, p, t, ?_⟩
          rw [show k = 2 * (k / 2) + 1 by omega, gl_refT]
          show _ = some (ray (!psg _ ℓ) ℓ t)
          rw [s' ℓ (loc_ray pT'.loc ht).2]
          exact ht

end Tests

/-! ## C. The polarised vehicle -/

section Vehicle

theorem oneVehicle_ref (L : List (SequentVertex × SequentVertex)) (k p : Nat) :
    (oneLinkingVehicle L).rayRef k p = (L[k]?).bind fun e =>
      if p = 0 then some (ray true (.address e.1) X)
      else if p = 1 then some (ray false (.address e.2) X) else none := by
  unfold RawConstellation.rayRef oneLinkingVehicle RawConstellation.ofList
  rw [List.getElem?_map]
  cases L[k]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.bind_some, oneLinkStar, binaryStar]
    rcases Nat.lt_or_ge p 2 with hp | hp
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
    · simp [show ¬ p < 2 by omega, show p ≠ 0 by omega, show p ≠ 1 by omega]

theorem oneVehicle_occ (L : List (SequentVertex × SequentVertex)) (k : Nat) :
    ((oneLinkingVehicle L) k).isSome ↔ k < L.length := by
  unfold oneLinkingVehicle RawConstellation.ofList
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge k L.length with h | h
  · rw [List.getElem?_eq_getElem h]; simp [h]
  · rw [List.getElem?_eq_none h]; simp; omega

theorem oneVehicle_support (L : List (SequentVertex × SequentVertex)) :
    (oneLinkingVehicle L).SupportBelow L.length := fun n hn => (oneVehicle_occ L n).mp hn

/-- **The rays of the polarised vehicle**: at star `k`, `+s_u(X)` at `0` and `−s_v(X)` at `1`, for
the `k`-th link `(u, v)`. -/
theorem oneVehicle_ray {L : List (SequentVertex × SequentVertex)} {k p : Nat} {x : Term signature}
    (h : (oneLinkingVehicle L).rayRef k p = some x) :
    ∃ hk : k < L.length, (p = 0 ∧ x = ray true (.address L[k].1) X) ∨
      (p = 1 ∧ x = ray false (.address L[k].2) X) := by
  rw [oneVehicle_ref] at h
  rcases Nat.lt_or_ge k L.length with hk | hk
  · rw [List.getElem?_eq_getElem hk] at h
    simp only [Option.bind_some] at h
    refine ⟨hk, ?_⟩
    by_cases p0 : p = 0
    · simp only [p0, ↓reduceIte, Option.some.injEq] at h
      exact .inl ⟨p0, h.symm⟩
    · by_cases p1 : p = 1
      · simp only [p0, ↓reduceIte] at h
        simp only [p1, ↓reduceIte, Option.some.injEq] at h
        exact .inr ⟨p1, h.symm⟩
      · simp only [p0, p1, ↓reduceIte] at h; cases h
  · rw [List.getElem?_eq_none hk] at h; cases h

theorem oneVehicle_ref0 (L : List (SequentVertex × SequentVertex)) {k : Nat} (hk : k < L.length) :
    (oneLinkingVehicle L).rayRef k 0 = some (ray true (.address L[k].1) X) := by
  rw [oneVehicle_ref, List.getElem?_eq_getElem hk]; rfl

theorem oneVehicle_ref1 (L : List (SequentVertex × SequentVertex)) {k : Nat} (hk : k < L.length) :
    (oneLinkingVehicle L).rayRef k 1 = some (ray false (.address L[k].2) X) := by
  rw [oneVehicle_ref, List.getElem?_eq_getElem hk]; rfl

variable {Γ : List Formula}

/-- **The ends of a derivation's linking are distinct** (#315's `IsLinking`). -/
theorem linking_nodup (d : Derivation Γ) : (d.linking.flatMap fun e => [e.1, e.2]).Nodup :=
  d.isLinking.nodup_iff.mpr (ProofLikeStructure.leafVertices_nodup Γ 0)

theorem linking_lit (d : Derivation Γ) {k : Nat} (hk : k < d.linking.length) :
    ∃ i, PLit (rootPlacement Γ 0) (.address d.linking[k].1) (.atom i) ∧
      PLit (rootPlacement Γ 0) (.address d.linking[k].2) (.negAtom i) :=
  links_lit d _ (map_fst_rootPlacement Γ 0) _ (List.getElem_mem hk)

/-- **The vehicle is a vehicle side** at the leaf sites of `⊢ Γ`, with the member signs: each link
joins a positive leaf to a negative one (`links_lit`), and the linking's ends are distinct. -/
theorem vehicle_vside (d : Derivation Γ) :
    VSide d.oneVehicle (placedSites (rootPlacement Γ 0)) (psg (rootPlacement Γ 0)) := by
  have hΘ := rootPlacement_apart Γ 0
  have hnd := linking_nodup d
  refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} hx hx' => ?_⟩
  · obtain ⟨hk, H⟩ := oneVehicle_ray hx
    obtain ⟨i, h₁, h₂⟩ := linking_lit d hk
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, X, plit_sites h₁, plainTerm_X, by rw [psg_lit hΘ h₁]; rfl⟩
    · exact ⟨_, X, plit_sites h₂, plainTerm_X, by rw [psg_lit hΘ h₂]; rfl⟩
  · obtain ⟨hk, H⟩ := oneVehicle_ray hx
    obtain ⟨hk', H'⟩ := oneVehicle_ray hx'
    have e₁ : (p = 0 ∧ ℓ = .address d.linking[k].1) ∨ (p = 1 ∧ ℓ = .address d.linking[k].2) :=
      H.imp (fun ⟨a, b⟩ => ⟨a, (ray_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (ray_inj b).2.1⟩)
    have e₂ : (p' = 0 ∧ ℓ = .address d.linking[k'].1) ∨ (p' = 1 ∧ ℓ = .address d.linking[k'].2) :=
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


theorem vehicle_holds_iff (d : Derivation Γ) {k : Nat} {ℓ : StableSite} :
    Holds d.oneVehicle (psg (rootPlacement Γ 0)) k ℓ ↔
      ∃ hk : k < d.linking.length, ℓ = .address d.linking[k].1 ∨ ℓ = .address d.linking[k].2 := by
  have hΘ := rootPlacement_apart Γ 0
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hk, H⟩ := oneVehicle_ray h
    exact ⟨hk, H.imp (fun ⟨_, b⟩ => (ray_inj b).2.1) (fun ⟨_, b⟩ => (ray_inj b).2.1)⟩
  · rintro ⟨hk, rfl | rfl⟩
    · obtain ⟨i, h₁, -⟩ := linking_lit d hk
      refine ⟨0, X, ?_⟩
      rw [psg_lit hΘ h₁]
      exact oneVehicle_ref0 _ hk
    · obtain ⟨i, -, h₂⟩ := linking_lit d hk
      refine ⟨1, X, ?_⟩
      rw [psg_lit hΘ h₂]
      exact oneVehicle_ref1 _ hk

/-- **The vehicle's star partition is the axiom partition** of the linking. -/
theorem vehicle_blocks (d : Derivation Γ) :
    blocks d.oneVehicle (psg (rootPlacement Γ 0)) = linkPart d.linking :=
  funext fun x => funext fun y => propext
    ⟨fun ⟨_, hx, hy⟩ => by
      obtain ⟨hk, hx⟩ := (vehicle_holds_iff d).mp hx
      obtain ⟨hk', hy⟩ := (vehicle_holds_iff d).mp hy
      exact ⟨_, List.getElem_mem hk, hx, hy⟩,
    fun ⟨e, he, hx, hy⟩ => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact ⟨k, (vehicle_holds_iff d).mpr ⟨hk, hx⟩, (vehicle_holds_iff d).mpr ⟨hk, hy⟩⟩⟩

/-- **Every star of the vehicle holds a site.** -/
theorem vehicle_holds (d : Derivation Γ) :
    ∀ k, (d.oneVehicle k).isSome → ∃ ℓ, Holds d.oneVehicle (psg (rootPlacement Γ 0)) k ℓ :=
  fun k hk => ⟨_, (vehicle_holds_iff d).mpr ⟨(oneVehicle_occ _ k).mp hk, .inl rfl⟩⟩

/-- **Every vehicle payload is the variable `X`.** -/
theorem vehicle_payload (d : Derivation Γ) {k p : Nat} {x : Term signature}
    (h : d.oneVehicle.rayRef k p = some x) : ∃ b ℓ, x = ray b ℓ X :=
  let ⟨_, H⟩ := oneVehicle_ray h
  H.elim (fun ⟨_, e⟩ => ⟨_, _, e⟩) (fun ⟨_, e⟩ => ⟨_, _, e⟩)

/-- **A derivation has a link**, at every placement of its conclusions. -/
theorem links_ne_nil : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → d.links Θ ≠ []
  | _, .ax _, Θ, hΘ => by
      match Θ, hΘ with
      | [(_, _), (_, _)], _ => exact List.cons_ne_nil _ _
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        exact links_ne_nil d ((A, child w .left) :: (B, child w .right) :: Θ) (by simp [hΘ.2])
  | _, .tensor (A := A) (Γ := Γ) d₁ _, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        exact List.append_ne_nil_of_left_ne_nil (links_ne_nil d₁ ((A, child w .left) :: Θ.take Γ.length)
          (by simp only [List.map_cons, map_fst_take hΘ.2])) _
  | _, .mix (Γ := Γ) d₁ _, Θ, hΘ =>
      List.append_ne_nil_of_left_ne_nil (links_ne_nil d₁ _ (map_fst_take hΘ)) _
  | _, .exch Γ d, Θ, hΘ => links_ne_nil d _ (by rw [map_swapAt, hΘ, swapAt_append])

theorem linking_occ (d : Derivation Γ) : ∃ o, (d.oneVehicle o).isSome :=
  ⟨0, (oneVehicle_occ _ 0).mpr (List.length_pos_iff.mpr
    (links_ne_nil d _ (map_fst_rootPlacement Γ 0)))⟩

end Vehicle

/-! ## D. The two-sided frame (G2) and the orientation -/

section Frame

variable {V T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The vehicle and a test make a two-sided constellation** (`ProbeV0Partitions.TwoSided`), with
the member signs on `V` and the test signs on `T`: the links are the vehicle's ray and the test's
opposite ray at one site (`gl_links`), dual because the vehicle's payloads are variables. -/
theorem twoSided_vt {N : Nat} (hV : VSide V S σ)
    (hX : ∀ {k p : Nat} {x : Term signature}, V.rayRef k p = some x → ∃ b ℓ, x = ray b ℓ X)
    (hT : PreTest T S σ) (hN : ∀ ℓ, S ℓ → ℓ.key < N) : TwoSided V T σ (fun ℓ => !σ ℓ) N where
  uA := ⟨hV.uniq⟩
  uB := ⟨hT.uniq⟩
  links := fun h => by
    rcases gl_links hV hT h with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ |
      ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inr ⟨rfl, rfl⟩⟩
  dual := fun {ℓ _ _ _ _ w t} hv ht => by
    obtain ⟨b, ℓ', e⟩ := hX hv
    obtain ⟨-, -, rfl⟩ := ray_inj e
    exact vt_dual hV hT hv ht (unif_X t)
  keyA := fun ⟨_, _, h⟩ => hN _ (vray_plain hV h).2.1
  keyB := fun ⟨_, _, h⟩ => hN _ (loc_ray hT.loc h).2

/-- **A linked ray of the test has the test sign.** -/
theorem linked_test (hV : VSide V S σ) (hT : PreTest T S σ) {j q : Nat} {x : Term signature}
    (hx : T.rayRef j q = some x) (hp : HasPartner (Gl V T) selectStable (2 * j + 1, q)) :
    ∃ ℓ t, x = ray (!σ ℓ) ℓ t := by
  obtain ⟨b, hb⟩ := hp
  rcases gl_links hV hT hb with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, e1, -⟩ |
    ⟨ℓ, k, p, k', p', w, t, h1, h2, -, -, e2⟩
  · simp only [Prod.mk.injEq] at e1
    omega
  · simp only [Prod.mk.injEq] at e2
    obtain ⟨e, rfl⟩ := e2
    obtain rfl : j = k' := by omega
    rw [hx] at h2
    exact ⟨ℓ, t, Option.some.inj h2⟩

/-- **The inputs**: the positive rays. -/
def PosRef (Φ : RawConstellation signature) (a : Nat × Nat) : Prop :=
  ∃ ℓ t, Φ.rayRef a.1 a.2 = some (ray true ℓ t)

/-- **The admissible values at a reference** of a placement `Θ`: for a ray at a leaf of `Xᵢ` or
`Xᵢ^⊥`, its underlying term with a ground plain payload `i·g`. -/
def AdmRef (Θ : Placement) (Φ : RawConstellation signature) (a : Nat × Nat) (u : Term signature) :
    Prop :=
  ∃ b ℓ t i g, Φ.rayRef a.1 a.2 = some (ray b ℓ t) ∧ AtomAt Θ ℓ i ∧ Ground g ∧ PlainTerm g ∧
    u = .app (.plain ℓ.colour) (fun _ => dot (idxTerm i) g)

/-- **Every link joins an input to an output**: dual objective rays have opposite signs. -/
theorem posRef_orient {Φ : RawConstellation signature} (hl : OLocated S Φ) {a b : Nat × Nat}
    (h : Φ.LinkedRefs selectStable a b) : PosRef Φ a ↔ ¬ PosRef Φ b := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_obj (hl _ _ _ hx) (hl _ _ _ hy) hd
  constructor
  · rintro ⟨ℓ₁, t₁, h₁⟩ ⟨ℓ₂, t₂, h₂⟩
    have e₁ := (ray_inj (Option.some.inj (hx.symm.trans h₁))).1
    have e₂ := (ray_inj (Option.some.inj (hy.symm.trans h₂))).1
    rw [e₁] at e₂
    exact absurd e₂ (by decide)
  · intro h
    cases c
    · exact absurd ⟨ℓ, s, hy⟩ h
    · exact ⟨ℓ, t, hx⟩

/-- **An admissible value at one end of a link is admissible at the other**: the two rays are at
one site. -/
theorem admRef_trans {Θ : Placement} {Φ : RawConstellation signature} (hl : OLocated S Φ)
    {a b : Nat × Nat} (h : Φ.LinkedRefs selectStable a b) {u : Term signature}
    (hu : AdmRef Θ Φ a u) : AdmRef Θ Φ b u := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_obj (hl _ _ _ hx) (hl _ _ _ hy) hd
  obtain ⟨b', ℓ', t', i, g, h', hi, hg, hgp, rfl⟩ := hu
  obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj (hx.symm.trans h'))
  exact ⟨_, _, _, i, g, hy, hi, hg, hgp, rfl⟩

end Frame

/-! ## E. Freedom: the payload half -/

section Freedom

theorem ground_dot_right {a r : Term signature} (h : Ground (dot a r)) : Ground r := fun θ =>
  (dot_inj ((subst_dot θ a r).symm.trans (h θ))).2

theorem plain_dot_right {a r : Term signature} (h : PlainTerm (dot a r)) : PlainTerm r := by
  unfold dot at h
  cases h with
  | app _ _ hargs => simpa using hargs ⟨1, by decide⟩

/-- **A test of a placement is free at its negative leaves** (G3 for sequents): for every ground
plain `g`, one substitution per star sends each of its rays of the test sign at a leaf `ℓ` to
`RayVal g ℓ L` for the leaf's literal `L`: `i·g ℓ` at a leaf of `Xᵢ^⊥`, a ground plain `i·r` at a
leaf of `Xᵢ`. Each formula's test by `free_test_ground` (G3), the stars of the pretensor indexed
apart. -/
theorem free_seq {g : StableSite → Term signature} (hg : ∀ ℓ, Ground (g ℓ))
    (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∀ (Θ : Placement) {T : RawConstellation signature}, PlacedApart Θ → oplacedTests Θ T →
      ∃ κ : Nat → Nat → Term signature, ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
        T.rayRef k p = some (ray (!psg Θ ℓ) ℓ t) →
          ∃ L, PLit Θ ℓ L ∧ RayVal g ℓ L (Term.subst (κ k) t) ∧
            Ground (Term.subst (κ k) t) ∧ PlainTerm (Term.subst (κ k) t)
  | [], _, _, rfl => ⟨fun _ => Term.var, fun h => by simp [empty_ref] at h⟩
  | (C, w) :: Θ, _, h, ⟨T₁, T', hT₁, hT', rfl⟩ => by
      obtain ⟨κ₁, hκ₁⟩ := free_test_ground C w hT₁ hg hgp
      obtain ⟨κ', hκ'⟩ := free_seq hg hgp Θ h.tail hT'
      have pT₁ : PreTest T₁ (formulaSites C w) (sg C w) := ((ifaceC C w).tests hT₁).1
      have lT' := seqTest_loc Θ hT'
      refine ⟨fun n => if n % 2 = 0 then κ₁ (n / 2) else κ' (n / 2), fun {k p ℓ t} ht => ?_⟩
      rcases gl_ref (V := T₁) (T := T') ht with ⟨e, ht⟩ | ⟨e, ht⟩
      · have hℓ := (loc_ray pT₁.loc ht).2
        rw [psg_at h List.mem_cons_self hℓ] at ht
        obtain ⟨L, v, hl, hr⟩ := hκ₁ ht
        simp only [e, ↓reduceIte]
        exact ⟨L, ⟨(C, w), List.mem_cons_self, v, hl⟩, hr⟩
      · have hℓ := (loc_ray lT' ht).2
        rw [psg_tail h hℓ] at ht
        obtain ⟨L, hl, hr⟩ := hκ' ht
        simp only [show k % 2 ≠ 0 by omega, ↓reduceIte]
        exact ⟨L, plit_mono (fun _ hc => List.mem_cons_of_mem _ hc) hl, hr⟩

theorem litSign_false {L : Formula} (h : (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i)
    (hs : litSign L = false) : ∃ i, L = .negAtom i :=
  h.elim (fun ⟨_, e⟩ => by subst e; cases hs) id

theorem litSign_true {L : Formula} (h : (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i)
    (hs : litSign L = true) : ∃ i, L = .atom i :=
  h.resolve_right fun ⟨_, e⟩ => by subst e; cases hs

theorem plit_literal {Θ : Placement} {ℓ : StableSite} {L : Formula} (h : PLit Θ ℓ L) :
    (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i :=
  let ⟨_, _, _, hl⟩ := h
  litAt_literal hl

variable {Γ : List Formula}

/-- **A wire is free at its input**: `[+u(X), −v(X)]`, for a link `(u, v)` from a leaf of `Xᵢ` to
one of `Xᵢ^⊥`, passes the value `i·g` it receives at `u` to `v`, and with no partner at `u` it
gives `i·0` at `v`. -/
theorem wire_free (d : Derivation Γ) {T : RawConstellation signature} {j : Nat}
    (hj : j < d.linking.length) (f : Nat → Term signature)
    (hf : ∀ q, PosRef (Gl d.oneVehicle T) (2 * j, q) →
      HasPartner (Gl d.oneVehicle T) selectStable (2 * j, q) →
        AdmRef (rootPlacement Γ 0) (Gl d.oneVehicle T) (2 * j, q) (f q)) :
    ∃ θ, Solves (Gl d.oneVehicle T) selectStable (PosRef (Gl d.oneVehicle T))
      (AdmRef (rootPlacement Γ 0) (Gl d.oneVehicle T)) (2 * j) f θ := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨i₀, h₁, h₂⟩ := linking_lit d hj
  have r0 : (Gl d.oneVehicle T).rayRef (2 * j) 0 = some (ray true (.address d.linking[j].1) X) :=
    (gl_refV j 0).trans (oneVehicle_ref0 _ hj)
  have r1 : (Gl d.oneVehicle T).rayRef (2 * j) 1 = some (ray false (.address d.linking[j].2) X) :=
    (gl_refV j 1).trans (oneVehicle_ref1 _ hj)
  have rr : ∀ {q : Nat} {x : Term signature}, (Gl d.oneVehicle T).rayRef (2 * j) q = some x →
      (q = 0 ∧ x = ray true (.address d.linking[j].1) X) ∨
        (q = 1 ∧ x = ray false (.address d.linking[j].2) X) :=
    fun h => (oneVehicle_ray ((gl_refV j _).symm.trans h)).2
  -- the value the wire passes
  obtain ⟨g, hg, hgp, hfg⟩ : ∃ g : Term signature, Ground g ∧ PlainTerm g ∧
      (HasPartner (Gl d.oneVehicle T) selectStable (2 * j, 0) →
        f 0 = .app (.plain (StableSite.address d.linking[j].1).colour)
          (fun _ => dot (idxTerm i₀) g)) := by
    by_cases hp : HasPartner (Gl d.oneVehicle T) selectStable (2 * j, 0)
    · obtain ⟨b, ℓ, t, i, g, h, hi, hg, hgp, e⟩ := hf 0 ⟨_, _, r0⟩ hp
      obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj (r0.symm.trans h))
      obtain rfl : i = i₀ := atomAt_unique hΘ hi (.inl h₁)
      exact ⟨g, hg, hgp, fun _ => e⟩
    · exact ⟨idxTerm 0, ground_idxTerm 0, plainTerm_idxTerm 0, fun h => (hp h).elim⟩
  refine ⟨fun _ => dot (idxTerm i₀) g, fun q x hx hq hp => ?_, fun p x hx hq _ => ?_⟩
  · rcases rr hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [subst_underlying_ray _ _ _ plainTerm_X, hfg hp]
      rfl
    · obtain ⟨ℓ, t, h⟩ := hq
      exact absurd (ray_inj (Option.some.inj (r1.symm.trans h))).1 (by decide)
  · rcases rr hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨_, _, r0⟩ hq
    · exact ⟨false, _, X, i₀, g, r1, .inr h₂, hg, hgp, by
        rw [subst_underlying_ray _ _ _ plainTerm_X]; rfl⟩

/-- **A test star is free at its inputs**: whatever admissible values `i·g` its positive rays
receive, one substitution matches them and gives a ground plain `i·r` at its linked negative
rays (`free_seq` at a ground assignment extending the values received; the received values at one
site agree, by the test side's one ray per site and sign). -/
theorem test_free {Θ : Placement} (hΘ : PlacedApart Θ) {V T : RawConstellation signature}
    (hV : VSide V (placedSites Θ) (psg Θ)) (hT : oplacedTests Θ T)
    (pT : PreTest T (placedSites Θ) (psg Θ)) (j : Nat) (f : Nat → Term signature)
    (hf : ∀ q, PosRef (Gl V T) (2 * j + 1, q) → HasPartner (Gl V T) selectStable (2 * j + 1, q) →
      AdmRef Θ (Gl V T) (2 * j + 1, q) (f q)) :
    ∃ θ, Solves (Gl V T) selectStable (PosRef (Gl V T)) (AdmRef Θ (Gl V T)) (2 * j + 1) f θ := by
  classical
  -- the prescribed ground payload at each site, from the values the star receives
  let Pre : StableSite → Term signature → Prop := fun ℓ g' => Ground g' ∧ PlainTerm g' ∧
    ∃ q t i, T.rayRef j q = some (ray true ℓ t) ∧
      HasPartner (Gl V T) selectStable (2 * j + 1, q) ∧ AtomAt Θ ℓ i ∧
        f q = .app (.plain ℓ.colour) (fun _ => dot (idxTerm i) g')
  let g : StableSite → Term signature := fun ℓ =>
    if h : ∃ g', Pre ℓ g' then h.choose else idxTerm 0
  have hgs : ∀ ℓ (h : ∃ g', Pre ℓ g'), Pre ℓ (g ℓ) := fun ℓ h => by
    show Pre ℓ (if h : ∃ g', Pre ℓ g' then h.choose else idxTerm 0)
    rw [dite_eq_left h]
    exact h.choose_spec
  have hg : ∀ ℓ, Ground (g ℓ) := fun ℓ => by
    by_cases h : ∃ g', Pre ℓ g'
    · exact (hgs ℓ h).1
    · show Ground (if h : ∃ g', Pre ℓ g' then h.choose else idxTerm 0)
      rw [dite_eq_right h]
      exact ground_idxTerm 0
  have hgp : ∀ ℓ, PlainTerm (g ℓ) := fun ℓ => by
    by_cases h : ∃ g', Pre ℓ g'
    · exact (hgs ℓ h).2.1
    · show PlainTerm (if h : ∃ g', Pre ℓ g' then h.choose else idxTerm 0)
      rw [dite_eq_right h]
      exact plainTerm_idxTerm 0
  obtain ⟨κ, hκ⟩ := free_seq hg hgp Θ hΘ hT
  refine ⟨κ j, fun q x hx hq hp => ?_, fun p x hx hq hp => ?_⟩
  · have hxT : T.rayRef j q = some x := (gl_refT j q).symm.trans hx
    obtain ⟨ℓ, t, hq'⟩ := hq
    obtain rfl : x = ray true ℓ t := Option.some.inj (hx.symm.trans hq')
    obtain ⟨ℓ', t', e'⟩ := linked_test hV pT hxT hp
    obtain ⟨hsign, rfl, rfl⟩ := ray_inj e'
    have hxT' : T.rayRef j q = some (ray (!psg Θ ℓ) ℓ t) := by rw [← hsign]; exact hxT
    have pt : PlainTerm t := (loc_ray pT.loc hxT).1
    obtain ⟨L, hL, hr, -, -⟩ := hκ hxT'
    have hs : litSign L = false := by
      rw [← psg_lit hΘ hL]
      cases e : psg Θ ℓ
      · rfl
      · rw [e] at hsign; cases hsign
    obtain ⟨iL, rfl⟩ := litSign_false (plit_literal hL) hs
    -- the value received at `ℓ` is the prescribed one
    obtain ⟨b, ℓ₂, t₂, i, g', h', hi, hg', hgp', hfq⟩ := hf q ⟨ℓ, t, hq'⟩ hp
    obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj (hq'.symm.trans h'))
    obtain ⟨-, -, q'', t'', i'', h'', -, hi'', hf''⟩ := hgs ℓ ⟨g', hg', hgp', q, t, i, hxT, hp, hi, hfq⟩
    have e := pT.uniq hxT' (show T.rayRef j q'' = some (ray (!psg Θ ℓ) ℓ t'') by rw [← hsign]; exact h'')
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    obtain rfl : i'' = iL := atomAt_unique hΘ hi'' (.inr hL)
    show Term.subst (κ j) (Term.underlying (ray true ℓ t)) = f q
    rw [subst_underlying_ray _ _ _ pt, hf'']
    exact congrArg _ (funext fun _ => hr)
  · have hxT : T.rayRef j p = some x := (gl_refT j p).symm.trans hx
    obtain ⟨ℓ, t, rfl⟩ := linked_test hV pT hxT hp
    have pt : PlainTerm t := (loc_ray pT.loc hxT).1
    have hsign : psg Θ ℓ = true := by
      cases e : psg Θ ℓ
      · rw [e] at hx; exact absurd ⟨ℓ, t, hx⟩ hq
      · rfl
    obtain ⟨L, hL, hr, hgr, hpr⟩ := hκ hxT
    have hs : litSign L = true := by rw [← psg_lit hΘ hL, hsign]
    obtain ⟨iL, rfl⟩ := litSign_true (plit_literal hL) hs
    obtain ⟨r, hr⟩ := hr
    rw [hr] at hgr hpr
    exact ⟨_, ℓ, t, iL, r, hx, .inl hL, ground_dot_right hgr, plain_dot_right hpr, by
      rw [subst_underlying_ray _ _ _ pt, hr]⟩

end Freedom

/-! ## F. The class count (G5), and soundness -/

section Soundness

variable {Γ : List Formula}

/-- **Each test of `⊢ Γ` with the vehicle of a MIX-free derivation has exactly one class**, in
`𝒰ᵒ` (G5). `V ⊎ T` is two-sided (`twoSided_vt`, `seqTest_facts`); its partitions, the axiom
partition and a test partition of the root placement, form a tree (`linking_tree`, G1), so it is
acyclic and connected (`TwoSided.acyclic`, `TwoSided.reach`); the stars are free with the
positive rays as inputs (`wire_free`, `test_free`), so one substitution per star solves its links
(`solve_oriented`, G4); and `tree_singleClass` counts one class. -/
theorem union_oneClass (d : Derivation Γ) (hm : d.MixFree) {T : RawConstellation signature}
    (hT : oplacedTests (rootPlacement Γ 0) T) :
    OOneAt (placedSites (rootPlacement Γ 0)) d.oneVehicle T := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨N, hN⟩ := placed_keys_bounded (rootPlacement Γ 0)
  have hV := vehicle_vside d
  obtain ⟨pT, uT, fT, sT⟩ := seqTest_facts (rootPlacement Γ 0) hΘ hN hT
  have H := twoSided_vt hV (vehicle_payload d) pT hN
  have ht := linking_tree d hm hN fT
  rw [← vehicle_blocks d] at ht
  have hac := H.acyclic ht.forest
  have hreach := H.reach ht.connected (vehicle_holds d) sT
  have hone : (Gl d.oneVehicle T).AtMostOnePartner selectStable := gl_partner hV pT
  have hl : OLocated (placedSites (rootPlacement Γ 0)) (Gl d.oneVehicle T) := gl_loc hV pT
  obtain ⟨NT, hNT⟩ := uT.1.1
  have hsupp := supp_union (oneVehicle_support d.linking) hNT
  have hfree : ∀ k, ((Gl d.oneVehicle T) k).isSome → ∀ f : Nat → Term signature,
      (∀ q, PosRef (Gl d.oneVehicle T) (k, q) → HasPartner (Gl d.oneVehicle T) selectStable (k, q) →
        AdmRef (rootPlacement Γ 0) (Gl d.oneVehicle T) (k, q) (f q)) →
      ∃ θ, Solves (Gl d.oneVehicle T) selectStable (PosRef (Gl d.oneVehicle T))
        (AdmRef (rootPlacement Γ 0) (Gl d.oneVehicle T)) k f θ := by
    intro k hk f hf
    rcases gl_occ (V := d.oneVehicle) (T := T) hk with ⟨e, hk⟩ | ⟨e, hk⟩
    · rw [show k = 2 * (k / 2) by omega] at hf ⊢
      exact wire_free d ((oneVehicle_occ _ _).mp hk) f hf
    · rw [show k = 2 * (k / 2) + 1 by omega] at hf ⊢
      exact test_free hΘ hV hT pT (k / 2) f hf
  obtain ⟨κ, hκ⟩ := solve_oriented hsupp hone hac (PosRef (Gl d.oneVehicle T))
    (AdmRef (rootPlacement Γ 0) (Gl d.oneVehicle T)) (fun _ _ h => posRef_orient hl h)
    (fun _ _ h _ _ hu => admRef_trans hl h hu) hfree
  obtain ⟨o, ho⟩ := linking_occ d
  obtain ⟨hsc, hfin⟩ := tree_singleClass hsupp hone hκ hac (gl_occV ho) (hreach ⟨_, gl_occV ho⟩)
  exact ⟨⟨⟨⟨_, hsupp⟩, hone, hfin⟩, hl⟩, hsc⟩

/-- **Cut-free MLL soundness in `𝒰ᵒ`.** For every MIX-free cut-free derivation `d` of `⊢ Γ`, its
polarised vehicle (one wire `[+s_u(X), −s_v(X)]` per axiom link) lies in `⟦⊢ Γ⟧ᵒ`: it is in `𝒰ᵒ`
at the leaf sites, and it has exactly one correct saturated class with every test of `⊢ Γ`. -/
theorem sequent_osequent (d : Derivation Γ) (hm : d.MixFree) : osequent Γ d.oneVehicle :=
  ⟨OU_vside (vehicle_vside d) (oneVehicle_support d.linking),
    fun _ hT => (union_oneClass d hm hT).symm⟩

end Soundness

/-! ## G. Checks: the earlier instances, identity soundness, proof nets -/

section Checks

/-- **Membership of `⟦⊢ Γ⟧ᵒ` is invariant under presentation.** -/
theorem osequent_of_equiv {Γ : List Formula} {V V' : RawConstellation signature}
    (h : osequent Γ V) (e : V.PresentationEquiv V') : osequent Γ V' :=
  ⟨h.1.of_equiv (fun _ h => h) e, fun T hT =>
    (h.2 T hT).of_equiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion e) fun _ h => h⟩

/-- **`ProbeV0Tree.typed_osequent`, again**: the theorem at `dc`, whose vehicle is `typedV`. -/
theorem typed_osequent_seq : osequent Γc typedV := dc_vehicle ▸ sequent_osequent dc dc_mixFree

/-- **`ProbeV0Nested.nested_osequent`, again**: the theorem at `dN`, whose vehicle is `typedN`. -/
theorem nested_osequent_seq : osequent Γn typedN := dN_vehicle ▸ sequent_osequent dN dN_mixFree

/-- **The η-expanded derivation of `⊢ C, C^⊥`**: an axiom at an atom; at `⊗`, the tensor of the two
expansions, then the par of the duals; at `⅋`, the tensor of the exchanged expansions, then the
par; exchanges bring the active formulas first. -/
def etaDer : (C : Formula) → Derivation [C, C.dual]
  | .atom i => .ax i
  | .negAtom i => .exch [] (.ax i)
  | .tensor a b => .exch [] (.par (.exch [a.dual] (.exch [] (.tensor (etaDer a) (etaDer b)))))
  | .par a b => .par (.exch [a] (.exch [] (.tensor (.exch [] (etaDer a)) (.exch [] (etaDer b)))))

theorem etaDer_mixFree : ∀ C : Formula, (etaDer C).MixFree
  | .atom _ => trivial
  | .negAtom _ => trivial
  | .tensor a b => ⟨etaDer_mixFree a, etaDer_mixFree b⟩
  | .par a b => ⟨etaDer_mixFree a, etaDer_mixFree b⟩

/-- **The η-expansion's links**: one per leaf, the address in `C` with the address in `C^⊥`, the
atom first. -/
def etaLinks : Formula → SequentVertex → SequentVertex → List (SequentVertex × SequentVertex)
  | .atom _, w, w' => [(w, w')]
  | .negAtom _, w, w' => [(w', w)]
  | .tensor a b, w, w' =>
      etaLinks a (child w .left) (child w' .left) ++ etaLinks b (child w .right) (child w' .right)
  | .par a b, w, w' =>
      etaLinks a (child w .left) (child w' .left) ++ etaLinks b (child w .right) (child w' .right)

theorem etaDer_links : ∀ (C : Formula) (w w' : SequentVertex),
    (etaDer C).links [(C, w), (C.dual, w')] = etaLinks C w w'
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor a b, w, w' => by
      show (etaDer a).links [(a, child w .left), (a.dual, child w' .left)] ++
        (etaDer b).links [(b, child w .right), (b.dual, child w' .right)] = _
      rw [etaDer_links a, etaDer_links b]
      rfl
  | .par a b, w, w' => by
      show (etaDer a).links [(a, child w .left), (a.dual, child w' .left)] ++
        (etaDer b).links [(b, child w .right), (b.dual, child w' .right)] = _
      rw [etaDer_links a, etaDer_links b]
      rfl

/-- **The η-expansion's polarised vehicle presents the identity vehicle**: star by star in the order
of the leaves, with a wire's two rays exchanged at the negative leaves. -/
theorem eta_equiv {ρ : SiteRelocation} {σ : StableSite → Bool} : ∀ (C : Formula)
    {w w' : SequentVertex}, Moves ρ w w' → PolOK σ C w →
      (oneLinkingVehicle (etaLinks C w w')).PresentationEquivalent
        (RawConstellation.ofList ((leaves C w).map fun ℓ =>
          binaryStar (ray (σ ℓ) ℓ X) (ray (!σ ℓ) (ρ.map ℓ) X)))
  | .atom _, w, w', hm, hσ => by
      refine ⟨ofListSingle (RawStar.VariantMap.ofEq ?_)⟩
      show oneLinkStar w w' = binaryStar (ray (σ (.address w)) (.address w) X)
        (ray (!σ (.address w)) (ρ.map (.address w)) X)
      rw [hσ, hm.self]
      rfl
  | .negAtom _, w, w', hm, hσ => by
      refine ⟨ofListSingle ((binaryStar_swap _ _).trans (RawStar.VariantMap.ofEq ?_))⟩
      show binaryStar (stableRay false (.address w)) (stableRay true (.address w')) =
        binaryStar (ray (σ (.address w)) (.address w) X)
          (ray (!σ (.address w)) (ρ.map (.address w)) X)
      rw [hσ, hm.self]
      rfl
  | .tensor a b, w, w', hm, ⟨ha, hb⟩ => by
      obtain ⟨e₁⟩ := eta_equiv a (hm.child .left) ha
      obtain ⟨e₂⟩ := eta_equiv b (hm.child .right) hb
      show Nonempty ((oneLinkingVehicle (_ ++ _)).PresentationEquiv
        (RawConstellation.ofList ((leaves a (child w .left) ++ leaves b (child w .right)).map _)))
      rw [List.map_append]
      exact ⟨(oneLinkingVehicle_append _ _).trans
        ((e₁.disjointUnion e₂).trans (RawConstellation.ofListAppend _ _).symm)⟩
  | .par a b, w, w', hm, ⟨ha, hb⟩ => by
      obtain ⟨e₁⟩ := eta_equiv a (hm.child .left) ha
      obtain ⟨e₂⟩ := eta_equiv b (hm.child .right) hb
      show Nonempty ((oneLinkingVehicle (_ ++ _)).PresentationEquiv
        (RawConstellation.ofList ((leaves a (child w .left) ++ leaves b (child w .right)).map _)))
      rw [List.map_append]
      exact ⟨(oneLinkingVehicle_append _ _).trans
        ((e₁.disjointUnion e₂).trans (RawConstellation.ofListAppend _ _).symm)⟩

/-- **The η-derivation's vehicle presents `idVehicle C r₀ (swapRel 0 1)`** (G6). -/
theorem eta_vehicle (C : Formula) :
    (etaDer C).oneVehicle.PresentationEquivalent (idVehicle C r₀ (swapRel 0 1)) := by
  show (oneLinkingVehicle ((etaDer C).links [(C, r₀), (C.dual, r₁)])).PresentationEquivalent _
  rw [etaDer_links]
  exact eta_equiv C moves_swap (polOK_aux _ C r₀ fun _ _ => rfl)

/-- **Identity soundness for every `C` is an instance** (G6): `identity_osequent_fused` and
`identity_osequent_all`, through the η-expanded derivation. -/
theorem identity_osequent_seq (C : Formula) :
    osequent [C, C.dual] (idVehicle C r₀ (swapRel 0 1)) :=
  let ⟨e⟩ := eta_vehicle C
  osequent_of_equiv (sequent_osequent (etaDer C) (etaDer_mixFree C)) e

/-- **Proof nets** (G7). For a nonempty `⊢ Γ` and a linking `L` of its leaves joining dual atoms
whose structure is `CorrectMLL`, the polarised vehicle of `L`, oriented atom first, lies in
`⟦⊢ Γ⟧ᵒ`: the library's MLL sequentialisation gives a MIX-free derivation with that linking up to
orientation and order (`exists_mixFree_derivation_of_correctMLL`), whose vehicle presents it
(`Derivation.oneVehicle_orient`). -/
theorem correctMLL_osequent {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hd : ProofLikeStructure.JoinsDual Γ L) (hc : (structureOf Γ L).CorrectMLL = true) :
    osequent Γ (oneLinkingVehicle (orient Γ L)) := by
  obtain ⟨d, hm, hdL⟩ := exists_mixFree_derivation_of_correctMLL hne hL hd hc
  obtain ⟨e⟩ := d.oneVehicle_orient hdL
  exact osequent_of_equiv (sequent_osequent d hm) e

end Checks

end TranscendentalSyntax.MLL.ProbeV0SequentSoundness
