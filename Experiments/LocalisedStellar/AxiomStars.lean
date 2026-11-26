import Experiments.LocalisedStellar.GeneralisedAxioms

/-!
# The localised stellar model: the stars of a G-derivation's axioms, and the interpretation

**The stars of the axioms, relocated** (`GDeriv.axStars`), by recursion on a derivation, with
relocations and namings only: no execution and no `hMGU`. They describe cut-free derivations; the
cut branch is a placeholder (see `GDeriv.axStars`).
- an axiom gives its star, `gStar e`;
- ⅋ relocates by the relocation of `par_mem`, the first two roots to the children of the root `0`;
- ⊗ gives the union of the two premises relocated: the left one with `A` at the left child of the
  root `0` and `Γ` at the roots from `1` (`tensorRelLeft`), the right one with `B` at the right
  child and `Δ` at the roots from `|Γ| + 1` (`tensorRelRight`);
- exchange names by the exchange, as the interpretation does (`homAct`).

The net of a derivation (`GDeriv.net`, in `LocalisedStellar.DerivationNets`), built with no
relocation at all, is a presentation of these stars (Proposition I there).

**Stellar interpretation: the interpretation is the stars of the axioms**
(`GDeriv.interp_eq_axStars`). For every cut-free derivation `d`, `d.axStars` is a sign-tested arrow
whose class is the interpretation: `(isSignTestedArrow_closed hMGU).laws.cls h = d.interp hMGU`, an
equality in Shulman's hom-set, so up to `~ps`.
- **From the tensor rule** (`GDeriv.interp_axStars`): the axiom, ⅋ and exchange cases are literal;
  the ⊗ case is the tensor rule on representatives (`TensorRule`), through the representative of
  `tensorHom` on classes (`tensorRep`, `tensorHom_cls`).
- **The tensor rule holds** (`tensorRule`): the representative of the ⊗ rule, the tensor's arrow
  composed with the two premises and then named by `tensorIso`, is, up to `~ps`, the union of the
  two premises relocated. In three steps, with `n = |Γ|`:
  - the cut on `A` (`tensorCut_left`): `repComp_renamed` names the two members, the tensor's arrow
    at the roots `n`, `n + 3`, `n + 1` (`named_tensorArrow`). The wires of `B` are a bystander
    (`wiredCut_bystander_right`), and the wires of `A` an identity on the right (`comp_identity`);
  - the cut on `B` (`tensorCut_right`): the same, with `f` relocated as the bystander
    (`wiredCut_bystander_left`), after the first composite is replaced by its `~ps` form
    (`PlainSiteEquivalent.wiredCut`). The naming of the second member moves the relocated `f`
    entry by entry, its child address at the tensor's root included (`moves_getElem?`,
    `movesBelow_path'`, `movesPlacement_zipIdx`);
  - the naming by `tensorIso` (`tensorIso_pos`), entry by entry again, down to `tensorRelLeft` and
    `tensorRelRight`; the two parts commute in the union.
- **The bystander** (`wiredCut_bystander_right`, `wiredCut_bystander_left`): in a wired cut, a part
  of the second member with no ray at its interface stays as it is, up to presentation, on either
  side of the union.

`hMGU` is explicit wherever a composite is, as the first explicit argument: the bystander lemmas,
`tensorRep`, `TensorRule`, `tensorHom_cls`, `GDeriv.interp_axStars`, `tensorCut_left`,
`tensorCut_right`, `tensorRule` and `GDeriv.interp_eq_axStars`. `GDeriv.axStars` and the
relocations take none.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7161743151, for the reduction to the tensor rule, and
issuecomment-7162125320, for the tensor rule). The composites of `tensorHom`, through
`repComp_renamed`, with the bystander lemma and the unit law, then the namings down to the two
relocations.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GeneralisedAxioms`, `LocalisedStellar.ArrowStarPolycategory`,
`LocalisedStellar.GradedStarPolycategory`, `LocalisedStellar.UnitLaws`,
`LocalisedStellar.ContractionLocality` and `LocalisedStellar.StarPolycategoryLaws`, through their
theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/PolycategoryInterpStars.lean` and `Probe/PolycategoryTensorRule.lean`, of branch
`research/c3-v0-multiplicative` at d10a4f5, with `map_idx_rootsAt` of the probe
`Probe/PolycategoryStar.lean` (the same branch), which the earlier packages did not port. They are
unchanged but for these:
- the names: `moves_zipIdx` is `movesPlacement_zipIdx`, after `main`'s `MovesPlacement`
  (`movesBelow_path'` keeps its name, as `main` has `movesBelow`); `SignTestedOver` is
  `IsSignTestedArrow` and `compRep` is `repComp`; and the probes' names of `main`'s lemmas are
  `main`'s (`gStar_isSignTestedArrow`, `tensorArrow_isSignTestedArrow`,
  `isSignTestedArrow_erasedEquivalent`, `frozenContraction_congr`, `exists_movesPlacement_apart`);
- `main`'s `Hom`, `homAct`, `ClosedClass.act_mem`, `ClosedClass.isArrow` and `repComp_mem` take
  `hMGU` as their first explicit argument, where the probes' have it implicit;
- in the proofs, `main`'s forms: `MovesPlacement.relocate_comp_eq` for the probes'
  `IsArrow.relocate_relocate`, `PlainSiteEquivalent.wiredCut` for `comp_congr`, and core's
  `List.zipIdx_map_fst` for `map_fst_zipIdx`;
- three docstrings and a section heading no longer name research labels; thirteen lines are
  rewrapped.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The statements
are about cut-free derivations, and the interpretation is an equality of `~ps`-classes.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The indices of a placement of roots -/

section Indices

/-- **The indices of the placement of an indexed list.** -/
theorem map_idx_rootsAt (l : List (Formula × Nat)) :
    (rootsAt l).map (fun c => c.2.1) = l.map Prod.snd := by
  simp only [rootsAt, List.map_map]
  rfl

end Indices

/-! ## The stars of the axioms, relocated -/

section Stars

/-- **The tensor's left relocation**: `A` to the left child of the root `0`, `Γ` at the roots
from `1`. -/
noncomputable abbrev tensorRelLeft (A : Formula) (Γ : List Formula) : SiteRelocation :=
  moveRel (rootPlacement (A :: Γ) 0) ((A, child (0, []) .left) :: rootPlacement Γ 1)

/-- **The tensor's right relocation**: `B` to the right child of the root `0`, `Δ` at the roots
from `|Γ| + 1`. -/
noncomputable abbrev tensorRelRight (B : Formula) (Γ Δ : List Formula) : SiteRelocation :=
  moveRel (rootPlacement (B :: Δ) 0) ((B, child (0, []) .right) :: rootPlacement Δ (Γ.length + 1))

/-- **The stars of the axioms of a derivation, each relocated to its leaves.** This describes
cut-free derivations only: the definition is total, but its cut branch returns only the left
premise's stars. That branch is a placeholder, never to be read as the static interpretation of a
derivation with cuts; the static treatment of cuts is package 8's. The statements here are about
cut-free derivations. -/
noncomputable def GDeriv.axStars : {Γ : List Formula} → GDeriv Γ → RawConstellation signature
  | _, .ax e _ => gStar e
  | _, .par (A := A) (B := B) (Γ := Γ) d =>
      (moveRel (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ)).relocate d.axStars
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d d' =>
      ((tensorRelLeft A Γ).relocate d.axStars).disjointUnion
        ((tensorRelRight B Γ Δ).relocate d'.axStars)
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d => named (exchIso Γ A B Δ).pos d.axStars
  | _, .cut d _ => d.axStars

end Stars

/-! ## The bystander of a wired cut -/

section Bystander

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {X W P : RawConstellation signature}

/-- **A bystander on the right**: a part of the second member with no ray at the second interface
passes through the wired cut, up to presentation. -/
theorem wiredCut_bystander_right (hP : P.NoSelectedRay (siteColours (formulaSites A v))) :
    (wiredCut hMGU A w v X (W.disjointUnion P)).PresentationEquivalent
      ((wiredCut hMGU A w v X W).disjointUnion P) := by
  obtain ⟨a⟩ := frozenContraction_congr hMGU (L := formulaSites A v)
    ⟨(RawConstellation.disjointUnion_assoc _ W P).symm⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion_right hMGU
    (X := (frozenCut hMGU (formulaSites A w) X
      (wiring A w v)).disjointUnion W) hP
  exact ⟨a.trans b⟩

/-- **A bystander on the left** of the second member: the same, up to presentation. -/
theorem wiredCut_bystander_left (hP : P.NoSelectedRay (siteColours (formulaSites A v))) :
    (wiredCut hMGU A w v X (P.disjointUnion W)).PresentationEquivalent
      ((wiredCut hMGU A w v X W).disjointUnion P) := by
  obtain ⟨a⟩ := frozenContraction_congr hMGU (L := formulaSites A v)
    ⟨(RawConstellation.PresentationEquiv.refl _).disjointUnion
      (RawConstellation.disjointUnion_comm P W)⟩
  obtain ⟨b⟩ := wiredCut_bystander_right hMGU (A := A) (w := w) (v := v) (X := X) (W := W) hP
  exact ⟨a.trans b⟩

end Bystander

/-! ## The naming of the tensor rule -/

section TensorIso

/-- **The naming of `tensorIso`**: `Δ` to the roots from `|Γ| + 1`, `Γ` to those from `1`, and the
tensor to the root `0`. -/
theorem tensorIso_pos (A B : Formula) (Γ Δ : List Formula) :
    (tensorIso A B Γ Δ).pos = Δ.zipIdx (Γ.length + 1) ++ Γ.zipIdx 1 ++ [(.tensor A B, 0)] := by
  have hΓ := ListIso.zipIdx_map_renameBy Γ [] (Γ.zipIdx 1)
    ([(Formula.tensor A B, 0)] ++ Δ.zipIdx (Γ.length + 1)) (List.zipIdx_map_fst 1 Γ)
  have hT := ListIso.zipIdx_map_renameBy [Formula.tensor A B] (Γ.zipIdx 1)
    [(Formula.tensor A B, 0)] (Δ.zipIdx (Γ.length + 1)) rfl
  have hΔ := ListIso.zipIdx_map_renameBy Δ (Γ.zipIdx 1 ++ [(Formula.tensor A B, 0)])
    (Δ.zipIdx (Γ.length + 1)) [] (List.zipIdx_map_fst _ Δ)
  simp only [List.length_zipIdx, List.length_append, List.length_singleton, List.length_nil,
    List.nil_append, List.append_nil, List.append_assoc, List.singleton_append,
    List.zipIdx_singleton] at hΓ hT hΔ
  simp only [tensorIso, ListIso.trans, ListIso.swap, ListIso.cast, List.length_nil, Nat.zero_add,
    List.nil_append, List.append_nil, List.zipIdx_append, List.map_append, List.length_singleton,
    List.zipIdx_nil, Nat.add_comm 1 Γ.length, List.append_assoc, List.zipIdx_singleton,
    List.singleton_append, List.length_append]
  rw [hΔ, hΓ, hT]

end TensorIso


/-! ## The interpretation as the stars of the axioms, from the tensor rule -/

section Interp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The tensor rule's representative**: the tensor's arrow composed with the two premises, then
named by `tensorIso`, as `tensorHom` computes it on classes (`tensorHom_cls`). -/
noncomputable abbrev tensorRep (A B : Formula) (Γ Δ : List Formula)
    (f g : RawConstellation signature) : RawConstellation signature :=
  named (tensorIso A B Γ Δ).pos (repComp hMGU B (Γ ++ [.tensor A B]) [] [] Δ
    (repComp hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) g)

/-- **The tensor rule on representatives**, the one hypothesis of `GDeriv.interp_axStars`: the
tensor rule's representative is, up to `~ps`, the union of the two premises relocated. -/
def TensorRule : Prop :=
  ∀ (A B : Formula) (Γ Δ : List Formula) (f g : RawConstellation signature),
    IsSignTestedArrow (rootPlacement (A :: Γ) 0) f →
      IsSignTestedArrow (rootPlacement (B :: Δ) 0) g →
      PlainSiteEquivalent (tensorRep hMGU A B Γ Δ f g)
        (((tensorRelLeft A Γ).relocate f).disjointUnion ((tensorRelRight B Γ Δ).relocate g))

/-- **`tensorHom` on classes** is the class of the tensor rule's representative. -/
theorem tensorHom_cls {A B : Formula} {Γ Δ : List Formula} {f g : RawConstellation signature}
    (hf : IsSignTestedArrow (rootPlacement (A :: Γ) 0) f)
    (hg : IsSignTestedArrow (rootPlacement (B :: Δ) 0) g) :
    ∃ h : IsSignTestedArrow (rootPlacement (.tensor A B :: (Γ ++ Δ)) 0)
        (tensorRep hMGU A B Γ Δ f g),
      tensorHom hMGU ((isSignTestedArrow_closed hMGU).laws.cls hf)
        ((isSignTestedArrow_closed hMGU).laws.cls hg) =
          (isSignTestedArrow_closed hMGU).laws.cls h := by
  have h₁ := repComp_mem hMGU (isSignTestedArrow_closed hMGU) (Ψ₁ := [.tensor A B])
    (Ψ₂ := [B.dual]) (Δ₁ := []) (Δ₂ := Γ) (tensorArrow_isSignTestedArrow hMGU A B) hf
  have h₂ : IsSignTestedArrow (rootPlacement ((Γ ++ [.tensor A B]) ++ B.dual :: []) 0)
      (repComp hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) := by
    have e : [] ++ Γ ++ [Formula.tensor A B] ++ [B.dual] =
        (Γ ++ [.tensor A B]) ++ B.dual :: [] := by simp
    rw [← e]
    exact h₁
  have h₃ := repComp_mem hMGU (isSignTestedArrow_closed hMGU) (Δ₁ := []) (Δ₂ := Δ) h₂ hg
  refine ⟨ClosedClass.act_mem hMGU (isSignTestedArrow_closed hMGU) (tensorIso A B Γ Δ) h₃, ?_⟩
  unfold tensorHom
  rw [homComp_cls, homAct_ofEq, homComp_cls, homAct_cls]

/-- **From the tensor rule**: for a cut-free derivation, the stars of its axioms, relocated to their
leaves, are a sign-tested arrow whose class is the interpretation, an equality in Shulman's hom-set
(up to `~ps`). -/
theorem GDeriv.interp_axStars (hT : TensorRule hMGU) :
    ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree →
      ∃ h : IsSignTestedArrow (rootPlacement Γ 0) d.axStars,
        (isSignTestedArrow_closed hMGU).laws.cls h = d.interp hMGU
  | _, .ax e h, _ => ⟨gStar_isSignTestedArrow h, rfl⟩
  | _, .par d, hd => by
      obtain ⟨h, e⟩ := interp_axStars hT d hd
      refine ⟨par_mem hMGU h, ?_⟩
      show _ = parHom hMGU (GDeriv.interp hMGU d)
      rw [← e]
      rfl
  | _, .exch Γ d, hd => by
      obtain ⟨h, e⟩ := interp_axStars hT d hd
      refine ⟨ClosedClass.act_mem hMGU (isSignTestedArrow_closed hMGU) _ h, ?_⟩
      show _ = homAct hMGU _ (exchIso Γ _ _ _) (GDeriv.interp hMGU d)
      rw [← e]
      rfl
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d d', hd => by
      obtain ⟨h, e⟩ := interp_axStars hT d hd.1
      obtain ⟨h', e'⟩ := interp_axStars hT d' hd.2
      obtain ⟨hr, er⟩ := tensorHom_cls hMGU h h'
      have hps := hT A B Γ Δ _ _ h h'
      refine ⟨(isSignTestedArrow_erasedEquivalent (ErasedEquivalent.of_plainSite hps)).mp hr, ?_⟩
      show _ = tensorHom hMGU (GDeriv.interp hMGU d) (GDeriv.interp hMGU d')
      rw [← e, ← e', er]
      exact (isSignTestedArrow_closed hMGU).laws.cls_eq _ _ hps.symm
  | _, .cut _ _, hd => hd.elim

end Interp


/-! ## Placements of roots and children -/

section Helpers

/-- **A list of indices, then a segment of indices beyond them, has no repetition.** -/
theorem nodup_append_zipIdx {Γ : List Formula} {k : Nat} {l : List Nat} (hl : l.Nodup)
    (hk : ∀ x ∈ l, x < k ∨ k + Γ.length ≤ x) : (l ++ (Γ.zipIdx k).map Prod.snd).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, zipIdx_nodup Γ k, fun x hx y hy hxy => ?_⟩
  subst hxy
  simp only [List.mem_map] at hy
  obtain ⟨⟨C, i⟩, hi, rfl⟩ := hy
  have := List.mem_zipIdx hi
  rcases hk _ hx with h | h <;> simp only at this h <;> omega

/-- **Entries at distinct roots, before a segment of roots beyond them, are apart.** -/
theorem placedApart_append_zipIdx {l : Placement} {Γ : List Formula} {k : Nat}
    (hl : (l.map fun c => c.2.1).Nodup) (hk : ∀ c ∈ l, c.2.1 < k ∨ k + Γ.length ≤ c.2.1) :
    PlacedApart (l ++ rootsAt (Γ.zipIdx k)) := by
  refine placedApart_of_indices ?_
  show (List.map (fun c => c.2.1) (l ++ rootsAt (Γ.zipIdx k))).Nodup
  rw [List.map_append, map_idx_rootsAt]
  exact nodup_append_zipIdx hl fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hk c hc

/-- **A relocation moving the roots moves the paths below them.** -/
theorem movesBelow_path' {σ : SiteRelocation} {n m : Nat} (h : σ.MovesBelow (n, []) (m, []))
    (π : List Branch) : σ.MovesBelow (n, π) (m, π) := fun π' => by
  have := h (π ++ π')
  simpa using this

/-- **A relocation moving a segment of roots onto another moves its root placement.** -/
theorem movesPlacement_zipIdx {ρ : SiteRelocation} :
    ∀ (Γ : List Formula) (k k' : Nat), (∀ i < Γ.length, ρ.MovesBelow (k + i, []) (k' + i, [])) →
      MovesPlacement ρ (rootsAt (Γ.zipIdx k)) (rootsAt (Γ.zipIdx k'))
  | [], _, _, _ => .nil
  | C :: Γ, k, k', h => by
      have h₀ := h 0 (by simp)
      simp only [Nat.add_zero] at h₀
      refine .cons C h₀ (movesPlacement_zipIdx Γ (k + 1) (k' + 1) fun i hi => ?_)
      have := h (i + 1) (by simp; omega)
      rwa [show k + (i + 1) = k + 1 + i by omega, show k' + (i + 1) = k' + 1 + i by omega] at this

end Helpers


/-! ## The cut on `A` -/

section CutA

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ : List Formula} {f g : RawConstellation signature}

/-- **The tensor's arrow, named at new roots**, is the tensor's arrow at those roots. -/
theorem named_tensorArrow (A B : Formula) {t a b : Nat} (hn : [t, a, b].Nodup) :
    named [(.tensor A B, t), (A.dual, a), (B.dual, b)] (tensorArrow A B (1, []) (2, []) (0, [])) =
      tensorArrow A B (a, []) (b, []) (t, []) := by
  have hm := named_moves (Q := [(.tensor A B, t), (A.dual, a), (B.dual, b)]) (by simpa using hn)
  obtain ⟨-, h₀⟩ := moves_getElem? hm (i := 0) (c := (.tensor A B, ((0, []) : SequentVertex)))
    (c' := (.tensor A B, ((t, []) : SequentVertex))) rfl rfl
  obtain ⟨-, h₁⟩ := moves_getElem? hm (i := 1) (c := (A.dual, ((1, []) : SequentVertex)))
    (c' := (A.dual, ((a, []) : SequentVertex))) rfl rfl
  obtain ⟨-, h₂⟩ := moves_getElem? hm (i := 2) (c := (B.dual, ((2, []) : SequentVertex)))
    (c' := (B.dual, ((b, []) : SequentVertex))) rfl rfl
  unfold named tensorArrow
  rw [SiteRelocation.relocate_disjointUnion,
    show child ((0 : Nat), ([] : List Branch)) .left = ((0, [.left]) : SequentVertex) from rfl,
    show child ((0 : Nat), ([] : List Branch)) .right = ((0, [.right]) : SequentVertex) from rfl,
    relocate_etaWires _ h₁ (movesBelow_path' h₀ [.left]),
    relocate_etaWires _ h₂ (movesBelow_path' h₀ [.right])]
  rfl

/-- **The cut on `A`**: the tensor's arrow composed with `f` along `A` is `f`, with `A` at the left
child of the tensor's root, side by side with the wires of `B`, up to `~ps`. -/
theorem tensorCut_left (hf : IsSignTestedArrow (rootPlacement (A :: Γ) 0) f) :
    PlainSiteEquivalent
      (repComp hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f)
      (((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, child (Γ.length, []) .left) :: rootsAt Γ.zipIdx)).relocate f).disjointUnion
        (etaWires B.dual (Γ.length + 1, []) (child (Γ.length, []) .right))) := by
  have K := isSignTestedArrow_closed hMGU
  have hfA : IsArrow (rootsAt ([] ++ A :: Γ).zipIdx) f := ClosedClass.isArrow hMGU K hf
  have hTA : IsArrow (rootsAt ([Formula.tensor A B] ++ A.dual :: [B.dual]).zipIdx)
      (tensorArrow A B (1, []) (2, []) (0, [])) :=
    ClosedClass.isArrow hMGU K (tensorArrow_isSignTestedArrow hMGU A B)
  have hnf : (((A, Γ.length + 2) :: Γ.zipIdx).map Prod.snd).Nodup := by
    have := nodup_append_zipIdx (Γ := Γ) (k := 0) (l := [Γ.length + 2]) (by simp)
      (by intro x hx; simp at hx; omega)
    simpa using this
  have e₁ := repComp_renamed (hMGU := hMGU) hTA hfA (Q₁ := []) (Q₂ := Γ.zipIdx)
    (Q₃ := [(.tensor A B, Γ.length)]) (Q₄ := [(B.dual, Γ.length + 1)]) (w := Γ.length + 2)
    (v := Γ.length + 3) rfl (List.zipIdx_map_fst 0 Γ) rfl rfl (by simp [List.zipIdx_append]) rfl rfl
    (by
      have := nodup_append_zipIdx (Γ := Γ) (k := 0)
        (l := [Γ.length, Γ.length + 1, Γ.length + 2, Γ.length + 3]) (by simp)
        (by intro x hx; simp at hx; omega)
      simpa using this.perm List.perm_append_comm)
  simp only [List.nil_append, List.singleton_append] at e₁
  rw [named_tensorArrow A B (by simp)] at e₁
  -- the wires of `B` are a bystander
  have hWB :
      (etaWires B.dual (Γ.length + 1, []) (child (Γ.length, []) .right)).NoSelectedRay
      (siteColours (formulaSites A (Γ.length + 3, []))) :=
    noSelectedRay_of_apart (formulaSites_apart_placed fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> exact apart_of_index (by simp [child]))
      (etaWires_isAdmissibleArrow B (apart_of_index (by simp [child]))).arrow.mem.1.2
  obtain ⟨e₂⟩ := wiredCut_bystander_right hMGU (A := A) (w := (Γ.length + 2, []))
    (v := (Γ.length + 3, [])) (X := named ((A, Γ.length + 2) :: Γ.zipIdx) f)
    (W := etaWires A.dual (Γ.length + 3, []) (child (Γ.length, []) .left)) hWB
  -- the unit law on the right
  have hX := hfA.naming (Q := (A, Γ.length + 2) :: Γ.zipIdx) (by simp) hnf
  have hXA : AdmissibleAt A (Γ.length + 2, []) (named ((A, Γ.length + 2) :: Γ.zipIdx) f) :=
    admissibleAt_named hfA (by simp) hnf (i := 0) rfl rfl
      (hf.admissible.admissible _ List.mem_cons_self)
  have hap : PlacedApart ((A, ((Γ.length + 2, []) : SequentVertex)) ::
      (A, ((Γ.length + 3, []) : SequentVertex)) :: (A, child (Γ.length, []) .left) ::
        rootsAt Γ.zipIdx) := by
    have := nodup_append_zipIdx (Γ := Γ) (k := 0)
      (l := [Γ.length + 2, Γ.length + 3, Γ.length]) (by simp)
      (by intro x hx; simp at hx; omega)
    have h' : ((((A, ((Γ.length + 2, []) : SequentVertex)) ::
        (A, ((Γ.length + 3, []) : SequentVertex)) :: (A, child (Γ.length, []) .left) ::
          rootsAt Γ.zipIdx)).map fun c => c.2.1).Nodup := by
      simpa [map_idx_rootsAt, child] using this
    exact placedApart_of_indices h'
  obtain ⟨ρ, hρ⟩ := exists_movesPlacement_apart
    (Θ := (A, ((Γ.length + 2, []) : SequentVertex)) :: rootsAt Γ.zipIdx)
    (Θ' := (A, child (Γ.length, []) .left) :: rootsAt Γ.zipIdx) rfl
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
    (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _)))))
  obtain ⟨e₃⟩ := comp_identity hMGU hap hX hXA hρ
  -- the relocations compose
  have e₄ : ρ.relocate (named ((A, Γ.length + 2) :: Γ.zipIdx) f) =
      (moveRel (rootsAt (A :: Γ).zipIdx)
        ((A, child (Γ.length, []) .left) :: rootsAt Γ.zipIdx)).relocate f :=
    MovesPlacement.relocate_comp_eq (named_moves' (Γ := A :: Γ) (by simp) hnf) hρ
      (moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootsAt])
        (rootsAt_apart (zipIdx_nodup _ 0))
        (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _))))))) hfA.mem.1.2
  rw [← e₄]
  exact e₁.trans (PlainSiteEquivalent.of_equivalent
    ⟨e₂.trans (e₃.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩)

end CutA


/-! ## The cut on `B` -/

section CutB

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ : List Formula} {f g : RawConstellation signature}

theorem rootsAt_zipIdx_getElem? (l : List Formula) (k i : Nat) :
    (rootsAt (l.zipIdx k))[i]? = l[i]?.map fun C => (C, ((k + i, []) : SequentVertex)) := by
  simp only [rootsAt, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  rfl

/-- **The cut on `B`**: the first composite cut with `g` along `B` is `g` relocated, with `B` at the
right child of the tensor's root, side by side with `f` relocated, up to `~ps`. -/
theorem tensorCut_right (hf : IsSignTestedArrow (rootPlacement (A :: Γ) 0) f)
    (hg : IsSignTestedArrow (rootPlacement (B :: Δ) 0) g) :
    PlainSiteEquivalent
      (repComp hMGU B (Γ ++ [.tensor A B]) [] [] Δ
        (repComp hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) g)
      (((moveRel (rootsAt (B :: Δ).zipIdx)
          ((B, (Δ.length + Γ.length, [.right])) :: rootsAt Δ.zipIdx)).relocate g).disjointUnion
        ((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, (Δ.length + Γ.length, [.left])) :: rootsAt (Γ.zipIdx Δ.length))).relocate f)) := by
  have K := isSignTestedArrow_closed hMGU
  have hc₁ := repComp_mem hMGU K (Ψ₁ := [.tensor A B]) (Ψ₂ := [B.dual]) (Δ₁ := []) (Δ₂ := Γ)
    (tensorArrow_isSignTestedArrow hMGU A B) hf
  have hc₁A : IsArrow (rootsAt ((Γ ++ [Formula.tensor A B]) ++ B.dual :: []).zipIdx)
      (repComp hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) := by
    have := ClosedClass.isArrow hMGU K hc₁
    simpa using this
  have hgA : IsArrow (rootsAt ([] ++ B :: Δ).zipIdx) g := ClosedClass.isArrow hMGU K hg
  have hnQ : (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
      [(B.dual, Δ.length + Γ.length + 2)]).map Prod.snd).Nodup := by
    have := nodup_append_zipIdx (Γ := Γ ++ [Formula.tensor A B]) (k := Δ.length)
      (l := [Δ.length + Γ.length + 2]) (by simp)
      (by intro x hx; simp at hx; simp only [List.length_append, List.length_singleton]; omega)
    simpa using this.perm List.perm_append_comm
  have hnf : (((B, Δ.length + Γ.length + 1) :: Δ.zipIdx).map Prod.snd).Nodup := by
    have := nodup_append_zipIdx (Γ := Δ) (k := 0) (l := [Δ.length + Γ.length + 1]) (by simp)
      (by intro x hx; simp at hx; omega)
    simpa using this
  have e₁ := repComp_renamed (hMGU := hMGU) hc₁A hgA (Q₁ := []) (Q₂ := Δ.zipIdx)
    (Q₃ := (Γ ++ [Formula.tensor A B]).zipIdx Δ.length) (Q₄ := []) (w := Δ.length + Γ.length + 1)
    (v := Δ.length + Γ.length + 2) rfl (List.zipIdx_map_fst 0 Δ) (List.zipIdx_map_fst _ _) rfl
    (by simp [List.zipIdx_append]) rfl rfl
    (by
      have := nodup_append_zipIdx (Γ := Δ ++ (Γ ++ [Formula.tensor A B])) (k := 0)
        (l := [Δ.length + Γ.length + 1, Δ.length + Γ.length + 2]) (by simp)
        (by intro x hx; simp at hx; simp only [List.length_append, List.length_singleton]; omega)
      simpa [List.zipIdx_append] using this.perm List.perm_append_comm)
  simp only [List.nil_append] at e₁
  -- the first composite, in its `~ps` form
  have e₂ := PlainSiteEquivalent.wiredCut hMGU (A := B) (w := (Δ.length + Γ.length + 1, []))
    (w' := (Δ.length + Γ.length + 2, []))
    (PlainSiteEquivalent.refl (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g))
    (PlainSiteEquivalent.relocate (moveRel (rootsAt (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
      [(B.dual, Δ.length + Γ.length + 2)]).map Prod.fst).zipIdx)
      (rootsAt ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]))) (tensorCut_left hMGU (B := B) hf))
  -- the naming of the second member
  have hmQ := named_moves hnQ
  have hT := (moves_getElem? hmQ (i := Γ.length)
    (c := (Formula.tensor A B, ((0 + Γ.length, []) : SequentVertex)))
    (c' := (Formula.tensor A B, ((Δ.length + Γ.length, []) : SequentVertex)))
    (by simp [rootsAt_zipIdx_getElem?])
    (by simp [rootsAt, List.getElem?_append_left])).2
  have hT' : _ := hT
  simp only [Nat.zero_add] at hT'
  have hΓ : ∀ i < Γ.length, (moveRel
      (rootsAt (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]).map Prod.fst).zipIdx)
      (rootsAt ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]))).MovesBelow (0 + i, []) (Δ.length + i, []) :=
    fun i hi => (moves_getElem? hmQ (i := i) (c := (Γ[i], ((0 + i, []) : SequentVertex)))
      (c' := (Γ[i], ((Δ.length + i, []) : SequentVertex)))
      (by simp [rootsAt_zipIdx_getElem?, List.getElem?_append_left, hi])
      (by
        rw [rootsAt, List.map_append, List.getElem?_append_left (by simp; omega)]
        simp [List.getElem?_zipIdx, List.getElem?_append_left hi, hi])).2
  have hBd := (moves_getElem? hmQ (i := Γ.length + 1)
    (c := (B.dual, ((0 + (Γ.length + 1), []) : SequentVertex)))
    (c' := (B.dual, ((Δ.length + Γ.length + 2, []) : SequentVertex)))
    (by simp [rootsAt_zipIdx_getElem?])
    (by simp [rootsAt])).2
  simp only [Nat.zero_add] at hBd
  have hmf := MovesPlacement.cons A (movesBelow_path' hT' [.left])
    (movesPlacement_zipIdx Γ 0 Δ.length hΓ)
  -- the second member, named, is `f` relocated and the wires of `B` relocated
  have hapf : PlacedApart ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
      rootsAt (Γ.zipIdx Δ.length)) :=
    placedApart_append_zipIdx (l := [(A, ((Δ.length + Γ.length, [.left]) : SequentVertex))])
      (by simp) (by simp)
  have hτ : MovesPlacement (moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx Δ.length)))
      (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx Δ.length)) :=
    moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootsAt])
      (rootsAt_apart (zipIdx_nodup _ 0)) hapf)
  have hτA : MovesPlacement (moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Γ.length, [.left]) : SequentVertex)) :: rootsAt Γ.zipIdx))
      (rootsAt (A :: Γ).zipIdx) ((A, ((Γ.length, [.left]) : SequentVertex)) :: rootsAt Γ.zipIdx) :=
    moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootsAt])
      (rootsAt_apart (zipIdx_nodup _ 0))
      (placedApart_append_zipIdx (l := [(A, ((Γ.length, [.left]) : SequentVertex))]) (by simp)
        (by simp)))
  have hfA : IsArrow (rootsAt (A :: Γ).zipIdx) f := ClosedClass.isArrow hMGU K hf
  have eN : (moveRel
      (rootsAt (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]).map Prod.fst).zipIdx)
      (rootsAt ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]))).relocate
      (((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, ((Γ.length, [.left]) : SequentVertex)) :: rootsAt Γ.zipIdx)).relocate
            f).disjointUnion
        (etaWires B.dual (Γ.length + 1, []) (Γ.length, [.right]))) =
      ((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
            rootsAt (Γ.zipIdx Δ.length))).relocate f).disjointUnion
        (etaWires B.dual (Δ.length + Γ.length + 2, [])
          (Δ.length + Γ.length, [.right])) := by
    rw [SiteRelocation.relocate_disjointUnion,
      MovesPlacement.relocate_comp_eq hτA hmf hτ hfA.mem.1.2,
      relocate_etaWires _ hBd (movesBelow_path' hT' [.right])]
  have e₂' : PlainSiteEquivalent
      (wiredCut hMGU B (Δ.length + Γ.length + 1, []) (Δ.length + Γ.length + 2, [])
        (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g)
        (named ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++ [(B.dual, Δ.length + Γ.length + 2)])
          (repComp hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f)))
      (wiredCut hMGU B (Δ.length + Γ.length + 1, []) (Δ.length + Γ.length + 2, [])
        (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g)
        (((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
            rootsAt (Γ.zipIdx Δ.length))).relocate f).disjointUnion
        (etaWires B.dual (Δ.length + Γ.length + 2, [])
          (Δ.length + Γ.length, [.right])))) := by
    rw [← eN]
    exact e₂
  -- `f` relocated is a bystander
  have hP : ((moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
        rootsAt (Γ.zipIdx Δ.length))).relocate f).NoSelectedRay
      (siteColours (formulaSites B (Δ.length + Γ.length + 2, []))) := by
    refine noSelectedRay_of_apart (formulaSites_apart_placed fun d hd => ?_)
      (hfA.relocate hτ).mem.1.2
    rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index (by simp)
    · obtain ⟨⟨C, i⟩, hi, rfl⟩ := List.mem_map.mp hd
      have := List.mem_zipIdx hi
      exact apart_of_index (by simp at this ⊢; omega)
  obtain ⟨e₃⟩ := wiredCut_bystander_left hMGU (A := B) (w := (Δ.length + Γ.length + 1, []))
    (v := (Δ.length + Γ.length + 2, [])) (X := named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g)
    (W := etaWires B.dual (Δ.length + Γ.length + 2, []) (Δ.length + Γ.length, [.right]))
    hP
  -- the unit law on the right, for `g`
  have hX := hgA.naming (Q := (B, Δ.length + Γ.length + 1) :: Δ.zipIdx) (by simp) hnf
  have hXA : AdmissibleAt B (Δ.length + Γ.length + 1, [])
      (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g) :=
    admissibleAt_named hgA (by simp) hnf (i := 0) rfl rfl
      (hg.admissible.admissible _ List.mem_cons_self)
  have hap : PlacedApart ((B, ((Δ.length + Γ.length + 1, []) : SequentVertex)) ::
      (B, ((Δ.length + Γ.length + 2, []) : SequentVertex)) ::
        (B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx) :=
    placedApart_append_zipIdx (l := [(B, ((Δ.length + Γ.length + 1, []) : SequentVertex)),
      (B, ((Δ.length + Γ.length + 2, []) : SequentVertex)),
      (B, ((Δ.length + Γ.length, [.right]) : SequentVertex))]) (by simp)
      (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl <;> simp <;> omega)
  obtain ⟨ρ, hρ⟩ := exists_movesPlacement_apart
    (Θ := (B, ((Δ.length + Γ.length + 1, []) : SequentVertex)) :: rootsAt Δ.zipIdx)
    (Θ' := (B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx) rfl
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
    (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _)))))
  obtain ⟨e₄⟩ := comp_identity hMGU hap hX hXA hρ
  have e₅ : ρ.relocate (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g) =
      (moveRel (rootsAt (B :: Δ).zipIdx)
        ((B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx)).relocate g :=
    MovesPlacement.relocate_comp_eq (named_moves' (Γ := B :: Δ) (by simp) hnf) hρ
      (moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootsAt])
        (rootsAt_apart (zipIdx_nodup _ 0))
        (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _))))))) hgA.mem.1.2
  rw [← e₅]
  exact e₁.trans (e₂'.trans (PlainSiteEquivalent.of_equivalent
    ⟨e₃.trans (e₄.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩))

end CutB


/-! ## The naming of the tensor rule, and the tensor rule -/

section Rule

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The tensor rule on representatives holds**: the tensor rule's representative is, up to `~ps`,
the union of its two premises relocated. -/
theorem tensorRule : TensorRule hMGU := by
  intro A B Γ Δ f g hf hg
  have K := isSignTestedArrow_closed hMGU
  have hfA : IsArrow (rootsAt (A :: Γ).zipIdx) f := ClosedClass.isArrow hMGU K hf
  have hgA : IsArrow (rootsAt (B :: Δ).zipIdx) g := ClosedClass.isArrow hMGU K hg
  have e := PlainSiteEquivalent.relocate
    (moveRel (rootsAt ((tensorIso A B Γ Δ).pos.map Prod.fst).zipIdx)
      (rootsAt (tensorIso A B Γ Δ).pos)) (tensorCut_right hMGU hf hg)
  have hmσ := named_moves (tensorIso A B Γ Δ).nodup
  have hpos := tensorIso_pos A B Γ Δ
  have hfst : (tensorIso A B Γ Δ).pos.map Prod.fst = Δ ++ Γ ++ [Formula.tensor A B] := by
    rw [hpos]
    simp
  have hTσ := (moves_getElem? hmσ (i := Δ.length + Γ.length)
    (c := (Formula.tensor A B, ((0 + (Δ.length + Γ.length), []) : SequentVertex)))
    (c' := (Formula.tensor A B, ((0, []) : SequentVertex)))
    (by rw [hfst, rootsAt_zipIdx_getElem?]; simp)
    (by rw [hpos]; simp [rootsAt])).2
  simp only [Nat.zero_add] at hTσ
  have hΔσ : ∀ j < Δ.length, (moveRel (rootsAt ((tensorIso A B Γ Δ).pos.map Prod.fst).zipIdx)
      (rootsAt (tensorIso A B Γ Δ).pos)).MovesBelow (0 + j, []) (Γ.length + 1 + j, []) :=
    fun j hj => (moves_getElem? hmσ (i := j) (c := (Δ[j], ((0 + j, []) : SequentVertex)))
      (c' := (Δ[j], ((Γ.length + 1 + j, []) : SequentVertex)))
      (by
        rw [hfst, rootsAt_zipIdx_getElem?, List.append_assoc, List.getElem?_append_left hj]
        simp [hj])
      (by
        rw [hpos, rootsAt, List.map_append, List.map_append, List.append_assoc,
          List.getElem?_append_left (by simp; omega)]
        simp [hj])).2
  have hΓσ : ∀ i < Γ.length, (moveRel (rootsAt ((tensorIso A B Γ Δ).pos.map Prod.fst).zipIdx)
      (rootsAt (tensorIso A B Γ Δ).pos)).MovesBelow (Δ.length + i, []) (1 + i, []) :=
    fun i hi => by
      have := (moves_getElem? hmσ (i := Δ.length + i)
        (c := (Γ[i], ((0 + (Δ.length + i), []) : SequentVertex)))
        (c' := (Γ[i], ((1 + i, []) : SequentVertex)))
        (by
          rw [hfst, rootsAt_zipIdx_getElem?, List.append_assoc,
            List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
          simp [hi])
        (by
          rw [hpos, rootsAt, List.map_append, List.map_append,
            List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
          simp [hi])).2
      simpa using this
  have hmg := MovesPlacement.cons B (movesBelow_path' hTσ [.right])
    (movesPlacement_zipIdx Δ 0 (Γ.length + 1) hΔσ)
  have hmf := MovesPlacement.cons A (movesBelow_path' hTσ [.left])
    (movesPlacement_zipIdx Γ Δ.length 1 hΓσ)
  have hρg : MovesPlacement (moveRel (rootsAt (B :: Δ).zipIdx)
      ((B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx))
      (rootsAt (B :: Δ).zipIdx) ((B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) ::
        rootsAt Δ.zipIdx) :=
    moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootsAt])
      (rootsAt_apart (zipIdx_nodup _ 0))
      (placedApart_append_zipIdx (l := [(B, ((Δ.length + Γ.length, [.right]) : SequentVertex))])
        (by simp) (by simp)))
  have hτf : MovesPlacement (moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx Δ.length)))
      (rootsAt (A :: Γ).zipIdx) ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
        rootsAt (Γ.zipIdx Δ.length)) :=
    moveRel_moves (exists_movesPlacement_apart (by simp [map_fst_rootsAt])
      (rootsAt_apart (zipIdx_nodup _ 0))
      (placedApart_append_zipIdx (l := [(A, ((Δ.length + Γ.length, [.left]) : SequentVertex))])
        (by simp) (by simp)))
  have hRg : MovesPlacement (tensorRelRight B Γ Δ) (rootsAt (B :: Δ).zipIdx)
      ((B, ((0, [.right]) : SequentVertex)) :: rootsAt (Δ.zipIdx (Γ.length + 1))) := by
    have := moveRel_moves (exists_movesPlacement_apart (Θ := rootPlacement (B :: Δ) 0)
      (Θ' := (B, child (0, []) .right) :: rootPlacement Δ (Γ.length + 1))
      (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt]) (rootPlacement_apart _ 0)
      (by
        rw [rootPlacement_eq_rootsAt]
        exact placedApart_append_zipIdx (l := [(B, child (0, []) .right)]) (by simp)
          (by simp [child])))
    unfold tensorRelRight
    rw [← rootPlacement_eq_rootsAt (B :: Δ) 0, ← rootPlacement_eq_rootsAt Δ (Γ.length + 1)]
    exact this
  have hRf : MovesPlacement (tensorRelLeft A Γ) (rootsAt (A :: Γ).zipIdx)
      ((A, ((0, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx 1)) := by
    have := moveRel_moves (exists_movesPlacement_apart (Θ := rootPlacement (A :: Γ) 0)
      (Θ' := (A, child (0, []) .left) :: rootPlacement Γ 1)
      (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt]) (rootPlacement_apart _ 0)
      (by
        rw [rootPlacement_eq_rootsAt]
        exact placedApart_append_zipIdx (l := [(A, child (0, []) .left)]) (by simp)
          (by simp [child])))
    unfold tensorRelLeft
    rw [← rootPlacement_eq_rootsAt (A :: Γ) 0, ← rootPlacement_eq_rootsAt Γ 1]
    exact this
  rw [SiteRelocation.relocate_disjointUnion,
    MovesPlacement.relocate_comp_eq hρg hmg hRg hgA.mem.1.2,
    MovesPlacement.relocate_comp_eq hτf hmf hRf hfA.mem.1.2] at e
  exact e.trans (PlainSiteEquivalent.of_equivalent ⟨RawConstellation.disjointUnion_comm _ _⟩)

/-- **The interpretation is the stars of the axioms**: for a cut-free derivation, the stars of its
axioms, relocated to their leaves, are a sign-tested arrow whose class is the interpretation, an
equality in Shulman's hom-set (up to `~ps`). -/
theorem GDeriv.interp_eq_axStars {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    ∃ h : IsSignTestedArrow (rootPlacement Γ 0) d.axStars,
      (isSignTestedArrow_closed hMGU).laws.cls h = d.interp hMGU :=
  GDeriv.interp_axStars hMGU (tensorRule hMGU) d hd

end Rule

end TranscendentalSyntax.MLL.LocalisedStellar
