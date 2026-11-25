import Probe.PolycategoryFusedBlocks

/-!
# Probe (research only, #58 C3): a cut-free interpretation, star by star (P9 d′, step 12)

Track P. Every result is [Lean]. Item 2 of Conjecture A, reduced to one lemma about the tensor rule
(`TensorRule`), whose exact statement is here and whose proof is not. The note
`promo/c/sequentialisation-note.md` §6.4 says what it needs.

**The stars of the axioms, relocated** (`GDeriv.axStars`), by recursion on a derivation:
- an axiom gives its star, `gStar e`;
- ⅋ relocates by the relocation of `par_mem`, the first two roots to the children of the root `0`;
- ⊗ gives the union of the two premises relocated: the left one with `A` at the left child of the
  root `0` and `Γ` at the roots from `1` (`tensorRelLeft`), the right one with `B` at the right
  child and `Δ` at the roots from `|Γ| + 1` (`tensorRelRight`);
- exchange names by the exchange, as the interpretation does (`homAct`).

**Item 2, from the tensor rule** (`GDeriv.interp_axStars`). If the tensor rule's representative is,
up to `~ps`, the union of its premises relocated (`TensorRule`), then for every cut-free derivation
`d`, the stars of its axioms relocated are a sign-tested arrow whose class is the interpretation:
`(signTestedOver_closed hMGU).laws.cls h = d.interp hMGU`. That is an equality in Shulman's
hom-set, so up to `~ps`. The axiom, ⅋ and exchange cases are literal. The ⊗ case is
`TensorRule`, through the representative of `tensorHom` on classes (`tensorHom_cls`).

**Two of the three pieces of `TensorRule`.**
- **The bystander** (`wiredCut_bystander_right`, `wiredCut_bystander_left`): in a wired cut, a part
  of the second member with no ray at its interface stays as it is, up to presentation, on either
  side of the union. It is `frozenContraction_disjointUnion_right` at the second stage.
- **The unit law on the right** is `comp_identity` [Lean, P2]: the wired cut of an arrow with the
  wires of its entry is the arrow relocated, for an arrow admissible at the entry.
- **The bookkeeping** that is missing: the two composites of `tensorHom`, through `compRep_renamed`,
  and the naming by `tensorIso` (`tensorIso_pos`, computed here), down to the two relocations.

Scope: the localised stellar model, unchanged; `hMGU` throughout.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (siteColours)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenContraction_equivalent
  frozenContraction_disjointUnion_right)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)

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

/-- **The stars of the axioms of a derivation, each relocated to its leaves.** The cut case is not
used: the statements are about cut-free derivations. -/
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
    (ProbeFrozenCut.wiredCut hMGU A w v X (W.disjointUnion P)).PresentationEquivalent
      ((ProbeFrozenCut.wiredCut hMGU A w v X W).disjointUnion P) := by
  obtain ⟨a⟩ := frozenContraction_equivalent hMGU (L := formulaSites A v)
    ⟨(RawConstellation.disjointUnion_assoc _ W P).symm⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion_right hMGU
    (X := (LocalisedStellar.FrozenCutCoherence.frozenCut hMGU (formulaSites A w) X
      (ProbeFrozenCut.wiring A w v)).disjointUnion W) hP
  exact ⟨a.trans b⟩

/-- **A bystander on the left** of the second member: the same, up to presentation. -/
theorem wiredCut_bystander_left (hP : P.NoSelectedRay (siteColours (formulaSites A v))) :
    (ProbeFrozenCut.wiredCut hMGU A w v X (P.disjointUnion W)).PresentationEquivalent
      ((ProbeFrozenCut.wiredCut hMGU A w v X W).disjointUnion P) := by
  obtain ⟨a⟩ := frozenContraction_equivalent hMGU (L := formulaSites A v)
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
    ([(Formula.tensor A B, 0)] ++ Δ.zipIdx (Γ.length + 1)) (map_fst_zipIdx Γ 1)
  have hT := ListIso.zipIdx_map_renameBy [Formula.tensor A B] (Γ.zipIdx 1)
    [(Formula.tensor A B, 0)] (Δ.zipIdx (Γ.length + 1)) rfl
  have hΔ := ListIso.zipIdx_map_renameBy Δ (Γ.zipIdx 1 ++ [(Formula.tensor A B, 0)])
    (Δ.zipIdx (Γ.length + 1)) [] (map_fst_zipIdx Δ _)
  simp only [List.length_zipIdx, List.length_append, List.length_singleton, List.length_nil,
    List.nil_append, List.append_nil, List.append_assoc, List.singleton_append,
    List.zipIdx_singleton] at hΓ hT hΔ
  simp only [tensorIso, ListIso.trans, ListIso.swap, ListIso.cast, List.length_nil, Nat.zero_add,
    List.nil_append, List.append_nil, List.zipIdx_append, List.map_append, List.length_singleton,
    List.zipIdx_nil, Nat.add_comm 1 Γ.length, List.append_assoc, List.zipIdx_singleton,
    List.singleton_append, List.length_append]
  rw [hΔ, hΓ, hT]

end TensorIso


/-! ## Item 2, from the tensor rule -/

section Interp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The tensor rule's representative**: the tensor's arrow composed with the two premises, then
named by `tensorIso`, as `tensorHom` computes it on classes (`tensorHom_cls`). -/
noncomputable abbrev tensorRep (A B : Formula) (Γ Δ : List Formula)
    (f g : RawConstellation signature) : RawConstellation signature :=
  named (tensorIso A B Γ Δ).pos (compRep hMGU B (Γ ++ [.tensor A B]) [] [] Δ
    (compRep hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) g)

/-- **The tensor rule on representatives**, the one lemma that item 2 still needs: the tensor
rule's representative is, up to `~ps`, the union of the two premises relocated. -/
def TensorRule : Prop :=
  ∀ (A B : Formula) (Γ Δ : List Formula) (f g : RawConstellation signature),
    SignTestedOver (rootPlacement (A :: Γ) 0) f → SignTestedOver (rootPlacement (B :: Δ) 0) g →
      PlainSiteEquivalent (tensorRep hMGU A B Γ Δ f g)
        (((tensorRelLeft A Γ).relocate f).disjointUnion ((tensorRelRight B Γ Δ).relocate g))

/-- **`tensorHom` on classes** is the class of the tensor rule's representative. -/
theorem tensorHom_cls {A B : Formula} {Γ Δ : List Formula} {f g : RawConstellation signature}
    (hf : SignTestedOver (rootPlacement (A :: Γ) 0) f)
    (hg : SignTestedOver (rootPlacement (B :: Δ) 0) g) :
    ∃ h : SignTestedOver (rootPlacement (.tensor A B :: (Γ ++ Δ)) 0) (tensorRep hMGU A B Γ Δ f g),
      tensorHom hMGU ((signTestedOver_closed hMGU).laws.cls hf)
        ((signTestedOver_closed hMGU).laws.cls hg) = (signTestedOver_closed hMGU).laws.cls h := by
  have h₁ := compRep_mem (signTestedOver_closed hMGU) (Ψ₁ := [.tensor A B]) (Ψ₂ := [B.dual])
    (Δ₁ := []) (Δ₂ := Γ) (tensorArrow_signTestedOver hMGU A B) hf
  have h₂ : SignTestedOver (rootPlacement ((Γ ++ [.tensor A B]) ++ B.dual :: []) 0)
      (compRep hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) := by
    have e : [] ++ Γ ++ [Formula.tensor A B] ++ [B.dual] =
        (Γ ++ [.tensor A B]) ++ B.dual :: [] := by simp
    rw [← e]
    exact h₁
  have h₃ := compRep_mem (signTestedOver_closed hMGU) (Δ₁ := []) (Δ₂ := Δ) h₂ hg
  refine ⟨(signTestedOver_closed hMGU).act_mem (tensorIso A B Γ Δ) h₃, ?_⟩
  unfold tensorHom
  rw [homComp_cls, homAct_ofEq, homComp_cls, homAct_cls]

/-- **Item 2, from the tensor rule**: for a cut-free derivation, the stars of its axioms, relocated
to their leaves, are a sign-tested arrow whose class is the interpretation, an equality in
Shulman's hom-set (up to `~ps`). -/
theorem GDeriv.interp_axStars (hT : TensorRule hMGU) :
    ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree →
      ∃ h : SignTestedOver (rootPlacement Γ 0) d.axStars,
        (signTestedOver_closed hMGU).laws.cls h = d.interp hMGU
  | _, .ax e h, _ => ⟨gStar_signTestedOver h, rfl⟩
  | _, .par d, hd => by
      obtain ⟨h, e⟩ := interp_axStars hT d hd
      refine ⟨par_mem hMGU h, ?_⟩
      show _ = parHom hMGU (GDeriv.interp hMGU d)
      rw [← e]
      rfl
  | _, .exch Γ d, hd => by
      obtain ⟨h, e⟩ := interp_axStars hT d hd
      refine ⟨(signTestedOver_closed hMGU).act_mem _ h, ?_⟩
      show _ = homAct _ (exchIso Γ _ _ _) (GDeriv.interp hMGU d)
      rw [← e]
      rfl
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d d', hd => by
      obtain ⟨h, e⟩ := interp_axStars hT d hd.1
      obtain ⟨h', e'⟩ := interp_axStars hT d' hd.2
      obtain ⟨hr, er⟩ := tensorHom_cls hMGU h h'
      have hps := hT A B Γ Δ _ _ h h'
      refine ⟨(signTestedOver_sameErased (SameErased.of_plainSite hps)).mp hr, ?_⟩
      show _ = tensorHom hMGU (GDeriv.interp hMGU d) (GDeriv.interp hMGU d')
      rw [← e, ← e', er]
      exact (signTestedOver_closed hMGU).laws.cls_eq _ _ hps.symm
  | _, .cut _ _, hd => hd.elim

end Interp

end TranscendentalSyntax.MLL.ProbeMultiplicative
