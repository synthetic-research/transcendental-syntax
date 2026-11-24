import Experiments.LocalisedStellar.ParRule
import Experiments.LocalisedStellar.CutRelocation

/-!
# The localised stellar model: the tensor/par step, and cuts of unions

The cut of a tensor against a par reduces to two cuts, at its premises, for arbitrary members, and
the cut of two unions is the union of two cuts, in the localised stellar model ((V0) in #58, C3),
under the library's assumption on unification (`hMGU`). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.**
- *The step, at one address* (`frozenCut_tensor`): for members `f` of `⊢ C, Γ` and `g` of `⊢ D, Δ`,
  with `C` and `D` at the children of `w`, and `h` of `⊢ (C ⊗ D)^⊥, Λ`, with `(C ⊗ D)^⊥` at `w`, the
  frozen cut at the sites of `C ⊗ D` of `f ⊎ g` with `h` is the frozen cuts of `h` with `f` at `C`
  and with `g` at `D`, in either order, up to presentation.
- *The step, wired* (`wiredCut_tensor`): the same with `(C ⊗ D)^⊥` at another address `v`, for the
  wired cut, up to presentation:
  ```lean
  theorem wiredCut_tensor
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {C D : Formula} {w v : SequentVertex} {Γ Δ Λ : Placement}
      {f g h : RawConstellation signature}
      (hap : PlacedApart ((.tensor C D, w) :: (.tensor C D, v) :: (Γ ++ (Λ ++ Δ))))
      (hf : placed ((C, child w .left) :: Γ) f) (hg : placed ((D, child w .right) :: Δ) g)
      (hh : placed (((Formula.tensor C D).dual, v) :: Λ) h) :
      (wiredCut hMGU (.tensor C D) w v (f.disjointUnion g) h).PresentationEquivalent
          (wiredCut hMGU D (child w .right) (child v .right) g
            (wiredCut hMGU C (child w .left) (child v .left) f h)) ∧
        (wiredCut hMGU (.tensor C D) w v (f.disjointUnion g) h).PresentationEquivalent
          (wiredCut hMGU C (child w .left) (child v .left) f
            (wiredCut hMGU D (child w .right) (child v .right) g h))
  ```
- *Cuts of unions* (`frozenCut_union`, `wiredCut_union`): for constellations located on two sides
  with apart sites, the frozen cut of two unions at the union of two sets of sites, and the wired
  cut of two unions at a tensor, are the unions of the two cuts, up to presentation. No member, no
  admissibility: only where the constellations are located. The wiring of a tensor is the wirings of
  its premises side by side (`wiring_tensor`), and a wiring is located at its two ends
  (`located_wiring_ends`). A member cut with the wiring is a member at the other end
  (`frozenCut_wiring_mem`).

**What it does not say.** The step is for a union at the children of the tensor; other members of
`⊢ C ⊗ D, …` are not covered. The cuts of unions are for located constellations on apart sides, and
nothing is said otherwise. The interchange of the tensor with the composition of morphisms, which
the cut of unions gives, is not stated here. No coherence laws, no units of the tensor, no freeness,
no cut elimination on derivations. The cuts are frozen: freezing is the model's operation, not
ES2022's. The closest precedent is Girard's explicit forms (Transcendental syntax I, revised 2016,
§2.4), which replace residual colours by uncoloured duplicates: there for the residues of all
correct diagrams, with one duplicate for each colour, here only for what the saturated classes
leave, with the site kept and the sign dropped. With them Girard states the Church–Rosser property
for several cuts and anticipates the compositionality of cut (§4.2). The model realises that
programme locally: it is neither the explicit-form construction nor ES2022's semantics, and it is
not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous category of conducts
and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7135824748). The step at one address: by the par rule `h` is a
member of `⊢ C^⊥, D^⊥, Λ` at the children (`placed_par_cons`, `LocalisedStellar.ParRule`), and both
sides are one frozen contraction at the sites of `C` and `D` together, by the coherence of two cuts
(`two_cuts_coherent`, `LocalisedStellar.TwoCuts`). The cut of unions: locality of the frozen
contraction (`frozenContraction_disjointUnion`), with sites where a side has no ray changing nothing
(`frozenContraction_sitesUnion`, `frozenContraction_sitesUnion_left`,
`LocalisedStellar.ContractionLocality`). The step, wired: the first cut is the two cuts with the
wirings side by side, and the second is the step at one address.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ParRule`, `LocalisedStellar.TwoCuts` and `LocalisedStellar.ContractionLocality`,
through their theorems.

**Changes from the research proofs.** The probe's `located_wiring` is `located_wiring_ends`, as the
library's `located_wiring` (`LocalisedStellar.CutRelocation`) is another statement; its
`located_frozenContraction` is the library's `located_frozenCut`, and its `tensor_addresses` comes
from the main library's `PlacedApart.children` and `placedApart_of_addresses`. `siteOr` is the
library's `sitesUnion`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The interchange of the tensor with the composition of morphisms, at addresses and at
the roots, and `wiredCut_par`, stay on the research branch. Statements of the research probe
`Probe/MultiplicativeCut.lean`, of branch `research/c3-v0-formula-associativity`, unchanged but for
the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The tensor/par step, at one address -/

section Step

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w : SequentVertex} {Γ Δ Λ : Placement} {f g h : RawConstellation signature}

/-- **The tensor/par step, at one address.** Let `f` be a member of `⊢ C, Γ`, `g` one of `⊢ D, Δ`,
with `C` and `D` at the children of `w`, and `h` one of `⊢ (C ⊗ D)^⊥, Λ`, with `(C ⊗ D)^⊥` at `w`,
which is the same as one of `⊢ C^⊥, D^⊥, Λ` at the children (the par rule). The frozen cut at the
sites of `C ⊗ D` of the union `f ⊎ g` with `h` is the two frozen cuts of `h`, with `f` at `C` and
with `g` at `D`, in either order, up to presentation. No admissibility: both sides are one
contraction, by the coherence of two cuts (`two_cuts_coherent`). -/
theorem frozenCut_tensor (hap : PlacedApart ((.tensor C D, w) :: (Γ ++ (Λ ++ Δ))))
    (hf : placed ((C, child w .left) :: Γ) f) (hg : placed ((D, child w .right) :: Δ) g)
    (hh : placed (((Formula.tensor C D).dual, w) :: Λ) h) :
    (frozenCut hMGU (formulaSites (.tensor C D) w) (f.disjointUnion g) h).PresentationEquivalent
        (frozenCut hMGU (formulaSites D (child w .right))
          (frozenCut hMGU (formulaSites C (child w .left)) f h) g) ∧
      (frozenCut hMGU (formulaSites (.tensor C D) w) (f.disjointUnion g) h).PresentationEquivalent
        (frozenCut hMGU (formulaSites C (child w .left)) f
          (frozenCut hMGU (formulaSites D (child w .right)) h g)) := by
  have hapΛ : PlacedApart ((.par C.dual D.dual, w) :: Λ) := placedApart_of_addresses hap
  have hh' : placed ((C.dual, child w .left) :: (D.dual, child w .right) :: Λ) h := by
    rw [placed_par_cons hMGU hapΛ]
    exact hh
  have hg' : placed ((D.dual.dual, child w .right) :: Δ) g := by
    rw [Formula.dual_dual]
    exact hg
  obtain ⟨⟨e₁⟩, ⟨e₂⟩, -⟩ := two_cuts_coherent hMGU (A := C) (B := D.dual) (w := child w .left)
    (v := child w .right) (Γ := Γ) (Δ' := Λ) (Δ := Δ) hap.children hf hh' hg'
  -- the cut at the tensor is the simultaneous contraction
  obtain ⟨a⟩ := frozenContraction_congr hMGU (L := formulaSites (.tensor C D) w)
    ⟨(RawConstellation.disjointUnion_assoc f g h).trans
      (((RawConstellation.PresentationEquiv.refl f).disjointUnion
        (RawConstellation.disjointUnion_comm g h)).trans
        (RawConstellation.disjointUnion_assoc f h g).symm)⟩
  rw [formulaSites_dual] at e₁ e₂
  exact ⟨⟨a.trans e₁.symm⟩, ⟨a.trans e₂.symm⟩⟩

end Step

/-! ## Cuts of unions -/

section Unions

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {u v : SequentVertex} {L L' S S' : StableSite → Prop}
  {X X' Y Y' f f' g g' : RawConstellation signature}

/-- **The frozen cut of two unions is the union of two frozen cuts**, up to presentation: let `X`
and `Y` be located at `S`, and `X'` and `Y'` at `S'`, apart, with `L'` apart from `S` and `L` from
`S'`. Then the cut of `X ⊎ X'` with `Y ⊎ Y'` at `L ∪ L'` is the cut of `X` with `Y` at `L`, beside
the cut of `X'` with `Y'` at `L'`. Locality only; no member, no partner condition. -/
theorem frozenCut_union (hS : Apart S S') (hL : Apart L S') (hL' : Apart L' S)
    (hX : Located S X) (hY : Located S Y) (hX' : Located S' X') (hY' : Located S' Y') :
    (frozenCut hMGU (sitesUnion L L') (X.disjointUnion X')
      (Y.disjointUnion Y')).PresentationEquivalent
      ((frozenCut hMGU L X Y).disjointUnion (frozenCut hMGU L' X' Y')) := by
  have h := Located.disjointUnion_same hX hY
  have h' := Located.disjointUnion_same hX' hY'
  obtain ⟨a⟩ := frozenContraction_congr hMGU (L := sitesUnion L L')
    ⟨disjointUnion_interchange X X' Y Y'⟩
  obtain ⟨b⟩ := frozenContraction_disjointUnion hMGU (L := sitesUnion L L')
    (noLinkAcross_of_apart hS h h' (siteColours (sitesUnion L L')))
  obtain ⟨c⟩ := frozenContraction_sitesUnion hMGU (L₁ := L) (L₂ := L')
    (noSelectedRay_of_apart hL' h)
  obtain ⟨d⟩ := frozenContraction_sitesUnion_left hMGU (L₁ := L) (L₂ := L')
    (noSelectedRay_of_apart hL h')
  exact ⟨(a.trans b).trans (c.disjointUnion d)⟩

/-- **The wiring of a tensor is the wirings of its premises, side by side**, up to presentation. -/
theorem wiring_tensor (C D : Formula) (u v : SequentVertex) :
    (wiring (.tensor C D) u v).PresentationEquivalent
      ((wiring C (child u .left) (child v .left)).disjointUnion
        (wiring D (child u .right) (child v .right))) :=
  ⟨ofPairsAppend (cutWirePairs C (child u .left) (child v .left))
    (cutWirePairs D (child u .right) (child v .right))⟩

/-- **A wiring is located at its two ends.** -/
theorem located_wiring_ends {C : Formula} (huv : Apart (Below u) (Below v)) :
    Located (sitesUnion (formulaSites C u) (formulaSites C v)) (wiring C u v) := by
  refine (placed_cutWires C huv).1.2.mono fun ℓ h => ?_
  rw [placedSites_cons, placedSites_singleton, formulaSites_dual] at h
  exact h

/-- **The wired cut of two unions at a tensor is the union of the two wired cuts**, up to
presentation: for `f`, `g` located at `S` and `f'`, `g'` at `S'`, apart, with the sites of `C` at
the left children of the interfaces `u` and `v` in `S` and those of `D` at the right ones in `S'`.
No member, no admissibility. -/
theorem wiredCut_union (huv : Apart (Below u) (Below v)) (hS : Apart S S')
    (hCu : ∀ ℓ, formulaSites C (child u .left) ℓ → S ℓ)
    (hCv : ∀ ℓ, formulaSites C (child v .left) ℓ → S ℓ)
    (hDu : ∀ ℓ, formulaSites D (child u .right) ℓ → S' ℓ)
    (hDv : ∀ ℓ, formulaSites D (child v .right) ℓ → S' ℓ)
    (hf : Located S f) (hg : Located S g) (hf' : Located S' f') (hg' : Located S' g') :
    (wiredCut hMGU (.tensor C D) u v (f.disjointUnion f')
      (g.disjointUnion g')).PresentationEquivalent
      ((wiredCut hMGU C (child u .left) (child v .left) f g).disjointUnion
        (wiredCut hMGU D (child u .right) (child v .right) f' g')) := by
  have hK : Located S (wiring C (child u .left) (child v .left)) :=
    (located_wiring_ends (apart_children_of_apart huv _ _)).mono fun ℓ h =>
      h.elim (hCu ℓ) (hCv ℓ)
  have hK' : Located S' (wiring D (child u .right) (child v .right)) :=
    (located_wiring_ends (apart_children_of_apart huv _ _)).mono fun ℓ h =>
      h.elim (hDu ℓ) (hDv ℓ)
  -- the first cut
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) u)
    ⟨RawConstellation.PresentationEquiv.refl (f.disjointUnion f')⟩ (wiring_tensor C D u v)
  obtain ⟨b⟩ := frozenCut_union hMGU (L := formulaSites C (child u .left))
    (L' := formulaSites D (child u .right)) hS (fun ℓ h h' => hS ℓ (hCu ℓ h) h')
    (fun ℓ h h' => hS ℓ h' (hDu ℓ h)) hf hK hf' hK'
  -- the second cut
  obtain ⟨c⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) v) ⟨a.trans b⟩
    ⟨RawConstellation.PresentationEquiv.refl (g.disjointUnion g')⟩
  have hl : Located S (frozenCut hMGU (formulaSites C (child u .left)) f
      (wiring C (child u .left) (child v .left))) :=
    (located_frozenCut hMGU (hf.mono fun _ h => .inr h) (hK.mono fun _ h => .inr h)).mono
      fun _ h => h.elim id id
  have hl' : Located S' (frozenCut hMGU (formulaSites D (child u .right)) f'
      (wiring D (child u .right) (child v .right))) :=
    (located_frozenCut hMGU (hf'.mono fun _ h => .inr h) (hK'.mono fun _ h => .inr h)).mono
      fun _ h => h.elim id id
  obtain ⟨d⟩ := frozenCut_union hMGU (L := formulaSites C (child v .left))
    (L' := formulaSites D (child v .right)) hS (fun ℓ h h' => hS ℓ (hCv ℓ h) h')
    (fun ℓ h h' => hS ℓ h' (hDv ℓ h)) hl hg hl' hg'
  exact ⟨c.trans d⟩

end Unions

/-! ## The tensor/par step, wired -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A C D : Formula} {w v : SequentVertex} {Γ Δ Λ : Placement}
  {X f g h : RawConstellation signature}

include hMGU in
/-- **A member cut with the wiring is a member at the other end**, with any context. -/
theorem frozenCut_wiring_mem (hap : PlacedApart ((A, w) :: (A, v) :: Γ))
    (hX : placed ((A, w) :: Γ) X) :
    placed ((A, v) :: Γ) (frozenCut hMGU (formulaSites A w) X (wiring A w v)) :=
  placed_perm (List.perm_append_singleton (A, v) Γ)
    (cut_closure hMGU (Γ := Γ) (Δ := [(A, v)]) (placedApart_of_addresses hap) hX
      (placed_wiring hap))

/-- **The tensor/par step, wired.** Let `f` be a member of `⊢ C, Γ`, `g` one of `⊢ D, Δ`, with `C`
and `D` at the children of `w`, and `h` one of `⊢ (C ⊗ D)^⊥, Λ`, with `(C ⊗ D)^⊥` at `v`. The wired
cut along `C ⊗ D` of the union `f ⊎ g` with `h` is the two wired cuts of `h`, with `f` along `C` and
with `g` along `D`, in either order, up to presentation. No admissibility. -/
theorem wiredCut_tensor (hap : PlacedApart ((.tensor C D, w) :: (.tensor C D, v) ::
      (Γ ++ (Λ ++ Δ))))
    (hf : placed ((C, child w .left) :: Γ) f) (hg : placed ((D, child w .right) :: Δ) g)
    (hh : placed (((Formula.tensor C D).dual, v) :: Λ) h) :
    (wiredCut hMGU (.tensor C D) w v (f.disjointUnion g) h).PresentationEquivalent
        (wiredCut hMGU D (child w .right) (child v .right) g
          (wiredCut hMGU C (child w .left) (child v .left) f h)) ∧
      (wiredCut hMGU (.tensor C D) w v (f.disjointUnion g) h).PresentationEquivalent
        (wiredCut hMGU C (child w .left) (child v .left) f
          (wiredCut hMGU D (child w .right) (child v .right) g h)) := by
  have hwv : Apart (Below w) (Below v) := hap.head _ List.mem_cons_self
  -- the children of `v` in its place, then those of `w`
  have h₁ : PlacedApart ((.tensor C D, v) :: (.tensor C D, w) :: (Γ ++ Δ)) :=
    placedApart_of_addresses hap
  have h₂ : PlacedApart ((.tensor C D, w) :: (C, child v .left) :: (D, child v .right) ::
      (Γ ++ Δ)) := placedApart_of_addresses (h₁.children (A := C) (B := D))
  have H : PlacedApart ((C, child w .left) :: (D, child w .right) :: (C, child v .left) ::
      (D, child v .right) :: (Γ ++ Δ)) := h₂.children
  have hapC : PlacedApart ((C, child w .left) :: (C, child v .left) :: Γ) :=
    placedApart_of_addresses H
  have hapD : PlacedApart ((D, child w .right) :: (D, child v .right) :: Δ) :=
    placedApart_of_addresses H
  have hapCD : PlacedApart ((C, child w .left) :: (C, child v .left) :: Γ ++
      (D, child w .right) :: (D, child v .right) :: Δ) := placedApart_of_addresses H
  -- the first cut, with the wiring
  have hSS : Apart (placedSites ((C, child w .left) :: (C, child v .left) :: Γ))
      (placedSites ((D, child w .right) :: (D, child v .right) :: Δ)) :=
    placedSites_append_apart hapCD
  have kC : Located (placedSites ((C, child w .left) :: (C, child v .left) :: Γ))
      (wiring C (child w .left) (child v .left)) :=
    (located_wiring_ends (apart_children_of_apart hwv _ _)).mono fun ℓ h => by
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inl h)
  have kD : Located (placedSites ((D, child w .right) :: (D, child v .right) :: Δ))
      (wiring D (child w .right) (child v .right)) :=
    (located_wiring_ends (apart_children_of_apart hwv _ _)).mono fun ℓ h => by
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inl h)
  have lf : Located (placedSites ((C, child w .left) :: (C, child v .left) :: Γ)) f :=
    hf.1.2.mono fun ℓ h => by
      rw [placedSites_cons] at h
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inr h)
  have lg : Located (placedSites ((D, child w .right) :: (D, child v .right) :: Δ)) g :=
    hg.1.2.mono fun ℓ h => by
      rw [placedSites_cons] at h
      rw [placedSites_cons, placedSites_cons]
      exact h.elim .inl fun h => .inr (.inr h)
  obtain ⟨a⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) w)
    ⟨RawConstellation.PresentationEquiv.refl (f.disjointUnion g)⟩ (wiring_tensor C D w v)
  obtain ⟨b⟩ := frozenCut_union hMGU (L := formulaSites C (child w .left))
    (L' := formulaSites D (child w .right)) hSS
    (fun ℓ h h' => hSS ℓ (by rw [placedSites_cons]; exact .inl h) h')
    (fun ℓ h h' => hSS ℓ h' (by rw [placedSites_cons]; exact .inl h)) lf kC lg kD
  obtain ⟨c⟩ := frozenCut_congr hMGU (L := formulaSites (.tensor C D) v) ⟨a.trans b⟩
    ⟨RawConstellation.PresentationEquiv.refl h⟩
  -- the second cut, by the step at `v`
  have hF := frozenCut_wiring_mem hMGU hapC hf
  have hG := frozenCut_wiring_mem hMGU hapD hg
  obtain ⟨⟨d₁⟩, ⟨d₂⟩⟩ := frozenCut_tensor hMGU (Γ := Γ) (Δ := Δ) (Λ := Λ)
    (placedApart_of_addresses hap) hF hG hh
  obtain ⟨e₁⟩ := frozenContraction_congr hMGU (L := formulaSites D (child v .right))
    ⟨RawConstellation.disjointUnion_comm
      (wiredCut hMGU C (child w .left) (child v .left) f h)
      (frozenCut hMGU (formulaSites D (child w .right)) g
        (wiring D (child w .right) (child v .right)))⟩
  obtain ⟨e₂⟩ := frozenCut_congr hMGU (L := formulaSites C (child v .left))
    ⟨RawConstellation.PresentationEquiv.refl (frozenCut hMGU (formulaSites C (child w .left)) f
      (wiring C (child w .left) (child v .left)))⟩
    (frozenContraction_congr hMGU (L := formulaSites D (child v .right))
      ⟨RawConstellation.disjointUnion_comm h (frozenCut hMGU (formulaSites D (child w .right)) g
        (wiring D (child w .right) (child v .right)))⟩)
  exact ⟨⟨(c.trans d₁).trans e₁⟩, ⟨(c.trans d₂).trans e₂⟩⟩

end Wired

end TranscendentalSyntax.MLL.LocalisedStellar
