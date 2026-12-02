import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.LiteralCopyLaw

/-!
# R_c⁺: the copy law on the nose and up to erasure, in `×` form (VDT's R1, its `×` pair)

DOCSTRING TO COME
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Renamings, variants and arrow stars -/

/-- **A ray of a star, read back from a variant** (support; ledger S0.pres): the variant's ray,
renamed back by the inverse permutation. -/
theorem variant_ray_eq {s s' : RawStar signature} {π : IndexBijection (Fin s.1) (Fin s'.1)}
    {ν : VariablePermutation} (hν : ∀ i, Term.rename ν.forward (s.2 i) = s'.2 (π.forward i))
    (i : Fin s.1) : s.2 i = Term.rename ν.backward (s'.2 (π.forward i)) := by
  rw [← hν, Term.rename_comp, show ν.backward ∘ ν.forward = id from funext ν.leftInv,
    Term.rename_id]

/-- **Renaming by a permutation is injective** (support; ledger S0.pres). -/
theorem rename_perm_inj (ν : VariablePermutation) {t t' : Term signature}
    (h : Term.rename ν.forward t = Term.rename ν.forward t') : t = t' := by
  have h' := congrArg (Term.rename ν.backward) h
  rwa [Term.rename_comp, Term.rename_comp, show ν.backward ∘ ν.forward = id from funext ν.leftInv,
    Term.rename_id, Term.rename_id] at h'

/-- **Renaming a pair renames its components** (support; ledger L.encoding). -/
theorem rename_pairTerm (ρ : Nat → Nat) (u v : Term signature) :
    Term.rename ρ (pairTerm u v) = pairTerm (Term.rename ρ u) (Term.rename ρ v) := by
  rw [Term.rename_eq_subst, subst_pairTerm, ← Term.rename_eq_subst, ← Term.rename_eq_subst]

/-- **A renamed substitution keeps a left inverse** (support; ledger S0.pres): if `μ` sends each
`θ z` to `ζ z`, then `μ`, read through the inverse permutation, sends each renamed `θ z` to `ζ z`. -/
theorem subst_inv_rename (ν : VariablePermutation) {θ μ ζ : Nat → Term signature}
    (h : ∀ z, Term.subst μ (θ z) = ζ z) (z : Nat) :
    Term.subst (fun w => μ (ν.backward w)) (Term.rename ν.forward (θ z)) = ζ z := by
  rw [Term.subst_rename]
  simp only [ν.leftInv]
  exact h z

/-- **A variant of an arrow star is an arrow star, its payloads renamed** (support; ledger
S1.syntax): the rays are carried back by the inverse permutation. -/
theorem IsArrowStar.of_variant {i o : StableSite} {s s' : RawStar signature}
    {π t : Term signature} (h : IsArrowStar i o s' π t) (hv : s.Variant s') :
    ∃ ν : VariablePermutation,
      IsArrowStar i o s (Term.rename ν.forward π) (Term.rename ν.forward t) := by
  obtain ⟨e, ρ, hρ⟩ := hv
  obtain ⟨p, q, hp, hq, hpl⟩ := h
  have back := variant_ray_eq hρ
  refine ⟨ρ.symm, e.backward p, e.backward q, ?_, ?_, fun j hjp hjq => ?_⟩
  · rw [back, e.rightInv, hp, LocalisedStellar.rename_siteRay]
    rfl
  · rw [back, e.rightInv, hq, LocalisedStellar.rename_siteRay]
    rfl
  · rw [back, LocalisedStellar.plainTerm_rename_iff]
    exact hpl _ (fun h => hjp (by rw [← h, e.leftInv])) (fun h => hjq (by rw [← h, e.leftInv]))

/-- **A ray one up to the site of a plain ray with a plain ray is plain** (support; ledger
S0.interface). -/
theorem plainTerm_of_sameRayUpToSite {x y : Term signature}
    (h : LocalisedStellar.SameRayUpToSite x y) (hx : PlainTerm x) : PlainTerm y := by
  rcases h with rfl | ⟨ℓ, ℓ', u, hu, -, rfl⟩
  · exact hx
  · exact LocalisedStellar.plainTerm_unaryApp hu

/-! ## The output star of a hub chain's line, ray by ray -/

namespace HubChain.Line

variable {U : RawConstellation signature} {H : HubChain U} {δ : LinkDiagram U DualD}
  (l : H.Line δ)

/-- **The rays of an output star of a sorted line, unfrozen** (support; ledger S0.exec): each is
the image of a free ray of the first star, under the principal solution at the first vertex, a
pad's image plain, or the image of a free ray of the hub, under the solution at the hub. -/
theorem outputStar_rays {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (j : Fin (δ.outputStar u Lcut).1) :
    (∃ p x, H.Free₀ (δ.map.vertex l.v₀) p x ∧
      (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x ∧
      (PlainTerm x → PlainTerm (Term.subst (δ.solutionAt u l.v₀) x))) ∨
    (∃ p x, H.FreeHub p x ∧ (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x) := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨hty, h | h⟩ := l.outputStar_ray SC hsat u hΓv hσs hσn j
  · obtain ⟨p, x, hx, -, -, he, hs⟩ := h
    refine .inl ⟨p, x, hx, he, fun hpl => ?_⟩
    rw [he] at hty
    rcases hty with ⟨c, ℓ, w, hw, -⟩ | hpad
    · obtain ⟨t, rfl, -⟩ := hs c ℓ w hw
      exact absurd hpl LocalisedStellar.siteRay_not_plain
    · exact hpad.1
  · obtain ⟨p, x, hx, -, -, he, -⟩ := h
    exact .inr ⟨p, x, hx, he⟩

/-- **A free ray of the first star has its image in the output star** (support; ledger S0.exec). -/
theorem exists_outputStar_free₀ {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation) {p : Nat}
    {x : Term signature} (h : H.Free₀ (δ.map.vertex l.v₀) p x) :
    ∃ j, (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨j, hj, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn h
  exact ⟨j, hj⟩

/-- **A free ray of the hub has its image in the output star** (support; ledger S0.exec). -/
theorem exists_outputStar_freeHub {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation) {p : Nat}
    {x : Term signature} (h : H.FreeHub p x) :
    ∃ j, (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨j, hj, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn h
  exact ⟨j, hj⟩

end HubChain.Line

/-! ## `Diag_B ∘ f`: the per-key normal form of every execution -/

/-- **The per-key normal form of a star of `Diag_B ∘ f`** (support; ledger S0.exec; DT report
l. 58: "Diag_B∘f … with outputs pair(t_k, t_k)"; the review of #493, §3, "per-key syntactic normal
forms ... including exactly the surviving pad positions and no frozen boundary rays"): through the
star `k` of `f`, with input payload `π` and output payload `t`, under a renaming `γ` of its
variables (a left inverse `μ`), the star has the shape with the input `(0, [])` and the output
`(3, [])`, its rays are `+(0)(πγ)`, `−(3)(pair(tγ, tγ))` and the images of the star's pads, plain,
and each of these occurs. -/
def DiagOutNF (f : RawConstellation signature) (k : Nat) (e : RawStar signature) : Prop :=
  ∃ (π t : Term signature) (γ μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    (∀ y, Term.subst μ (γ y) = .var y) ∧ StarShape (rootSite 0) [rootSite 3] e ∧
    (∀ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst γ π) ∨
      e.2 j = LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (Term.subst γ t) (Term.subst γ t)) ∨
      (PlainTerm (e.2 j) ∧ ∃ p r, f.rayRef k p = some r ∧ PlainTerm r)) ∧
    (∃ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst γ π)) ∧
    (∃ j, e.2 j = LocalisedStellar.siteRay false (rootSite 3)
      (pairTerm (Term.subst γ t) (Term.subst γ t))) ∧
    ∀ p r, f.rayRef k p = some r → PlainTerm r → ∃ j, e.2 j = Term.subst γ r

/-- **The normal form passes to variants** (support; ledger S0.exec): the renaming and its left
inverse are carried through the variant's permutation. -/
theorem DiagOutNF.of_variant {f : RawConstellation signature} {k : Nat}
    {e e' : RawStar signature} (h : DiagOutNF f k e') (hv : e.Variant e') : DiagOutNF f k e := by
  obtain ⟨π, t, γ, μ, hp, hq, hμ, hsh, hcases, hin, hout, hpads⟩ := h
  obtain ⟨e₀, ν, hν⟩ := hv
  have back := variant_ray_eq hν
  refine ⟨π, t, fun y => Term.rename ν.backward (γ y), fun w => μ (ν.forward w), hp, hq,
    fun y => ?_, hsh.variant (RawStar.Variant.symm ⟨e₀, ν, hν⟩), fun j => ?_, ?_, ?_,
    fun p r hr hpl => ?_⟩
  · exact subst_inv_rename ν.symm hμ y
  · rw [back]
    rcases hcases (e₀.forward j) with h | h | ⟨hpl, hr⟩
    · rw [h, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
      exact .inl rfl
    · rw [h, LocalisedStellar.rename_siteRay, rename_pairTerm, SourceDualDescent.rename_subst]
      exact .inr (.inl rfl)
    · exact .inr (.inr ⟨(LocalisedStellar.plainTerm_rename_iff _ _).mpr hpl, hr⟩)
  · obtain ⟨j, hj⟩ := hin
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
  · obtain ⟨j, hj⟩ := hout
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, LocalisedStellar.rename_siteRay, rename_pairTerm,
      SourceDualDescent.rename_subst]
  · obtain ⟨j, hj⟩ := hpads p r hr hpl
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, SourceDualDescent.rename_subst]

section DiagOut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The normal form names its star** (support; ledger S0.H3c): two normal forms of one star go
through one star of `f`, since its input ray instantiates both guards, and the guards of distinct
stars do not unify (`arrow_guards_apart`). -/
theorem DiagOutNF.key_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} {e : RawStar signature} (h : DiagOutNF f k e) (h' : DiagOutNF f k' e) :
    k = k' := by
  obtain ⟨π, t, γ, μ, ⟨p, hp⟩, -, -, -, -, ⟨j, hj⟩, -, -⟩ := h
  obtain ⟨π', t', γ', μ', ⟨p', hp'⟩, -, -, -, hcases', -, -, -⟩ := h'
  refine Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp hp' ⟨γ, γ', ?_⟩
  rcases hcases' j with h | h | ⟨hpl, -⟩
  · rw [hj] at h
    exact (LocalisedStellar.siteRay_inj h).2.2
  · rw [hj] at h
    exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
  · exact absurd hpl (by rw [hj]; exact LocalisedStellar.siteRay_not_plain)

/-- **A class of `Diag_B ∘ f` has the normal form of its star of `f`** (support; ledger S0.exec;
the review of #493, §3), under every principal solution: the identity on the star of `f`, with the
wire and the diagonal taking its output payload, solves the line, so the principal solution renames
the star's variables (a left inverse); the free rays are the star's input and pads, renamed, and
the diagonal's `−(3)(pair(x, x))`, whose `x` the line sends to the output payload. Nothing is
frozen. -/
theorem diagOut_outputStar_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (diagOutCut b f) DualD} (hsat : δ.Saturated)
    (l : (diagOutChain hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 4 * k) :
    DiagOutNF f k (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) := by
  obtain ⟨k', hk', hfk⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  obtain rfl : k' = k := by omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hout : ∀ {p : Nat} {t : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay false (rootSite 1) t) → t = t₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hq₀))).2.2
  have hin : ∀ {p : Nat} {π : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  -- the line's solution carries the output payload to the diagonal
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hhub : δ.solutionAt u l.v₂ 0 = Term.subst (δ.solutionAt u l.v₀) t₀ :=
    ((hsol.1 q₀ t₀ (by rw [hk]; exact downChain_rPort_arrow.mpr hq₀)).trans
      (hsol.2 0 X (downChain_lPort_hub.mpr ⟨rfl, rfl⟩))).symm
  -- the principal solution renames the star of `f`
  have h02 := l.v₀_ne_v₂
  have h01 := l.v₀_ne_v₁
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then Term.var else fun _ => t₀
  have hξ₀ : ξ l.v₀ = Term.var := ite_eq_left rfl
  have hξ₁ : ξ l.v₁ = fun _ => t₀ := ite_eq_right fun h => h01 h.symm
  have hξ₂ : ξ l.v₂ = fun _ => t₀ := ite_eq_right fun h => h02 h.symm
  have hsolξ : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · rw [hk] at hR
      rw [hout (downChain_rPort_arrow.mp hR), hξ₀, hξ₁, Term.subst_var]
      rfl
    · obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
      rw [hξ₁, hξ₂]
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsolξ
  have hμ₀ : ∀ y, Term.subst μ (δ.solutionAt u l.v₀ y) = .var y := fun y => by
    rw [← hμ, hξ₀]
  refine ⟨π₀, t₀, δ.solutionAt u l.v₀, μ, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, hμ₀,
    diagOut_starShape O K hinh hA hB hf hne hsat l u, fun j => ?_, ?_, ?_, fun p r hr hpl => ?_⟩
  · rcases l.outputStar_rays (diagOutSorted hinh hA hB hf hne) O K hinh hsat u j with
      ⟨p, x, hx, he, hpl⟩ | ⟨p, x, hx, he⟩
    · rw [hk] at hx
      obtain ⟨hx, hnot⟩ := downChain_free₀.mp hx
      rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
      · rw [he, LocalisedStellar.subst_siteRay, hin hx]
        exact .inl rfl
      · exact absurd rfl (hnot t)
      · exact .inr (.inr ⟨he ▸ hpl hp, p, x, hx, hp⟩)
    · obtain ⟨-, rfl⟩ := downChain_freeHub.mp hx
      rw [he, LocalisedStellar.subst_siteRay, subst_pairTerm]
      refine .inr (.inl ?_)
      show LocalisedStellar.siteRay false (rootSite 3)
          (pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 0)) = _
      rw [hhub]
  · obtain ⟨j, hj⟩ := l.exists_outputStar_free₀ (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (p := p₀)
      (x := LocalisedStellar.siteRay true (rootSite 0) π₀)
      (by rw [hk]; exact downChain_free₀.mpr ⟨hp₀, fun t he =>
        absurd (LocalisedStellar.siteRay_inj he).1 (by decide)⟩)
    exact ⟨j, by rw [hj, LocalisedStellar.subst_siteRay]⟩
  · obtain ⟨j, hj⟩ := l.exists_outputStar_freeHub (diagOutSorted hinh hA hB hf hne) O K hinh hsat
      u (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (downChain_freeHub.mpr ⟨rfl, rfl⟩)
    refine ⟨j, ?_⟩
    rw [hj, LocalisedStellar.subst_siteRay, subst_pairTerm]
    show LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 0)) = _
    rw [hhub]
  · obtain ⟨j, hj⟩ := l.exists_outputStar_free₀ (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (p := p) (x := r)
      (by rw [hk]; exact downChain_free₀.mpr ⟨hr, fun t he =>
        LocalisedStellar.siteRay_not_plain (he ▸ hpl)⟩)
    exact ⟨j, hj⟩

/-- **Every execution of `Diag_B ∘ f` has the per-key normal form** (support; ledger S0.exec; the
review of #493, §3): for every representative and every principal solution that `IsExecution`
admits, each star has the normal form of one star of `f`; two stars with the normal form of one
star of `f` are one; and every star of `f` has a star of the execution in its normal form. -/
theorem diagOut_execution_nf (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E) :
    (∀ o, ∃ k, DiagOutNF f k (E.starAt o)) ∧
      (∀ o o' k, DiagOutNF f k (E.starAt o) → DiagOutNF f k (E.starAt o') → o = o') ∧
      ∀ k, Occurs f k → ∃ o, DiagOutNF f k (E.starAt o) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k', k = 4 * k' ∧ DiagOutNF f k' s
  obtain ⟨key, hinj, hP, hon⟩ := (diagOutChain hA hf hne).execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨k', hk, -⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      exact ⟨k', hk, diagOut_outputStar_nf O K hinh hA hB hf hne hδ.2 l u hk⟩)
    (fun k s s' hv ⟨k', hk, h⟩ => ⟨k', hk, h.of_variant hv⟩)
  refine ⟨fun o => ?_, fun o o' k h h' => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, k', -, h⟩ := hP o
    exact ⟨k', h⟩
  · obtain ⟨-, -, k₁, h₁, hn₁⟩ := hP o
    obtain ⟨-, -, k₂, h₂, hn₂⟩ := hP o'
    obtain rfl := hn₁.key_unique hA hf h
    obtain rfl := hn₂.key_unique hA hf h'
    exact hinj o o' (h₁.trans h₂.symm)
  · obtain ⟨o, ho⟩ := hon (4 * k) (downCut_isSome_arrow hk) (downSlot_arrow (by omega))
      (diagOut_chainSolves hA hf hne hk)
    obtain ⟨-, -, k', hk', h⟩ := hP o
    rw [ho] at hk'
    obtain rfl : k = k' := by omega
    exact ⟨o, h⟩

end DiagOut

end TranscendentalSyntax.MLL.CaseTyped
