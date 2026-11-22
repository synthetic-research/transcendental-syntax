import Probe.V0Partitions

/-!
# Probe (experiment only, #58 C3): calibrations for cut-free soundness in `𝒰ᵒ`

Two small calibrations for `research/c3/notes/c3-v0-soundness-scope.md`. Nothing here is a
soundness proof.

**The payload half's key fact: a test is free at its negative leaves** (`free_test`,
`free_test_ground`). For a test `T` of a formula `C` at `w` and any ground plain payloads `g`,
one substitution per star of `T` sends each of its rays at a negative leaf `Xᵢ^⊥` (the test
sign `+`) to `i·g ℓ`, simultaneously, and each of its rays at a positive leaf `Xᵢ` (the test
sign `−`) to some `i·r`; with `gs` (`ProbeV0Contraction`), to a ground plain `i·r`.
- **The witness** (`rich_all`): the explicit family `WitF` (`ProbeV0Transport`) has, for every
  `g`, a witness whose ray at each negative leaf carries `i·g ℓ` and at each positive leaf `i·y`
  for a variable `y`. One-ray members at the atoms (`gens_memO`, `negS_testO`), unions at `⊗`,
  fusions at `⅋`; a fusion renames variables (`rA`, `ren odd`) and leaves ground payloads alone.
  It generalises `ProbeV0Contraction.rich`, which places one ground payload at one leaf.
- **The extraction** (`free_test`): `Iface.tests`' joint clause `Cons`, from `bridge`, solves
  every link of the witness and the test by one substitution per star, read off at `T`'s stars.
- So the information that a switching tree lacks, the joint consistency of the link equations,
  comes from the members' genericity at the atoms, kept independent leaf by leaf by unions and
  renaming fusions, and forced on every test by orthogonality.

**The statement's instances** (`dc_vehicle`, `typed_is_instance`, `dN_vehicle`,
`nested_is_instance`). For MIX-free derivations `dc` of `Γc = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` and `dN`
of `Γn = ⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` in the library's calculus (`Derivation`), the
library's polarised vehicle `Derivation.oneVehicle` is `ProbeV0C.typedV`, resp.
`ProbeV0Nested.typedN`, by `rfl`. So `ProbeV0Tree.typed_osequent` and
`ProbeV0Nested.nested_osequent` are the candidate statement `osequent Γ d.oneVehicle` at `dc` and
`dN`.

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`) with a site-only
selection, counting classes, the library's ray-injective execution, #292's linear base, stable
sites. A reconstruction, not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0) is
experimental; (c) stays the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0SoundnessScope

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident ProbeV0Contraction
  LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## A. Witnesses with prescribed ground payloads at the negative leaves -/

section Witness

variable (g : StableSite → Term signature)

/-- **The pattern of a witness payload at a leaf with the literal `L`**: `i·y`, `y` a variable,
at `Xᵢ`; the prescribed `i·g ℓ` at `Xᵢ^⊥`. -/
def RayPat (ℓ : StableSite) : Formula → Term signature → Prop
  | .atom i, x => ∃ y, x = dot (idxTerm i) (.var y)
  | .negAtom i, x => x = dot (idxTerm i) (g ℓ)
  | _, _ => False

/-- **Every ray of `W` is at a leaf of `C`, with its literal's pattern.** -/
def Patterned (C : Formula) (w : SequentVertex) (W : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
    W.rayRef k p = some (ray b ℓ x) → ∃ L v, LitAt C w ℓ L v ∧ RayPat g ℓ L x

variable {g}

theorem ren_idx (f : Nat → Nat) (i : Nat) (t : Term signature) :
    ren f (dot (idxTerm i) t) = dot (idxTerm i) (ren f t) := by
  unfold ren
  rw [subst_dot, subst_idxTerm]

/-- **A renaming keeps the pattern**: it renames the variable, and leaves `i·g ℓ` alone. -/
theorem rayPat_ren (hg : ∀ ℓ, Ground (g ℓ)) (f : Nat → Nat) :
    ∀ {ℓ : StableSite} {L : Formula} {x : Term signature}, RayPat g ℓ L x →
      RayPat g ℓ L (ren f x)
  | _, .atom i, _, ⟨y, e⟩ => ⟨f y, by rw [e, ren_idx]; rfl⟩
  | ℓ, .negAtom i, _, e => by rw [e]; exact ren_ground (ProbeV0Tree.ground_idx i (hg ℓ))
  | _, .tensor _ _, _, h => h.elim
  | _, .par _ _, _, h => h.elim

theorem rayPat_rA (hg : ∀ ℓ, Ground (g ℓ)) (a k : Nat) {ℓ : StableSite} {L : Formula}
    {x : Term signature} (h : RayPat g ℓ L x) : RayPat g ℓ L (rA a k x) := by
  unfold rA
  split
  · exact rayPat_ren hg _ h
  · exact h

/-- **A witness of `C` with every negative leaf carrying its prescribed ground payload**, in the
explicit family `WitF`, by induction on `C`: one-ray members at the atoms, the union at `⊗`, a
fusion at `⅋`. -/
theorem rich_all {σ : StableSite → Bool} (hg : ∀ ℓ, Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∀ (C : Formula) (w : SequentVertex), PolOK σ C w →
      ∃ W G, WitF C w W G ∧ Patterned g C w W
  | .atom i, w, _ => by
      refine ⟨one true (.address w) (dot (idxTerm i) X), one true (.address w) X,
        ⟨rfl, _, plainTerm_idxX i, gens_memO _ (.inr rfl), rfl⟩, fun {k p b ℓ x} h => ?_⟩
      obtain ⟨-, -, e⟩ := unary_rayRef h
      obtain ⟨-, rfl, rfl⟩ := ray_inj e
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, 0, rfl⟩
  | .negAtom i, w, _ => by
      refine ⟨one false (.address w) (dot (idxTerm i) (g (.address w))), one false (.address w) X,
        ⟨rfl, _, plain_idx i (hgp _), negS_testO (plain_idx i (hgp _))
          ⟨Term.var, fun _ => g (.address w), by
            rw [ProbeV0Tree.ground_idx i (hg _), subst_idx]⟩, rfl⟩,
        fun {k p b ℓ x} h => ?_⟩
      obtain ⟨-, -, e⟩ := unary_rayRef h
      obtain ⟨-, rfl, rfl⟩ := ray_inj e
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl⟩
  | .tensor a b, w, ⟨ha, hb⟩ => by
      obtain ⟨W₁, G₁, hw₁, p₁⟩ := rich_all hg hgp a _ ha
      obtain ⟨W₂, G₂, hw₂, p₂⟩ := rich_all hg hgp b _ hb
      refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, hw₁, hw₂, rfl, rfl⟩, fun {k p b' ℓ x} h => ?_⟩
      rcases gl_ref (V := W₁) (T := W₂) h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨L, v, hl, hr⟩ := p₁ h
        exact ⟨L, v, .inl hl, hr⟩
      · obtain ⟨L, v, hl, hr⟩ := p₂ h
        exact ⟨L, v, .inr hl, hr⟩
  | .par a b, w, ⟨ha, hb⟩ => by
      obtain ⟨W₁, G₁, hw₁, p₁⟩ := rich_all hg hgp a _ ha
      obtain ⟨W₂, G₂, hw₂, p₂⟩ := rich_all hg hgp b _ hb
      have Ia := iface_allF a _ ha
      have Ib := iface_allF b _ hb
      obtain ⟨a', ha'⟩ := (Ia.gen hw₁).2.occ_of (sites_nonempty a _)
      obtain ⟨b', hb'⟩ := (Ib.gen hw₂).2.occ_of (sites_nonempty b _)
      refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, a', b', hw₁, hw₂, ha', hb', rfl, rfl⟩,
        fun {k p bb ℓ x} h => ?_⟩
      rcases fuse_ray_cases (Ia.mem hw₁).2.1 (Ib.mem hw₂).2.1 h with
        ⟨k₁, ℓ₁, w₁, h₁, -, e⟩ | ⟨k₂, q, ℓ₂, w₂, h₂, ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩⟩
      · obtain ⟨-, rfl, rfl⟩ := ray_inj e
        obtain ⟨L, v, hl, hr⟩ := p₁ h₁
        exact ⟨L, v, .inl hl, rayPat_rA hg _ _ hr⟩
      · obtain ⟨-, rfl, rfl⟩ := ray_inj e
        obtain ⟨L, v, hl, hr⟩ := p₂ h₂
        exact ⟨L, v, .inr hl, rayPat_ren hg _ hr⟩
      · obtain ⟨-, rfl, rfl⟩ := ray_inj e
        obtain ⟨L, v, hl, hr⟩ := p₂ h₂
        exact ⟨L, v, .inr hl, hr⟩

end Witness

/-! ## B. Freedom of a test at its negative leaves -/

section Free

variable (g : StableSite → Term signature)

/-- **The value a solution gives a test's ray at a leaf with the literal `L`**: some `i·r` at
`Xᵢ`, exactly the prescribed `i·g ℓ` at `Xᵢ^⊥`. -/
def RayVal (ℓ : StableSite) : Formula → Term signature → Prop
  | .atom i, u => ∃ r, u = dot (idxTerm i) r
  | .negAtom i, u => u = dot (idxTerm i) (g ℓ)
  | _, _ => False

variable {g}

theorem rayVal_of_pat (hg : ∀ ℓ, Ground (g ℓ)) (θ : Nat → Term signature) :
    ∀ {ℓ : StableSite} {L : Formula} {x : Term signature}, RayPat g ℓ L x →
      RayVal g ℓ L (Term.subst θ x)
  | _, .atom i, _, ⟨y, e⟩ => ⟨θ y, by rw [e, subst_dot, subst_idxTerm]; rfl⟩
  | ℓ, .negAtom i, _, e => by rw [e]; exact ProbeV0Tree.ground_idx i (hg ℓ) θ
  | _, .tensor _ _, _, h => h.elim
  | _, .par _ _, _, h => h.elim

/-- **Freedom of a test at its negative leaves.** For a test `T` of `C` at `w` and any ground
plain payloads `g`, one substitution per star of `T` (`κ k` for the star `k`) sends every ray of
`T` of the test sign at a leaf `ℓ` with the literal `L` to `RayVal g ℓ L`: `i·g ℓ` at `Xᵢ^⊥`, some
`i·r` at `Xᵢ`. The witness of `rich_all` and `Iface.tests`' joint clause `Cons`. -/
theorem free_test (C : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : oitests C w T) (hg : ∀ ℓ, Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∃ κ : Nat → Nat → Term signature, ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
      T.rayRef k p = some (ray (!sg C w ℓ) ℓ t) →
        ∃ L v, LitAt C w ℓ L v ∧ RayVal g ℓ L (Term.subst (κ k) t) := by
  have hp : PolOK (sg C w) C w := polOK_aux _ C w fun _ _ => rfl
  have I := ifaceC C w
  obtain ⟨W, G, hw, hpat⟩ := rich_all hg hgp C w hp
  have hts := I.tests hT
  obtain ⟨-, κ, hκ⟩ := hts.2.2 hw
  refine ⟨fun k => κ (2 * k + 1), fun {k p ℓ t} ht => ?_⟩
  have hℓ : formulaSites C w ℓ := (loc_ray hts.1.loc ht).2
  obtain ⟨k₀, p₀, w₀, h₀⟩ := ProbeV0Transport.Iface.wit_ray I hw hℓ
  obtain ⟨L, v, hl, hr⟩ := hpat h₀
  refine ⟨L, v, hl, ?_⟩
  rw [← hκ ℓ k₀ p₀ k p w₀ t h₀ ht]
  exact rayVal_of_pat hg _ hr

theorem strip_dot (a b : Term signature) : strip (dot a b) = dot (strip a) (strip b) := by
  show Term.app (.plain 1) (fun i => strip (if i.val = 0 then a else b)) = _
  unfold dot
  congr 1
  funext i
  split <;> rfl

/-- **`gs` after a solution is a solution's grounding**: for a plain `t`, the plain ground part
of `t[θ]` is `t` under `gs ∘ θ`. -/
theorem gs_subst {t : Term signature} (ht : PlainTerm t) (θ : Nat → Term signature) :
    Term.subst (fun x => gs (θ x)) t = gs (Term.subst θ t) := by
  unfold gs
  rw [strip_subst ht, SourceDualDescent.subst_subst]

theorem rayVal_gs : ∀ {ℓ : StableSite} {L : Formula} {u : Term signature}, RayVal g ℓ L u →
    (∀ ℓ, Ground (g ℓ)) → (∀ ℓ, PlainTerm (g ℓ)) → RayVal g ℓ L (gs u)
  | _, .atom i, _, ⟨r, e⟩, _, _ => ⟨gs r, by
      rw [e]
      unfold gs
      rw [strip_dot, strip_of_plain (plainTerm_idxTerm i), subst_dot, subst_idxTerm]⟩
  | ℓ, .negAtom i, _, e, hg, hgp => by
      rw [e]
      unfold gs
      rw [strip_of_plain (plain_idx i (hgp ℓ))]
      exact ProbeV0Tree.ground_idx i (hg ℓ) _
  | _, .tensor _ _, _, h, _, _ => h.elim
  | _, .par _ _, _, h, _, _ => h.elim

/-- **Freedom with ground plain values**: as `free_test`, with every value of a test-sign ray
ground and plain, so that a value at a positive leaf is again admissible at its dual leaf. -/
theorem free_test_ground (C : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : oitests C w T) (hg : ∀ ℓ, Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∃ κ : Nat → Nat → Term signature, ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
      T.rayRef k p = some (ray (!sg C w ℓ) ℓ t) →
        ∃ L v, LitAt C w ℓ L v ∧ RayVal g ℓ L (Term.subst (κ k) t) ∧
          Ground (Term.subst (κ k) t) ∧ PlainTerm (Term.subst (κ k) t) := by
  obtain ⟨κ, hκ⟩ := free_test C w hT hg hgp
  refine ⟨fun k x => gs (κ k x), fun {k p ℓ t} ht => ?_⟩
  have pt : PlainTerm t := (loc_ray ((ifaceC C w).tests hT).1.loc ht).1
  obtain ⟨L, v, hl, hr⟩ := hκ ht
  rw [gs_subst pt]
  exact ⟨L, v, hl, rayVal_gs hr hg hgp, gs_ground _, gs_plain _⟩

end Free

/-! ## C. The candidate statement at two library derivations -/

section Instances

/-- **A MIX-free derivation of `Γc = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`**: `⊗` on two axioms, exchanges, `⅋`,
an exchange. -/
def dc : Derivation Γc :=
  .exch [] (.par (.exch [.negAtom 0] (.exch [] (.tensor (.ax 0) (.ax 1)))))

theorem dc_mixFree : dc.MixFree := ⟨trivial, trivial⟩

/-- **Its polarised vehicle is `typedV`.** -/
theorem dc_vehicle : dc.oneVehicle = typedV := rfl

/-- **`typed_osequent` is the candidate statement at `dc`.** -/
theorem typed_is_instance : osequent Γc dc.oneVehicle := typed_osequent

/-- **A MIX-free derivation of `Γn`**: `⊗` on two axioms, `⅋`, `⊗` with a third axiom (both
premises with nonempty contexts), exchanges, `⅋` in the context `FR`. -/
def dN : Derivation Γn :=
  .par (.exch [.tensor (.atom 0) (.atom 1)] (.exch []
    (.tensor (.par (.exch [.negAtom 0] (.exch [] (.tensor (.ax 0) (.ax 1)))))
      (.exch [] (.ax 2)))))

theorem dN_mixFree : dN.MixFree := ⟨⟨trivial, trivial⟩, trivial⟩

/-- **Its polarised vehicle is `typedN`.** -/
theorem dN_vehicle : dN.oneVehicle = typedN := rfl

/-- **`nested_osequent` is the candidate statement at `dN`.** -/
theorem nested_is_instance : osequent Γn dN.oneVehicle := nested_osequent

end Instances

end TranscendentalSyntax.MLL.ProbeV0SoundnessScope
