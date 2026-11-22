import Probe.V0Ident

/-!
# Probe (experiment only, #58 C3): signed coverage of identity vehicles in `𝒰ᵒ`

A wire `[σℓ ℓ(X), σ'ρℓ ρℓ(X)]` of the identity vehicle `V_C` of `⊢ C, C^⊥` links, at its end
at `ℓ`, only a ray of the **opposite** sign: a ray of a test of `C` of the test sign. `V0Ident`'s
`HasRayAt` forgets the sign (`coverage_iff`, `gammaN_coverage`); here the coverage is signed
(`HasSignedRayAt`, `partner_iff`).

- **The `⊗` rule** (`tensor_rule`). If `ℓ`'s parent in `C` is `⊗`, every test of `⟦C⟧_w` has a
  ray of the test sign at `ℓ`. The proof is by forcing: a witness member `G` of `C` in which
  `ℓ`'s ray is alone in its star, beside another star (`iso_witness`, by recursion on `C` through
  `V0Transport`'s named witness family `WitF`: unions at `⊗`, at `⅋` a fusion of a star other
  than `ℓ`'s); its union with a test is one class, solved by one substitution per star
  (`gen_cons`), so by #360's `singleClass_iff_of_linksSolvedBySubstitutions` every star reaches
  every star, and `ℓ`'s star needs a partner in the test.
- **The `⅋` rule** (`par_rule`). If `ℓ`'s parent is `⅋`, every member of `⟦C⟧_w` has a ray of
  the member sign at `ℓ`: the `⊗` rule for `C^⊥`, whose tests are the members of `C`
  (`ointerp_dual`).
- **The roots** (`atom_root_members`, `negAtom_root_tests`, `negAtom_empty_member`). For `Xᵢ`
  the members carry the root, for `Xᵢ^⊥` the tests do; `∅` is a member of `⟦Xᵢ^⊥⟧`, so the
  members of a negative literal do not.
- **Signed coverage** (`side_cover`, `identity_coverage`, `identity_partner`): through
  `V0Ident`'s relocation (`oitests_dual_reloc`), every wire of `V_C` has a partner in `T` or in
  `B`, for every test `T` of `C` at `w` and every test `B` of `C^⊥` at `w'`.
- **Checks**: `gammaN_coverage_signed` (the signed `gammaN_coverage`, from the general rules) and
  the instance `(X₀ ⊗ X₁^⊥) ⅋ X₂` (`fm_tests`, `fm_members`, `fm_coverage`).

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), narrower than
ES2022's objective fragment after Def 2.2; counting classes, the library's ray-injective
execution, #292's linear base, stable sites. A reconstruction, not ES2022 Def 6.1, Def 6.13 or
Thm 6.14 as printed. Coverage is a necessary condition for identity soundness, not identity
soundness itself: no wire contraction is proved here.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Coverage

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident
  LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## A. Signed rays, partners, and the kinds of leaves -/

section Leaves

/-- **`Φ` has a ray of sign `b` at `ℓ`.** `HasRayAt` (`V0Ident`) is this with the sign
forgotten. -/
def HasSignedRayAt (Φ : RawConstellation signature) (b : Bool) (ℓ : StableSite) : Prop :=
  ∃ k p t, Φ.rayRef k p = some (ray b ℓ t)

theorem HasSignedRayAt.hasRayAt {Φ : RawConstellation signature} {b : Bool} {ℓ : StableSite}
    (h : HasSignedRayAt Φ b ℓ) : HasRayAt Φ ℓ :=
  let ⟨k, p, t, h⟩ := h
  ⟨k, p, b, t, h⟩

/-- **`Φ` has a partner for the ray `x`**: a ray dual to it. -/
def Partner (Φ : RawConstellation signature) (x : Term signature) : Prop :=
  ∃ k p y, Φ.rayRef k p = some y ∧ Dual selectStable x y

/-- **A wire end `bℓ(X)` has a partner in a located `Φ` exactly when `Φ` has a ray of the
opposite sign at `ℓ`.** A ray of the same sign at `ℓ`, which `HasRayAt` also counts, is not one. -/
theorem partner_iff {L : StableSite → Prop} {Φ : RawConstellation signature} (hΦ : OLocated L Φ)
    (b : Bool) (ℓ : StableSite) : Partner Φ (ray b ℓ X) ↔ HasSignedRayAt Φ (!b) ℓ := by
  constructor
  · rintro ⟨k, p, y, hy, hd⟩
    rcases hΦ k p y hy with ⟨b', ℓ', t, -, ht, rfl⟩ | hp
    · obtain ⟨hb, rfl, -⟩ := (dual_ray_iff plainTerm_X ht).mp hd
      refine ⟨k, p, t, ?_⟩
      rw [hb, Bool.not_not]
      exact hy
    · exact absurd hd (not_dual_plain_right hp)
  · rintro ⟨k, p, t, h⟩
    exact ⟨k, p, _, h, (dual_ray_iff plainTerm_X (loc_ray hΦ h).1).mpr
      ⟨(Bool.not_not b).symm, rfl, unif_X t⟩⟩

/-- **`ℓ` is a leaf of `C` at `w` whose parent connective is `⊗`.** -/
def TensorLeaf : Formula → SequentVertex → StableSite → Prop
  | .atom _, _, _ => False
  | .negAtom _, _, _ => False
  | .tensor a b, w, ℓ =>
      (a.IsAtomic = true ∧ ℓ = .address (child w .left)) ∨
        (b.IsAtomic = true ∧ ℓ = .address (child w .right)) ∨
          TensorLeaf a (child w .left) ℓ ∨ TensorLeaf b (child w .right) ℓ
  | .par a b, w, ℓ => TensorLeaf a (child w .left) ℓ ∨ TensorLeaf b (child w .right) ℓ

/-- **`ℓ` is a leaf of `C` at `w` whose parent connective is `⅋`.** -/
def ParLeaf : Formula → SequentVertex → StableSite → Prop
  | .atom _, _, _ => False
  | .negAtom _, _, _ => False
  | .tensor a b, w, ℓ => ParLeaf a (child w .left) ℓ ∨ ParLeaf b (child w .right) ℓ
  | .par a b, w, ℓ =>
      (a.IsAtomic = true ∧ ℓ = .address (child w .left)) ∨
        (b.IsAtomic = true ∧ ℓ = .address (child w .right)) ∨
          ParLeaf a (child w .left) ℓ ∨ ParLeaf b (child w .right) ℓ

theorem atomic_self : ∀ {a : Formula} (v : SequentVertex), a.IsAtomic = true →
    formulaSites a v (.address v)
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor _ _, _, h => nomatch h
  | .par _ _, _, h => nomatch h

theorem tensorLeaf_sites : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite},
    TensorLeaf C w ℓ → formulaSites C w ℓ
  | .atom _, _, _, h => h.elim
  | .negAtom _, _, _, h => h.elim
  | .tensor _ _, w, _, h => by
      rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | h | h
      · exact .inl (atomic_self (child w .left) ha)
      · exact .inr (atomic_self (child w .right) hb)
      · exact .inl (tensorLeaf_sites h)
      · exact .inr (tensorLeaf_sites h)
  | .par _ _, _, _, h => h.elim (fun h => .inl (tensorLeaf_sites h))
      (fun h => .inr (tensorLeaf_sites h))

theorem parLeaf_sites : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite},
    ParLeaf C w ℓ → formulaSites C w ℓ
  | .atom _, _, _, h => h.elim
  | .negAtom _, _, _, h => h.elim
  | .tensor _ _, _, _, h => h.elim (fun h => .inl (parLeaf_sites h))
      (fun h => .inr (parLeaf_sites h))
  | .par _ _, w, _, h => by
      rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | h | h
      · exact .inl (atomic_self (child w .left) ha)
      · exact .inr (atomic_self (child w .right) hb)
      · exact .inl (parLeaf_sites h)
      · exact .inr (parLeaf_sites h)

/-- **Every leaf is a `⊗`-leaf, a `⅋`-leaf, or the root of a literal.** -/
theorem leaf_cases : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}, formulaSites C w ℓ →
    TensorLeaf C w ℓ ∨ ParLeaf C w ℓ ∨ (C.IsAtomic = true ∧ ℓ = .address w)
  | .atom _, _, _, h => .inr (.inr ⟨rfl, h⟩)
  | .negAtom _, _, _, h => .inr (.inr ⟨rfl, h⟩)
  | .tensor _ _, _, _, h => by
      rcases h with h | h
      · rcases leaf_cases h with h' | h' | ⟨ha, e⟩
        · exact .inl (.inr (.inr (.inl h')))
        · exact .inr (.inl (.inl h'))
        · exact .inl (.inl ⟨ha, e⟩)
      · rcases leaf_cases h with h' | h' | ⟨hb, e⟩
        · exact .inl (.inr (.inr (.inr h')))
        · exact .inr (.inl (.inr h'))
        · exact .inl (.inr (.inl ⟨hb, e⟩))
  | .par _ _, _, _, h => by
      rcases h with h | h
      · rcases leaf_cases h with h' | h' | ⟨ha, e⟩
        · exact .inl (.inl h')
        · exact .inr (.inl (.inr (.inr (.inl h'))))
        · exact .inr (.inl (.inl ⟨ha, e⟩))
      · rcases leaf_cases h with h' | h' | ⟨hb, e⟩
        · exact .inl (.inr h')
        · exact .inr (.inl (.inr (.inr (.inr h'))))
        · exact .inr (.inl (.inr (.inl ⟨hb, e⟩)))

theorem dual_isAtomic : ∀ (a : Formula), a.dual.IsAtomic = a.IsAtomic
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor _ _ => rfl
  | .par _ _ => rfl

/-- **A `⅋`-leaf of `C` is a `⊗`-leaf of `C^⊥`.** -/
theorem parLeaf_dual : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite},
    ParLeaf C w ℓ → TensorLeaf C.dual w ℓ
  | .atom _, _, _, h => h.elim
  | .negAtom _, _, _, h => h.elim
  | .tensor _ _, _, _, h => h.elim (fun h => .inl (parLeaf_dual h))
      (fun h => .inr (parLeaf_dual h))
  | .par a b, _, _, h => by
      rcases h with ⟨ha, e⟩ | ⟨hb, e⟩ | h | h
      · exact .inl ⟨(dual_isAtomic a).trans ha, e⟩
      · exact .inr (.inl ⟨(dual_isAtomic b).trans hb, e⟩)
      · exact .inr (.inr (.inl (parLeaf_dual h)))
      · exact .inr (.inr (.inr (parLeaf_dual h)))

theorem negLeaf_false {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : ¬ formulaSites C w ℓ) : negLeaf C w ℓ = false := by
  cases e : negLeaf C w ℓ
  · rfl
  · exact (h (negLeaf_sites C w ℓ e)).elim

/-- **At a leaf, the dual flips the sign.** -/
theorem negLeaf_dual : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite},
    formulaSites C w ℓ → negLeaf C.dual w ℓ = !negLeaf C w ℓ
  | .atom _, w, ℓ, h => by
      have e : ℓ = .address w := h
      subst e
      simp [Formula.dual, negLeaf]
  | .negAtom _, w, ℓ, h => by
      have e : ℓ = .address w := h
      subst e
      simp [Formula.dual, negLeaf]
  | .tensor a b, w, ℓ, h => by
      show (negLeaf a.dual _ ℓ || negLeaf b.dual _ ℓ) = !(negLeaf a _ ℓ || negLeaf b _ ℓ)
      rcases h with h | h
      · have hb : ¬ formulaSites b (child w .right) ℓ := formulaSites_apart a b w ℓ h
        have hb' : ¬ formulaSites b.dual (child w .right) ℓ := by rwa [formulaSites_dual]
        rw [negLeaf_dual h, negLeaf_false hb, negLeaf_false hb']
        simp
      · have ha : ¬ formulaSites a (child w .left) ℓ := fun h' => formulaSites_apart a b w ℓ h' h
        have ha' : ¬ formulaSites a.dual (child w .left) ℓ := by rwa [formulaSites_dual]
        rw [negLeaf_dual h, negLeaf_false ha, negLeaf_false ha']
        simp
  | .par a b, w, ℓ, h => by
      show (negLeaf a.dual _ ℓ || negLeaf b.dual _ ℓ) = !(negLeaf a _ ℓ || negLeaf b _ ℓ)
      rcases h with h | h
      · have hb : ¬ formulaSites b (child w .right) ℓ := formulaSites_apart a b w ℓ h
        have hb' : ¬ formulaSites b.dual (child w .right) ℓ := by rwa [formulaSites_dual]
        rw [negLeaf_dual h, negLeaf_false hb, negLeaf_false hb']
        simp
      · have ha : ¬ formulaSites a (child w .left) ℓ := fun h' => formulaSites_apart a b w ℓ h' h
        have ha' : ¬ formulaSites a.dual (child w .left) ℓ := by rwa [formulaSites_dual]
        rw [negLeaf_dual h, negLeaf_false ha, negLeaf_false ha']
        simp

/-- **The member sign of `C^⊥` is the test sign of `C`**, at the leaves of `C`. -/
theorem sg_dual {C : Formula} {w : SequentVertex} {ℓ : StableSite} (h : formulaSites C w ℓ) :
    (!sg C.dual w ℓ) = sg C w ℓ := by
  show (!!negLeaf C.dual w ℓ) = !negLeaf C w ℓ
  rw [Bool.not_not, negLeaf_dual h]

end Leaves

/-! ## B. Step 1: a witness that isolates a `⊗`-leaf -/

section Witness

/-- **`ℓ` is isolated in `G`**: every ray of the star `a` is at `ℓ` (one ray, for a generic side),
and `G` has another star `a'`. -/
def Isolates (G : RawConstellation signature) (ℓ : StableSite) : Prop :=
  ∃ a a', a ≠ a' ∧ (G a).isSome ∧ (G a').isSome ∧
    ∀ p x, G.rayRef a p = some x → ∃ b t, x = ray b ℓ t

/-- **A literal's witness** `[cℓ(X)]`: the star `0`, all of whose rays are at its site. -/
theorem literal_witness : ∀ {C : Formula} (v : SequentVertex), C.IsAtomic = true →
    ∃ W G, WitF C v W G ∧ (G 0).isSome ∧
      ∀ p x, G.rayRef 0 p = some x → ∃ b t, x = ray b (.address v) t
  | .atom _, _, _ => ⟨_, _, ⟨rfl, X, plainTerm_X, gens_memO _ (.inl rfl), rfl⟩, rfl,
      fun _ _ h => ⟨true, X, (unary_rayRef h).2.2⟩⟩
  | .negAtom _, _, _ => ⟨_, _, ⟨rfl, X, plainTerm_X, negS_testO plainTerm_X (unif_X _), rfl⟩, rfl,
      fun _ _ h => ⟨false, X, (unary_rayRef h).2.2⟩⟩
  | .tensor _ _, _, h => nomatch h
  | .par _ _, _, h => nomatch h

/-- **Every formula has a witness**, and its generic twin has a star. -/
theorem some_witness (C : Formula) (v : SequentVertex) :
    ∃ W G a, WitF C v W G ∧ (G a).isSome := by
  obtain ⟨G, hG⟩ := (ifaceC C v).base
  obtain ⟨a, ha⟩ := ((ifaceC C v).gen hG).2.occ_of (sites_nonempty C v)
  exact ⟨G, G, a, hG, ha⟩

/-- **Step 1: a witness of `C` isolating a `⊗`-leaf `ℓ`**, by recursion on `C`. At `ℓ`'s
`⊗`-parent the union keeps the atom's star `[cℓ(X)]` beside the other side's stars; a `⊗`
ancestor adds stars by a union; at a `⅋` ancestor the fusion takes a star of `ℓ`'s side other than
`ℓ`'s (there is one, `a'`) and any star of the other side. -/
theorem iso_witness : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite), TensorLeaf C w ℓ →
    ∃ W G, WitF C w W G ∧ Isolates G ℓ
  | .atom _, _, _, h => h.elim
  | .negAtom _, _, _, h => h.elim
  | .tensor a b, w, _, h => by
      rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | h | h
      · obtain ⟨W₁, G₁, hw₁, o₁, r₁⟩ := literal_witness (child w .left) ha
        obtain ⟨W₂, G₂, b₀, hw₂, o₂⟩ := some_witness b (child w .right)
        refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, hw₁, hw₂, rfl, rfl⟩, 2 * 0, 2 * b₀ + 1, by omega,
          (occ_even 0).trans o₁, (occ_odd b₀).trans o₂, fun p x hx => ?_⟩
        exact r₁ p x ((gl_refV 0 p).symm.trans hx)
      · obtain ⟨W₁, G₁, a₀, hw₁, o₁⟩ := some_witness a (child w .left)
        obtain ⟨W₂, G₂, hw₂, o₂, r₂⟩ := literal_witness (child w .right) hb
        refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, hw₁, hw₂, rfl, rfl⟩, 2 * 0 + 1, 2 * a₀, by omega,
          (occ_odd 0).trans o₂, (occ_even a₀).trans o₁, fun p x hx => ?_⟩
        exact r₂ p x ((gl_refT 0 p).symm.trans hx)
      · obtain ⟨W₁, G₁, hw₁, a₁, a₁', hne, o, o', r⟩ := iso_witness a (child w .left) _ h
        obtain ⟨W₂, G₂, b₀, hw₂, -⟩ := some_witness b (child w .right)
        refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, hw₁, hw₂, rfl, rfl⟩, 2 * a₁, 2 * a₁', by omega,
          (occ_even a₁).trans o, (occ_even a₁').trans o', fun p x hx => ?_⟩
        exact r p x ((gl_refV a₁ p).symm.trans hx)
      · obtain ⟨W₁, G₁, a₀, hw₁, -⟩ := some_witness a (child w .left)
        obtain ⟨W₂, G₂, hw₂, b₁, b₁', hne, o, o', r⟩ := iso_witness b (child w .right) _ h
        refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, hw₁, hw₂, rfl, rfl⟩, 2 * b₁ + 1, 2 * b₁' + 1, by omega,
          (occ_odd b₁).trans o, (occ_odd b₁').trans o', fun p x hx => ?_⟩
        exact r p x ((gl_refT b₁ p).symm.trans hx)
  | .par a b, w, _, h => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, hw₁, a₁, a₁', hne, o, o', r⟩ := iso_witness a (child w .left) _ h
        obtain ⟨W₂, G₂, b₀, hw₂, ob⟩ := some_witness b (child w .right)
        refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, a₁', b₀, hw₁, hw₂, o', ob, rfl, rfl⟩, 2 * a₁, 2 * a₁',
          by omega, (fuse_occ_iff _).mpr (.inr (.inl ⟨by omega, by omega, ?_⟩)),
          (fuse_occ_iff _).mpr (.inl ⟨rfl, o', ob⟩), fun p x hx => ?_⟩
        · rwa [show 2 * a₁ / 2 = a₁ by omega]
        · rw [fuse_refX hne] at hx
          exact r p x hx
      · obtain ⟨W₁, G₁, a₀, hw₁, oa⟩ := some_witness a (child w .left)
        obtain ⟨W₂, G₂, hw₂, b₁, b₁', hne, o, o', r⟩ := iso_witness b (child w .right) _ h
        refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, a₀, b₁', hw₁, hw₂, oa, o', rfl, rfl⟩, 2 * b₁ + 1, 2 * a₀,
          by omega, (fuse_occ_iff _).mpr (.inr (.inr ⟨by omega, by omega, ?_⟩)),
          (fuse_occ_iff _).mpr (.inl ⟨rfl, oa, o'⟩), fun p x hx => ?_⟩
        · rwa [show (2 * b₁ + 1) / 2 = b₁ by omega]
        · rw [fuse_refY hne] at hx
          exact r p x hx

end Witness

/-! ## C. Steps 2 to 6: the `⊗` rule -/

section TensorRule

/-- **The `⊗` rule: if `ℓ`'s parent in `C` is `⊗`, every test of `⟦C⟧_w` has a ray of the test
sign `!σℓ` at `ℓ`.** The hand proof's steps:
2. the isolating witness's generic twin `G` is a member, a generic side (`Iface.gen`);
3. a test `T` is orthogonal to it: `G ⊎ T` is in `𝒰ᵒ`, with one class;
4. without a test-sign ray at `ℓ`, no link leaves `ℓ`'s star (`gl_links`: the links of `G ⊎ T`
   join a ray of `G` to a test-sign ray of `T` at its site);
5. `gen_cons` maps each variable of `G` to the payload of its unique partner, the identity on `T`:
   one substitution per star solving the links (#360's `LinksSolvedBySubstitutions`);
6. #360: one class, so acyclic, so every two stars reach each other; but `ℓ`'s star reaches only
   itself, and `G` has another star. -/
theorem tensor_rule {C : Formula} {w : SequentVertex} {ℓ : StableSite} (hℓ : TensorLeaf C w ℓ)
    {T : RawConstellation signature} (hT : oitests C w T) : HasSignedRayAt T (!sg C w ℓ) ℓ := by
  obtain ⟨W, G, hw, a, a', hne, ha, ha', hiso⟩ := iso_witness C w ℓ hℓ
  have I := ifaceC C w
  obtain ⟨mG, gG⟩ := I.gen hw
  have hO : OOneAt (formulaSites C w) G T := hT.2 G mG
  have hPre : PreTest T (formulaSites C w) (sg C w) := (I.tests hT).1
  obtain ⟨N, hN⟩ := hO.1.1.1
  have hone : (Gl G T).AtMostOnePartner selectStable := hO.1.1.2.1
  obtain ⟨κ, hκ⟩ := gen_cons gG hPre
  have hsol : (Gl G T).LinksSolvedBySubstitutions selectStable κ :=
    gl_solved gG.vside hPre κ (Cons.solves hκ)
  have hac := hone.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions hN hsol hO.2
  obtain ⟨-, hreach⟩ := (hone.singleClass_iff_of_linksSolvedBySubstitutions hN hsol hac).mp hO.2
  refine Classical.byContradiction fun hno => ?_
  have closed : ∀ x y, (Gl G T).LinkedRefs selectStable x y → x.1 = 2 * a → y.1 = 2 * a := by
    intro x y hxy hx
    exfalso
    rcases gl_links gG.vside hPre hxy with H | H
    · obtain ⟨ℓ', k, p, k', p', w', t, h1, h2, -, rfl, rfl⟩ := H
      obtain rfl : k = a := by simp only at hx; omega
      obtain ⟨b, t', e⟩ := hiso p _ h1
      obtain ⟨-, rfl, -⟩ := ray_inj e
      exact hno ⟨k', p', t, h2⟩
    · have := (vt_parity H).2
      omega
  have := RawConstellation.LinkReach.of_linkClosed (fun n => n = 2 * a) closed
    (hreach ⟨2 * a, gl_occV ha⟩ ⟨2 * a', gl_occV ha'⟩) rfl
  simp only at this
  omega

/-- **The same rule from `Iface.tests`' tree clause.** Steps 3, 5 and 6 are already packaged
there (`gen_tree`: `gen_cons` with the probe's `acyclic_of_singleClassS` and `allReach`, the
copies of #360's lemmas); only the isolating witness (step 1) and step 4 are new. -/
theorem tensor_rule_of_tree {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    (hℓ : TensorLeaf C w ℓ) {T : RawConstellation signature} (hT : oitests C w T) :
    HasSignedRayAt T (!sg C w ℓ) ℓ := by
  obtain ⟨W, G, hw, a, a', hne, ha, ha', hiso⟩ := iso_witness C w ℓ hℓ
  have I := ifaceC C w
  obtain ⟨-, gG⟩ := I.gen hw
  obtain ⟨hPre, htree, -⟩ := I.tests hT
  obtain ⟨-, hreach⟩ := htree hw
  refine Classical.byContradiction fun hno => ?_
  have := gl_closed gG.vside hPre (fun n => n = 2 * a) (fun x y H => ?_)
    (hreach ⟨2 * a, gl_occV ha⟩ ⟨2 * a', gl_occV ha'⟩) rfl
  · simp only at this
    omega
  · obtain ⟨ℓ', k, p, k', p', w', t, h1, h2, -, rfl, rfl⟩ := H
    simp only
    refine ⟨fun e => ?_, fun e => by omega⟩
    obtain rfl : k = a := by omega
    obtain ⟨b, t', e⟩ := hiso p _ h1
    obtain ⟨-, rfl, -⟩ := ray_inj e
    exact (hno ⟨k', p', t, h2⟩).elim

end TensorRule

/-! ## D. Step 7: the `⅋` rule by duality, and the roots -/

section ParRule

/-- **The members of `C` are the tests of `C^⊥`**: `ointerp_dual` for `C^⊥`, with `C^⊥⊥ = C`, at
the same sites. -/
theorem ointerp_eq_oitests_dual (C : Formula) (w : SequentVertex) :
    ointerp C w = oitests C.dual w := by
  have h := ointerp_dual C.dual w
  rwa [Formula.dual_dual] at h

/-- **The `⅋` rule: if `ℓ`'s parent in `C` is `⅋`, every member of `⟦C⟧_w` has a ray of the
member sign `σℓ` at `ℓ`.** `ℓ` is a `⊗`-leaf of `C^⊥`, whose tests are the members of `C`, and
the test sign of `C^⊥` is the member sign of `C`. -/
theorem par_rule {C : Formula} {w : SequentVertex} {ℓ : StableSite} (hℓ : ParLeaf C w ℓ)
    {M : RawConstellation signature} (hM : ointerp C w M) : HasSignedRayAt M (sg C w ℓ) ℓ := by
  rw [ointerp_eq_oitests_dual] at hM
  have h := tensor_rule (parLeaf_dual hℓ) hM
  rwa [sg_dual (parLeaf_sites hℓ)] at h

/-- **The root of `Xᵢ`: every member has `+` there** (`member_sideΩ`). -/
theorem atom_root_members {i : Nat} {w : SequentVertex} {M : RawConstellation signature}
    (hM : ointerp (.atom i) w M) : HasSignedRayAt M true (.address w) := by
  obtain ⟨s, r, hS, hne, -⟩ := member_sideΩ hM
  exact ⟨r.1, r.2, s, hS.special hne⟩

/-- **The root of `Xᵢ^⊥`: every test has `+`, the test sign, there** (`member_side`: the tests of
`Xᵢ^⊥` are the members of `¬¬Ωᵒ_i`). -/
theorem negAtom_root_tests {i : Nat} {w : SequentVertex} {T : RawConstellation signature}
    (hT : oitests (.negAtom i) w T) : HasSignedRayAt T true (.address w) := by
  obtain ⟨s, r, hS, hne, -⟩ := member_side hT
  exact ⟨r.1, r.2, s, hS.special hne⟩

/-- **At the root of a literal only one side covers.** `∅` is a member of `⟦Xᵢ^⊥⟧_w` (a test of
`Xᵢ`, `empty_gensTestO`) and has no ray, so "every member covers the root" fails for `Xᵢ^⊥`; dually
`∅` is a test of `Xᵢ`. -/
theorem negAtom_empty_member (i : Nat) (w : SequentVertex) :
    ointerp (.negAtom i) w (emptyConstellation signature) ∧
      oitests (.atom i) w (emptyConstellation signature) ∧
        ∀ b ℓ, ¬ HasSignedRayAt (emptyConstellation signature) b ℓ :=
  ⟨test_of_gensTestO empty_gensTestO, test_of_gensTestO empty_gensTestO,
    fun _ _ ⟨_, _, _, h⟩ => by cases h⟩

end ParRule

/-! ## E. Signed coverage, and step 8: the identity vehicles -/

section Coverage

variable {ρ : SiteRelocation}

/-- **Signed coverage, on `C` alone.** At every leaf `ℓ` of `C` at `w`, every test of `⟦C⟧_w` has
a ray of the test sign (`⊗`-leaves, and the root of `Xᵢ^⊥`), or every member has a ray of the
member sign (`⅋`-leaves, and the root of `Xᵢ`). -/
theorem side_cover {C : Formula} {w : SequentVertex} {ℓ : StableSite} (hℓ : formulaSites C w ℓ) :
    (∀ T, oitests C w T → HasSignedRayAt T (!sg C w ℓ) ℓ) ∨
      (∀ M, ointerp C w M → HasSignedRayAt M (sg C w ℓ) ℓ) := by
  rcases leaf_cases hℓ with h | h | ⟨hC, rfl⟩
  · exact .inl fun T hT => tensor_rule h hT
  · exact .inr fun M hM => par_rule h hM
  · cases C with
    | atom i => exact .inr fun M hM => atom_root_members hM
    | negAtom i =>
        refine .inl fun T hT => ?_
        have e : (!sg (.negAtom i) w (.address w)) = true := by simp [sg, negLeaf]
        rw [e]
        exact negAtom_root_tests hT
    | tensor => nomatch hC
    | par => nomatch hC

/-- **Signed rays are carried by a relocation** (`hasRayAt_relocate` with the sign). -/
theorem hasSignedRayAt_relocate {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hΦ : OLocated L Φ) (b : Bool) (ℓ : StableSite) :
    HasSignedRayAt (ρ.relocate Φ) b (ρ.map ℓ) ↔ HasSignedRayAt Φ b ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [rayRef_mapRays] at h
    cases h0 : Φ.rayRef k p with
    | none => rw [h0] at h; cases h
    | some y =>
      rw [h0] at h
      have h' : ρ.ray y = ray b (ρ.map ℓ) t := Option.some.inj h
      rcases hΦ k p y h0 with ⟨b', ℓ', t', -, -, rfl⟩ | hp
      · rw [reloc_ray] at h'
        obtain ⟨eb, e, et⟩ := ray_inj h'
        exact ⟨k, p, t, by rw [h0, eb, ρ.injective e, et]⟩
      · rw [ρ.ray_plain hp] at h'
        exact absurd (h' ▸ hp) ray_not_plain
  · rintro ⟨k, p, t, h⟩
    refine ⟨k, p, t, ?_⟩
    rw [rayRef_mapRays, h]
    exact congrArg some (reloc_ray ρ b ℓ t)

/-- **The sign of a leaf is carried by a relocation moving `w` to `w'`.** -/
theorem negLeaf_reloc : ∀ (C : Formula) {w w' : SequentVertex}, Moves ρ w w' → ∀ ℓ,
    negLeaf C w' (ρ.map ℓ) = negLeaf C w ℓ
  | .atom _, _, _, _, _ => rfl
  | .negAtom _, w, w', h, ℓ => by
      show decide (ρ.map ℓ = .address w') = decide (ℓ = .address w)
      rw [← h.self]
      exact decide_eq_decide.mpr ⟨fun e => ρ.injective e, fun e => e ▸ rfl⟩
  | .tensor a b, _, _, h, ℓ => by
      show (negLeaf a _ _ || negLeaf b _ _) = (negLeaf a _ _ || negLeaf b _ _)
      rw [negLeaf_reloc a (h.child _) ℓ, negLeaf_reloc b (h.child _) ℓ]
  | .par a b, _, _, h, ℓ => by
      show (negLeaf a _ _ || negLeaf b _ _) = (negLeaf a _ _ || negLeaf b _ _)
      rw [negLeaf_reloc a (h.child _) ℓ, negLeaf_reloc b (h.child _) ℓ]

/-- **The test sign of `C^⊥` at `ρℓ` is the member sign of `C` at `ℓ`.** -/
theorem sg_dual_reloc {C : Formula} {w w' : SequentVertex} (h : Moves ρ w w') {ℓ : StableSite}
    (hℓ : formulaSites C w ℓ) : (!sg C.dual w' (ρ.map ℓ)) = sg C w ℓ := by
  show (!!negLeaf C.dual w' (ρ.map ℓ)) = !negLeaf C w ℓ
  rw [Bool.not_not, negLeaf_reloc C.dual h ℓ, negLeaf_dual hℓ]

/-- **So the wire of `V_C` at `ℓ` is `[σℓ ℓ(X), (!σℓ) ρℓ(X)]`**: its end at `ρℓ` carries the
member sign of `C^⊥`, the opposite of `C`'s at `ℓ`. -/
theorem wire_signs {C : Formula} {w w' : SequentVertex} (h : Moves ρ w w') {ℓ : StableSite}
    (hℓ : formulaSites C w ℓ) : sg C.dual w' (ρ.map ℓ) = !sg C w ℓ := by
  rw [← sg_dual_reloc h hℓ, Bool.not_not]

/-- **Step 8, signed coverage for identity vehicles.** Let `ρ` move `w` to `w'` (`Moves`), `ℓ` a
leaf of `C` at `w`, `T` a test of `C` at `w` and `B` a test of `C^⊥` at `w'`. Then `T` has a ray
of the test sign of `C` at `ℓ`, or `B` has a ray of the test sign of `C^⊥` at `ρℓ`. Through
`oitests_dual_reloc`, `B` is a relocated member of `⟦C⟧_w`, and `side_cover` decides the side. -/
theorem identity_coverage (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w')
    {ℓ : StableSite} (hℓ : formulaSites C w ℓ) {T B : RawConstellation signature}
    (hT : oitests C w T) (hB : oitests C.dual w' B) :
    HasSignedRayAt T (!sg C w ℓ) ℓ ∨ HasSignedRayAt B (!sg C.dual w' (ρ.map ℓ)) (ρ.map ℓ) := by
  rw [sg_dual_reloc h hℓ]
  rw [oitests_dual_reloc C h] at hB
  obtain ⟨M, hM, rfl⟩ := hB
  exact (side_cover hℓ).imp (fun H => H T hT)
    (fun H => (hasSignedRayAt_relocate (ointerp_sub C w M hM).2 _ ℓ).mpr (H M hM))

/-- **Each wire of `V_C` has a partner at one of its ends**: the wire at the leaf `ℓ` is
`[σℓ ℓ(X), σ'ρℓ ρℓ(X)]`, `σ` and `σ'` the member signs of `C` and `C^⊥` (`wire_signs`), and one
of its ends has a dual ray in `T` or in `B`. -/
theorem identity_partner (C : Formula) {w w' : SequentVertex} (h : Moves ρ w w')
    {ℓ : StableSite} (hℓ : formulaSites C w ℓ) {T B : RawConstellation signature}
    (hT : oitests C w T) (hB : oitests C.dual w' B) :
    Partner T (ray (sg C w ℓ) ℓ X) ∨ Partner B (ray (sg C.dual w' (ρ.map ℓ)) (ρ.map ℓ) X) := by
  rw [partner_iff hT.1.2, partner_iff hB.1.2]
  exact identity_coverage C h hℓ hT hB

end Coverage

/-! ## F. Checks: `Γn` again, and a formula with a negative literal -/

section Checks

/-- **`gammaN_coverage`, signed, from the general rules**: `u₀`, `u₁` are `⊗`-leaves of
`FL = (X₀ ⊗ X₁) ⅋ X₂` (`tensor_rule`), `u₂` is a `⅋`-leaf (`par_rule`, relocated by
`gammaN_reloc`). -/
theorem gammaN_coverage_signed {A B : RawConstellation signature} (hA : oitests FL r₀ A)
    (hB : oitests FR r₁ B) :
    HasSignedRayAt A false u0 ∧ HasSignedRayAt A false u1 ∧
      HasSignedRayAt B true ((swapRel 0 1).map u2) := by
  refine ⟨tensor_rule (C := FL) (w := r₀) (ℓ := u0) (.inl (.inl ⟨rfl, rfl⟩)) hA,
    tensor_rule (C := FL) (w := r₀) (ℓ := u1) (.inl (.inr (.inl ⟨rfl, rfl⟩))) hA, ?_⟩
  rw [gammaN_reloc.1] at hB
  obtain ⟨M, hM, rfl⟩ := hB
  exact (hasSignedRayAt_relocate (ointerp_sub FL r₀ M hM).2 _ u2).mpr
    (par_rule (C := FL) (w := r₀) (ℓ := u2) (.inr (.inl ⟨rfl, rfl⟩)) hM)

/-- **And `gammaN_coverage` itself, its statement, by forgetting the signs.** -/
theorem gammaN_coverage_of_signed {A B : RawConstellation signature} (hA : oitests FL r₀ A)
    (hB : oitests FR r₁ B) :
    HasRayAt A u0 ∧ HasRayAt A u1 ∧ HasRayAt B ((swapRel 0 1).map u2) :=
  let ⟨h0, h1, h2⟩ := gammaN_coverage_signed hA hB
  ⟨h0.hasRayAt, h1.hasRayAt, h2.hasRayAt⟩

/-- **`C = (X₀ ⊗ X₁^⊥) ⅋ X₂`** at `r₀`: a negative literal, both connectives, the leaves `u₀`,
`u₁`, `u₂` of `Γn`. -/
abbrev Fm : Formula := .par (.tensor (.atom 0) (.negAtom 1)) (.atom 2)

/-- **The tests of `C` carry `−u₀` and `+u₁`**: the test signs of `X₀` and of `X₁^⊥`, both under
`⊗`. -/
theorem fm_tests {T : RawConstellation signature} (hT : oitests Fm r₀ T) :
    HasSignedRayAt T false u0 ∧ HasSignedRayAt T true u1 := by
  have h0 := tensor_rule (C := Fm) (w := r₀) (ℓ := u0) (.inl (.inl ⟨rfl, rfl⟩)) hT
  have h1 := tensor_rule (C := Fm) (w := r₀) (ℓ := u1) (.inl (.inr (.inl ⟨rfl, rfl⟩))) hT
  have e0 : (!sg Fm r₀ u0) = false := by decide
  have e1 : (!sg Fm r₀ u1) = true := by decide
  rw [e0] at h0
  rw [e1] at h1
  exact ⟨h0, h1⟩

/-- **The members of `C` carry `+u₂`**: the member sign of `X₂`, under `⅋`. -/
theorem fm_members {M : RawConstellation signature} (hM : ointerp Fm r₀ M) :
    HasSignedRayAt M true u2 := by
  have h := par_rule (C := Fm) (w := r₀) (ℓ := u2) (.inr (.inl ⟨rfl, rfl⟩)) hM
  have e : sg Fm r₀ u2 = true := by decide
  rwa [e] at h

/-- **Signed coverage of `V_C` for `⊢ C, C^⊥`**, `C^⊥ = (X₀^⊥ ⅋ X₁) ⊗ X₂^⊥` at `r₁`: every test
`T` of `C` meets the wires at `u₀` and `u₁` with rays of the test sign, and every test `B` of
`C^⊥` meets the wire at `u₂` at its other end `v₂ = ρu₂`, with `+v₂`. -/
theorem fm_coverage {T B : RawConstellation signature} (hT : oitests Fm r₀ T)
    (hB : oitests Fm.dual r₁ B) :
    HasSignedRayAt T false u0 ∧ HasSignedRayAt T true u1 ∧
      HasSignedRayAt B true ((swapRel 0 1).map u2) := by
  obtain ⟨h0, h1⟩ := fm_tests hT
  rw [oitests_dual_reloc Fm moves_swap] at hB
  obtain ⟨M, hM, rfl⟩ := hB
  exact ⟨h0, h1, (hasSignedRayAt_relocate (ointerp_sub Fm r₀ M hM).2 _ u2).mpr (fm_members hM)⟩

/-- **The general corollary at `C = (X₀ ⊗ X₁^⊥) ⅋ X₂`**: each of the three wires of `V_C` has a
partner in `T` or in `B` (`identity_partner` with the exchange of conclusions `swapRel 0 1`). -/
theorem fm_partner {T B : RawConstellation signature} (hT : oitests Fm r₀ T)
    (hB : oitests Fm.dual r₁ B) {ℓ : StableSite} (hℓ : formulaSites Fm r₀ ℓ) :
    Partner T (ray (sg Fm r₀ ℓ) ℓ X) ∨
      Partner B (ray (sg Fm.dual r₁ ((swapRel 0 1).map ℓ)) ((swapRel 0 1).map ℓ) X) :=
  identity_partner Fm moves_swap hℓ hT hB

end Checks

end TranscendentalSyntax.MLL.ProbeV0Coverage
