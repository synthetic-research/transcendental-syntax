import Experiments.LocalisedStellar.StarPolycategoryLaws

/-!
# Research probe (#58, C3): Fox's theorem in the category of commutative ⅋-comonoids

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

Abstract: for any right-sided `∗`-polycategory with units in the sense of main's
`RightStarPolycategoryUnits` (Shulman's Definition 7.2, transcribed), bundled as `StarPoly`, and a
cotensor `⅋` in the sense of a bijection of composition with a chosen `∂_{A,B} ∈ P(A⅋B; A, B)`
(`Cotensor`). `Probe/R00FoxModel.lean` instantiates it with R00's admissible arrows (main's
`admissibleArrows_rightStarUnits`, and the cotensor of `tensorArrow_isCotensor`).

**Conventions.** An arrow from `A` to the list `Δ` is an element of `Hom (A• :: Δ)`, `A• = dual A`.
`S.comp A g f`, with `g`'s input `A•` first (`Ψ₁ = []`), composes `g` into the output `A` of `f`
that has `Δ₁` before it and `Δ₂` after it; the outputs of `g` go last (Shulman's order
`Δ₁, Δ₂, Ψ₁, Ψ₂`). Every statement below is about short concrete lists, so the records' casts
`ListIso.ofEq` are definitional (`StarPoly.act_ofEq`), and every permutation identity is checked by
`rfl` on positions (`StarPoly.act_eq_self`).

The category `C` (agent K, final report §3.3): objects are commutative `⅋`-comonoids `(A, δ, ε)`,
`δ ∈ P(A; A, A)`, `ε ∈ P(A; )` (`IsComonoid`); morphisms are `f ∈ P(A; B)` with (M1)
`δ_B ∘ f = f ∘₂ (f ∘₁ δ_A)` (`PresDelta`) and (M2) `ε_B ∘ f = ε_A` (`PresEps`). `C_δ` and `C_ε`
keep one condition each.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

/-- **A right-sided `∗`-polycategory with units**, bundled: main's records
`RightStarPolycategoryUnits` with their data. -/
structure StarPoly (α : Type) where
  /-- The involution on objects. -/
  dual : α → α
  /-- Shulman's hom-sets `P(; Δ)`. -/
  Hom : List α → Type
  /-- The action of the permutations of entries. -/
  act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ'
  /-- Shulman's composition `∘^r_A`. -/
  comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)
  /-- The identities `1^r_A ∈ P(; A, A•)`. -/
  ident : ∀ A, Hom [A, dual A]
  /-- Shulman's laws, as main transcribes them. -/
  laws : RightStarPolycategoryUnits dual Hom act comp ident

namespace StarPoly

variable {α : Type} (S : StarPoly α)

/-! ## Casts, permutations, identities -/

/-- **A permutation that fixes every position acts trivially.** -/
theorem act_eq_self {Γ : List α} (σ : ListIso Γ Γ) (h : σ.pos = Γ.zipIdx) (x : S.Hom Γ) :
    S.act σ x = x := by
  rw [show σ = ListIso.refl Γ from ListIso.ext h, S.laws.act_refl]

/-- **Two permutations with the same positions act alike.** -/
theorem act_congr {Γ Γ' : List α} (σ τ : ListIso Γ Γ') (h : σ.pos = τ.pos) (x : S.Hom Γ) :
    S.act σ x = S.act τ x := by
  rw [show σ = τ from ListIso.ext h]

/-- **The records' casts**: reading over an equal list is transport. On concrete lists equal by
definition, `h ▸ x` is `x` by definition. -/
theorem act_ofEq {Γ Γ' : List α} (h : Γ = Γ') (x : S.Hom Γ) :
    S.act (ListIso.ofEq h) x = h ▸ x := by
  subst h
  exact S.act_eq_self _ rfl x

end StarPoly

/-- **A law instance with the records' casts removed**: the casts are definitional on concrete
lists (`StarPoly.act_ofEq`). -/
local macro "law " t:term : tactic => `(tactic| (have h := $t; simp only [StarPoly.act_ofEq] at h; exact h))

/-- **The reverse of a law instance.** -/
local macro "law' " t:term : tactic => `(tactic| (have h := $t; simp only [StarPoly.act_ofEq] at h; exact h.symm))

/-- **`g` composed into the output `A` of `f`**, with `Δ₁` before it and `Δ₂` after it in `f`, and
`g`'s outputs `Ψ`: Shulman's `g ∘^r_A f` with `g`'s input first. -/
local notation:max "cut⟦" A "; " D₁ "; " D₂ "; " Ψ "⟧" =>
  StarPoly.comp _ A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := D₁) (Δ₂ := D₂)

namespace StarPoly

variable {α : Type} (S : StarPoly α)

/-- **Two actions are one.** -/
theorem act_act {Γ Γ' Γ'' : List α} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'') (x : S.Hom Γ) :
    S.act τ (S.act σ x) = S.act (σ.trans τ) x :=
  (S.laws.act_trans σ τ x).symm

/-- **The identity `1_A ∈ P(A; A)`**: Shulman's `1^r_A ∈ P(; A, A•)` with its entries exchanged. -/
def idt (A : α) : S.Hom [S.dual A, A] :=
  S.act (ListIso.swap [] [A] [S.dual A] []) (S.ident A)

/-- **The unary composite** `g ∘ f : A → C` of `f : A → B` and `g : B → C`. -/
def ucomp {A B C : α} (g : S.Hom [S.dual B, C]) (f : S.Hom [S.dual A, B]) : S.Hom [S.dual A, C] :=
  S.comp B (Ψ₁ := []) (Ψ₂ := [C]) (Δ₁ := [S.dual A]) (Δ₂ := []) g f

/-- **Left unit**, `1_B ∘ f = f`, for `f` with an output `B` last, after one other entry. -/
theorem idt_comp₁ {X B : α} (f : S.Hom [X, B]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X]) (Δ₂ := []) (S.idt B) f = f := by
  have e := S.laws.equivariance B (Δ₁ := [X]) (Δ₂ := []) (Δ₁' := [X]) (Δ₂' := [])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_eq_self _ rfl f

/-- **Left unit**, at the last of three entries. -/
theorem idt_comp₂ {X Y B : α} (f : S.Hom [X, Y, B]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X, Y]) (Δ₂ := []) (S.idt B) f = f := by
  have e := S.laws.equivariance B (Δ₁ := [X, Y]) (Δ₂ := []) (Δ₁' := [X, Y]) (Δ₂' := [])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_eq_self _ rfl f

/-- **Left unit**, at the middle of three entries: the output moves last. -/
theorem idt_comp₁₃ {X Y B : α} (f : S.Hom [X, B, Y]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X]) (Δ₂ := [Y]) (S.idt B) f =
      S.act (ListIso.swap [X] [B] [Y] []) f := by
  have e := S.laws.equivariance B (Δ₁ := [X]) (Δ₂ := [Y]) (Δ₁' := [X]) (Δ₂' := [Y])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_congr _ _ rfl f

/-- **Left unit**, at the second of four entries. -/
theorem idt_comp₁₄ {X Y Z B : α} (f : S.Hom [X, B, Y, Z]) :
    S.comp B (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [X]) (Δ₂ := [Y, Z]) (S.idt B) f =
      S.act (ListIso.swap [X] [B] [Y, Z] []) f := by
  have e := S.laws.equivariance B (Δ₁ := [X]) (Δ₂ := [Y, Z]) (Δ₁' := [X]) (Δ₂' := [Y, Z])
    (Ψ₁ := [B]) (Ψ₂ := []) (Ψ₁' := []) (Ψ₂' := [B])
    (ListIso.refl _) (ListIso.swap [] [B] [S.dual B] []) rfl rfl f (S.ident B)
  rw [S.laws.act_refl, S.laws.unit_left, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  exact S.act_congr _ _ rfl f

/-- **Right unit**, `f ∘ 1_A = f`, for `f` with input `A•` and any outputs. -/
theorem comp_idt {A : α} {Ψ : List α} (f : S.Hom (S.dual A :: Ψ)) :
    S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := [S.dual A]) (Δ₂ := []) f (S.idt A) = f := by
  have e := S.laws.equivariance A (Δ₁ := []) (Δ₂ := [S.dual A]) (Δ₁' := [S.dual A]) (Δ₂' := [])
    (Ψ₁ := []) (Ψ₂ := Ψ) (Ψ₁' := []) (Ψ₂' := Ψ)
    (ListIso.swap [] [A] [S.dual A] []) (ListIso.refl _) rfl rfl (S.ident A) f
  rw [S.laws.act_refl, S.laws.unit_right, ← S.laws.act_trans] at e
  unfold idt
  rw [e]
  refine S.act_eq_self _ ?_ f
  simp only [ListIso.trans, ListIso.cutSum, ListIso.unitRight, ListIso.cast, ListIso.swap,
    ListIso.refl, ListIso.skipIdx, List.zipIdx_cons]
  simp
  rw [zipIdx_map_index Ψ 1 1 (fun n => 1 + (n - 1)) (fun j _ => by omega)]
  have := ListIso.zipIdx_map_renameBy Ψ [(S.dual A, 0)] (Ψ.zipIdx 1) [] (List.zipIdx_map_fst 1 Ψ)
  exact ⟨rfl, by simpa using this⟩

theorem idt_ucomp {A B : α} (f : S.Hom [S.dual A, B]) : S.ucomp (S.idt B) f = f :=
  S.idt_comp₁ f

theorem ucomp_idt {A B : α} (f : S.Hom [S.dual A, B]) : S.ucomp f (S.idt A) = f :=
  S.comp_idt f

/-- **Associativity of the unary composite**, by (2.4). -/
theorem ucomp_assoc {A B C D : α} (h : S.Hom [S.dual C, D]) (g : S.Hom [S.dual B, C])
    (f : S.Hom [S.dual A, B]) : S.ucomp h (S.ucomp g f) = S.ucomp (S.ucomp h g) f := by
  unfold ucomp
  law' S.laws.assoc_after B C (Δ₁ := [S.dual A]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
    (Ω₁ := []) (Ω₂ := [D]) f g h

end StarPoly

/-! ## Commutative ⅋-comonoids and their morphisms -/

section Comonoids

variable {α : Type} (S : StarPoly α)

/-- **A commutative `⅋`-comonoid** on `A` (agent K, §3.3): `δ ∈ P(A; A, A)` and `ε ∈ P(A; )` with
- the counit laws `ε ∘₁ δ = 1 = ε ∘₂ δ`;
- coassociativity: `δ ∘₁ δ`, its untouched output moved last, is `δ ∘₂ δ`; that is,
  `(δ ⅋ 1) ∘ δ = (1 ⅋ δ) ∘ δ`, read on the three outputs in order;
- cocommutativity: `δ` with its two outputs exchanged is `δ`. -/
structure IsComonoid (A : α) (δ : S.Hom [S.dual A, A, A]) (ε : S.Hom [S.dual A]) : Prop where
  counit_left : S.comp A (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual A]) (Δ₂ := [A]) ε δ = S.idt A
  counit_right : S.comp A (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual A, A]) (Δ₂ := []) ε δ = S.idt A
  coassoc : S.act (ListIso.swap [S.dual A] [A] [A, A] [])
      (S.comp A (Ψ₁ := []) (Ψ₂ := [A, A]) (Δ₁ := [S.dual A]) (Δ₂ := [A]) δ δ) =
    S.comp A (Ψ₁ := []) (Ψ₂ := [A, A]) (Δ₁ := [S.dual A, A]) (Δ₂ := []) δ δ
  cocomm : S.act (ListIso.swap [S.dual A] [A] [A] []) δ = δ

/-- **An object of `C`**: a commutative `⅋`-comonoid. -/
structure CObj where
  /-- The underlying object. -/
  carrier : α
  /-- The comultiplication. -/
  δ : S.Hom [S.dual carrier, carrier, carrier]
  /-- The counit. -/
  ε : S.Hom [S.dual carrier]
  /-- The laws. -/
  laws : IsComonoid S carrier δ ε

variable {S}

/-- **(M1), δ-preservation**: `δ_Y ∘ f = f ∘₂ (f ∘₁ δ_X)`, both composites along one object. -/
def PresDelta (X Y : CObj S) (f : S.Hom [S.dual X.carrier, Y.carrier]) : Prop :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier, Y.carrier]) (Δ₁ := [S.dual X.carrier]) (Δ₂ := [])
      Y.δ f =
    S.comp X.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier]) (Δ₁ := [S.dual X.carrier]) (Δ₂ := [Y.carrier])
      f (S.comp X.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier]) (Δ₁ := [S.dual X.carrier])
        (Δ₂ := [X.carrier]) f X.δ)

/-- **(M2), ε-preservation**: `ε_Y ∘ f = ε_X`. -/
def PresEps (X Y : CObj S) (f : S.Hom [S.dual X.carrier, Y.carrier]) : Prop :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) Y.ε f = X.ε

/-- **A comonoid morphism**: (M1) and (M2). The arrows of `C`. -/
def IsCMor (X Y : CObj S) (f : S.Hom [S.dual X.carrier, Y.carrier]) : Prop :=
  PresDelta X Y f ∧ PresEps X Y f

/-- **The identity preserves ε.** -/
theorem presEps_idt (X : CObj S) : PresEps X X (S.idt X.carrier) :=
  S.comp_idt X.ε

/-- **The identity preserves δ.** -/
theorem presDelta_idt (X : CObj S) : PresDelta X X (S.idt X.carrier) := by
  unfold PresDelta
  rw [S.comp_idt, S.idt_comp₁₃, S.idt_comp₁₃, S.act_act]
  exact (S.act_eq_self _ rfl X.δ).symm

/-- **ε-preservation is closed under composition** (agent K, §6): `ε ∘ g ∘ f = ε ∘ f = ε`. -/
theorem PresEps.ucomp {X Y Z : CObj S} {f : S.Hom [S.dual X.carrier, Y.carrier]}
    {g : S.Hom [S.dual Y.carrier, Z.carrier]} (hf : PresEps X Y f) (hg : PresEps Y Z g) :
    PresEps X Z (S.ucomp g f) := by
  unfold PresEps StarPoly.ucomp at *
  have e : S.comp Z.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) Z.ε
      (S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := [Z.carrier]) (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) g f) =
      S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual X.carrier]) (Δ₂ := [])
        (S.comp Z.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual Y.carrier]) (Δ₂ := []) Z.ε g) f := by
    law' S.laws.assoc_after Y.carrier Z.carrier (Δ₁ := [S.dual X.carrier]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) f g Z.ε
  rw [e, hg, hf]

/-- **δ-preservation is closed under composition** (agent K, §6):
`δ ∘ g ∘ f = (g ∘₂ (g ∘₁ δ)) ∘ f = g ∘₂ g ∘₁ (δ ∘ f) = (g f) ∘₂ ((g f) ∘₁ δ)`, by (2.4), (2.6) and
(2.7). -/
theorem PresDelta.ucomp {X Y Z : CObj S} {f : S.Hom [S.dual X.carrier, Y.carrier]}
    {g : S.Hom [S.dual Y.carrier, Z.carrier]} (hf : PresDelta X Y f) (hg : PresDelta Y Z g) :
    PresDelta X Z (S.ucomp g f) := by
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Z with ⟨z, dz, ez, lz⟩
  unfold PresDelta StarPoly.ucomp at *
  simp only at hf hg ⊢
  -- the left side: `δ_z ∘ (g ∘ f) = g ∘₂ (g ∘₁ (f ∘₂ (f ∘₁ δ_x)))`
  have e₁ : S.comp z (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual x]) (Δ₂ := []) dz
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := []) g f) =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
        (S.comp z (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual y]) (Δ₂ := []) dz g) f := by
    law' S.laws.assoc_after y z (Δ₁ := [S.dual x]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [z, z]) f g dz
  have e₂ : S.comp y (Ψ₁ := []) (Ψ₂ := [z, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [z]) g
        (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy)) f =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [z]) g
        (S.comp y (Ψ₁ := []) (Ψ₂ := [y, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
          (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy) f) := by
    law S.laws.assoc_after y y (Δ₁ := [S.dual x]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [z])
      (Ω₁ := []) (Ω₂ := [z]) f (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy)
      g
  have e₃ : S.comp y (Ψ₁ := []) (Ψ₂ := [y, z]) (Δ₁ := [S.dual x]) (Δ₂ := [])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual y]) (Δ₂ := [y]) g dy) f =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) g
        (S.comp y (Ψ₁ := []) (Ψ₂ := [y, y]) (Δ₁ := [S.dual x]) (Δ₂ := []) dy f) := by
    law S.laws.assoc_after y y (Δ₁ := [S.dual x]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y])
      (Ω₁ := []) (Ω₂ := [z]) f dy g
  rw [e₁, hg, e₂, e₃, hf]
  -- the right side: `(g f) ∘₂ ((g f) ∘₁ δ_x)`
  have e₄ : S.comp x (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [x])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := []) g f) dx =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx) := by
    law S.laws.assoc_after x y (Δ₁ := [S.dual x]) (Δ₂ := [x]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [z]) dx f g
  have e₅ : S.comp x (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [z])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := []) g f)
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)) =
      S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, z]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [z]) f
          (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
            (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx))) := by
    law S.laws.assoc_after x y (Δ₁ := [S.dual x]) (Δ₂ := [z]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [z])
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)) f g
  have e₆ : S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [z]) f
      (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x, x]) (Δ₂ := []) g
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)) =
      S.act (ListIso.parallelInBA [S.dual x] [] [] [] [z] [] [y])
        (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) g
          (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) f
            (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx))) := by
    law S.laws.parallel_in_ba y x (Δ₁ := [S.dual x]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [z])
      (Ω₁ := []) (Ω₂ := [y]) (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx)
      g f
  rw [e₄, e₅, e₆]
  have e₇ := S.laws.equivariance y (Δ₁ := [S.dual x]) (Δ₂ := [z]) (Δ₁' := [S.dual x, z]) (Δ₂' := [])
    (Ψ₁ := []) (Ψ₂ := [z]) (Ψ₁' := []) (Ψ₂' := [z])
    (ListIso.parallelInBA [S.dual x] [] [] [] [z] [] [y]) (ListIso.refl _) rfl rfl
    (S.comp y (Ψ₁ := []) (Ψ₂ := [z]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) g
      (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [y]) f
        (S.comp x (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual x]) (Δ₂ := [x]) f dx))) g
  rw [S.laws.act_refl] at e₇
  rw [e₇]
  exact (S.act_eq_self _ rfl _).symm

end Comonoids

namespace StarPoly

variable {α : Type} (S : StarPoly α)

/-- **Undoing a permutation**: from `a = σ b` and `τ` inverse to `σ`, `b = τ a`. -/
theorem eq_act_of_eq_act {Γ Γ' : List α} {σ : ListIso Γ Γ'} (τ : ListIso Γ' Γ)
    (hτ : (σ.trans τ).pos = Γ.zipIdx) {a : S.Hom Γ'} {b : S.Hom Γ} (h : a = S.act σ b) :
    b = S.act τ a := by
  rw [h, S.act_act, S.act_eq_self _ hτ]

/-- **A permutation of the second operand moves out of a composite** (2.7), as any permutation with
the positions of the one that it induces. -/
theorem comp_act (A : α) (Δ₁ Δ₂ Δ₁' Δ₂' Ψ : List α) (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (τ : ListIso (Δ₁ ++ Δ₂ ++ [] ++ Ψ) (Δ₁' ++ Δ₂' ++ [] ++ Ψ))
    (hτ : (ListIso.cutSum σ (ListIso.refl ([] ++ S.dual A :: Ψ)) hσ rfl).pos = τ.pos)
    (g : S.Hom ([] ++ S.dual A :: Ψ)) (f : S.Hom (Δ₁ ++ A :: Δ₂)) :
    S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁') (Δ₂ := Δ₂') g (S.act σ f) =
      S.act τ (S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) g f) := by
  have e := S.laws.equivariance A σ (ListIso.refl ([] ++ S.dual A :: Ψ)) hσ rfl f g
  rw [S.laws.act_refl] at e
  rw [e]
  exact S.act_congr _ _ hτ _

/-- **A permutation of the first operand that keeps its input moves out of a composite** (2.7). -/
theorem act_comp (A : α) (Δ₁ Δ₂ Ψ Ψ' : List α)
    (ρ : ListIso ([] ++ S.dual A :: Ψ) ([] ++ S.dual A :: Ψ'))
    (hρ : ρ.pos[0]? = some (S.dual A, 0))
    (hσ : (ListIso.refl (Δ₁ ++ A :: Δ₂)).pos[Δ₁.length]? = some (A, Δ₁.length))
    (τ : ListIso (Δ₁ ++ Δ₂ ++ [] ++ Ψ) (Δ₁ ++ Δ₂ ++ [] ++ Ψ'))
    (hτ : (ListIso.cutSum (ListIso.refl (Δ₁ ++ A :: Δ₂)) ρ hσ hρ).pos = τ.pos)
    (g : S.Hom ([] ++ S.dual A :: Ψ)) (f : S.Hom (Δ₁ ++ A :: Δ₂)) :
    S.comp A (Ψ₁ := []) (Ψ₂ := Ψ') (Δ₁ := Δ₁) (Δ₂ := Δ₂) (S.act ρ g) f =
      S.act τ (S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) g f) := by
  have e := S.laws.equivariance A (ListIso.refl (Δ₁ ++ A :: Δ₂)) ρ hσ hρ f g
  rw [S.laws.act_refl] at e
  rw [e]
  exact S.act_congr _ _ hτ _

/-- **A permutation with an inverse acts injectively.** -/
theorem act_inj {Γ Γ' : List α} {σ : ListIso Γ Γ'} (τ : ListIso Γ' Γ)
    (hτ : (σ.trans τ).pos = Γ.zipIdx) {a b : S.Hom Γ} (h : S.act σ a = S.act σ b) : a = b := by
  rw [← S.act_eq_self _ hτ a, ← S.act_eq_self _ hτ b, ← S.act_act, ← S.act_act, h]

end StarPoly

/-! ## The medial law of a commutative ⅋-comonoid -/

section Medial

variable {α : Type} {S : StarPoly α} {γ : α} {dγ : S.Hom [S.dual γ, γ, γ]} {eγ : S.Hom [S.dual γ]}

set_option hygiene false in
local notation "𝐆" => S.dual γ
set_option hygiene false in
local notation "𝚫₃" => cut⟦γ; [S.dual γ]; [γ]; [γ, γ]⟧ dγ dγ
set_option hygiene false in
local notation "𝚫₄" => cut⟦γ; [S.dual γ]; [γ, γ]; [γ, γ]⟧ dγ (cut⟦γ; [S.dual γ]; [γ]; [γ, γ]⟧ dγ dγ)

/-- **The medial law**: the four-fold comultiplication `(δ ⅋ δ) ∘ δ` is fixed by the exchange of
its middle two outputs, `((a, b), (c, d)) = ((a, c), (b, d))`. By coassociativity it is
`(a, ((b, c), d))`, and cocommutativity exchanges `b` and `c`. -/
theorem medial (lγ : IsComonoid S γ dγ eγ) :
    S.act (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) 𝚫₄ = 𝚫₄ := by
  have m₁ : 𝚫₃ = S.act (ListIso.swap [𝐆] [γ, γ] [γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) :=
    S.eq_act_of_eq_act _ rfl lγ.coassoc.symm
  have m₂ : cut⟦γ; [𝐆]; [γ, γ]; [γ, γ]⟧ dγ
      (S.act (ListIso.swap [𝐆] [γ, γ] [γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ)) =
      cut⟦γ; [𝐆, γ, γ]; []; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) :=
    (S.comp_act γ [𝐆, γ, γ] [] [𝐆] [γ, γ] [γ, γ] (ListIso.swap [𝐆] [γ, γ] [γ] []) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have m₃ : cut⟦γ; [𝐆, γ, γ]; []; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) =
      cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) dγ := by
    law' S.laws.assoc_after γ γ (Δ₁ := [𝐆, γ]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [γ]) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [γ, γ]) dγ dγ dγ
  have m₄ : cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ (cut⟦γ; [𝐆, γ]; []; [γ, γ]⟧ dγ dγ) dγ =
      S.act (ListIso.swap [𝐆, γ] [γ] [γ, γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ 𝚫₃ dγ) := by
    rw [← lγ.coassoc]
    exact S.act_comp γ [𝐆, γ] [] [γ, γ, γ] [γ, γ, γ] (ListIso.swap [𝐆] [γ] [γ, γ] []) rfl rfl _
      rfl _ _
  have m₅ : 𝚫₃ = S.act (ListIso.swap [𝐆, γ] [γ] [γ] []) 𝚫₃ := by
    have k := S.act_comp γ [𝐆] [γ] [γ, γ] [γ, γ] (ListIso.swap [𝐆] [γ] [γ] []) rfl rfl
      (ListIso.swap [𝐆, γ] [γ] [γ] []) rfl dγ dγ
    rw [lγ.cocomm] at k
    exact k
  have m₆ : cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ 𝚫₃ dγ =
      S.act (ListIso.swap [𝐆, γ, γ] [γ] [γ] []) (cut⟦γ; [𝐆, γ]; []; [γ, γ, γ]⟧ 𝚫₃ dγ) := by
    conv => lhs; rw [m₅]
    exact S.act_comp γ [𝐆, γ] [] [γ, γ, γ] [γ, γ, γ] (ListIso.swap [𝐆, γ] [γ] [γ] []) rfl rfl _
      rfl _ _
  rw [m₁, m₂, m₃, m₄]
  conv => rhs; rw [m₆]
  rw [S.act_act, S.act_act]
  exact S.act_congr _ _ rfl _

variable {A B C E : α}

/-- **`δ`, then `δ` on both outputs, then `a, b, c, d` on the four**: the pairing raw of `(a, b)`
and of `(c, d)` composed into the two outputs of `δ`. -/
def four (dγ : S.Hom [S.dual γ, γ, γ]) (a : S.Hom [S.dual γ, A]) (b : S.Hom [S.dual γ, B])
    (c : S.Hom [S.dual γ, C]) (d : S.Hom [S.dual γ, E]) : S.Hom [S.dual γ, A, B, C, E] :=
  cut⟦γ; [S.dual γ]; [A, B]; [C, E]⟧
    (cut⟦γ; [S.dual γ]; [C]; [E]⟧ d (cut⟦γ; [S.dual γ]; [γ]; [C]⟧ c dγ))
    (cut⟦γ; [S.dual γ]; [γ]; [A, B]⟧
      (cut⟦γ; [S.dual γ]; [A]; [B]⟧ b (cut⟦γ; [S.dual γ]; [γ]; [A]⟧ a dγ)) dγ)

/-- **The same, as the four arrows applied to the four outputs of `(δ ⅋ δ) ∘ δ`.** -/
theorem four_eq (a : S.Hom [S.dual γ, A]) (b : S.Hom [S.dual γ, B]) (c : S.Hom [S.dual γ, C])
    (d : S.Hom [S.dual γ, E]) :
    four dγ a b c d =
      cut⟦γ; [𝐆]; [A, B, C]; [E]⟧ d (cut⟦γ; [𝐆]; [γ, A, B]; [C]⟧ c
        (cut⟦γ; [𝐆]; [γ, γ, A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄))) := by
  unfold four
  have i₁ : cut⟦γ; [𝐆]; [A, B]; [C, E]⟧
      (cut⟦γ; [𝐆]; [C]; [E]⟧ d (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ))
      (cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ)) dγ) =
      cut⟦γ; [𝐆, A, B]; [C]; [E]⟧ d (cut⟦γ; [𝐆]; [A, B]; [γ, C]⟧ (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ)
        (cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ))
          dγ)) := by
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [A, B]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [C])
      (Ω₁ := []) (Ω₂ := [E])
      (cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ)) dγ)
      (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ) d
  have i₂ : ∀ Y : S.Hom [𝐆, γ, A, B],
      cut⟦γ; [𝐆]; [A, B]; [γ, C]⟧ (cut⟦γ; [𝐆]; [γ]; [C]⟧ c dγ) Y =
      cut⟦γ; [𝐆, A, B]; [γ]; [C]⟧ c (cut⟦γ; [𝐆]; [A, B]; [γ, γ]⟧ dγ Y) := by
    intro Y
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [A, B]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [γ])
      (Ω₁ := []) (Ω₂ := [C]) Y dγ c
  have i₃ : cut⟦γ; [𝐆]; [γ]; [A, B]⟧ (cut⟦γ; [𝐆]; [A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ)) dγ =
      cut⟦γ; [𝐆, γ]; [A]; [B]⟧ b
        (cut⟦γ; [𝐆]; [γ]; [γ, A]⟧ (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ) dγ) := by
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [A])
      (Ω₁ := []) (Ω₂ := [B]) dγ (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ) b
  have i₄ : cut⟦γ; [𝐆]; [γ]; [γ, A]⟧ (cut⟦γ; [𝐆]; [γ]; [A]⟧ a dγ) dγ =
      cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃ := by
    law S.laws.assoc_after γ γ (Δ₁ := [𝐆]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [γ])
      (Ω₁ := []) (Ω₂ := [A]) dγ dγ a
  have i₅ : cut⟦γ; [𝐆]; [A, B]; [γ, γ]⟧ dγ
      (cut⟦γ; [𝐆, γ]; [A]; [B]⟧ b (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃)) =
      S.act (ListIso.parallelInBA [𝐆] [] [A] [] [B] [] [γ, γ])
        (cut⟦γ; [𝐆]; [A, γ, γ]; [B]⟧ b
          (cut⟦γ; [𝐆]; [γ, A]; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃))) := by
    law S.laws.parallel_in_ba γ γ (Δ₁ := [𝐆]) (Δ₂ := []) (Δ₃ := [A]) (Ψ₁ := []) (Ψ₂ := [B])
      (Ω₁ := []) (Ω₂ := [γ, γ]) (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃) b dγ
  have i₆ : cut⟦γ; [𝐆]; [γ, A]; [γ, γ]⟧ dγ (cut⟦γ; [𝐆, γ]; [γ]; [A]⟧ a 𝚫₃) =
      S.act (ListIso.parallelInBA [𝐆] [] [γ] [] [A] [] [γ, γ])
        (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄) := by
    law S.laws.parallel_in_ba γ γ (Δ₁ := [𝐆]) (Δ₂ := []) (Δ₃ := [γ]) (Ψ₁ := []) (Ψ₂ := [A])
      (Ω₁ := []) (Ω₂ := [γ, γ]) 𝚫₃ a dγ
  have i₇ : cut⟦γ; [𝐆]; [A, γ, γ]; [B]⟧ b
      (S.act (ListIso.parallelInBA [𝐆] [] [γ] [] [A] [] [γ, γ])
        (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄)) =
      S.act (ListIso.swap [𝐆] [γ, γ] [A] [B])
        (cut⟦γ; [𝐆]; [γ, γ, A]; [B]⟧ b (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄)) :=
    S.comp_act γ [𝐆] [γ, γ, A] [𝐆] [A, γ, γ] [B]
      (ListIso.parallelInBA [𝐆] [] [γ] [] [A] [] [γ, γ]) rfl _ rfl _ _
  have i₈ : ∀ Z₂ : S.Hom [𝐆, γ, γ, A, B],
      cut⟦γ; [𝐆, A, B]; [γ]; [C]⟧ c
        (S.act (ListIso.parallelInBA [𝐆] [] [A] [] [B] [] [γ, γ])
          (S.act (ListIso.swap [𝐆] [γ, γ] [A] [B]) Z₂)) =
      S.act (ListIso.swap [𝐆] [γ] [A, B] [C]) (cut⟦γ; [𝐆]; [γ, A, B]; [C]⟧ c Z₂) := by
    intro Z₂
    rw [S.act_act]
    exact S.comp_act γ [𝐆] [γ, A, B] [𝐆, A, B] [γ] [C]
      ((ListIso.swap [𝐆] [γ, γ] [A] [B]).trans (ListIso.parallelInBA [𝐆] [] [A] [] [B] [] [γ, γ]))
      rfl _ rfl _ _
  have i₉ : ∀ Z₃ : S.Hom [𝐆, γ, A, B, C],
      cut⟦γ; [𝐆, A, B]; [C]; [E]⟧ d (S.act (ListIso.swap [𝐆] [γ] [A, B] [C]) Z₃) =
      cut⟦γ; [𝐆]; [A, B, C]; [E]⟧ d Z₃ := fun Z₃ =>
    (S.comp_act γ [𝐆] [A, B, C] [𝐆, A, B] [C] [E] (ListIso.swap [𝐆] [γ] [A, B] [C]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  rw [i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉]

/-- **The medial law, applied**: exchanging the middle two arrows exchanges the middle two
outputs. -/
theorem four_swap (lγ : IsComonoid S γ dγ eγ) (a : S.Hom [S.dual γ, A])
    (b : S.Hom [S.dual γ, B]) (c : S.Hom [S.dual γ, C]) (d : S.Hom [S.dual γ, E]) :
    four dγ a c b d = S.act (ListIso.swap [S.dual γ, A] [B] [C] [E]) (four dγ a b c d) := by
  rw [four_eq, four_eq]
  conv => lhs; rw [← medial lγ]
  have w₁ : cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a (S.act (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) 𝚫₄) =
      S.act (ListIso.swap [𝐆] [γ] [γ] [γ, A]) (cut⟦γ; [𝐆]; [γ, γ, γ]; [A]⟧ a 𝚫₄) :=
    S.comp_act γ [𝐆] [γ, γ, γ] [𝐆] [γ, γ, γ] [A] (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) rfl _ rfl _ _
  have w₂ : ∀ Z₁ : S.Hom [𝐆, γ, γ, γ, A],
      cut⟦γ; [𝐆]; [γ, γ, A]; [C]⟧ c (S.act (ListIso.swap [𝐆] [γ] [γ] [γ, A]) Z₁) =
      cut⟦γ; [𝐆, γ]; [γ, A]; [C]⟧ c Z₁ := fun Z₁ =>
    (S.comp_act γ [𝐆, γ] [γ, A] [𝐆] [γ, γ, A] [C] (ListIso.swap [𝐆] [γ] [γ] [γ, A]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have w₃ : ∀ Z₁ : S.Hom [𝐆, γ, γ, γ, A],
      cut⟦γ; [𝐆]; [γ, A, C]; [B]⟧ b (cut⟦γ; [𝐆, γ]; [γ, A]; [C]⟧ c Z₁) =
      S.act (ListIso.swap [𝐆, γ, A] [B] [C] [])
        (cut⟦γ; [𝐆]; [γ, A, B]; [C]⟧ c (cut⟦γ; [𝐆]; [γ, γ, A]; [B]⟧ b Z₁)) := by
    intro Z₁
    have k := S.laws.parallel_in_ab γ γ (Δ₁ := [𝐆]) (Δ₂ := []) (Δ₃ := [γ, A]) (Ψ₁ := [])
      (Ψ₂ := [B]) (Ω₁ := []) (Ω₂ := [C]) Z₁ b c
    simp only [StarPoly.act_ofEq] at k
    exact S.eq_act_of_eq_act _ rfl k
  have w₄ : ∀ Z₃ : S.Hom [𝐆, γ, A, B, C],
      cut⟦γ; [𝐆]; [A, C, B]; [E]⟧ d (S.act (ListIso.swap [𝐆, γ, A] [B] [C] []) Z₃) =
      S.act (ListIso.swap [𝐆, A] [B] [C] [E]) (cut⟦γ; [𝐆]; [A, B, C]; [E]⟧ d Z₃) := fun Z₃ =>
    S.comp_act γ [𝐆] [A, B, C] [𝐆] [A, C, B] [E] (ListIso.swap [𝐆, γ, A] [B] [C] []) rfl _ rfl _ _
  rw [w₁, w₂, w₃, w₄]

end Medial

/-! ## The cotensor -/

/-- **A cotensor** `A ⅋ B` of every two objects (Shulman's Definition 2.9 for the cotensor, read on
`P(; Λ, −)`): an arrow `∂_{A,B} ∈ P(A⅋B; A, B)` such that composing with it, from `P(; Λ, A⅋B)` to
`P(; Λ, A, B)`, is injective and surjective, for every list `Λ`. -/
structure Cotensor {α : Type} (S : StarPoly α) where
  /-- The cotensor of two objects. -/
  par : α → α → α
  /-- Its arrow `∂`. -/
  cot : ∀ A B : α, S.Hom [S.dual (par A B), A, B]
  /-- Composing with `∂` is injective. -/
  inj : ∀ (A B : α) (Λ : List α) (h h' : S.Hom (Λ ++ [par A B])),
    S.comp (par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (cot A B) h =
      S.comp (par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (cot A B) h' → h = h'
  /-- And surjective. -/
  surj : ∀ (A B : α) (Λ : List α) (k : S.Hom (Λ ++ [] ++ [] ++ [A, B])),
    ∃ h : S.Hom (Λ ++ [par A B]),
      S.comp (par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (cot A B) h = k

namespace Cotensor

variable {α : Type} {S : StarPoly α} (T : Cotensor S)

/-- **Packing**: the inverse of composing with `∂`. -/
noncomputable def pack {A B : α} (Λ : List α) (k : S.Hom (Λ ++ [] ++ [] ++ [A, B])) :
    S.Hom (Λ ++ [T.par A B]) :=
  Classical.choose (T.surj A B Λ k)

theorem unpack_pack {A B : α} (Λ : List α) (k : S.Hom (Λ ++ [] ++ [] ++ [A, B])) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := Λ) (Δ₂ := []) (T.cot A B)
      (T.pack Λ k) = k :=
  Classical.choose_spec (T.surj A B Λ k)

/-! ### Composing `∂` into an output that is not last -/

/-- **`∂` into the middle of three entries**, as `∂` into the last after an exchange (2.7). -/
theorem comp_mid₁ {A B a b : α} (h : S.Hom [a, T.par A B, b]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b]) (Δ₂ := []) (T.cot A B)
        (S.act (ListIso.swap [a] [T.par A B] [b] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b]) (Δ₂ := []) (Δ₁' := [a]) (Δ₂' := [b])
    (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

/-- **`∂` into the second of four entries.** -/
theorem comp_mid₂ {A B a b c : α} (h : S.Hom [a, T.par A B, b, c]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b, c]) (Δ₂ := []) (T.cot A B)
        (S.act (ListIso.swap [a] [T.par A B] [b, c] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b, c]) (Δ₂ := []) (Δ₁' := [a])
    (Δ₂' := [b, c]) (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b, c] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b, c] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

theorem mid₁_inj {A B a b : α} {h h' : S.Hom [a, T.par A B, b]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₁, T.comp_mid₁] at e
  exact S.act_inj (ListIso.swap [a] [b] [T.par A B] []) rfl (T.inj A B [a, b] _ _ e)

theorem mid₁_surj {A B a b : α} (k : S.Hom [a, b, A, B]) :
    ∃ h : S.Hom [a, T.par A B, b],
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b]) (T.cot A B) h = k := by
  obtain ⟨h₀, e⟩ := T.surj A B [a, b] k
  refine ⟨S.act (ListIso.swap [a] [b] [T.par A B] []) h₀, ?_⟩
  rw [T.comp_mid₁, S.act_act, S.act_eq_self _ rfl]
  exact e

theorem mid₂_inj {A B a b c : α} {h h' : S.Hom [a, T.par A B, b, c]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₂, T.comp_mid₂] at e
  exact S.act_inj (ListIso.swap [a] [b, c] [T.par A B] []) rfl (T.inj A B [a, b, c] _ _ e)

theorem mid₂_surj {A B a b c : α} (k : S.Hom [a, b, c, A, B]) :
    ∃ h : S.Hom [a, T.par A B, b, c],
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c]) (T.cot A B) h =
        k := by
  obtain ⟨h₀, e⟩ := T.surj A B [a, b, c] k
  refine ⟨S.act (ListIso.swap [a] [b, c] [T.par A B] []) h₀, ?_⟩
  rw [T.comp_mid₂, S.act_act, S.act_eq_self _ rfl]
  exact e

/-- **`∂` into the second of five entries.** -/
theorem comp_mid₃ {A B a b c d : α} (h : S.Hom [a, T.par A B, b, c, d]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b, c, d]) (Δ₂ := []) (T.cot A B)
        (S.act (ListIso.swap [a] [T.par A B] [b, c, d] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b, c, d]) (Δ₂ := []) (Δ₁' := [a])
    (Δ₂' := [b, c, d]) (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b, c, d] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b, c, d] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

theorem mid₃_inj {A B a b c d : α} {h h' : S.Hom [a, T.par A B, b, c, d]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d]) (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₃, T.comp_mid₃] at e
  exact S.act_inj (ListIso.swap [a] [b, c, d] [T.par A B] []) rfl (T.inj A B [a, b, c, d] _ _ e)

/-- **`∂` into the second of six entries.** -/
theorem comp_mid₄ {A B a b c d f : α} (h : S.Hom [a, T.par A B, b, c, d, f]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d, f]) (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a, b, c, d, f]) (Δ₂ := [])
        (T.cot A B) (S.act (ListIso.swap [a] [T.par A B] [b, c, d, f] []) h) := by
  have e := S.laws.equivariance (T.par A B) (Δ₁ := [a, b, c, d, f]) (Δ₂ := []) (Δ₁' := [a])
    (Δ₂' := [b, c, d, f]) (Ψ₁ := []) (Ψ₂ := [A, B]) (Ψ₁' := []) (Ψ₂' := [A, B])
    (ListIso.swap [a] [b, c, d, f] [T.par A B] []) (ListIso.refl _) rfl rfl
    (S.act (ListIso.swap [a] [T.par A B] [b, c, d, f] []) h) (T.cot A B)
  rw [S.laws.act_refl, S.act_act, S.act_eq_self _ rfl] at e
  rw [e]
  exact S.act_eq_self _ rfl _

theorem mid₄_inj {A B a b c d f : α} {h h' : S.Hom [a, T.par A B, b, c, d, f]}
    (e : S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d, f])
        (T.cot A B) h =
      S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [a]) (Δ₂ := [b, c, d, f])
        (T.cot A B) h') :
    h = h' := by
  rw [T.comp_mid₄, T.comp_mid₄] at e
  exact S.act_inj (ListIso.swap [a] [b, c, d, f] [T.par A B] []) rfl
    (T.inj A B [a, b, c, d, f] _ _ e)

/-! ### Fox's data (agent K, final report §3.4) -/

variable (X Y : CObj S)

/-- **The first projection** `π₁ = ε_B ∘_B ∂ : A ⅋ B → A`. -/
def proj₁ : S.Hom [S.dual (T.par X.carrier Y.carrier), X.carrier] :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par X.carrier Y.carrier), X.carrier])
    (Δ₂ := []) Y.ε (T.cot X.carrier Y.carrier)

/-- **The second projection** `π₂ = ε_A ∘_A ∂ : A ⅋ B → B`. -/
def proj₂ : S.Hom [S.dual (T.par X.carrier Y.carrier), Y.carrier] :=
  S.comp X.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par X.carrier Y.carrier)])
    (Δ₂ := [Y.carrier]) X.ε (T.cot X.carrier Y.carrier)

/-- **The counit of `A ⅋ B`**: `ε_P = ε_B ∘_B (ε_A ∘_A ∂)`. -/
def parEps : S.Hom [S.dual (T.par X.carrier Y.carrier)] :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par X.carrier Y.carrier)])
    (Δ₂ := []) Y.ε (T.proj₂ X Y)

/-- **`δ_A ⅋ δ_B`, unpacked**: `δ_B ∘_B (δ_A ∘_A ∂)`, with the outputs `a₁, a₂, b₁, b₂`. -/
def parDeltaRaw : S.Hom [S.dual (T.par X.carrier Y.carrier), X.carrier, X.carrier, Y.carrier,
    Y.carrier] :=
  S.comp Y.carrier (Ψ₁ := []) (Ψ₂ := [Y.carrier, Y.carrier])
    (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [X.carrier, X.carrier]) Y.δ
    (S.comp X.carrier (Ψ₁ := []) (Ψ₂ := [X.carrier, X.carrier])
      (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [Y.carrier]) X.δ
      (T.cot X.carrier Y.carrier))

/-- **The comultiplication of `A ⅋ B`** (agent K, §3.4): the arrow whose two outputs, unpacked
by `∂` in turn, are `δ_A ⅋ δ_B` with its outputs shuffled to `a₁, b₁, a₂, b₂`. It exists and is
unique by the cotensor (`unpack_parDelta`). -/
noncomputable def parDelta : S.Hom [S.dual (T.par X.carrier Y.carrier),
    T.par X.carrier Y.carrier, T.par X.carrier Y.carrier] :=
  Classical.choose (T.mid₁_surj (Classical.choose (T.mid₂_surj
    (S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier), X.carrier] [X.carrier] [Y.carrier]
      [Y.carrier]) (T.parDeltaRaw X Y)))))

/-- **The defining property of `δ_P`**: `∂` into its first output, then `∂` into its second, is
`δ_A ⅋ δ_B` shuffled. -/
theorem unpack_parDelta :
    S.comp (T.par X.carrier Y.carrier) (Ψ₁ := []) (Ψ₂ := [X.carrier, Y.carrier])
      (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [X.carrier, Y.carrier])
      (T.cot X.carrier Y.carrier)
      (S.comp (T.par X.carrier Y.carrier) (Ψ₁ := []) (Ψ₂ := [X.carrier, Y.carrier])
        (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := [T.par X.carrier Y.carrier])
        (T.cot X.carrier Y.carrier) (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier), X.carrier] [X.carrier] [Y.carrier]
        [Y.carrier]) (T.parDeltaRaw X Y) := by
  unfold parDelta
  rw [Classical.choose_spec (T.mid₁_surj _), Classical.choose_spec (T.mid₂_surj _)]

/-- **The pairing, unpacked**: `g ∘₂ (f ∘₁ δ_Γ)`. -/
def pairRaw (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) : S.Hom [S.dual Γ.carrier, A, B] :=
  S.comp Γ.carrier (Ψ₁ := []) (Ψ₂ := [B]) (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := [A]) g
    (S.comp Γ.carrier (Ψ₁ := []) (Ψ₂ := [A]) (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := [Γ.carrier]) f Γ.δ)

/-- **The pairing** `⟨f, g⟩ : Γ → A ⅋ B`: the arrow with `∂ ∘ ⟨f, g⟩ = g ∘₂ (f ∘₁ δ_Γ)`. -/
noncomputable def pair (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) : S.Hom [S.dual Γ.carrier, T.par A B] :=
  T.pack [S.dual Γ.carrier] (pairRaw Γ f g)

theorem unpack_pair (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) :
    S.comp (T.par A B) (Ψ₁ := []) (Ψ₂ := [A, B]) (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := [])
      (T.cot A B) (T.pair Γ f g) = pairRaw Γ f g :=
  T.unpack_pack _ _

/-! ### P3: the projection laws, from ε-preservation of the other component -/

variable {X Y}

/-- **P3, first projection** (agent K, §3.4): `π₁ ∘ ⟨f, g⟩ = f` when `g` preserves `ε`. Only
(M2) for `g` and the counit law of `Γ` are used: the `C_ε` half of Fox's theorem. -/
theorem proj₁_pair (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hg : PresEps Γ Y g) :
    S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f := by
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Γ with ⟨γ, dγ, eγ, lγ⟩
  unfold StarPoly.ucomp proj₁
  unfold PresEps at hg
  simp only at hg ⊢
  have e₁ : S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [])
      (S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par x y), x]) (Δ₂ := []) ey (T.cot x y))
      (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) =
      S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, x]) (Δ₂ := []) ey
        (S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [x, y]) (Δ₁ := [S.dual γ]) (Δ₂ := []) (T.cot x y)
          (T.pair ⟨γ, dγ, eγ, lγ⟩ f g)) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual γ]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [x])
      (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) (T.cot x y) ey
  rw [e₁, unpack_pair]
  unfold pairRaw
  simp only
  have e₂ : S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, x]) (Δ₂ := []) ey
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := [x]) g
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)) =
      S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [x])
        (S.comp y (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := []) ey g)
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ) := by
    law' S.laws.assoc_after γ y (Δ₁ := [S.dual γ]) (Δ₂ := [x]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := []) (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)
      g ey
  have e₃ : S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [x]) eγ
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ) =
      S.act (ListIso.parallelInAB [S.dual γ] [] [] [] [x] [] [])
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := []) f
          (S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, γ]) (Δ₂ := []) eγ dγ)) := by
    law S.laws.parallel_in_ab γ γ (Δ₁ := [S.dual γ]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x])
      (Ω₁ := []) (Ω₂ := []) dγ f eγ
  rw [e₂, hg, e₃, lγ.counit_right, S.comp_idt]
  exact S.act_eq_self _ rfl f

/-- **P3, second projection**: `π₂ ∘ ⟨f, g⟩ = g` when `f` preserves `ε`. -/
theorem proj₂_pair (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresEps Γ X f) :
    S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g := by
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Γ with ⟨γ, dγ, eγ, lγ⟩
  unfold StarPoly.ucomp proj₂
  unfold PresEps at hf
  simp only at hf ⊢
  have e₁ : S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := [])
      (S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) ex (T.cot x y))
      (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) =
      S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [y]) ex
        (S.comp (T.par x y) (Ψ₁ := []) (Ψ₂ := [x, y]) (Δ₁ := [S.dual γ]) (Δ₂ := []) (T.cot x y)
          (T.pair ⟨γ, dγ, eγ, lγ⟩ f g)) := by
    law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual γ]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) (T.pair ⟨γ, dγ, eγ, lγ⟩ f g) (T.cot x y) ex
  rw [e₁, unpack_pair]
  unfold pairRaw
  simp only
  have e₂ : S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [y]) ex
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := [x]) g
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)) =
      S.act (ListIso.parallelInAB [S.dual γ] [] [] [] [y] [] [])
        (S.comp γ (Ψ₁ := []) (Ψ₂ := [y]) (Δ₁ := [S.dual γ]) (Δ₂ := []) g
          (S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, γ]) (Δ₂ := []) ex
            (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ))) := by
    law S.laws.parallel_in_ab γ x (Δ₁ := [S.dual γ]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [y])
      (Ω₁ := []) (Ω₂ := []) (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ)
      g ex
  have e₃ : S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ, γ]) (Δ₂ := []) ex
      (S.comp γ (Ψ₁ := []) (Ψ₂ := [x]) (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) f dγ) =
      S.comp γ (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := [γ])
        (S.comp x (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [S.dual γ]) (Δ₂ := []) ex f) dγ := by
    law' S.laws.assoc_after γ x (Δ₁ := [S.dual γ]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := []) dγ f ex
  rw [e₂, e₃, hf, lγ.counit_left, S.comp_idt]
  exact S.act_eq_self _ rfl g

/-! ### P4: uniqueness, from δ-preservation -/

/-- **The two projections on the two outputs of `δ_P` give back `∂`** (agent K, §3.4, P4):
`π₂ ∘₂ (π₁ ∘₁ δ_P) = (ε_A ∘_{A₂} δ_A) ∘_A ((ε_B ∘_{B₁} δ_B) ∘_B ∂) = ∂`, by the counit laws of
`A` and `B`. -/
theorem proj₂_proj₁_parDelta (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
        [Y.carrier]⟧ (T.proj₂ X Y)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) =
      T.cot X.carrier Y.carrier := by
  have hU := T.unpack_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₁ proj₂
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
      (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) =
      cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [T.par x y])
      (Ψ₁ := []) (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y) ey
  have e₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
      (cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) =
      cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    have h := S.laws.parallel_in_ab (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x])
      (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ey
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₃ : cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.equivariance y (Δ₁ := [S.dual (T.par x y), x, x]) (Δ₂ := [y])
      (Δ₁' := [S.dual (T.par x y), x]) (Δ₂' := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₁' := [])
      (Ψ₂' := []) (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) (ListIso.refl _) rfl rfl
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) ey
    rw [S.laws.act_refl] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₄ : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
    have h : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
        cut⟦y; [S.dual (T.par x y)]; [x, x]; [y]⟧ (cut⟦y; [S.dual y]; [y]; []⟧ ey dy)
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
      law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, x]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ey
    rw [h, ly.counit_left, S.idt_comp₁₄]
  have e₅ : cut⟦x; [S.dual (T.par x y), x]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      S.act (ListIso.cutSum (Δ₁ := [S.dual (T.par x y), y, x]) (Δ₂ := [])
          (Δ₁' := [S.dual (T.par x y), x]) (Δ₂' := [y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₁' := [])
          (Ψ₂' := []) (B := S.dual x) (ListIso.swap [S.dual (T.par x y)] [y] [x, x] []) (ListIso.refl _)
          rfl rfl)
        (cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.equivariance x (Δ₁ := [S.dual (T.par x y), y, x]) (Δ₂ := [])
      (Δ₁' := [S.dual (T.par x y), x]) (Δ₂' := [y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₁' := [])
      (Ψ₂' := []) (ListIso.swap [S.dual (T.par x y)] [y] [x, x] []) (ListIso.refl _) rfl rfl
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) ex
    rw [S.laws.act_refl] at h
    exact h
  have e₆ : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x, x]; []; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_right, S.idt_comp₁₃]
  calc _ = cut⟦x; [S.dual (T.par x y), x]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
            (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
              (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
              (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
        law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x]) (Ψ₁ := [])
          (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
            (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ex
    _ = _ := by
        rw [e₁, e₂, hU, e₃, e₄, e₅, e₆, S.act_act]
        exact S.act_eq_self _ rfl _

/-- **P4, uniqueness** (agent K, §3.4): an arrow `h : Γ → A ⅋ B` that preserves `δ`, for the
comultiplication `δ_P` of `A ⅋ B`, is the pairing of its two projections. Only (M1) for `h` and
the counit laws of `A` and `B` are used: the `C_δ` half of Fox's theorem. The hypothesis is (M1)
as an equation, so that it does not presuppose that `A ⅋ B` is an object of `C`. -/
theorem pair_proj (Γ : CObj S) (h : S.Hom [S.dual Γ.carrier, T.par X.carrier Y.carrier])
    (hh : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y) h =
      cut⟦Γ.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
        [T.par X.carrier Y.carrier]⟧ h
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ)) :
    T.pair Γ (S.ucomp (T.proj₁ X Y) h) (S.ucomp (T.proj₂ X Y) h) = h := by
  have hkey := T.proj₂_proj₁_parDelta X Y
  refine T.inj X.carrier Y.carrier [S.dual Γ.carrier] _ _ ?_
  rw [unpack_pair]
  unfold pairRaw StarPoly.ucomp
  have e₁ : cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [X.carrier]⟧
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [X.carrier]⟧ (T.proj₁ X Y) h) Γ.δ =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ) := by
    law S.laws.assoc_after Γ.carrier (T.par X.carrier Y.carrier) (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := [Γ.carrier]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [X.carrier]) Γ.δ h
      (T.proj₁ X Y)
  have e₂ : cut⟦Γ.carrier; [S.dual Γ.carrier]; [X.carrier]; [Y.carrier]⟧
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [Y.carrier]⟧ (T.proj₂ X Y) h)
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ)) =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, X.carrier]; []; [Y.carrier]⟧
        (T.proj₂ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [X.carrier]; [T.par X.carrier Y.carrier]⟧ h
          (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
            (T.proj₁ X Y)
            (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h
              Γ.δ))) := by
    law S.laws.assoc_after Γ.carrier (T.par X.carrier Y.carrier) (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := [X.carrier]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [Y.carrier])
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ))
      h (T.proj₂ X Y)
  have e₃ : cut⟦Γ.carrier; [S.dual Γ.carrier]; [X.carrier]; [T.par X.carrier Y.carrier]⟧ h
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier, Γ.carrier]; []; [X.carrier]⟧
        (T.proj₁ X Y)
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ)) =
      S.act (ListIso.swap [S.dual Γ.carrier] [T.par X.carrier Y.carrier] [X.carrier] [])
        (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
          [X.carrier]⟧ (T.proj₁ X Y)
          (cut⟦Γ.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
            [T.par X.carrier Y.carrier]⟧ h
            (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h
              Γ.δ))) := by
    have k := S.laws.parallel_in_ab Γ.carrier (T.par X.carrier Y.carrier)
      (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
      (Ψ₂ := [T.par X.carrier Y.carrier]) (Ω₁ := []) (Ω₂ := [X.carrier])
      (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [T.par X.carrier Y.carrier]⟧ h Γ.δ) h
      (T.proj₁ X Y)
    simp only [StarPoly.act_ofEq] at k
    exact S.eq_act_of_eq_act _ rfl k
  have e₄ : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [T.par X.carrier Y.carrier];
      [X.carrier]⟧ (T.proj₁ X Y)
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y) h) =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [T.par X.carrier Y.carrier,
        X.carrier]⟧
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) h := by
    law' S.laws.assoc_after (T.par X.carrier Y.carrier) (T.par X.carrier Y.carrier)
      (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [T.par X.carrier Y.carrier])
      (Ω₁ := []) (Ω₂ := [X.carrier]) h (T.parDelta X Y) (T.proj₁ X Y)
  have e₅ := S.laws.equivariance (T.par X.carrier Y.carrier) (Δ₁ := [S.dual Γ.carrier])
    (Δ₂ := [X.carrier]) (Δ₁' := [S.dual Γ.carrier, X.carrier]) (Δ₂' := []) (Ψ₁ := [])
    (Ψ₂ := [Y.carrier]) (Ψ₁' := []) (Ψ₂' := [Y.carrier])
    (ListIso.swap [S.dual Γ.carrier] [T.par X.carrier Y.carrier] [X.carrier] [])
    (ListIso.refl _) rfl rfl
    (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [T.par X.carrier Y.carrier,
      X.carrier]⟧
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) h)
    (T.proj₂ X Y)
  rw [S.laws.act_refl] at e₅
  have e₆ : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; [X.carrier]; [Y.carrier]⟧
      (T.proj₂ X Y)
      (cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [T.par X.carrier Y.carrier,
        X.carrier]⟧
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) h) =
      cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; [X.carrier, Y.carrier]⟧
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
          [Y.carrier]⟧ (T.proj₂ X Y)
          (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
            [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y))) h := by
    law' S.laws.assoc_after (T.par X.carrier Y.carrier) (T.par X.carrier Y.carrier)
      (Δ₁ := [S.dual Γ.carrier]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [X.carrier]) (Ω₁ := [])
      (Ω₂ := [Y.carrier]) h
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) (T.proj₂ X Y)
  rw [e₁, e₂, e₃, ← hh, e₄, e₅, e₆, hkey]
  exact S.act_eq_self _ rfl _

/-! ### P1: the projections preserve ε and δ -/

/-- **`π₁` preserves ε**: `ε_A ∘ π₁ = ε_P`, by (2.6). -/
theorem proj₁_presEps (X Y : CObj S) :
    cut⟦X.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; []⟧ X.ε (T.proj₁ X Y) =
      T.parEps X Y := by
  unfold proj₁ parEps proj₂
  have h := S.laws.parallel_in_ab X.carrier Y.carrier
    (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [])
    (Ω₁ := []) (Ω₂ := []) (T.cot X.carrier Y.carrier) X.ε Y.ε
  simp only [StarPoly.act_ofEq] at h
  exact (h.trans (S.act_eq_self _ rfl _)).symm

/-- **`π₂` preserves ε**: `ε_B ∘ π₂ = ε_P`, by definition. -/
theorem proj₂_presEps (X Y : CObj S) :
    cut⟦Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; []⟧ Y.ε (T.proj₂ X Y) =
      T.parEps X Y :=
  rfl

/-- **`π₁ ∘₁ δ_P`, unpacked**: `∂` into its remaining output gives `δ_A ∘_A ∂`, the output `B`
moved last. The counit law of `B` is used. -/
theorem unpack_proj₁_parDelta (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
        [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [Y.carrier]
        [X.carrier, X.carrier] [])
        (cut⟦X.carrier; [S.dual (T.par X.carrier Y.carrier)]; [Y.carrier];
          [X.carrier, X.carrier]⟧ X.δ (T.cot X.carrier Y.carrier)) := by
  have hU := T.unpack_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₁
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
      (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) =
      cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [T.par x y])
      (Ψ₁ := []) (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y) ey
  have e₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
      (cut⟦y; [S.dual (T.par x y), T.par x y, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) =
      cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    have h := S.laws.parallel_in_ab (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x])
      (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ey
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₃ : cut⟦y; [S.dual (T.par x y), x]; [x, y]; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) :=
    (S.comp_act y [S.dual (T.par x y), x, x] [y] [S.dual (T.par x y), x] [x, y] []
      (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  have e₄ : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
    have h : cut⟦y; [S.dual (T.par x y), x, x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
        cut⟦y; [S.dual (T.par x y)]; [x, x]; [y]⟧ (cut⟦y; [S.dual y]; [y]; []⟧ ey dy)
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
      law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, x]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ey
    rw [h, ly.counit_left, S.idt_comp₁₄]
  rw [e₁, e₂, hU, e₃, e₄]

/-- **`π₂ ∘₁ δ_P`, unpacked**: `∂` into its remaining output gives `δ_B ∘_B ∂`, the output `A`
moved after the first copy of `B`. The counit law of `A` is used. -/
theorem unpack_proj₂_parDelta (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [Y.carrier];
        [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; [Y.carrier]⟧ (T.proj₂ X Y) (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [X.carrier] [Y.carrier]
        [Y.carrier])
        (cut⟦Y.carrier; [S.dual (T.par X.carrier Y.carrier), X.carrier]; [];
          [Y.carrier, Y.carrier]⟧ Y.δ (T.cot X.carrier Y.carrier)) := by
  have hU := T.unpack_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₂
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
      (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) =
      cut⟦x; [S.dual (T.par x y), T.par x y]; [y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [T.par x y])
      (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y) ex
  have e₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [y]; [x, y]⟧ (T.cot x y)
      (cut⟦x; [S.dual (T.par x y), T.par x y]; [y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) =
      cut⟦x; [S.dual (T.par x y)]; [y, x, y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    have h := S.laws.parallel_in_ab (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [])
      (Δ₃ := [y]) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ex
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₃ : cut⟦x; [S.dual (T.par x y)]; [y, x, y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] [y])
        (cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
          (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
            (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) :=
    S.comp_act x [S.dual (T.par x y)] [x, y, y] [S.dual (T.par x y)] [y, x, y] []
      (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) rfl _ rfl _ _
  have e₄ : cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.parallel_in_ab y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [x])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₅ : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x]; [x]; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [x]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_left, S.idt_comp₁₃]
  have e₆ : cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) :=
    (S.comp_act y [S.dual (T.par x y), x] [] [S.dual (T.par x y)] [x] [y, y]
      (ListIso.swap [S.dual (T.par x y)] [x] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₁, e₂, hU, e₃, e₄, e₅, e₆]

/-- **`π₁` preserves δ**: `δ_A ∘ π₁ = π₁ ∘₂ (π₁ ∘₁ δ_P)`. The counit law of `B` is used. -/
theorem proj₁_presDelta (X Y : CObj S) :
    cut⟦X.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; [X.carrier, X.carrier]⟧ X.δ
        (T.proj₁ X Y) =
      cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [X.carrier];
        [X.carrier]⟧ (T.proj₁ X Y)
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [X.carrier]⟧ (T.proj₁ X Y) (T.parDelta X Y)) := by
  have hB := T.unpack_proj₁_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₁ at hB ⊢
  simp only at hB ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x]⟧
      (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
        (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦y; [S.dual (T.par x y), x, x]; []; []⟧ ey
        (cut⟦T.par x y; [S.dual (T.par x y)]; [x]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
            (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x]) (Ψ₁ := [])
      (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x]⟧
        (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ey
  have e₂ : cut⟦y; [S.dual (T.par x y), x, x]; []; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y)] [y] [x, x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x, x]; []⟧ ey
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) :=
    (S.comp_act y [S.dual (T.par x y)] [x, x] [S.dual (T.par x y), x, x] [] []
      (ListIso.swap [S.dual (T.par x y)] [y] [x, x] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  have e₃ : cut⟦y; [S.dual (T.par x y)]; [x, x]; []⟧ ey
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      cut⟦x; [S.dual (T.par x y)]; []; [x, x]⟧ dx
        (cut⟦y; [S.dual (T.par x y), x]; []; []⟧ ey (T.cot x y)) := by
    have h := S.laws.parallel_in_ab x y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [])
      (Ψ₁ := []) (Ψ₂ := [x, x]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ey
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  rw [e₁, hB, e₂, e₃]

/-- **`π₂` preserves δ**: `δ_B ∘ π₂ = π₂ ∘₂ (π₂ ∘₁ δ_P)`. The counit law of `A` is used. -/
theorem proj₂_presDelta (X Y : CObj S) :
    cut⟦Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; []; [Y.carrier, Y.carrier]⟧ Y.δ
        (T.proj₂ X Y) =
      cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)]; [Y.carrier];
        [Y.carrier]⟧ (T.proj₂ X Y)
        (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
          [T.par X.carrier Y.carrier]; [Y.carrier]⟧ (T.proj₂ X Y) (T.parDelta X Y)) := by
  have hB := T.unpack_proj₂_parDelta X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold proj₂ at hB ⊢
  simp only at hB ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [y]; [y]⟧
      (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦x; [S.dual (T.par x y), y]; [y]; []⟧ ex
        (cut⟦T.par x y; [S.dual (T.par x y)]; [y]; [x, y]⟧ (T.cot x y)
          (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
            (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
            (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩))) := by
    law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
      (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) (T.cot x y) ex
  have e₂ : cut⟦x; [S.dual (T.par x y), y]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y))) =
      cut⟦x; [S.dual (T.par x y)]; [y, y]; []⟧ ex
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) :=
    (S.comp_act x [S.dual (T.par x y)] [y, y] [S.dual (T.par x y), y] [y] []
      (ListIso.swap [S.dual (T.par x y)] [x] [y] [y]) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  have e₃ : cut⟦x; [S.dual (T.par x y)]; [y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y)]; []; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) := by
    have h := S.laws.parallel_in_ba y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  rw [e₁, hB, e₂, e₃]

/-! ### P2, ε: the pairing preserves ε -/

/-- **The pairing preserves ε** (agent K, §3.4, P2): `ε_P ∘ ⟨f, g⟩ = ε_B ∘ g = ε_Γ`, when both
components do. -/
theorem pair_presEps (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresEps Γ X f) (hg : PresEps Γ Y g) :
    cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; []⟧ (T.parEps X Y) (T.pair Γ f g) =
      Γ.ε := by
  have e : cut⟦T.par X.carrier Y.carrier; [S.dual Γ.carrier]; []; []⟧ (T.parEps X Y)
      (T.pair Γ f g) =
      cut⟦Y.carrier; [S.dual Γ.carrier]; []; []⟧ Y.ε (S.ucomp (T.proj₂ X Y) (T.pair Γ f g)) := by
    unfold parEps StarPoly.ucomp
    law S.laws.assoc_after (T.par X.carrier Y.carrier) Y.carrier (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.pair Γ f g)
      (T.proj₂ X Y) Y.ε
  rw [e, T.proj₂_pair Γ f g hf]
  exact hg

/-! ### Identities of `δ_A ⅋ δ_B` -/

section Raw

variable {x y : α} {dx : S.Hom [S.dual x, x, x]} {ex : S.Hom [S.dual x]}
  {dy : S.Hom [S.dual y, y, y]} {ey : S.Hom [S.dual y]}

/-- **`ε_A` on the first copy of `A` in `δ_A ⅋ δ_B`** leaves `δ_B ∘_B ∂`. -/
theorem ex_parDeltaRaw₁ (lx : IsComonoid S x dx ex) :
    cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) := by
  have e₄ : cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.parallel_in_ab y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := []) (Δ₃ := [x])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₅ : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y]; [x]; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x]; [x]; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [x]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_left, S.idt_comp₁₃]
  have e₆ : cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) :=
    (S.comp_act y [S.dual (T.par x y), x] [] [S.dual (T.par x y)] [x] [y, y]
      (ListIso.swap [S.dual (T.par x y)] [x] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₄, e₅, e₆]

/-- **`ε_A` on the second copy of `A` in `δ_A ⅋ δ_B`** leaves `δ_B ∘_B ∂`. -/
theorem ex_parDeltaRaw₂ (lx : IsComonoid S x dx ex) :
    cut⟦x; [S.dual (T.par x y), x]; [y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) := by
  have e₄ : cut⟦x; [S.dual (T.par x y), x]; [y, y]; []⟧ ex
      (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    have h := S.laws.parallel_in_ab y x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x]) (Δ₃ := [])
      (Ψ₁ := []) (Ψ₂ := [y, y]) (Ω₁ := []) (Ω₂ := [])
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) dy ex
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₅ : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y) := by
    have h : cut⟦x; [S.dual (T.par x y), y, x]; []; []⟧ ex
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
        cut⟦x; [S.dual (T.par x y)]; [y]; [x]⟧ (cut⟦x; [S.dual x, x]; []; []⟧ ex dx)
          (T.cot x y) := by
      law' S.laws.assoc_after x x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [y]) (Ψ₁ := [])
        (Ψ₂ := [x]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dx ex
    rw [h, lx.counit_right, S.idt_comp₁₃]
  have e₆ : cut⟦y; [S.dual (T.par x y)]; [x]; [y, y]⟧ dy
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [y] []) (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y) :=
    (S.comp_act y [S.dual (T.par x y), x] [] [S.dual (T.par x y)] [x] [y, y]
      (ListIso.swap [S.dual (T.par x y)] [x] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₄, e₅, e₆]

/-- **`ε_B` on the first copy of `B` in `δ_B ∘_B ∂`** gives `∂`. -/
theorem ey_dy₁ (ly : IsComonoid S y dy ey) :
    cut⟦y; [S.dual (T.par x y), x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) = T.cot x y := by
  have h : cut⟦y; [S.dual (T.par x y), x]; [y]; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y]⟧ (cut⟦y; [S.dual y]; [y]; []⟧ ey dy)
        (T.cot x y) := by
    law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y), x]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dy ey
  rw [h, ly.counit_left, S.idt_comp₂]

/-- **`ε_B` on the second copy of `B` in `δ_B ∘_B ∂`** gives `∂`. -/
theorem ey_dy₂ (ly : IsComonoid S y dy ey) :
    cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) = T.cot x y := by
  have h : cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
      (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) =
      cut⟦y; [S.dual (T.par x y), x]; []; [y]⟧ (cut⟦y; [S.dual y, y]; []; []⟧ ey dy)
        (T.cot x y) := by
    law' S.laws.assoc_after y y (Δ₁ := [S.dual (T.par x y), x]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := [y]) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) (T.cot x y) dy ey
  rw [h, ly.counit_right, S.idt_comp₂]

/-- **`δ_A ⅋ δ_B` is symmetric in each factor**: exchanging the two copies of `A` and the two
copies of `B` fixes it, by cocommutativity. -/
theorem parDeltaRaw_symm (lx : IsComonoid S x dx ex) (ly : IsComonoid S y dy ey) :
    S.act (ListIso.swap [S.dual (T.par x y), x, x] [y] [y] [])
      (S.act (ListIso.swap [S.dual (T.par x y)] [x] [x] [y, y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
  have hx : cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y) =
      S.act (ListIso.swap [S.dual (T.par x y), y] [x] [x] [])
        (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) := by
    conv => lhs; rw [← lx.cocomm]
    exact S.act_comp x [S.dual (T.par x y)] [y] [x, x] [x, x]
      (ListIso.swap [S.dual x] [x] [x] []) rfl rfl _ rfl _ _
  have hy : cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y), x, x] [y] [y] [])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    conv => lhs; rw [← ly.cocomm]
    exact S.act_comp y [S.dual (T.par x y)] [x, x] [y, y] [y, y]
      (ListIso.swap [S.dual y] [y] [y] []) rfl rfl _ rfl _ _
  have hxy : cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
      (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)) =
      S.act (ListIso.swap [S.dual (T.par x y)] [x] [x] [y, y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) := by
    conv => lhs; rw [hx]
    exact S.comp_act y [S.dual (T.par x y)] [x, x] [S.dual (T.par x y)] [x, x] [y, y]
      (ListIso.swap [S.dual (T.par x y), y] [x] [x] []) rfl _ rfl _ _
  conv => rhs; rw [hy, hxy]

end Raw

/-! ### P0: `A ⅋ B` is a commutative ⅋-comonoid -/

/-- **`∂` into the second output of `δ_P`, then into the first**: the unpacking in the other
order, a block exchange of `U(δ_P)`, by (2.6). -/
theorem unpack_parDelta_swapped (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [X.carrier, Y.carrier]; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier),
        T.par X.carrier Y.carrier]; []; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
        (T.parDelta X Y)) =
      S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [X.carrier, Y.carrier]
        [X.carrier, Y.carrier] [])
        (S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier), X.carrier] [X.carrier]
          [Y.carrier] [Y.carrier]) (T.parDeltaRaw X Y)) := by
  rw [← T.unpack_parDelta X Y]
  have h := S.laws.parallel_in_ab (T.par X.carrier Y.carrier) (T.par X.carrier Y.carrier)
    (Δ₁ := [S.dual (T.par X.carrier Y.carrier)]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
    (Ψ₂ := [X.carrier, Y.carrier]) (Ω₁ := []) (Ω₂ := [X.carrier, Y.carrier]) (T.parDelta X Y)
    (T.cot X.carrier Y.carrier) (T.cot X.carrier Y.carrier)
  simp only [StarPoly.act_ofEq] at h
  exact S.eq_act_of_eq_act _ rfl h

/-- **The first counit law for `A ⅋ B`**: `ε_P ∘₁ δ_P = 1`, unpacked by `∂`. -/
theorem parDelta_counit_left (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier]; []⟧ (T.parEps X Y) (T.parDelta X Y) =
      S.idt (T.par X.carrier Y.carrier) := by
  have hK := T.unpack_parDelta_swapped X Y
  refine T.inj X.carrier Y.carrier [S.dual (T.par X.carrier Y.carrier)] _ _ ?_
  rw [S.comp_idt]
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold parEps proj₂ at *
  unfold parDeltaRaw at hK
  simp only at hK ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; []; [x, y]⟧ (T.cot x y)
      (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (cut⟦T.par x y; [S.dual (T.par x y), T.par x y]; []; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    have h := S.laws.parallel_in_ab (T.par x y) (T.par x y) (Δ₁ := [S.dual (T.par x y)])
      (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := []) (Ω₁ := []) (Ω₂ := [x, y])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)
      (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) (T.cot x y)
    simp only [StarPoly.act_ofEq] at h
    exact h.trans (S.act_eq_self _ rfl _)
  have e₂ : ∀ Z : S.Hom [S.dual (T.par x y), T.par x y, x, y],
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
      cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z)) := by
    intro Z
    have k₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
        cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
            (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z) := by
      law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) Z
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) ey
    have k₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z =
        cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z) := by
      law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) Z (T.cot x y) ex
    rw [k₁, k₂]
  have e₃ : cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y)] [x, y] [x, y] [])
        (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
          (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
            (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))))) =
      S.act (ListIso.swap [S.dual (T.par x y), x] [y] [y] [])
        (cut⟦x; [S.dual (T.par x y)]; [x, y, y]; []⟧ ex
          (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
            (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) := by
    rw [S.act_act]
    exact S.comp_act x [S.dual (T.par x y)] [x, y, y] [S.dual (T.par x y), x, y] [y] []
      ((ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]).trans
        (ListIso.swap [S.dual (T.par x y)] [x, y] [x, y] [])) rfl _ rfl _ _
  have e₄ : cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
      (S.act (ListIso.swap [S.dual (T.par x y), x] [y] [y] [])
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y))) =
      cut⟦y; [S.dual (T.par x y), x]; [y]; []⟧ ey
        (cut⟦y; [S.dual (T.par x y), x]; []; [y, y]⟧ dy (T.cot x y)) :=
    (S.comp_act y [S.dual (T.par x y), x] [y] [S.dual (T.par x y), x, y] [] []
      (ListIso.swap [S.dual (T.par x y), x] [y] [y] []) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₁, e₂, hK, e₃, T.ex_parDeltaRaw₁ lx, e₄, T.ey_dy₁ ly]

/-- **The second counit law for `A ⅋ B`**: `ε_P ∘₂ δ_P = 1`, unpacked by `∂`. -/
theorem parDelta_counit_right (X Y : CObj S) :
    cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier),
        T.par X.carrier Y.carrier]; []; []⟧ (T.parEps X Y) (T.parDelta X Y) =
      S.idt (T.par X.carrier Y.carrier) := by
  have hU := T.unpack_parDelta X Y
  refine T.inj X.carrier Y.carrier [S.dual (T.par X.carrier Y.carrier)] _ _ ?_
  rw [S.comp_idt]
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold parEps proj₂ at *
  unfold parDeltaRaw at hU
  simp only at hU ⊢
  have e₁ : cut⟦T.par x y; [S.dual (T.par x y)]; []; [x, y]⟧ (T.cot x y)
      (cut⟦T.par x y; [S.dual (T.par x y), T.par x y]; []; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) =
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
        (cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
          (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)) := by
    have h := S.laws.parallel_in_ab (T.par x y) (T.par x y) (Δ₁ := [S.dual (T.par x y)])
      (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [x, y]) (Ω₁ := []) (Ω₂ := [])
      (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩) (T.cot x y)
      (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)))
    simp only [StarPoly.act_ofEq] at h
    exact (h.trans (S.act_eq_self _ rfl _)).symm
  have e₂ : ∀ Z : S.Hom [S.dual (T.par x y), T.par x y, x, y],
      cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
      cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
        (cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z)) := by
    intro Z
    have k₁ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; []⟧
        (cut⟦y; [S.dual (T.par x y)]; []; []⟧ ey
          (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y))) Z =
        cut⟦y; [S.dual (T.par x y), x, y]; []; []⟧ ey
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
            (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z) := by
      law S.laws.assoc_after (T.par x y) y (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := []) Z
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) ey
    have k₂ : cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [y]⟧
        (cut⟦x; [S.dual (T.par x y)]; [y]; []⟧ ex (T.cot x y)) Z =
        cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
          (cut⟦T.par x y; [S.dual (T.par x y)]; [x, y]; [x, y]⟧ (T.cot x y) Z) := by
      law S.laws.assoc_after (T.par x y) x (Δ₁ := [S.dual (T.par x y)]) (Δ₂ := [x, y])
        (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := []) Z (T.cot x y) ex
    rw [k₁, k₂]
  have e₃ : cut⟦x; [S.dual (T.par x y), x, y]; [y]; []⟧ ex
      (S.act (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y])
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)))) =
      cut⟦x; [S.dual (T.par x y), x]; [y, y]; []⟧ ex
        (cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))) :=
    (S.comp_act x [S.dual (T.par x y), x] [y, y] [S.dual (T.par x y), x, y] [y] []
      (ListIso.swap [S.dual (T.par x y), x] [x] [y] [y]) rfl (ListIso.refl _) rfl _
      _).trans (S.laws.act_refl _)
  rw [e₁, e₂, hU, e₃, T.ex_parDeltaRaw₂ lx, T.ey_dy₂ ly]

/-- **Cocommutativity of `A ⅋ B`**: exchanging the two outputs of `δ_P` fixes it, by the two
unpackings and cocommutativity of `A` and `B`. -/
theorem parDelta_cocomm (X Y : CObj S) :
    S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
      [T.par X.carrier Y.carrier] []) (T.parDelta X Y) = T.parDelta X Y := by
  have hK := T.unpack_parDelta_swapped X Y
  have hU := T.unpack_parDelta X Y
  have hS := T.parDeltaRaw_symm X.laws Y.laws
  refine T.mid₁_inj (T.mid₂_inj ?_)
  have e₁ : cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
      [T.par X.carrier Y.carrier]; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
      (S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
        [T.par X.carrier Y.carrier] []) (T.parDelta X Y)) =
      cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier),
        T.par X.carrier Y.carrier]; []; [X.carrier, Y.carrier]⟧ (T.cot X.carrier Y.carrier)
        (T.parDelta X Y) :=
    (S.comp_act (T.par X.carrier Y.carrier)
      [S.dual (T.par X.carrier Y.carrier), T.par X.carrier Y.carrier] []
      [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier] [X.carrier, Y.carrier]
      (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
        [T.par X.carrier Y.carrier] []) rfl (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  rw [e₁, hK, hU]
  unfold parDeltaRaw
  conv => lhs; rw [← hS]
  rw [S.act_act, S.act_act, S.act_act]
  exact S.act_congr _ _ rfl _

set_option hygiene false in
local notation "𝐏" => T.par x y
set_option hygiene false in
local notation "𝐏d" => S.dual (T.par x y)
set_option hygiene false in
local notation "𝐜" => T.cot x y
set_option hygiene false in
local notation "𝛅" => T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩
set_option hygiene false in
local notation "𝐖" => cut⟦T.par x y; [S.dual (T.par x y)]; [T.par x y]; [x, y]⟧ (T.cot x y)
  (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)
set_option hygiene false in
local notation "𝐊" => cut⟦T.par x y; [S.dual (T.par x y), T.par x y]; []; [x, y]⟧ (T.cot x y)
  (T.parDelta ⟨x, dx, ex, lx⟩ ⟨y, dy, ey, ly⟩)
set_option hygiene false in
local notation "𝐃₀" => cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y)
set_option hygiene false in
local notation "𝐃" => cut⟦y; [S.dual (T.par x y)]; [x, x]; [y, y]⟧ dy
  (cut⟦x; [S.dual (T.par x y)]; [y]; [x, x]⟧ dx (T.cot x y))

/-- **Coassociativity of `A ⅋ B`** (agent K, §3.4, P0): `δ_P ∘₁ δ_P`, its untouched output moved
last, is `δ_P ∘₂ δ_P`. Proof: unpack the three outputs by `∂` (each unpacking is injective); both
sides become `(δ_B ∘ᵢ δ_B) ∘_B ((δ_A ∘ᵢ δ_A) ∘_A ∂)`, for `i = 1` and `i = 2`, up to the
exchange of outputs, and coassociativity of `A` and `B` identifies them. -/
theorem parDelta_coassoc (X Y : CObj S) :
    S.act (ListIso.swap [S.dual (T.par X.carrier Y.carrier)] [T.par X.carrier Y.carrier]
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier] [])
      (cut⟦T.par X.carrier Y.carrier; [S.dual (T.par X.carrier Y.carrier)];
        [T.par X.carrier Y.carrier];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y)
        (T.parDelta X Y)) =
      cut⟦T.par X.carrier Y.carrier;
        [S.dual (T.par X.carrier Y.carrier), T.par X.carrier Y.carrier]; [];
        [T.par X.carrier Y.carrier, T.par X.carrier Y.carrier]⟧ (T.parDelta X Y)
        (T.parDelta X Y) := by
  have hU := T.unpack_parDelta X Y
  have hK := T.unpack_parDelta_swapped X Y
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  unfold parDeltaRaw at hU hK
  simp only at hU hK ⊢
  refine T.mid₂_inj (T.mid₃_inj (T.mid₄_inj ?_))
  -- the right side, `δ_P ∘₂ δ_P`
  have r₁ : cut⟦𝐏; [𝐏d]; [𝐏, 𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d, 𝐏]; []; [𝐏, 𝐏]⟧ 𝛅 𝛅) =
      S.act (ListIso.parallelInBA [𝐏d] [] [] [] [𝐏, 𝐏] [] [x, y])
        (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖) := by
    law S.laws.parallel_in_ba 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [𝐏, 𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝛅 𝛅 𝐜
  have r₂ : cut⟦𝐏; [𝐏d]; [𝐏, x, y]; [x, y]⟧ 𝐜
      (S.act (ListIso.parallelInBA [𝐏d] [] [] [] [𝐏, 𝐏] [] [x, y])
        (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖)) =
      S.act (ListIso.swap [𝐏d] [x, y] [𝐏] [x, y])
        (cut⟦𝐏; [𝐏d, x, y]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖)) :=
    S.comp_act 𝐏 [𝐏d, x, y] [𝐏] [𝐏d] [𝐏, x, y] [x, y]
      (ListIso.parallelInBA [𝐏d] [] [] [] [𝐏, 𝐏] [] [x, y]) rfl _ rfl _ _
  have r₃ : cut⟦𝐏; [𝐏d, x, y]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, 𝐏]⟧ 𝛅 𝐖) =
      cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝐖 𝛅 𝐜
  have r₄ : cut⟦𝐏; [𝐏d]; [x, y, x, y]; [x, y]⟧ 𝐜
      (S.act (ListIso.swap [𝐏d] [x, y] [𝐏] [x, y]) (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖)) =
      cut⟦𝐏; [𝐏d, x, y]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖) :=
    (S.comp_act 𝐏 [𝐏d, x, y] [x, y] [𝐏d] [x, y, x, y] [x, y]
      (ListIso.swap [𝐏d] [x, y] [𝐏] [x, y]) rfl (ListIso.refl _) rfl _ _).trans
      (S.laws.act_refl _)
  have r₅ : cut⟦𝐏; [𝐏d, x, y]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [x, y]; [𝐏, x, y]⟧ 𝐖 𝐖) =
      cut⟦𝐏; [𝐏d]; [x, y]; [x, y, x, y]⟧ (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 𝐖) 𝐖 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := [x, y]) (Ω₁ := []) (Ω₂ := [x, y]) 𝐖 𝐖 𝐜
  -- unpacking `D` composed into an arrow
  have u₁ : ∀ Z : S.Hom [𝐏d, 𝐏, x, y],
      cut⟦𝐏; [𝐏d]; [x, y]; [x, y, x, y]⟧
        (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) Z =
      S.act (ListIso.swap [𝐏d, x, y, x] [x] [y] [y])
        (cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy
          (cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 Z))) := by
    intro Z
    have k₁ := S.act_comp 𝐏 [𝐏d] [x, y] [x, x, y, y] [x, y, x, y]
      (ListIso.swap [𝐏d, x] [x] [y] [y]) rfl rfl (ListIso.swap [𝐏d, x, y, x] [x] [y] [y]) rfl
      𝐃 Z
    have k₂ : cut⟦𝐏; [𝐏d]; [x, y]; [x, x, y, y]⟧ 𝐃 Z =
        cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy (cut⟦𝐏; [𝐏d]; [x, y]; [y, x, x]⟧ 𝐃₀ Z) := by
      law S.laws.assoc_after 𝐏 y (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, x])
        (Ω₁ := []) (Ω₂ := [y, y]) Z 𝐃₀ dy
    have k₃ : cut⟦𝐏; [𝐏d]; [x, y]; [y, x, x]⟧ 𝐃₀ Z =
        cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 Z) := by
      law S.laws.assoc_after 𝐏 x (Δ₁ := [𝐏d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y])
        (Ω₁ := []) (Ω₂ := [x, x]) Z 𝐜 dx
    rw [k₁, k₂, k₃]
  have e₁ : cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) =
      cut⟦x; [𝐏d, x]; [y, y]; [x, x]⟧ dx 𝐃 :=
    (S.comp_act x [𝐏d, x] [y, y] [𝐏d, x, y] [y] [x, x] (ListIso.swap [𝐏d, x] [x] [y] [y]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have e₂ : cut⟦x; [𝐏d, x]; [y, y]; [x, x]⟧ dx 𝐃 =
      S.act (ListIso.parallelInAB [𝐏d] [x] [] [] [y, y] [] [x, x])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy
          (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x, x]; []; [x, x]⟧ dx dx) 𝐜)) := by
    have k₁ : cut⟦x; [𝐏d, y, x]; []; [x, x]⟧ dx 𝐃₀ =
        cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x, x]; []; [x, x]⟧ dx dx) 𝐜 := by
      law' S.laws.assoc_after x x (Δ₁ := [𝐏d]) (Δ₂ := [y]) (Ψ₁ := []) (Ψ₂ := [x]) (Ψ₃ := [])
        (Ω₁ := []) (Ω₂ := [x, x]) 𝐜 dx dx
    rw [← k₁]
    law S.laws.parallel_in_ab y x (Δ₁ := [𝐏d]) (Δ₂ := [x]) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [y, y])
      (Ω₁ := []) (Ω₂ := [x, x]) 𝐃₀ dy dx
  have e₃ : ∀ Z : S.Hom [𝐏d, y, x, x, x],
      cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy
        (S.act (ListIso.parallelInAB [𝐏d] [x] [] [] [y, y] [] [x, x])
          (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z)) =
      S.act (ListIso.swap [𝐏d, x] [x, x] [y] [y, y])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y, y]; []; [y, y]⟧ dy dy) Z) := by
    intro Z
    have k₁ := S.comp_act y [𝐏d, x, x, x, y] [] [𝐏d, x, y] [x, x] [y, y]
      (ListIso.parallelInAB [𝐏d] [x] [] [] [y, y] [] [x, x]) rfl
      (ListIso.swap [𝐏d, x] [x, x] [y] [y, y]) rfl dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z)
    have k₂ : cut⟦y; [𝐏d, x, x, x, y]; []; [y, y]⟧ dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z) =
        cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y, y]; []; [y, y]⟧ dy dy) Z := by
      law' S.laws.assoc_after y y (Δ₁ := [𝐏d]) (Δ₂ := [x, x, x]) (Ψ₁ := []) (Ψ₂ := [y])
        (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [y, y]) Z dy dy
    rw [k₁, k₂]
  -- the left side, `δ_P ∘₁ δ_P` with its untouched output moved last
  have l₁ : cut⟦𝐏; [𝐏d]; [𝐏, 𝐏]; [x, y]⟧ 𝐜
      (S.act (ListIso.swap [𝐏d] [𝐏] [𝐏, 𝐏] []) (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, 𝐏]⟧ 𝛅 𝛅)) =
      S.act (ListIso.swap [𝐏d] [𝐏] [𝐏] [x, y])
        (cut⟦𝐏; [𝐏d, 𝐏]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, 𝐏]⟧ 𝛅 𝛅)) :=
    S.comp_act 𝐏 [𝐏d, 𝐏] [𝐏] [𝐏d] [𝐏, 𝐏] [x, y] (ListIso.swap [𝐏d] [𝐏] [𝐏, 𝐏] []) rfl _ rfl
      _ _
  have l₂ : cut⟦𝐏; [𝐏d, 𝐏]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, 𝐏]⟧ 𝛅 𝛅) =
      cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [𝐏]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝛅 𝛅 𝐜
  have l₃ : cut⟦𝐏; [𝐏d]; [𝐏, x, y]; [x, y]⟧ 𝐜
      (S.act (ListIso.swap [𝐏d] [𝐏] [𝐏] [x, y]) (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅)) =
      cut⟦𝐏; [𝐏d, 𝐏]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅) :=
    (S.comp_act 𝐏 [𝐏d, 𝐏] [x, y] [𝐏d] [𝐏, x, y] [x, y] (ListIso.swap [𝐏d] [𝐏] [𝐏] [x, y]) rfl
      (ListIso.refl _) rfl _ _).trans (S.laws.act_refl _)
  have l₄ : cut⟦𝐏; [𝐏d, 𝐏]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐏d]; [𝐏]; [𝐏, x, y]⟧ 𝐖 𝛅) =
      cut⟦𝐏; [𝐏d]; [𝐏]; [x, y, x, y]⟧ (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 𝐖) 𝛅 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := [𝐏]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, y])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝛅 𝐖 𝐜
  have l₅ : cut⟦𝐏; [𝐏d]; [x, y, x, y]; [x, y]⟧ 𝐜
      (cut⟦𝐏; [𝐏d]; [𝐏]; [x, y, x, y]⟧ (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝛅) =
      S.act (ListIso.parallelInAB [𝐏d] [] [] [] [x, y, x, y] [] [x, y])
        (cut⟦𝐏; [𝐏d]; [x, y]; [x, y, x, y]⟧ (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝐊) := by
    law S.laws.parallel_in_ab 𝐏 𝐏 (Δ₁ := [𝐏d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
      (Ψ₂ := [x, y, x, y]) (Ω₁ := []) (Ω₂ := [x, y]) 𝛅
      (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝐜
  have f₁ : cut⟦x; [𝐏d, x, y]; [y]; [x, x]⟧ dx
      (S.act (ListIso.swap [𝐏d] [x, y] [x, y] []) (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃)) =
      S.act (ListIso.swap [𝐏d, x] [y] [y] [x, x]) (cut⟦x; [𝐏d]; [x, y, y]; [x, x]⟧ dx 𝐃) := by
    rw [S.act_act]
    exact S.comp_act x [𝐏d] [x, y, y] [𝐏d, x, y] [y] [x, x]
      ((ListIso.swap [𝐏d, x] [x] [y] [y]).trans (ListIso.swap [𝐏d] [x, y] [x, y] [])) rfl _ rfl
      _ _
  have f₂ : cut⟦x; [𝐏d]; [x, y, y]; [x, x]⟧ dx 𝐃 =
      S.act (ListIso.parallelInAB [𝐏d] [] [x] [] [y, y] [] [x, x])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy
          (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜)) := by
    have k₁ : cut⟦x; [𝐏d, y]; [x]; [x, x]⟧ dx 𝐃₀ =
        cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜 := by
      law' S.laws.assoc_after x x (Δ₁ := [𝐏d]) (Δ₂ := [y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x])
        (Ω₁ := []) (Ω₂ := [x, x]) 𝐜 dx dx
    rw [← k₁]
    law S.laws.parallel_in_ab y x (Δ₁ := [𝐏d]) (Δ₂ := []) (Δ₃ := [x]) (Ψ₁ := []) (Ψ₂ := [y, y])
      (Ω₁ := []) (Ω₂ := [x, x]) 𝐃₀ dy dx
  have f₃ : ∀ Z : S.Hom [𝐏d, y, x, x, x],
      cut⟦y; [𝐏d, x, y]; [x, x]; [y, y]⟧ dy
        (S.act (ListIso.swap [𝐏d, x] [y] [y] [x, x])
          (S.act (ListIso.parallelInAB [𝐏d] [] [x] [] [y, y] [] [x, x])
            (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z))) =
      S.act (ListIso.swap [𝐏d, x] [x, x] [y] [y, y])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy) Z) := by
    intro Z
    rw [S.act_act]
    have k₁ := S.comp_act y [𝐏d, x, x, x] [y] [𝐏d, x, y] [x, x] [y, y]
      ((ListIso.parallelInAB [𝐏d] [] [x] [] [y, y] [] [x, x]).trans
        (ListIso.swap [𝐏d, x] [y] [y] [x, x])) rfl
      (ListIso.swap [𝐏d, x] [x, x] [y] [y, y]) rfl dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z)
    have k₂ : cut⟦y; [𝐏d, x, x, x]; [y]; [y, y]⟧ dy (cut⟦y; [𝐏d]; [x, x, x]; [y, y]⟧ dy Z) =
        cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy) Z := by
      law' S.laws.assoc_after y y (Δ₁ := [𝐏d]) (Δ₂ := [x, x, x]) (Ψ₁ := []) (Ψ₂ := [])
        (Ψ₃ := [y]) (Ω₁ := []) (Ω₂ := [y, y]) Z dy dy
    rw [k₁, k₂]
  -- coassociativity of the factors
  have g₁ : cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x, x]; []; [x, x]⟧ dx dx) 𝐜 =
      S.act (ListIso.swap [𝐏d, y] [x] [x, x] [])
        (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜) := by
    rw [← lx.coassoc]
    exact S.act_comp x [𝐏d] [y] [x, x, x] [x, x, x] (ListIso.swap [S.dual x] [x] [x, x] []) rfl
      rfl _ rfl _ _
  have g₂ : ∀ Z : S.Hom [𝐏d, y, x, x, x],
      cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y, y]; []; [y, y]⟧ dy dy) Z =
      S.act (ListIso.swap [𝐏d, x, x, x] [y] [y, y] [])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy) Z) := by
    intro Z
    rw [← ly.coassoc]
    exact S.act_comp y [𝐏d] [x, x, x] [y, y, y] [y, y, y] (ListIso.swap [S.dual y] [y] [y, y] [])
      rfl rfl _ rfl _ _
  have g₃ : cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy)
      (S.act (ListIso.swap [𝐏d, y] [x] [x, x] [])
        (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜)) =
      S.act (ListIso.swap [𝐏d] [x] [x, x] [y, y, y])
        (cut⟦y; [𝐏d]; [x, x, x]; [y, y, y]⟧ (cut⟦y; [S.dual y]; [y]; [y, y]⟧ dy dy)
          (cut⟦x; [𝐏d]; [y]; [x, x, x]⟧ (cut⟦x; [S.dual x]; [x]; [x, x]⟧ dx dx) 𝐜)) :=
    S.comp_act y [𝐏d] [x, x, x] [𝐏d] [x, x, x] [y, y, y] (ListIso.swap [𝐏d, y] [x] [x, x] []) rfl
      _ rfl _ _
  rw [r₁, r₂, r₃, r₄, r₅, hU, u₁, hU, e₁, e₂, e₃, g₁, g₂, g₃]
  rw [l₁, l₂, l₃, l₄, hU, l₅, u₁, hK, f₁, f₂, f₃]
  simp only [S.act_act]
  exact S.act_congr _ _ rfl _

/-- **P0** (agent K, §3.4): `A ⅋ B`, with `δ_P` and `ε_P`, is a commutative `⅋`-comonoid. -/
noncomputable def parObj (X Y : CObj S) : CObj S where
  carrier := T.par X.carrier Y.carrier
  δ := T.parDelta X Y
  ε := T.parEps X Y
  laws := ⟨T.parDelta_counit_left X Y, T.parDelta_counit_right X Y, T.parDelta_coassoc X Y,
    T.parDelta_cocomm X Y⟩

/-! ### P2, δ: the pairing preserves δ -/

set_option hygiene false in
local notation "𝐆d" => S.dual γ
set_option hygiene false in
local notation "𝐇" => T.pair ⟨γ, dγ, eγ, lγ⟩ f g

/-- **The pairing preserves δ** (agent K, §3.4, P2): both sides of (M1), unpacked, are `f, f, g, g`
on the four outputs of `(δ_Γ ⅋ δ_Γ) ∘ δ_Γ`, once in the order `f, f, g, g` and once in the order
`f, g, f, g`; the medial law of `Γ` (from its coassociativity and cocommutativity) identifies
them. (M1) for `f` and `g` is used. -/
theorem pair_presDelta (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresDelta Γ X f) (hg : PresDelta Γ Y g) :
    PresDelta Γ (T.parObj X Y) (T.pair Γ f g) := by
  have hU := T.unpack_parDelta X Y
  have hP := T.unpack_pair Γ f g
  rcases X with ⟨x, dx, ex, lx⟩
  rcases Y with ⟨y, dy, ey, ly⟩
  rcases Γ with ⟨γ, dγ, eγ, lγ⟩
  unfold parDeltaRaw at hU
  unfold pairRaw at hP
  unfold PresDelta at hf hg ⊢
  simp only [parObj] at hU hP hf hg ⊢
  refine T.mid₁_inj (T.mid₂_inj ?_)
  -- the left side
  have a₁ : cut⟦𝐏; [𝐆d]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐆d]; []; [𝐏, 𝐏]⟧ 𝛅 𝐇) =
      cut⟦𝐏; [𝐆d]; []; [𝐏, x, y]⟧ 𝐖 𝐇 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝐇 𝛅 𝐜
  have a₂ : cut⟦𝐏; [𝐆d]; [x, y]; [x, y]⟧ 𝐜 (cut⟦𝐏; [𝐆d]; []; [𝐏, x, y]⟧ 𝐖 𝐇) =
      cut⟦𝐏; [𝐆d]; []; [x, y, x, y]⟧ (cut⟦𝐏; [𝐏d]; [x, y]; [x, y]⟧ 𝐜 𝐖) 𝐇 := by
    law' S.laws.assoc_after 𝐏 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, y])
      (Ω₁ := []) (Ω₂ := [x, y]) 𝐇 𝐖 𝐜
  have a₃ : cut⟦𝐏; [𝐆d]; []; [x, y, x, y]⟧ (S.act (ListIso.swap [𝐏d, x] [x] [y] [y]) 𝐃) 𝐇 =
      S.act (ListIso.swap [𝐆d, x] [x] [y] [y]) (cut⟦𝐏; [𝐆d]; []; [x, x, y, y]⟧ 𝐃 𝐇) :=
    S.act_comp 𝐏 [𝐆d] [] [x, x, y, y] [x, y, x, y] (ListIso.swap [𝐏d, x] [x] [y] [y]) rfl rfl _
      rfl _ _
  have a₄ : cut⟦𝐏; [𝐆d]; []; [x, x, y, y]⟧ 𝐃 𝐇 =
      cut⟦y; [𝐆d]; [x, x]; [y, y]⟧ dy (cut⟦𝐏; [𝐆d]; []; [y, x, x]⟧ 𝐃₀ 𝐇) := by
    law S.laws.assoc_after 𝐏 y (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [x, x])
      (Ω₁ := []) (Ω₂ := [y, y]) 𝐇 𝐃₀ dy
  have a₅ : cut⟦𝐏; [𝐆d]; []; [y, x, x]⟧ 𝐃₀ 𝐇 =
      cut⟦x; [𝐆d]; [y]; [x, x]⟧ dx (cut⟦𝐏; [𝐆d]; []; [x, y]⟧ 𝐜 𝐇) := by
    law S.laws.assoc_after 𝐏 x (Δ₁ := [𝐆d]) (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [y])
      (Ω₁ := []) (Ω₂ := [x, x]) 𝐇 𝐜 dx
  have a₆ : cut⟦x; [𝐆d]; [y]; [x, x]⟧ dx
      (cut⟦γ; [𝐆d]; [x]; [y]⟧ g (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ)) =
      S.act (ListIso.parallelInAB [𝐆d] [] [] [] [y] [] [x, x])
        (cut⟦γ; [𝐆d]; [x, x]; [y]⟧ g (cut⟦x; [𝐆d, γ]; []; [x, x]⟧ dx
          (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ))) := by
    law S.laws.parallel_in_ab γ x (Δ₁ := [𝐆d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [y])
      (Ω₁ := []) (Ω₂ := [x, x]) (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ) g dx
  have a₇ : cut⟦x; [𝐆d, γ]; []; [x, x]⟧ dx (cut⟦γ; [𝐆d]; [γ]; [x]⟧ f dγ) =
      cut⟦γ; [𝐆d]; [γ]; [x, x]⟧ (cut⟦x; [𝐆d]; []; [x, x]⟧ dx f) dγ := by
    law' S.laws.assoc_after γ x (Δ₁ := [𝐆d]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [x, x]) dγ f dx
  have a₈ : ∀ Z : S.Hom [𝐆d, x, x, y],
      cut⟦y; [𝐆d]; [x, x]; [y, y]⟧ dy
        (S.act (ListIso.parallelInAB [𝐆d] [] [] [] [y] [] [x, x]) Z) =
      cut⟦y; [𝐆d, x, x]; []; [y, y]⟧ dy Z := fun Z =>
    (S.comp_act y [𝐆d, x, x] [] [𝐆d] [x, x] [y, y]
      (ListIso.parallelInAB [𝐆d] [] [] [] [y] [] [x, x]) rfl (ListIso.refl _) rfl _ _).trans
      (S.laws.act_refl _)
  have a₉ : ∀ Z' : S.Hom [𝐆d, γ, x, x],
      cut⟦y; [𝐆d, x, x]; []; [y, y]⟧ dy (cut⟦γ; [𝐆d]; [x, x]; [y]⟧ g Z') =
      cut⟦γ; [𝐆d]; [x, x]; [y, y]⟧ (cut⟦y; [𝐆d]; []; [y, y]⟧ dy g) Z' := by
    intro Z'
    law' S.laws.assoc_after γ y (Δ₁ := [𝐆d]) (Δ₂ := [x, x]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [y, y]) Z' g dy
  -- the right side
  have b₁ : cut⟦𝐏; [𝐆d]; [𝐏]; [x, y]⟧ 𝐜 (cut⟦γ; [𝐆d]; [𝐏]; [𝐏]⟧ 𝐇 (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ)) =
      S.act (ListIso.parallelInAB [𝐆d] [] [] [] [𝐏] [] [x, y])
        (cut⟦γ; [𝐆d]; [x, y]; [𝐏]⟧ 𝐇 (cut⟦𝐏; [𝐆d, γ]; []; [x, y]⟧ 𝐜
          (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ))) := by
    law S.laws.parallel_in_ab γ 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := []) (Ψ₂ := [𝐏])
      (Ω₁ := []) (Ω₂ := [x, y]) (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ) 𝐇 𝐜
  have b₂ : cut⟦𝐏; [𝐆d, γ]; []; [x, y]⟧ 𝐜 (cut⟦γ; [𝐆d]; [γ]; [𝐏]⟧ 𝐇 dγ) =
      cut⟦γ; [𝐆d]; [γ]; [x, y]⟧ (cut⟦𝐏; [𝐆d]; []; [x, y]⟧ 𝐜 𝐇) dγ := by
    law' S.laws.assoc_after γ 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := [γ]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [x, y]) dγ 𝐇 𝐜
  have b₃ : ∀ R₁ : S.Hom [𝐆d, x, y, 𝐏],
      cut⟦𝐏; [𝐆d]; [x, y]; [x, y]⟧ 𝐜 (S.act (ListIso.parallelInAB [𝐆d] [] [] [] [𝐏] [] [x, y]) R₁) =
      cut⟦𝐏; [𝐆d, x, y]; []; [x, y]⟧ 𝐜 R₁ := fun R₁ =>
    (S.comp_act 𝐏 [𝐆d, x, y] [] [𝐆d] [x, y] [x, y]
      (ListIso.parallelInAB [𝐆d] [] [] [] [𝐏] [] [x, y]) rfl (ListIso.refl _) rfl _ _).trans
      (S.laws.act_refl _)
  have b₄ : ∀ Q' : S.Hom [𝐆d, γ, x, y],
      cut⟦𝐏; [𝐆d, x, y]; []; [x, y]⟧ 𝐜 (cut⟦γ; [𝐆d]; [x, y]; [𝐏]⟧ 𝐇 Q') =
      cut⟦γ; [𝐆d]; [x, y]; [x, y]⟧ (cut⟦𝐏; [𝐆d]; []; [x, y]⟧ 𝐜 𝐇) Q' := by
    intro Q'
    law' S.laws.assoc_after γ 𝐏 (Δ₁ := [𝐆d]) (Δ₂ := [x, y]) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [])
      (Ω₁ := []) (Ω₂ := [x, y]) Q' 𝐇 𝐜
  have hfour := four_swap lγ f f g g
  unfold four at hfour
  rw [a₁, a₂, hU, a₃, a₄, a₅, hP, a₆, a₇, hf, a₈, a₉, hg]
  rw [b₁, b₂, hP, b₃, b₄, hP]
  exact hfour.symm

/-! ### `A ⅋ B` in `C`, Fox's theorem in two halves, and Theorem T -/

/-- **P1**: the first projection is a comonoid morphism. -/
theorem proj₁_isCMor (X Y : CObj S) : IsCMor (T.parObj X Y) X (T.proj₁ X Y) :=
  ⟨T.proj₁_presDelta X Y, T.proj₁_presEps X Y⟩

/-- **P1**: the second projection is a comonoid morphism. -/
theorem proj₂_isCMor (X Y : CObj S) : IsCMor (T.parObj X Y) Y (T.proj₂ X Y) :=
  ⟨T.proj₂_presDelta X Y, T.proj₂_presEps X Y⟩

/-- **Fox's theorem, the `C_ε` half** (agent K, §3.4): for arrows `f : Γ → A` and `g : Γ → B`
that preserve ε, the pairing preserves ε, and its projections are `f` and `g`. Each projection
law uses only (M2) for the other component (`proj₁_pair`, `proj₂_pair`); no δ-preservation is
asked. -/
theorem fox_eps (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : PresEps Γ X f) (hg : PresEps Γ Y g) :
    PresEps Γ (T.parObj X Y) (T.pair Γ f g) ∧ S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f ∧
      S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g :=
  ⟨T.pair_presEps Γ f g hf hg, T.proj₁_pair Γ f g hg, T.proj₂_pair Γ f g hf⟩

/-- **Fox's theorem, the `C_δ` half** (agent K, §3.4): two arrows `Γ → A ⅋ B` that preserve δ
and have the same projections are equal (`pair_proj`). Only (M1) is used; no ε-preservation of
the arrows is asked. -/
theorem fox_delta (Γ : CObj S) {h h' : S.Hom [S.dual Γ.carrier, T.par X.carrier Y.carrier]}
    (hh : PresDelta Γ (T.parObj X Y) h) (hh' : PresDelta Γ (T.parObj X Y) h')
    (e₁ : S.ucomp (T.proj₁ X Y) h = S.ucomp (T.proj₁ X Y) h')
    (e₂ : S.ucomp (T.proj₂ X Y) h = S.ucomp (T.proj₂ X Y) h') : h = h' := by
  rw [← T.pair_proj Γ h hh, ← T.pair_proj Γ h' hh', e₁, e₂]

/-- **A terminal object of `C`**, relative to a class `O` of objects: every object of the class
has exactly one comonoid morphism into it. -/
def IsTerminalIn (O : CObj S → Prop) (T₀ : CObj S) : Prop :=
  O T₀ ∧ ∀ Z : CObj S, O Z → ∃ f, IsCMor Z T₀ f ∧ ∀ f', IsCMor Z T₀ f' → f' = f

/-- **Theorem T, abstractly** (agent K, §5.1): if the two projections of `T ⅋ T` differ for every
object `T` of a class `O` closed under `⅋`, then the full subcategory of `C` on `O` has no
terminal object. By P0 and P1, `π₁` and `π₂` are two arrows `T ⅋ T → T` of `C`. With `O` all
objects: `C` has no terminal object. -/
theorem no_terminal (O : CObj S → Prop) (hO : ∀ X Y, O X → O Y → O (T.parObj X Y))
    (hne : ∀ X : CObj S, O X → T.proj₁ X X ≠ T.proj₂ X X) : ¬ ∃ T₀, IsTerminalIn O T₀ := by
  rintro ⟨T₀, hT₀, h⟩
  obtain ⟨f, -, hf⟩ := h (T.parObj T₀ T₀) (hO T₀ T₀ hT₀ hT₀)
  exact hne T₀ hT₀ ((hf _ (T.proj₁_isCMor T₀ T₀)).trans (hf _ (T.proj₂_isCMor T₀ T₀)).symm)

/-- **P2**: the pairing of two comonoid morphisms is one. -/
theorem pair_isCMor (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
    (g : S.Hom [S.dual Γ.carrier, Y.carrier]) (hf : IsCMor Γ X f) (hg : IsCMor Γ Y g) :
    IsCMor Γ (T.parObj X Y) (T.pair Γ f g) :=
  ⟨T.pair_presDelta Γ f g hf.1 hg.1, T.pair_presEps Γ f g hf.2 hg.2⟩

/-- **Theorem F, Fox's theorem in `C`** (agent K, §3.4): `A ⅋ B`, with the projections
`π₁ = ε_B ∘_B ∂` and `π₂ = ε_A ∘_A ∂`, is a product of `A` and `B` in the category of commutative
`⅋`-comonoids and comonoid morphisms. The pairing is `⟨f, g⟩` (`pair_eq_parArrow`: it is
`(f ⅋ g) ∘ δ_Γ`), and it is the only comonoid morphism with these projections. -/
theorem fox (X Y : CObj S) :
    IsCMor (T.parObj X Y) X (T.proj₁ X Y) ∧ IsCMor (T.parObj X Y) Y (T.proj₂ X Y) ∧
      ∀ (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
        (g : S.Hom [S.dual Γ.carrier, Y.carrier]), IsCMor Γ X f → IsCMor Γ Y g →
          IsCMor Γ (T.parObj X Y) (T.pair Γ f g) ∧ S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f ∧
            S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g ∧
            ∀ h, IsCMor Γ (T.parObj X Y) h → S.ucomp (T.proj₁ X Y) h = f →
              S.ucomp (T.proj₂ X Y) h = g → h = T.pair Γ f g := by
  refine ⟨T.proj₁_isCMor X Y, T.proj₂_isCMor X Y, fun Γ f g hf hg => ⟨T.pair_isCMor Γ f g hf hg,
    T.proj₁_pair Γ f g hg.2, T.proj₂_pair Γ f g hf.2, fun h hh e₁ e₂ => ?_⟩⟩
  rw [← T.pair_proj Γ h hh.1, e₁, e₂]

/-! ### `⅋` on arrows (agent K, §3.2) -/

/-- **`f ⅋ g`**: the arrow `A ⅋ B → C ⅋ D` with `∂_{C,D} ∘ (f ⅋ g) = g ∘_B (f ∘_A ∂_{A,B})`. -/
noncomputable def parArrow {A B C D : α} (f : S.Hom [S.dual A, C]) (g : S.Hom [S.dual B, D]) :
    S.Hom [S.dual (T.par A B), T.par C D] :=
  T.pack [S.dual (T.par A B)]
    (cut⟦B; [S.dual (T.par A B)]; [C]; [D]⟧ g (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)))

theorem unpack_parArrow {A B C D : α} (f : S.Hom [S.dual A, C]) (g : S.Hom [S.dual B, D]) :
    cut⟦T.par C D; [S.dual (T.par A B)]; []; [C, D]⟧ (T.cot C D) (T.parArrow f g) =
      cut⟦B; [S.dual (T.par A B)]; [C]; [D]⟧ g
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)) :=
  T.unpack_pack _ _

/-- **`⅋` preserves identities**: `1 ⅋ 1 = 1`. -/
theorem parArrow_idt (A B : α) : T.parArrow (S.idt A) (S.idt B) = S.idt (T.par A B) := by
  refine T.inj A B [S.dual (T.par A B)] _ _ ?_
  rw [unpack_parArrow, S.comp_idt, S.idt_comp₁₃, S.idt_comp₁₃, S.act_act]
  exact S.act_eq_self _ rfl _

/-- **`⅋` is functorial**: `(f' ⅋ g') ∘ (f ⅋ g) = (f' ∘ f) ⅋ (g' ∘ g)`, by (2.4) and (2.6). -/
theorem parArrow_ucomp {A B C D C' D' : α} (f : S.Hom [S.dual A, C]) (g : S.Hom [S.dual B, D])
    (f' : S.Hom [S.dual C, C']) (g' : S.Hom [S.dual D, D']) :
    S.ucomp (T.parArrow f' g') (T.parArrow f g) = T.parArrow (S.ucomp f' f) (S.ucomp g' g) := by
  refine T.inj C' D' [S.dual (T.par A B)] _ _ ?_
  rw [unpack_parArrow]
  unfold StarPoly.ucomp
  have e₁ : cut⟦T.par C' D'; [S.dual (T.par A B)]; []; [C', D']⟧ (T.cot C' D')
      (cut⟦T.par C D; [S.dual (T.par A B)]; []; [T.par C' D']⟧ (T.parArrow f' g')
        (T.parArrow f g)) =
      cut⟦T.par C D; [S.dual (T.par A B)]; []; [C', D']⟧
        (cut⟦T.par C' D'; [S.dual (T.par C D)]; []; [C', D']⟧ (T.cot C' D') (T.parArrow f' g'))
        (T.parArrow f g) := by
    law' S.laws.assoc_after (T.par C D) (T.par C' D') (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := [])
      (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [C', D']) (T.parArrow f g)
      (T.parArrow f' g') (T.cot C' D')
  have e₂ : cut⟦T.par C D; [S.dual (T.par A B)]; []; [C', D']⟧
      (cut⟦D; [S.dual (T.par C D)]; [C']; [D']⟧ g'
        (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D))) (T.parArrow f g) =
      cut⟦D; [S.dual (T.par A B)]; [C']; [D']⟧ g'
        (cut⟦C; [S.dual (T.par A B)]; [D]; [C']⟧ f'
          (cut⟦T.par C D; [S.dual (T.par A B)]; []; [C, D]⟧ (T.cot C D) (T.parArrow f g))) := by
    have k₁ : cut⟦T.par C D; [S.dual (T.par A B)]; []; [C', D']⟧
        (cut⟦D; [S.dual (T.par C D)]; [C']; [D']⟧ g'
          (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D))) (T.parArrow f g) =
        cut⟦D; [S.dual (T.par A B)]; [C']; [D']⟧ g'
          (cut⟦T.par C D; [S.dual (T.par A B)]; []; [D, C']⟧
            (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D)) (T.parArrow f g)) := by
      law S.laws.assoc_after (T.par C D) D (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := []) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [C']) (Ω₁ := []) (Ω₂ := [D']) (T.parArrow f g)
        (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D)) g'
    have k₂ : cut⟦T.par C D; [S.dual (T.par A B)]; []; [D, C']⟧
        (cut⟦C; [S.dual (T.par C D)]; [D]; [C']⟧ f' (T.cot C D)) (T.parArrow f g) =
        cut⟦C; [S.dual (T.par A B)]; [D]; [C']⟧ f'
          (cut⟦T.par C D; [S.dual (T.par A B)]; []; [C, D]⟧ (T.cot C D) (T.parArrow f g)) := by
      law S.laws.assoc_after (T.par C D) C (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := []) (Ψ₁ := [])
        (Ψ₂ := []) (Ψ₃ := [D]) (Ω₁ := []) (Ω₂ := [C']) (T.parArrow f g) (T.cot C D) f'
    rw [k₁, k₂]
  have e₃ : cut⟦C; [S.dual (T.par A B)]; [D]; [C']⟧ f'
      (cut⟦B; [S.dual (T.par A B)]; [C]; [D]⟧ g
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B))) =
      S.act (ListIso.parallelInAB [S.dual (T.par A B)] [] [] [] [D] [] [C'])
        (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
          (cut⟦C; [S.dual (T.par A B), B]; []; [C']⟧ f'
            (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)))) := by
    law S.laws.parallel_in_ab B C (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := []) (Δ₃ := []) (Ψ₁ := [])
      (Ψ₂ := [D]) (Ω₁ := []) (Ω₂ := [C'])
      (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)) g f'
  have e₄ : cut⟦C; [S.dual (T.par A B), B]; []; [C']⟧ f'
      (cut⟦A; [S.dual (T.par A B)]; [B]; [C]⟧ f (T.cot A B)) =
      cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f) (T.cot A B) := by
    law' S.laws.assoc_after A C (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := [B]) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [C']) (T.cot A B) f f'
  have e₅ : cut⟦D; [S.dual (T.par A B)]; [C']; [D']⟧ g'
      (S.act (ListIso.parallelInAB [S.dual (T.par A B)] [] [] [] [D] [] [C'])
        (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
          (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
            (T.cot A B)))) =
      cut⟦D; [S.dual (T.par A B), C']; []; [D']⟧ g'
        (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
          (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
            (T.cot A B))) :=
    (S.comp_act D [S.dual (T.par A B), C'] [] [S.dual (T.par A B)] [C'] [D']
      (ListIso.parallelInAB [S.dual (T.par A B)] [] [] [] [D] [] [C']) rfl (ListIso.refl _) rfl
      _ _).trans (S.laws.act_refl _)
  have e₆ : cut⟦D; [S.dual (T.par A B), C']; []; [D']⟧ g'
      (cut⟦B; [S.dual (T.par A B)]; [C']; [D]⟧ g
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
          (T.cot A B))) =
      cut⟦B; [S.dual (T.par A B)]; [C']; [D']⟧ (cut⟦D; [S.dual B]; []; [D']⟧ g' g)
        (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f)
          (T.cot A B)) := by
    law' S.laws.assoc_after B D (Δ₁ := [S.dual (T.par A B)]) (Δ₂ := [C']) (Ψ₁ := []) (Ψ₂ := [])
      (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [D'])
      (cut⟦A; [S.dual (T.par A B)]; [B]; [C']⟧ (cut⟦C; [S.dual A]; []; [C']⟧ f' f) (T.cot A B))
      g g'
  rw [e₁, unpack_parArrow, e₂, unpack_parArrow, e₃, e₄, e₅, e₆]

/-- **The pairing is `(f ⅋ g) ∘ δ_Γ`** (agent K, §3.4), with `δ_Γ` packed into `Γ ⅋ Γ`. -/
theorem pair_eq_parArrow (Γ : CObj S) {A B : α} (f : S.Hom [S.dual Γ.carrier, A])
    (g : S.Hom [S.dual Γ.carrier, B]) :
    T.pair Γ f g = S.ucomp (T.parArrow f g) (T.pack [S.dual Γ.carrier] Γ.δ) := by
  refine T.inj A B [S.dual Γ.carrier] _ _ ?_
  rw [unpack_pair]
  unfold StarPoly.ucomp pairRaw
  have e₁ : cut⟦T.par A B; [S.dual Γ.carrier]; []; [A, B]⟧ (T.cot A B)
      (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [T.par A B]⟧ (T.parArrow f g)
        (T.pack [S.dual Γ.carrier] Γ.δ)) =
      cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [A, B]⟧
        (cut⟦T.par A B; [S.dual (T.par Γ.carrier Γ.carrier)]; []; [A, B]⟧ (T.cot A B)
          (T.parArrow f g)) (T.pack [S.dual Γ.carrier] Γ.δ) := by
    law' S.laws.assoc_after (T.par Γ.carrier Γ.carrier) (T.par A B) (Δ₁ := [S.dual Γ.carrier])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := []) (Ω₁ := []) (Ω₂ := [A, B])
      (T.pack [S.dual Γ.carrier] Γ.δ) (T.parArrow f g) (T.cot A B)
  have e₂ : cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [A, B]⟧
      (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [A]; [B]⟧ g
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
          (T.cot Γ.carrier Γ.carrier))) (T.pack [S.dual Γ.carrier] Γ.δ) =
      cut⟦Γ.carrier; [S.dual Γ.carrier]; [A]; [B]⟧ g
        (cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [A]⟧ f
          (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, Γ.carrier]⟧
            (T.cot Γ.carrier Γ.carrier) (T.pack [S.dual Γ.carrier] Γ.δ))) := by
    have k₁ : cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [A, B]⟧
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [A]; [B]⟧ g
          (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
            (T.cot Γ.carrier Γ.carrier))) (T.pack [S.dual Γ.carrier] Γ.δ) =
        cut⟦Γ.carrier; [S.dual Γ.carrier]; [A]; [B]⟧ g
          (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, A]⟧
            (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
              (T.cot Γ.carrier Γ.carrier)) (T.pack [S.dual Γ.carrier] Γ.δ)) := by
      law S.laws.assoc_after (T.par Γ.carrier Γ.carrier) Γ.carrier (Δ₁ := [S.dual Γ.carrier])
        (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [A]) (Ω₁ := []) (Ω₂ := [B])
        (T.pack [S.dual Γ.carrier] Γ.δ)
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
          (T.cot Γ.carrier Γ.carrier)) g
    have k₂ : cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, A]⟧
        (cut⟦Γ.carrier; [S.dual (T.par Γ.carrier Γ.carrier)]; [Γ.carrier]; [A]⟧ f
          (T.cot Γ.carrier Γ.carrier)) (T.pack [S.dual Γ.carrier] Γ.δ) =
        cut⟦Γ.carrier; [S.dual Γ.carrier]; [Γ.carrier]; [A]⟧ f
          (cut⟦T.par Γ.carrier Γ.carrier; [S.dual Γ.carrier]; []; [Γ.carrier, Γ.carrier]⟧
            (T.cot Γ.carrier Γ.carrier) (T.pack [S.dual Γ.carrier] Γ.δ)) := by
      law S.laws.assoc_after (T.par Γ.carrier Γ.carrier) Γ.carrier (Δ₁ := [S.dual Γ.carrier])
        (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (Ψ₃ := [Γ.carrier]) (Ω₁ := []) (Ω₂ := [A])
        (T.pack [S.dual Γ.carrier] Γ.δ) (T.cot Γ.carrier Γ.carrier) f
    rw [k₁, k₂]
  rw [e₁, unpack_parArrow, e₂, T.unpack_pack]

end Cotensor

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
