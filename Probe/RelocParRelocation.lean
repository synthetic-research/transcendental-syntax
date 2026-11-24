import Experiments.LocalisedStellar.Representation
import Probe.RelocParGluing

/-!
# Probe (B2): relocating a par onto the sequent's root placement

Research probe for #58 (C3), track B, task B2. In the associativity target for `⊢ C₁, C₂, C₃`,
the inner par `P₂₃ = par L₂ L₃ ⟦C₂⟧_{(1,[])} ⟦C₃⟧_{(2,[])}` is not `⟦C₂ ⅋ C₃⟧_w` for any address
`w`: its two operands sit at two roots. Here it is the image of `⟦C₂ ⅋ C₃⟧` at `(3, [r])` under a
relocation of sites, and so are its tests, and the same relocation sends `⟦C₁ ⅋ (C₂ ⅋ C₃)⟧` at
`(3, [])` onto the right bracketing `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)` of `right_subset_sequent` and its
tests onto its tests. A second relocation does the same for the left bracketing.

**The relocations** (`RouteCode`, `RouteCode.reloc`). A code of routes below a conclusion `k`
decodes some routes `ρ` as a target conclusion `j` and a remaining route `π`, and encodes them
back; the relocation exchanges the address `(k, enc j π)` with `(j, π)` and keeps every other
site. It is an involution (`RouteCode.map_map`), so injective, and it moves the subtree below
`(k, enc j [])` onto the one below `(j, [])` (`RouteCode.movesBelow_to`) and back
(`RouteCode.movesBelow_from`). The right code (`rightCode`, `rightReloc`) sends `(3, l·π)`,
`(3, r·l·π)` and `(3, r·r·π)` to `(0, π)`, `(1, π)` and `(2, π)`; the left code (`leftCode`,
`leftReloc`) sends `(3, l·l·π)`, `(3, l·r·π)` and `(3, r·π)` there.

**Relocation commutes with the local par** (`image_par`), from the model's `image_neg` and
`image_tensor`. So, for a relocation moving the children of `w` onto `v₁` and `v₂`, the image of
`⟦a ⅋ b⟧_w` is `par ⟦a⟧_{v₁} ⟦b⟧_{v₂}` and the image of its tests is the negation of that par at
the image sites (`image_interp_par`, `image_tests_par`); nested twice, the same for the two
bracketings of three formulas (`image_interp_parRight`, `image_interp_parLeft` and their tests).

**The instances** (`rootPar_eq_image`, `rootParTests_eq_image`, `rootRight_eq_image`,
`rootRightTests_eq_image`, `rootLeftPar_eq_image`, `rootLeftParTests_eq_image`,
`rootLeft_eq_image`, `rootLeftTests_eq_image`). Equalities of pre-behaviours, with the sites
`imageSites_rootPar` and the leaf signs (`isNegativeLeaf_relocate`, `rootParSign_relocate`)
transported too.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.RelocPar

open SourceStellar
open SitePartition.RelocPar (rootParSites rootRightSites)

/-! ## Relocations from codes of routes -/

/-- **A code of routes below the conclusion `k`**: `dec` reads some routes below `k` as a target
conclusion `j` (with `tgt j`) and a remaining route, `enc` writes them back, and `k` is no target.
Encoding is prefixing (`enc_append`). -/
structure RouteCode where
  /-- The source conclusion. -/
  k : Nat
  /-- The target conclusions. -/
  tgt : Nat → Bool
  /-- The decoding of routes below `k`. -/
  dec : List Branch → Option (Nat × List Branch)
  /-- The encoding of a target and a route. -/
  enc : Nat → List Branch → List Branch
  dec_enc : ∀ j π, tgt j = true → dec (enc j π) = some (j, π)
  enc_dec : ∀ r j π, dec r = some (j, π) → tgt j = true ∧ enc j π = r
  not_tgt : tgt k = false
  enc_append : ∀ j π, enc j π = enc j [] ++ π

namespace RouteCode

variable (c : RouteCode)

/-- **The exchange of addresses**: `(k, enc j π)` and `(j, π)` exchanged, the others kept. -/
def addr (w : SequentVertex) : SequentVertex :=
  if w.1 = c.k then
    match c.dec w.2 with
    | some jp => jp
    | none => w
  else if c.tgt w.1 = true then (c.k, c.enc w.1 w.2) else w

theorem addr_source {π : List Branch} {j : Nat} {π' : List Branch}
    (h : c.dec π = some (j, π')) : c.addr (c.k, π) = (j, π') := by
  simp only [addr, ↓reduceIte, h]

theorem addr_source_none {π : List Branch} (h : c.dec π = none) : c.addr (c.k, π) = (c.k, π) := by
  simp only [addr, ↓reduceIte, h]

theorem addr_target {j : Nat} (hj : c.tgt j = true) (π : List Branch) :
    c.addr (j, π) = (c.k, c.enc j π) := by
  have hne : j ≠ c.k := fun e => by rw [e, c.not_tgt] at hj; cases hj
  simp only [addr, hne, ↓reduceIte, hj]

theorem addr_other {i : Nat} (hi : i ≠ c.k) (ht : c.tgt i = false) (π : List Branch) :
    c.addr (i, π) = (i, π) := by
  simp only [addr, hi, ↓reduceIte, ht, Bool.false_eq_true]

/-- **The exchange is an involution.** -/
theorem addr_addr (w : SequentVertex) : c.addr (c.addr w) = w := by
  obtain ⟨i, π⟩ := w
  by_cases hi : i = c.k
  · subst hi
    cases hd : c.dec π with
    | none => rw [c.addr_source_none hd, c.addr_source_none hd]
    | some jp =>
        obtain ⟨j, π'⟩ := jp
        obtain ⟨ht, he⟩ := c.enc_dec π j π' hd
        rw [c.addr_source hd, c.addr_target ht, he]
  · cases ht : c.tgt i with
    | true => rw [c.addr_target ht, c.addr_source (c.dec_enc i π ht)]
    | false => rw [c.addr_other hi ht, c.addr_other hi ht]

/-- **The map of sites**: the exchange on address sites, positions kept. -/
def map : StableSite → StableSite
  | .address w => .address (c.addr w)
  | .position w => .position w

theorem map_map (ℓ : StableSite) : c.map (c.map ℓ) = ℓ := by
  cases ℓ with
  | address w => show StableSite.address (c.addr (c.addr w)) = _; rw [c.addr_addr]
  | position w => rfl

/-- **The relocation of a code**, injective as an involution. -/
def reloc : SiteRelocation where
  map := c.map
  injective {ℓ ℓ'} h := by rw [← c.map_map ℓ, h, c.map_map]

theorem reloc_map (ℓ : StableSite) : c.reloc.map ℓ = c.map ℓ := rfl

theorem reloc_map_map (ℓ : StableSite) : c.reloc.map (c.reloc.map ℓ) = ℓ := c.map_map ℓ

/-- **It moves the subtree below `(k, enc j [])` onto the one below `(j, [])`.** -/
theorem movesBelow_to {j : Nat} (hj : c.tgt j = true) :
    c.reloc.MovesBelow (c.k, c.enc j []) (j, []) := fun π => by
  show StableSite.address (c.addr (c.k, c.enc j [] ++ π)) = .address (j, [] ++ π)
  rw [← c.enc_append, c.addr_source (c.dec_enc j π hj), List.nil_append]

/-- **And the subtree below `(j, [])` onto the one below `(k, enc j [])`.** -/
theorem movesBelow_from {j : Nat} (hj : c.tgt j = true) :
    c.reloc.MovesBelow (j, []) (c.k, c.enc j []) := fun π => by
  show StableSite.address (c.addr (j, [] ++ π)) = .address (c.k, c.enc j [] ++ π)
  rw [← c.enc_append, List.nil_append, c.addr_target hj]

end RouteCode

/-! ## The right and left codes -/

section Codes

/-- **The right code's decoding**: `l·π`, `r·l·π`, `r·r·π` below `3` read as `0`, `1`, `2`. -/
def rightDec : List Branch → Option (Nat × List Branch)
  | .left :: π => some (0, π)
  | .right :: .left :: π => some (1, π)
  | .right :: .right :: π => some (2, π)
  | _ => none

/-- **The right code's encoding.** -/
def rightEnc : Nat → List Branch → List Branch
  | 0, π => .left :: π
  | 1, π => .right :: .left :: π
  | _, π => .right :: .right :: π

/-- **The left code's decoding**: `l·l·π`, `l·r·π`, `r·π` below `3` read as `0`, `1`, `2`. -/
def leftDec : List Branch → Option (Nat × List Branch)
  | .left :: .left :: π => some (0, π)
  | .left :: .right :: π => some (1, π)
  | .right :: π => some (2, π)
  | _ => none

/-- **The left code's encoding.** -/
def leftEnc : Nat → List Branch → List Branch
  | 0, π => .left :: .left :: π
  | 1, π => .left :: .right :: π
  | _, π => .right :: π

/-- **The right code**: the formula `C₁ ⅋ (C₂ ⅋ C₃)` at `(3, [])` onto the roots. -/
def rightCode : RouteCode where
  k := 3
  tgt j := decide (j < 3)
  dec := rightDec
  enc := rightEnc
  dec_enc j π h := by
    match j, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, h => exact absurd (of_decide_eq_true h) (by omega)
  enc_dec r j π h := by
    match r, h with
    | .left :: π', h =>
        simp only [rightDec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | .right :: .left :: π', h =>
        simp only [rightDec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | .right :: .right :: π', h =>
        simp only [rightDec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | [], h => simp [rightDec] at h
    | [.right], h => simp [rightDec] at h
  not_tgt := rfl
  enc_append j π := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

/-- **The left code**: the formula `(C₁ ⅋ C₂) ⅋ C₃` at `(3, [])` onto the roots. -/
def leftCode : RouteCode where
  k := 3
  tgt j := decide (j < 3)
  dec := leftDec
  enc := leftEnc
  dec_enc j π h := by
    match j, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, h => exact absurd (of_decide_eq_true h) (by omega)
  enc_dec r j π h := by
    match r, h with
    | .left :: .left :: π', h =>
        simp only [leftDec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | .left :: .right :: π', h =>
        simp only [leftDec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | .right :: π', h =>
        simp only [leftDec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | [], h => simp [leftDec] at h
    | [.left], h => simp [leftDec] at h
  not_tgt := rfl
  enc_append j π := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

/-- **The right relocation.** -/
abbrev rightReloc : SiteRelocation := rightCode.reloc

/-- **The left relocation.** -/
abbrev leftReloc : SiteRelocation := leftCode.reloc

theorem rightReloc_map_map (ℓ : StableSite) : rightReloc.map (rightReloc.map ℓ) = ℓ :=
  rightCode.map_map ℓ

theorem leftReloc_map_map (ℓ : StableSite) : leftReloc.map (leftReloc.map ℓ) = ℓ :=
  leftCode.map_map ℓ

/-- **`C₁` of `C₁ ⅋ (C₂ ⅋ C₃)` at `(3, [])` goes to `(0, [])`.** -/
theorem rightReloc_first : rightReloc.MovesBelow (child (3, []) .left) (0, []) :=
  rightCode.movesBelow_to (j := 0) rfl

/-- **`C₂` goes to `(1, [])`.** -/
theorem rightReloc_second :
    rightReloc.MovesBelow (child (child (3, []) .right) .left) (1, []) :=
  rightCode.movesBelow_to (j := 1) rfl

/-- **`C₃` goes to `(2, [])`.** -/
theorem rightReloc_third :
    rightReloc.MovesBelow (child (child (3, []) .right) .right) (2, []) :=
  rightCode.movesBelow_to (j := 2) rfl

/-- **`C₁` of `(C₁ ⅋ C₂) ⅋ C₃` at `(3, [])` goes to `(0, [])`.** -/
theorem leftReloc_first : leftReloc.MovesBelow (child (child (3, []) .left) .left) (0, []) :=
  leftCode.movesBelow_to (j := 0) rfl

/-- **`C₂` goes to `(1, [])`.** -/
theorem leftReloc_second : leftReloc.MovesBelow (child (child (3, []) .left) .right) (1, []) :=
  leftCode.movesBelow_to (j := 1) rfl

/-- **`C₃` goes to `(2, [])`.** -/
theorem leftReloc_third : leftReloc.MovesBelow (child (3, []) .right) (2, []) :=
  leftCode.movesBelow_to (j := 2) rfl

end Codes

/-! ## The local par, relocated -/

section Par

variable {ρ : SiteRelocation}

/-- **Relocation commutes with the local par**, for operands in the universes at their sites. -/
theorem image_par (L₁ L₂ : StableSite → Prop) {A B : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → Universe L₁ Φ) (hB : ∀ Φ, B Φ → Universe L₂ Φ) :
    par (ρ.imageSites L₁) (ρ.imageSites L₂) (PreBehaviour.image ρ.relocate A)
        (PreBehaviour.image ρ.relocate B) =
      PreBehaviour.image ρ.relocate (par L₁ L₂ A B) := by
  unfold par
  rw [image_neg L₁ (fun Φ h => (hA Φ h).sitePrefixed), image_neg L₂ (fun Φ h => (hB Φ h).sitePrefixed),
    image_tensor L₁ L₂ (fun _ h => h.1) (fun _ h => h.1), ← SiteRelocation.imageSites_sitesUnion,
    image_neg _ (fun _ h => h.1.sitePrefixed)]

/-- **The members of a local par lie in the universe at the union of the sites.** -/
theorem par_sub (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    ∀ Φ, par L₁ L₂ A B Φ → Universe (sitesUnion L₁ L₂) Φ := fun _ h => h.1

/-- **B2, the par of two formulas, relocated**: if `ρ` moves the subtree below `w·l` onto the one
below `v₁` and the subtree below `w·r` onto the one below `v₂`, the image of `⟦a ⅋ b⟧_w` is the
local par of `⟦a⟧_{v₁}` and `⟦b⟧_{v₂}`. -/
theorem image_interp_par (a b : Formula) {w v₁ v₂ : SequentVertex}
    (h₁ : ρ.MovesBelow (child w .left) v₁) (h₂ : ρ.MovesBelow (child w .right) v₂) :
    PreBehaviour.image ρ.relocate (interp (.par a b) w) =
      par (formulaSites a v₁) (formulaSites b v₂) (interp a v₁) (interp b v₂) := by
  rw [interp_par, ← image_par _ _ (interp_sub a _) (interp_sub b _),
    SiteRelocation.imageSites_formulaSites a h₁, SiteRelocation.imageSites_formulaSites b h₂,
    ← interp_reloc a h₁, ← interp_reloc b h₂]

/-- **The sites of `a ⅋ b` at `w`, relocated.** -/
theorem imageSites_formulaSites_par (a b : Formula) {w v₁ v₂ : SequentVertex}
    (h₁ : ρ.MovesBelow (child w .left) v₁) (h₂ : ρ.MovesBelow (child w .right) v₂) :
    ρ.imageSites (formulaSites (.par a b) w) =
      sitesUnion (formulaSites a v₁) (formulaSites b v₂) := by
  show ρ.imageSites (sitesUnion _ _) = _
  rw [SiteRelocation.imageSites_sitesUnion, SiteRelocation.imageSites_formulaSites a h₁,
    SiteRelocation.imageSites_formulaSites b h₂]

/-- **B2, the tests of the par, relocated**: the image of the tests of `a ⅋ b` at `w` is the
negation of the relocated par at the relocated sites. -/
theorem image_tests_par (a b : Formula) {w v₁ v₂ : SequentVertex}
    (h₁ : ρ.MovesBelow (child w .left) v₁) (h₂ : ρ.MovesBelow (child w .right) v₂) :
    PreBehaviour.image ρ.relocate (tests (.par a b) w) =
      neg (sitesUnion (formulaSites a v₁) (formulaSites b v₂))
        (par (formulaSites a v₁) (formulaSites b v₂) (interp a v₁) (interp b v₂)) := by
  unfold tests
  rw [← image_neg _ (fun Φ h => (interp_sub _ _ Φ h).sitePrefixed), image_interp_par a b h₁ h₂,
    imageSites_formulaSites_par a b h₁ h₂]

/-- **The right bracketing of three formulas, relocated.** -/
theorem image_interp_parRight (a b c : Formula) {w v₁ v₂ v₃ : SequentVertex}
    (h₁ : ρ.MovesBelow (child w .left) v₁) (h₂ : ρ.MovesBelow (child (child w .right) .left) v₂)
    (h₃ : ρ.MovesBelow (child (child w .right) .right) v₃) :
    PreBehaviour.image ρ.relocate (interp (.par a (.par b c)) w) =
      par (formulaSites a v₁) (sitesUnion (formulaSites b v₂) (formulaSites c v₃)) (interp a v₁)
        (par (formulaSites b v₂) (formulaSites c v₃) (interp b v₂) (interp c v₃)) := by
  rw [interp_par, ← image_par _ _ (interp_sub a _) (interp_sub (.par b c) _),
    SiteRelocation.imageSites_formulaSites a h₁, ← interp_reloc a h₁,
    imageSites_formulaSites_par b c h₂ h₃, image_interp_par b c h₂ h₃]

/-- **Its tests, relocated.** -/
theorem image_tests_parRight (a b c : Formula) {w v₁ v₂ v₃ : SequentVertex}
    (h₁ : ρ.MovesBelow (child w .left) v₁) (h₂ : ρ.MovesBelow (child (child w .right) .left) v₂)
    (h₃ : ρ.MovesBelow (child (child w .right) .right) v₃) :
    PreBehaviour.image ρ.relocate (tests (.par a (.par b c)) w) =
      neg (sitesUnion (formulaSites a v₁) (sitesUnion (formulaSites b v₂) (formulaSites c v₃)))
        (par (formulaSites a v₁) (sitesUnion (formulaSites b v₂) (formulaSites c v₃))
          (interp a v₁)
          (par (formulaSites b v₂) (formulaSites c v₃) (interp b v₂) (interp c v₃))) := by
  unfold tests
  rw [← image_neg _ (fun Φ h => (interp_sub _ _ Φ h).sitePrefixed),
    image_interp_parRight a b c h₁ h₂ h₃]
  show neg (ρ.imageSites (sitesUnion _ (formulaSites (.par b c) _))) _ = _
  rw [SiteRelocation.imageSites_sitesUnion, SiteRelocation.imageSites_formulaSites a h₁,
    imageSites_formulaSites_par b c h₂ h₃]

/-- **The left bracketing of three formulas, relocated.** -/
theorem image_interp_parLeft (a b c : Formula) {w v₁ v₂ v₃ : SequentVertex}
    (h₁ : ρ.MovesBelow (child (child w .left) .left) v₁)
    (h₂ : ρ.MovesBelow (child (child w .left) .right) v₂)
    (h₃ : ρ.MovesBelow (child w .right) v₃) :
    PreBehaviour.image ρ.relocate (interp (.par (.par a b) c) w) =
      par (sitesUnion (formulaSites a v₁) (formulaSites b v₂)) (formulaSites c v₃)
        (par (formulaSites a v₁) (formulaSites b v₂) (interp a v₁) (interp b v₂))
        (interp c v₃) := by
  rw [interp_par, ← image_par _ _ (interp_sub (.par a b) _) (interp_sub c _),
    SiteRelocation.imageSites_formulaSites c h₃, ← interp_reloc c h₃,
    imageSites_formulaSites_par a b h₁ h₂, image_interp_par a b h₁ h₂]

/-- **Its tests, relocated.** -/
theorem image_tests_parLeft (a b c : Formula) {w v₁ v₂ v₃ : SequentVertex}
    (h₁ : ρ.MovesBelow (child (child w .left) .left) v₁)
    (h₂ : ρ.MovesBelow (child (child w .left) .right) v₂)
    (h₃ : ρ.MovesBelow (child w .right) v₃) :
    PreBehaviour.image ρ.relocate (tests (.par (.par a b) c) w) =
      neg (sitesUnion (sitesUnion (formulaSites a v₁) (formulaSites b v₂)) (formulaSites c v₃))
        (par (sitesUnion (formulaSites a v₁) (formulaSites b v₂)) (formulaSites c v₃)
          (par (formulaSites a v₁) (formulaSites b v₂) (interp a v₁) (interp b v₂))
          (interp c v₃)) := by
  unfold tests
  rw [← image_neg _ (fun Φ h => (interp_sub _ _ Φ h).sitePrefixed),
    image_interp_parLeft a b c h₁ h₂ h₃]
  show neg (ρ.imageSites (sitesUnion (formulaSites (.par a b) _) _)) _ = _
  rw [SiteRelocation.imageSites_sitesUnion, SiteRelocation.imageSites_formulaSites c h₃,
    imageSites_formulaSites_par a b h₁ h₂]

end Par

/-! ## The instances at the root placement -/

section Instances

variable (C₁ C₂ C₃ : Formula)

/-- **`P₂₃`**: the local par of `⟦C₂⟧` at `(1, [])` and `⟦C₃⟧` at `(2, [])`, the inner par of the
right bracketing of `⊢ C₁, C₂, C₃`. -/
abbrev rootPar : PreBehaviour signature :=
  par (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, [])) (interp C₃ (2, []))

/-- **The right bracketing `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)` at the root placement**, as in
`right_subset_sequent`. -/
abbrev rootRight : PreBehaviour signature :=
  par (formulaSites C₁ (0, [])) (rootParSites C₂ C₃) (interp C₁ (0, [])) (rootPar C₂ C₃)

/-- **`P₁₂`**: the local par of `⟦C₁⟧` at `(0, [])` and `⟦C₂⟧` at `(1, [])`, the inner par of the
left bracketing. -/
abbrev rootLeftPar : PreBehaviour signature :=
  par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, [])) (interp C₂ (1, []))

/-- **The left bracketing `(⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧` at the root placement**, as in
`left_subset_sequent`. -/
abbrev rootLeft : PreBehaviour signature :=
  par (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) (formulaSites C₃ (2, []))
    (rootLeftPar C₁ C₂) (interp C₃ (2, []))

/-- **The sites of `C₂ ⅋ C₃` at `(3, [r])`, relocated, are those of `P₂₃`.** -/
theorem imageSites_rootPar :
    rightReloc.imageSites (formulaSites (.par C₂ C₃) (3, [.right])) = rootParSites C₂ C₃ :=
  imageSites_formulaSites_par C₂ C₃ rightReloc_second rightReloc_third

/-- **B2: `P₂₃` is the relocated `⟦C₂ ⅋ C₃⟧` at `(3, [r])`**, an equality of pre-behaviours. -/
theorem rootPar_eq_image :
    rootPar C₂ C₃ = PreBehaviour.image rightReloc.relocate (interp (.par C₂ C₃) (3, [.right])) :=
  (image_interp_par C₂ C₃ rightReloc_second rightReloc_third).symm

/-- **B2: the tests of `P₂₃` at its sites are the relocated tests of `C₂ ⅋ C₃` at `(3, [r])`.** -/
theorem rootParTests_eq_image :
    neg (rootParSites C₂ C₃) (rootPar C₂ C₃) =
      PreBehaviour.image rightReloc.relocate (tests (.par C₂ C₃) (3, [.right])) :=
  (image_tests_par C₂ C₃ rightReloc_second rightReloc_third).symm

/-- **The right bracketing is the relocated `⟦C₁ ⅋ (C₂ ⅋ C₃)⟧` at `(3, [])`.** -/
theorem rootRight_eq_image :
    rootRight C₁ C₂ C₃ =
      PreBehaviour.image rightReloc.relocate (interp (.par C₁ (.par C₂ C₃)) (3, [])) :=
  (image_interp_parRight C₁ C₂ C₃ rightReloc_first rightReloc_second rightReloc_third).symm

/-- **Its tests are the relocated tests of `C₁ ⅋ (C₂ ⅋ C₃)` at `(3, [])`.** -/
theorem rootRightTests_eq_image :
    neg (rootRightSites C₁ C₂ C₃) (rootRight C₁ C₂ C₃) =
      PreBehaviour.image rightReloc.relocate (tests (.par C₁ (.par C₂ C₃)) (3, [])) :=
  (image_tests_parRight C₁ C₂ C₃ rightReloc_first rightReloc_second rightReloc_third).symm

/-- **`P₁₂` is the relocated `⟦C₁ ⅋ C₂⟧` at `(3, [l])`.** -/
theorem rootLeftPar_eq_image :
    rootLeftPar C₁ C₂ = PreBehaviour.image leftReloc.relocate (interp (.par C₁ C₂) (3, [.left])) :=
  (image_interp_par C₁ C₂ leftReloc_first leftReloc_second).symm

/-- **Its tests.** -/
theorem rootLeftParTests_eq_image :
    neg (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) (rootLeftPar C₁ C₂) =
      PreBehaviour.image leftReloc.relocate (tests (.par C₁ C₂) (3, [.left])) :=
  (image_tests_par C₁ C₂ leftReloc_first leftReloc_second).symm

/-- **The left bracketing is the relocated `⟦(C₁ ⅋ C₂) ⅋ C₃⟧` at `(3, [])`.** -/
theorem rootLeft_eq_image :
    rootLeft C₁ C₂ C₃ =
      PreBehaviour.image leftReloc.relocate (interp (.par (.par C₁ C₂) C₃) (3, [])) :=
  (image_interp_parLeft C₁ C₂ C₃ leftReloc_first leftReloc_second leftReloc_third).symm

/-- **Its tests.** -/
theorem rootLeftTests_eq_image :
    neg (sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        (formulaSites C₃ (2, []))) (rootLeft C₁ C₂ C₃) =
      PreBehaviour.image leftReloc.relocate (tests (.par (.par C₁ C₂) C₃) (3, [])) :=
  (image_tests_parLeft C₁ C₂ C₃ leftReloc_first leftReloc_second leftReloc_third).symm

end Instances

/-! ## The leaf signs, relocated -/

section Signs

variable {ρ : SiteRelocation}

/-- **A relocation moving the subtree below `v` onto the one below `v'` keeps the negative
leaves**, at every site. -/
theorem isNegativeLeaf_relocate : ∀ (C : Formula) {v v' : SequentVertex}, ρ.MovesBelow v v' →
    ∀ ℓ, isNegativeLeaf C v' (ρ.map ℓ) = isNegativeLeaf C v ℓ
  | .atom _, _, _, _, _ => rfl
  | .negAtom _, v, v', h, ℓ => by
      simp only [isNegativeLeaf, decide_eq_decide]
      rw [← h.root]
      exact ⟨fun e => ρ.injective e, fun e => e ▸ rfl⟩
  | .tensor a b, _, _, h, ℓ => by
      simp only [isNegativeLeaf]
      rw [isNegativeLeaf_relocate a (h.child .left), isNegativeLeaf_relocate b (h.child .right)]
  | .par a b, _, _, h, ℓ => by
      simp only [isNegativeLeaf]
      rw [isNegativeLeaf_relocate a (h.child .left), isNegativeLeaf_relocate b (h.child .right)]

/-- **The member signs of `P₂₃`**: those of `C₂` at `(1, [])` and of `C₃` at `(2, [])`, the
placement's signs (`placedSign`). -/
abbrev rootParSign (C₂ C₃ : Formula) : StableSite → Bool :=
  placedSign (rootPlacement [C₂, C₃] 1)

/-- **The signs of `P₂₃` are the relocated leaf signs of `C₂ ⅋ C₃` at `(3, [r])`**, at every
site. -/
theorem rootParSign_relocate (C₂ C₃ : Formula) (ℓ : StableSite) :
    rootParSign C₂ C₃ (rightReloc.map ℓ) = leafSign (.par C₂ C₃) (3, [.right]) ℓ := by
  show (leafSign C₂ (1, []) _ && (leafSign C₃ (2, []) _ && true)) = _
  simp only [leafSign, isNegativeLeaf, Bool.and_true, Bool.not_or]
  rw [isNegativeLeaf_relocate C₂ rightReloc_second, isNegativeLeaf_relocate C₃ rightReloc_third]
  rfl

end Signs

end TranscendentalSyntax.MLL.LocalisedStellar.RelocPar
