import TranscendentalSyntax.Interactions.Variants

/-!
# Joint alpha-equivalence of port-indexed tuples

The port set is fixed. No permutation of ports is implicit in this relation.
Values are renamed by a single pair of mutually undoing variable maps.
Optional entries allow the existing occurrence lookup to be used directly;
a total tuple embeds by wrapping every item in some. Missing entries are
preserved, not identified with any term. A template's finiteness and totality
are separate conditions, not requirements of alpha-equivalence.

Renaming witnesses are propositions, not additional interaction arrows.
The maps need only be inverse on the variables actually used.
-/

namespace TranscendentalSyntax

universe u v w

namespace Term

variable {Symbol : Type u}

/-- Extract the variable name of a substitution value; the fallback is
irrelevant on terms on which the substitution can be undone. -/
private def variableName : Term Symbol → Nat
  | .var x => x
  | _ => 0

private theorem rename_of_subst_cancel (θ τ : Nat → Term Symbol) :
    ∀ t : Term Symbol, (t.subst θ).subst τ = t →
      t.rename (fun x => variableName (θ x)) = t.subst θ
  | .var x, h => by
      change (θ x).subst τ = .var x at h
      cases hx : θ x with
      | var y => simp [rename, hx, variableName]
      | symbol a => rw [hx] at h; cases h
      | pair a b => rw [hx] at h; cases h
  | .symbol _, _ => rfl
  | .pair a b, h => by
      simp only [subst_pair, pair.injEq] at h
      change Term.pair (a.rename _) (b.rename _) =
        Term.pair (a.subst θ) (b.subst θ)
      rw [rename_of_subst_cancel θ τ a h.1, rename_of_subst_cancel θ τ b h.2]

end Term

namespace Item

variable {Symbol : Type u}

private theorem rename_of_subst_cancel (θ τ : Nat → Term Symbol)
    (x : Item Symbol) (h : (x.subst θ).subst τ = x) :
    x.rename (fun v => Term.variableName (θ v)) = x.subst θ := by
  cases x with
  | term t =>
      exact congrArg Item.term (Term.rename_of_subst_cancel θ τ t
        (by simpa only [subst, term.injEq] using h))
  | literal a =>
      have ha : (a.arg.subst θ).subst τ = a.arg := by
        have hh := congrArg (fun z : Item Symbol => z.literal?.map Literal.arg) h
        exact Option.some.inj hh
      have hr := Term.rename_of_subst_cancel θ τ a.arg ha
      cases a with
      | mk sign symbol arg =>
          exact congrArg (fun t => Item.literal ⟨sign, symbol, t⟩) hr

end Item


namespace Term

variable {Symbol : Type u}

/-- The variable occurrences of a term, with repetitions. -/
def alphaVars : Term Symbol → List Nat
  | .var x => [x]
  | .symbol _ => []
  | .pair a b => a.alphaVars ++ b.alphaVars

theorem alphaVars_rename (r : Nat → Nat) (t : Term Symbol) :
    (t.rename r).alphaVars = t.alphaVars.map r := by
  induction t with
  | var x => rfl
  | symbol a => rfl
  | pair a b ha hb =>
      change (a.rename r).alphaVars ++ (b.rename r).alphaVars =
        (a.alphaVars ++ b.alphaVars).map r
      rw [ha, hb, List.map_append]

/-- Cancellation of renamings implies cancellation on every used variable. -/
theorem rename_cancel_on_alphaVars (r s : Nat → Nat) (t : Term Symbol)
    (h : (t.rename r).rename s = t) :
    ∀ x ∈ t.alphaVars, s (r x) = x := by
  induction t with
  | var y =>
      intro x hx
      have hxy : x = y := by simpa [alphaVars] using hx
      subst x
      exact Term.var.inj h
  | symbol a =>
      intro x hx
      simp [alphaVars] at hx
  | pair a b ha hb =>
      change Term.pair ((a.rename r).rename s) ((b.rename r).rename s) =
        Term.pair a b at h
      have hh := Term.pair.inj h
      intro x hx
      rcases List.mem_append.mp hx with hxa | hxb
      · exact ha hh.1 x hxa
      · exact hb hh.2 x hxb

end Term

namespace Item

variable {Symbol : Type u}

def alphaVars : Item Symbol → List Nat
  | .term t => t.alphaVars
  | .literal a => a.arg.alphaVars

theorem rename_id_alpha (x : Item Symbol) : x.rename id = x := by
  exact subst_var x

theorem rename_comp_alpha (r s : Nat → Nat) (x : Item Symbol) :
    (x.rename r).rename s = x.rename (fun v => s (r v)) := by
  simp only [rename, subst_comp, Term.subst_var]

theorem alphaVars_rename (r : Nat → Nat) (x : Item Symbol) :
    (x.rename r).alphaVars = x.alphaVars.map r := by
  cases x with
  | term t => exact Term.alphaVars_rename r t
  | literal a => exact Term.alphaVars_rename r a.arg

theorem rename_cancel_on_alphaVars (r s : Nat → Nat) (i : Item Symbol)
    (h : (i.rename r).rename s = i) :
    ∀ x ∈ i.alphaVars, s (r x) = x := by
  cases i with
  | term t =>
      exact Term.rename_cancel_on_alphaVars r s t (Item.term.inj h)
  | literal a =>
      have hh := congrArg (fun z : Item Symbol => z.literal?.map Literal.arg) h
      exact Term.rename_cancel_on_alphaVars r s a.arg (Option.some.inj hh)

end Item

/-- A port-indexed tuple. Port identity and variable identity are distinct. -/
abbrev PortTuple (Port : Type u) (Symbol : Type v) :=
  Port → Option (Item Symbol)

namespace PortTuple

variable {Port : Type u} {Symbol : Type v}

/-- Rename all present items using one variable map. -/
def rename (r : Nat → Nat) (t : PortTuple Port Symbol) : PortTuple Port Symbol :=
  fun p => (t p).map (Item.rename r)

theorem rename_id (t : PortTuple Port Symbol) : rename id t = t := by
  funext p
  cases h : t p with
  | none => simp [rename, h]
  | some x => simp [rename, h, Item.rename_id_alpha]

theorem rename_comp (r s : Nat → Nat) (t : PortTuple Port Symbol) :
    rename s (rename r t) = rename (fun x => s (r x)) t := by
  funext p
  cases h : t p with
  | none => simp [rename, h]
  | some x => simp [rename, h, Item.rename_comp_alpha]

/-- Joint alpha-equivalence at fixed ports, with no implicit reordering. -/
def Alpha (t t' : PortTuple Port Symbol) : Prop :=
  ∃ r s : Nat → Nat, rename r t = t' ∧ rename s t' = t

theorem Alpha.refl (t : PortTuple Port Symbol) : Alpha t t :=
  ⟨id, id, rename_id t, rename_id t⟩

theorem Alpha.symm {t t' : PortTuple Port Symbol} (h : Alpha t t') : Alpha t' t := by
  obtain ⟨r, s, hr, hs⟩ := h
  exact ⟨s, r, hs, hr⟩

theorem Alpha.trans {t t' t'' : PortTuple Port Symbol}
    (h : Alpha t t') (h' : Alpha t' t'') : Alpha t t'' := by
  obtain ⟨r, s, hr, hs⟩ := h
  obtain ⟨r', s', hr', hs'⟩ := h'
  refine ⟨fun x => r' (r x), fun x => s (s' x), ?_, ?_⟩
  · rw [← rename_comp, hr, hr']
  · rw [← rename_comp, hs', hs]

/-- Alpha classes on a fixed port set. -/
def alphaSetoid (Port : Type u) (Symbol : Type v) : Setoid (PortTuple Port Symbol) where
  r := Alpha
  iseqv := ⟨Alpha.refl, Alpha.symm, Alpha.trans⟩

/-- Reindexing preserves alpha-equivalence; it is not part of that relation. -/
theorem Alpha.reindex {Port' : Type w} {t t' : PortTuple Port Symbol}
    (h : Alpha t t') (f : Port' → Port) : Alpha (t ∘ f) (t' ∘ f) := by
  obtain ⟨r, s, hr, hs⟩ := h
  refine ⟨r, s, ?_, ?_⟩
  · exact congrArg (fun x : PortTuple Port Symbol => x ∘ f) hr
  · exact congrArg (fun x : PortTuple Port Symbol => x ∘ f) hs

/-- Occurring variable names of the entire tuple. -/
def Uses (t : PortTuple Port Symbol) (x : Nat) : Prop :=
  ∃ p i, t p = some i ∧ x ∈ i.alphaVars

theorem uses_rename_iff (r : Nat → Nat) (t : PortTuple Port Symbol) (y : Nat) :
    Uses (rename r t) y ↔ ∃ x, Uses t x ∧ r x = y := by
  constructor
  · rintro ⟨p, i, hi, hy⟩
    cases h : t p with
    | none => simp [rename, h] at hi
    | some j =>
        have he : j.rename r = i := by simpa [rename, h] using hi
        rw [← he, Item.alphaVars_rename] at hy
        obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
        exact ⟨x, ⟨p, j, h, hx⟩, hxy⟩
  · rintro ⟨x, ⟨p, i, hi, hx⟩, rfl⟩
    refine ⟨p, i.rename r, by simp [rename, hi], ?_⟩
    rw [Item.alphaVars_rename]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem cancel_on_uses {r s : Nat → Nat} {t : PortTuple Port Symbol}
    (h : rename s (rename r t) = t) {x : Nat} (hx : Uses t x) :
    s (r x) = x := by
  obtain ⟨p, i, hi, hxi⟩ := hx
  have hp := congrFun h p
  have he : (i.rename r).rename s = i := by
    simpa [rename, hi] using hp
  exact Item.rename_cancel_on_alphaVars r s i he x hxi

/-- A pair of joint renamings is a bijection on the occurring variables.
This holds for arbitrary tuples; finiteness is not needed. -/
theorem Alpha.support_bijection {t t' : PortTuple Port Symbol}
    (h : Alpha t t') :
    ∃ r s : Nat → Nat, rename r t = t' ∧ rename s t' = t ∧
      (∀ x, Uses t x → Uses t' (r x) ∧ s (r x) = x) ∧
      (∀ y, Uses t' y → Uses t (s y) ∧ r (s y) = y) := by
  obtain ⟨r, s, hr, hs⟩ := h
  refine ⟨r, s, hr, hs, ?_, ?_⟩
  · intro x hx
    constructor
    · rw [← hr]
      exact (uses_rename_iff r t (r x)).mpr ⟨x, hx, rfl⟩
    · exact cancel_on_uses (by rw [hr, hs]) hx
  · intro y hy
    constructor
    · rw [← hs]
      exact (uses_rename_iff s t' (s y)).mpr ⟨y, hy, rfl⟩
    · exact cancel_on_uses (by rw [hs, hr]) hy

/-- Mutual substitution instances at fixed ports give joint renamings.
There is one pair of variable maps for the whole tuple. -/
theorem rename_of_mutual_subst {t t' : PortTuple Port Symbol}
    {θ τ : Nat → Term Symbol}
    (h : ∀ p, t' p = (t p).map (Item.subst θ) ∧
      t p = (t' p).map (Item.subst τ)) :
    ∃ r s : Nat → Nat, ∀ p, t' p = (t p).map (Item.rename r) ∧
      t p = (t' p).map (Item.rename s) := by
  refine ⟨fun v => Term.variableName (θ v), fun v => Term.variableName (τ v), ?_⟩
  intro o
  obtain ⟨hf, hb⟩ := h o
  cases hx : t o with
  | none =>
      simp only [hx, Option.map_none] at hf
      simp [hf]
  | some x =>
      simp only [hx, Option.map_some] at hf hb
      rw [hf] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      have hc : (x.subst θ).subst τ = x := hb.symm
      have hd : ((x.subst θ).subst τ).subst θ = x.subst θ := by rw [hc]
      rw [hf]
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨(Item.rename_of_subst_cancel θ τ x hc).symm,
        hc.symm.trans (Item.rename_of_subst_cancel τ θ (x.subst θ) hd).symm⟩


end PortTuple

end TranscendentalSyntax
