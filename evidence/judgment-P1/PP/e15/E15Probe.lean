import Lean
import Probe.R00BridgeTransport
import Probe.R00BridgeBasics

/-!
# E15 probe: K3's `FamHom` as `TermCategory.Hom` over `ctxOfList`

Elaborated against the research build `research/c3-r00-products` at 408998d, where TermCategory is
`ProbeFamM` and K3's list view is `FamHom` (R00TypedTerms). Nothing here is part of any PR.

1. `FamHom δs γs := ProbeFamM.Hom (ctxOfList δs) (ctxOfList γs)`, with K3's accessors `φ`, `t`,
   `typed` kept as abbreviations of `att`, `term`, `typed`.
2. `fst`, `snd` and `pair` over `δs ++ δs'`, with the same index arithmetic as K3's, and their laws.
3. Against `Ctx.append`: TermCategory's `fst` (and a `snd`, a pairing over `Ctx.append`, which
   TermCategory does not have) after the bridge's `bt_appendIso`.
4. Whether statements keep their elaborated form: the same statement text, elaborated over the
   research `FamHom` and over this one, compared by `Expr.hash` after renaming.

In this build `InM` and `ProbeFamM.M` are not yet one definition (the term-level consolidation of
the addendum §3 comes with G2), so the typing goes through `mIffInM`; after the consolidation it is
the identity.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.E15

open SourceStellar

/-! ## 1. The abbreviation and K3's accessors -/

/-- **K3's hom, as TermCategory's** over the families of the lists. -/
abbrev FamHom (δs γs : List Nat) : Type := ProbeFamM.Hom (ctxOfList δs) (ctxOfList γs)

namespace FamHom

variable {δs γs γs' εs ζs : List Nat}

/-- The input of each output: `att`, read over the list. -/
abbrev φ (f : FamHom δs γs) : Fin γs.length → Fin δs.length := ProbeFamM.Hom.att f

/-- The term of each output: `term`. -/
abbrev t (f : FamHom δs γs) : Fin γs.length → Term signature := ProbeFamM.Hom.term f

/-- The typing, as K3 states it. -/
theorem typed (f : FamHom δs γs) (k : Fin γs.length) : InM δs[f.φ k] γs[k] (f.t k) :=
  (mIffInM _ _ _).1 (ProbeFamM.Hom.typed f k)

theorem ext {f g : FamHom δs γs} (hφ : f.φ = g.φ) (ht : f.t = g.t) : f = g :=
  ProbeFamM.Hom.ext hφ ht

def id (δs : List Nat) : FamHom δs δs := ProbeFamM.Hom.id _

def comp (g : FamHom γs εs) (f : FamHom δs γs) : FamHom δs εs := ProbeFamM.Hom.comp g f

theorem id_comp (f : FamHom δs γs) : comp (id γs) f = f := ProbeFamM.Hom.id_comp f

theorem comp_id (f : FamHom δs γs) : comp f (id δs) = f := ProbeFamM.Hom.comp_id f

theorem comp_assoc (h : FamHom εs ζs) (g : FamHom γs εs) (f : FamHom δs γs) :
    comp h (comp g f) = comp (comp h g) f :=
  (ProbeFamM.Hom.comp_assoc h g f).symm

/-- K3's composite, by `rfl`: `substX` is `inst` with its arguments exchanged. -/
theorem comp_φ_t (g : FamHom γs εs) (f : FamHom δs γs) (l : Fin εs.length) :
    (comp g f).φ l = f.φ (g.φ l) ∧ (comp g f).t l = substX (g.t l) (f.t (g.φ l)) :=
  ⟨rfl, rfl⟩

/-! ## 2. `fst`, `snd` and `pair` over `δs ++ δs'` -/

/-- **The first projection** `δs ++ δs' → δs`, as K3 defines it. -/
def fst (δs δs' : List Nat) : FamHom (δs ++ δs') δs where
  att k := ⟨k.val, by simp [ctxOfList]; omega⟩
  term _ := X
  typed k := ProbeFamM.M_X_iff.mpr (List.getElem_append_left k.isLt)

/-- **The second projection** `δs ++ δs' → δs'`. -/
def snd (δs δs' : List Nat) : FamHom (δs ++ δs') δs' where
  att k := ⟨δs.length + k.val, by
    show δs.length + k.val < (δs ++ δs').length
    rw [List.length_append]; exact Nat.add_lt_add_left k.isLt _⟩
  term _ := X
  typed k := ProbeFamM.M_X_iff.mpr (by
    show (δs ++ δs')[δs.length + k.val]'(by
      rw [List.length_append]; exact Nat.add_lt_add_left k.isLt _) = δs'[k.val]'k.isLt
    rw [List.getElem_append_right (by omega)]
    simp; rfl)

/-- **The pairing** `⟨f, g⟩ : δs → γs ++ γs'`. -/
def pair (f : FamHom δs γs) (g : FamHom δs γs') : FamHom δs (γs ++ γs') where
  att k := if h : k.val < γs.length then f.φ ⟨k.val, h⟩
    else g.φ ⟨k.val - γs.length, by have := k.isLt; simp [ctxOfList] at this; omega⟩
  term k := if h : k.val < γs.length then f.t ⟨k.val, h⟩
    else g.t ⟨k.val - γs.length, by have := k.isLt; simp [ctxOfList] at this; omega⟩
  typed k := by
    by_cases h : k.val < γs.length
    · simp only [h, ↓reduceDIte]
      have e : (γs ++ γs')[k.val]'k.isLt = γs[k.val] := List.getElem_append_left h
      show ProbeFamM.M _ ((γs ++ γs')[k.val]'k.isLt) _
      rw [e]
      exact ProbeFamM.Hom.typed f ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte]
      have e : (γs ++ γs')[k.val]'k.isLt =
          γs'[k.val - γs.length]'(by have := k.isLt; simp [ctxOfList] at this; omega) :=
        List.getElem_append_right (by omega)
      show ProbeFamM.M _ ((γs ++ γs')[k.val]'k.isLt) _
      rw [e]
      exact ProbeFamM.Hom.typed g _

theorem fst_pair (f : FamHom δs γs) (g : FamHom δs γs') : comp (fst γs γs') (pair f g) = f := by
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · show (if h : k.val < γs.length then f.φ ⟨k.val, h⟩ else _) = f.φ k
    simp [k.isLt]
  · show ProbeFamM.inst (if h : k.val < γs.length then f.t ⟨k.val, h⟩ else _) X = f.t k
    simp [k.isLt]

theorem snd_pair (f : FamHom δs γs) (g : FamHom δs γs') : comp (snd γs γs') (pair f g) = g := by
  have hn : ∀ k : Fin γs'.length, ¬ (γs.length + k.val < γs.length) := fun k => by omega
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · show (if h : γs.length + k.val < γs.length then _ else
      g.φ ⟨γs.length + k.val - γs.length, _⟩) = g.φ k
    simp only [hn k, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)
  · show ProbeFamM.inst (if h : γs.length + k.val < γs.length then _ else
      g.t ⟨γs.length + k.val - γs.length, _⟩) X = g.t k
    simp only [hn k, ↓reduceDIte, ProbeFamM.inst_X]
    congr 1
    exact Fin.ext (by simp)

theorem pair_fst_snd (h : FamHom δs (γs ++ γs')) :
    pair (comp (fst γs γs') h) (comp (snd γs γs') h) = h := by
  refine ext (funext fun k => ?_) (funext fun k => ?_)
  · by_cases hk : k.val < γs.length
    · show (if h' : k.val < γs.length then h.φ ⟨k.val, _⟩ else _) = h.φ k
      simp [hk]
    · show (if h' : k.val < γs.length then _ else h.φ ⟨γs.length + (k.val - γs.length), _⟩) =
        h.φ k
      simp only [hk, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp; omega)
  · by_cases hk : k.val < γs.length
    · show (if h' : k.val < γs.length then ProbeFamM.inst (h.t ⟨k.val, _⟩) X else _) = h.t k
      simp [hk]
    · show (if h' : k.val < γs.length then _ else
        ProbeFamM.inst (h.t ⟨γs.length + (k.val - γs.length), _⟩) X) = h.t k
      simp only [hk, ↓reduceDIte, ProbeFamM.inst_X]
      congr 1
      exact Fin.ext (by simp; omega)

end FamHom

/-! ## 3. Against `Ctx.append` -/

/-- `ctxOfList (δs ++ δs')` and `(ctxOfList δs).append (ctxOfList δs')` are equal only
propositionally: `rfl` fails (the lengths agree by `List.length_append`, a theorem, and the sorts by
`Fin.addCases`), and the equality holds by `bb_ctx_ext`. -/
theorem ctxOfList_append (δs δs' : List Nat) :
    ctxOfList (δs ++ δs') = (ctxOfList δs).append (ctxOfList δs') := by
  fail_if_success rfl
  refine bb_ctx_ext (by simp [ctxOfList]) fun j => ?_
  show (δs ++ δs')[j.val]'j.isLt = Fin.addCases (fun i => δs[i]) (fun i => δs'[i]) (Fin.cast _ j)
  by_cases h : j.val < δs.length
  · have : Fin.cast (by simp [ctxOfList]) j = Fin.castAdd δs'.length ⟨j.val, h⟩ := Fin.ext rfl
    rw [this, Fin.addCases_left]
    exact List.getElem_append_left h
  · have hj : j.val - δs.length < δs'.length := by have := j.isLt; simp [ctxOfList] at this; omega
    have : Fin.cast (by simp [ctxOfList]) j = Fin.natAdd δs.length ⟨j.val - δs.length, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [this, Fin.addCases_right]
    exact List.getElem_append_right (by omega)

/-- **A second projection over `Ctx.append`** (TermCategory has `fst` only). -/
def sndC (Γ B : ProbeFamM.Ctx) : ProbeFamM.Hom (Γ.append B) B where
  att j := Fin.natAdd Γ.len j
  term _ := X
  typed j := by rw [ProbeFamM.Ctx.append_sort_natAdd]; exact ProbeFamM.M_X _

/-- **A pairing into `Ctx.append`.** -/
def pairC {Δ Γ B : ProbeFamM.Ctx} (f : ProbeFamM.Hom Δ Γ) (g : ProbeFamM.Hom Δ B) :
    ProbeFamM.Hom Δ (Γ.append B) where
  att := Fin.addCases f.att g.att
  term := Fin.addCases f.term g.term
  typed k := by
    induction k using Fin.addCases with
    | left i =>
        simp only [Fin.addCases_left, ProbeFamM.Ctx.append_sort_castAdd]
        exact f.typed i
    | right j =>
        simp only [Fin.addCases_right, ProbeFamM.Ctx.append_sort_natAdd]
        exact g.typed j

/-- **TermCategory's `fst`, after the bridge's reindexing, is K3's `fst`**, by `rfl` on both fields. -/
theorem fst_appendIso (γs βs : List Nat) :
    (ProbeFamM.fst (ctxOfList γs) (ctxOfList βs)).comp (bt_appendIso γs βs) = FamHom.fst γs βs :=
  ProbeFamM.Hom.ext rfl rfl

/-- **The same for `snd`.** -/
theorem snd_appendIso (γs βs : List Nat) :
    (sndC (ctxOfList γs) (ctxOfList βs)).comp (bt_appendIso γs βs) = FamHom.snd γs βs :=
  ProbeFamM.Hom.ext rfl rfl

/-- K3's pairing, field by field. -/
theorem FamHom.pair_att_of_lt {δs γs γs' : List Nat} (f : FamHom δs γs) (g : FamHom δs γs')
    (k : Fin (γs ++ γs').length) (h : k.val < γs.length) :
    ProbeFamM.Hom.att (FamHom.pair f g) k = ProbeFamM.Hom.att f ⟨k.val, h⟩ := dif_pos h

theorem FamHom.pair_att_of_ge {δs γs γs' : List Nat} (f : FamHom δs γs) (g : FamHom δs γs')
    (k : Fin (γs ++ γs').length) (h : ¬ k.val < γs.length) :
    ProbeFamM.Hom.att (FamHom.pair f g) k =
      ProbeFamM.Hom.att g ⟨k.val - γs.length, by
        have := k.isLt; simp only [List.length_append] at this; show k.val - γs.length < γs'.length; omega⟩ :=
    dif_neg h

theorem FamHom.pair_term_of_lt {δs γs γs' : List Nat} (f : FamHom δs γs) (g : FamHom δs γs')
    (k : Fin (γs ++ γs').length) (h : k.val < γs.length) :
    ProbeFamM.Hom.term (FamHom.pair f g) k = ProbeFamM.Hom.term f ⟨k.val, h⟩ := dif_pos h

theorem FamHom.pair_term_of_ge {δs γs γs' : List Nat} (f : FamHom δs γs) (g : FamHom δs γs')
    (k : Fin (γs ++ γs').length) (h : ¬ k.val < γs.length) :
    ProbeFamM.Hom.term (FamHom.pair f g) k =
      ProbeFamM.Hom.term g ⟨k.val - γs.length, by
        have := k.isLt; simp only [List.length_append] at this; show k.val - γs.length < γs'.length; omega⟩ :=
    dif_neg h

/-- **K3's pairing, followed by the reindexing, is the pairing into `Ctx.append`.** The one place
where the length cast is felt: the index `Fin.cast _ (Fin.castAdd _ i)` or `Fin.cast _ (Fin.natAdd _ j)`
must be recognised as `i` or `γs.length + j`. -/
theorem appendIso_pair {δs γs γs' : List Nat} (f : FamHom δs γs) (g : FamHom δs γs') :
    (bt_appendIso γs γs').comp (FamHom.pair f g) = pairC f g := by
  refine ProbeFamM.Hom.ext (funext fun k => ?_) (funext fun k => ?_)
  · induction k using Fin.addCases with
    | left i =>
        have hi : (Fin.cast (List.length_append (as := γs) (bs := γs')).symm
            (Fin.castAdd γs'.length i)).val < γs.length := i.isLt
        exact (FamHom.pair_att_of_lt f g _ hi).trans (Fin.addCases_left (motive := fun _ => _) i).symm
    | right j =>
        have hj : ¬ (Fin.cast (List.length_append (as := γs) (bs := γs')).symm
            (Fin.natAdd γs.length j)).val < γs.length :=
          Nat.not_lt.mpr (Nat.le_add_right _ _)
        refine (FamHom.pair_att_of_ge f g _ hj).trans ?_
        refine Eq.trans ?_ (Fin.addCases_right (motive := fun _ => _) j).symm
        congr 1
        exact Fin.ext (Nat.add_sub_cancel_left ..)
  · induction k using Fin.addCases with
    | left i =>
        have hi : (Fin.cast (List.length_append (as := γs) (bs := γs')).symm
            (Fin.castAdd γs'.length i)).val < γs.length := i.isLt
        refine (congrArg (ProbeFamM.inst · X) (FamHom.pair_term_of_lt f g _ hi)).trans ?_
        exact (Fin.addCases_left (motive := fun _ => _) i).symm
    | right j =>
        have hj : ¬ (Fin.cast (List.length_append (as := γs) (bs := γs')).symm
            (Fin.natAdd γs.length j)).val < γs.length :=
          Nat.not_lt.mpr (Nat.le_add_right _ _)
        refine (congrArg (ProbeFamM.inst · X) (FamHom.pair_term_of_ge f g _ hj)).trans ?_
        refine Eq.trans ?_ (Fin.addCases_right (motive := fun _ => _) j).symm
        show ProbeFamM.Hom.term g _ = ProbeFamM.Hom.term g j
        congr 1
        exact Fin.ext (Nat.add_sub_cancel_left ..)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.E15

/-! ## 4. Do statements keep their elaborated form?

The same statement text, elaborated over the research `FamHom` (`ProbeR00.FamHom`) and over the
abbreviation (`ProbeR00.E15.FamHom`), compared by `Expr.hash` after renaming the first's constants
into the second's namespace: as elaborated, and up to proof irrelevance (proofs erased, as the gate's
`GateHashes.lean` does). The same for the research declarations of the hom API. -/

open Lean Meta in
def renameToE15 (e : Expr) : Expr :=
  let old := `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.FamHom
  let new := `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.E15.FamHom
  e.replace fun e => match e with
    | .const c us => if old.isPrefixOf c then some (.const (c.replacePrefix old new) us) else none
    | _ => none

open Lean Meta in
def eraseProofsE (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if e.isSort then return .continue
    try
      if ← isProof e then return .done (mkConst `proof) else return .continue
    catch _ => return .continue)

open Lean Meta in
def compareTypes (ea eb : Expr) : MetaM String := do
  let raw := hash (renameToE15 ea) == hash eb
  let up := hash (renameToE15 (← eraseProofsE ea)) == hash (← eraseProofsE eb)
  return s!"as elaborated: {raw}; up to proof irrelevance: {up}"

open Lean Elab Command Term Meta in
elab "#compare_statement " a:term " with " b:term : command => do
  liftTermElabM do
    let ea ← instantiateMVars (← elabType a)
    let eb ← instantiateMVars (← elabType b)
    logInfo m!"{← compareTypes ea eb}\n statement: {eb}"

open TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00 TranscendentalSyntax.SourceStellar in
#compare_statement
  (∀ (δs γs εs : List Nat) (g : FamHom γs εs) (f : FamHom δs γs) (l : Fin εs.length),
    (FamHom.comp g f).φ l = f.φ (g.φ l) ∧ (FamHom.comp g f).t l = substX (g.t l) (f.t (g.φ l)))
  with
  (∀ (δs γs εs : List Nat) (g : E15.FamHom γs εs) (f : E15.FamHom δs γs) (l : Fin εs.length),
    (E15.FamHom.comp g f).φ l = f.φ (g.φ l) ∧ (E15.FamHom.comp g f).t l = substX (g.t l) (f.t (g.φ l)))

open TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00 TranscendentalSyntax.SourceStellar in
#compare_statement
  (∀ (δs γs : List Nat) (f : FamHom δs γs) (k : Fin γs.length), InM δs[f.φ k] γs[k] (f.t k))
  with
  (∀ (δs γs : List Nat) (f : E15.FamHom δs γs) (k : Fin γs.length), InM δs[f.φ k] γs[k] (f.t k))

open TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00 TranscendentalSyntax.SourceStellar in
#compare_statement
  (∀ (δs γs : List Nat) (f g : FamHom δs γs), f.φ = g.φ → f.t = g.t → f = g)
  with
  (∀ (δs γs : List Nat) (f g : E15.FamHom δs γs), f.φ = g.φ → f.t = g.t → f = g)

/- The research declarations of the hom API, against this file's. -/
open Lean Elab Command Term Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let r := `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.FamHom
  let n := `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.E15.FamHom
  for s in [`id, `comp, `fst, `snd, `pair, `id_comp, `comp_id, `comp_assoc, `fst_pair, `snd_pair,
      `pair_fst_snd, `ext, `typed] do
    match env.find? (r ++ s), env.find? (n ++ s) with
    | some a, some b =>
      let res ← liftTermElabM (compareTypes a.type b.type)
      logInfo m!"{s}: {res}"
    | _, _ => logInfo m!"{s}: missing"
