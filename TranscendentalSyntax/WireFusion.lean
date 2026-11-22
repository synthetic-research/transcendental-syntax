import TranscendentalSyntax.ExecutionSplitting
import TranscendentalSyntax.LinearAssociativity

/-!
# Fusing a wire into its partner

A **wire** is a star `[x, y]` of two rays whose only variable is `X`, which occurs in `x`. If `x`
has a partner `z` in another star, and the constellation has at most one partner per ray, then
`z` is `x`'s only partner and `x` is `z`'s, and when the link's equation is `X = t` it can be
solved for `X`. **Fusing** the wire into its partner (`RawConstellation.WireFusion`) removes the
wire and puts `y′ = y[X := t]` in place of `z` (`RawConstellation.fuseWireAt` builds the result).
The correct saturated classes then correspond one to one, provided every ray dual to `y` is dual
to `y′`: the **identification**.

- **The setting** (`RawConstellation.WireFusion`): the wire at `iw`, with `x` at `px` and `y` at
  `py`; its partner at `ik`, with `z` at `pz`; a plain `t` with the colour-erased `z` the
  colour-erased `x` with `t` for `X`, so the unifier `X ↦ t` is explicit and no MGU is assumed;
  at most one partner per ray; and the identification. Nothing is asked of the other stars,
  which may include other wires. Two rays of `R'` are dual exactly when their rays back in `R`
  are (`dual_unfuse_iff`), so `R'` has at most one partner per ray (`atMostOnePartner_fused`),
  and the conditions for the next wire are conditions on `R'`, computed by `ref_eq`,
  `ref_unfuse` and `RawConstellation.rayRef_fuseWireAt`.
- **Inserting the wires** (`insertWires`), from `R'` to `R`: at every copy of the fused star, a
  copy of the wire, whose `py` takes the copy's edge at `pz` and whose `px` is joined to the
  copy's `pz`. The old vertices and edges keep their numbers (`Fin.castAdd`), and each copy
  adds a wire and an edge (`Fin.natAdd`). The inserted diagram is connected with simple links;
  it is ray-injective (`insert_rayInjective_iff`) and saturated (`insert_saturated_iff`, by
  #185's criterion) exactly when the diagram is, a port being linkable exactly when its ray back
  in `R` is (`rayLinkableAt_unfuse_iff`).
- **Equations, a separate obligation** (`insertWires_satisfied`, `satisfied_of_insertWires`,
  `insert_correct_iff`). A solution of a diagram over `R'` solves the inserted diagram once each
  variable of each inserted wire takes the value of `t` at its copy (`insertSubst`): that
  solves the wire's link, and `y` at the wire takes the value of `y′` at the copy. Conversely, a
  solution of the inserted diagram, with the wires' variables read at their copies
  (`restrictSubst`), solves the diagram: the wire's link gives `X` the value of `t` at the copy,
  `X` being the only variable of `x` and occurring in it
  (`ScopedTerm.var_eq_of_subst_fromTerm_instance`), so `y`, whose only variable is `X` too, takes
  at the wire the value of `y′` at the copy. That the other edges' equations agree, both ways,
  is this computation, not a property of the graphs.
- **Contracting the wires** (`contractWires`), from `R` to `R'`, for a ray-injective saturated
  diagram. Each copy of the wire is joined at `px` to exactly one copy of the partner, at `pz`,
  and each copy of the partner at `pz` to exactly one copy of the wire (`xEdge`, `zEdge`,
  `partnerOf`, `wireOf`): those ports are linkable, so used by an edge, which is unique, and its
  other end is at the ray's only partner. Contracting those edges merges each copy of the wire
  into its copy of the partner, which takes the wire's other edge at `y′`. Inserting the wires
  back gives the diagram, up to isomorphism (`insertContractIsomorphism`).
- **Isomorphisms.** Isomorphic diagrams over `R'` have isomorphic inserted diagrams
  (`insertIsomorphism`), and an isomorphism of inserted diagrams restricts to one of the
  diagrams (`isoRestrict`): labels send old vertices and edges to old ones, and the wire of a
  copy to the wire of its image (`iso_wire`).
- **Classes** (`RawConstellation.WireFusion.classBijection`). A class over `R` goes to the class
  of the contraction of any representative (`contractClass_class`), and back by inserting the
  wires (`insertClass_class`). The map is defined on classes, whatever the representative and
  the matching chosen, and with no solution chosen; two classes over `R` with one contraction
  are one class (`contractClass_injective`). So `R` has one class, finitely many or none exactly
  when `R'` has (`singleClass_iff`, `finiteClasses_iff`, `noClass_iff`).

The identification cannot be dropped: `WireFusionExamples.mismatch_changes_classes`, in
`Calibration`, fuses a cut star whose other partner does not unify with `y′`, and the classes
go from none to two.

Scope: the ray-injective reconstruction of ES2022's execution, counting classes, for any
signature and selection, with no MGU hypothesis. The thesis calls the diagram step contraction
(§49.33) and ES2022 Def 2.22 calls it fusion; here a wire is fused into its partner in the
constellation itself, for every diagram at once, which no source states. New implementation
mathematics; it arose in #58's C3 (V0) experiment, whose identity vehicles are made of wires.
Not here: the execution's entries, and any MLL semantics.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Rays by reference, copies of a star, and sums of indices -/

section Helpers

/-- **The ray of `R` at a reference that has one**, as an indexed ray. -/
noncomputable def RawConstellation.rayOfRef (R : RawConstellation σ) {j q : Nat} {v : Term σ}
    (h : R.rayRef j q = some v) : IndexedRay R j :=
  Classical.choose (RawConstellation.exists_ray_of_rayRef h)

theorem RawConstellation.rayOfRef_index (R : RawConstellation σ) {j q : Nat} {v : Term σ}
    (h : R.rayRef j q = some v) : (R.rayOfRef h).index.val = q :=
  (Classical.choose_spec (RawConstellation.exists_ray_of_rayRef h)).1

theorem RawConstellation.rayOfRef_value (R : RawConstellation σ) {j q : Nat} {v : Term σ}
    (h : R.rayRef j q = some v) : (R.rayOfRef h).value = v :=
  (Classical.choose_spec (RawConstellation.exists_ray_of_rayRef h)).2

/-- An index of `Fin (n + m)` is one of the first `n` or one of the last `m`. -/
theorem Fin.castAdd_or_natAdd {n m : Nat} (v : Fin (n + m)) :
    (∃ a, v = Fin.castAdd m a) ∨ (∃ i, v = Fin.natAdd n i) := by
  refine Fin.addCases (fun a => ?_) (fun i => ?_) v
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨i, rfl⟩

theorem Fin.castAdd_ne_natAdd {n m : Nat} (a : Fin n) (i : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd n i := fun e => by
  have := congrArg Fin.val e
  rw [Fin.val_castAdd, Fin.val_natAdd] at this
  have := a.isLt
  omega

theorem Fin.castAdd_injective' {n m : Nat} {a b : Fin n}
    (e : Fin.castAdd m a = Fin.castAdd m b) : a = b :=
  Fin.ext (by have := congrArg Fin.val e; rwa [Fin.val_castAdd, Fin.val_castAdd] at this)

theorem Fin.natAdd_injective' {n m : Nat} {i j : Fin m}
    (e : Fin.natAdd n i = Fin.natAdd n j) : i = j :=
  Fin.ext (by have := congrArg Fin.val e; rw [Fin.val_natAdd, Fin.val_natAdd] at this; omega)

/-! ### The elements of `Fin n` with a property, numbered -/

section FinFilter

variable {n : Nat} (P : Fin n → Prop) [DecidablePred P]

/-- The elements of `Fin n` with `P`, in order. -/
def Fin.filterList : List (Fin n) := (List.finRange n).filter fun v => decide (P v)

theorem Fin.mem_filterList {v : Fin n} : v ∈ Fin.filterList P ↔ P v := by
  simp [Fin.filterList, List.mem_filter, List.mem_finRange]

theorem Fin.filterList_nodup : (Fin.filterList P).Nodup :=
  (List.nodup_finRange n).sublist List.filter_sublist

/-- Their number. -/
abbrev Fin.filterCount : Nat := (Fin.filterList P).length

/-- Their numbering. -/
def Fin.filterNumbering : IndexBijection (Fin (Fin.filterCount P)) {v // v ∈ Fin.filterList P} :=
  IndexBijection.ofNodup _ (Fin.filterList_nodup P)

/-- The element numbered `i`. -/
def Fin.filterElem (i : Fin (Fin.filterCount P)) : Fin n := ((Fin.filterNumbering P).forward i).val

theorem Fin.filterElem_prop (i : Fin (Fin.filterCount P)) : P (Fin.filterElem P i) :=
  (Fin.mem_filterList P).mp ((Fin.filterNumbering P).forward i).property

/-- The number of an element with `P`. -/
def Fin.filterIndex {v : Fin n} (hv : P v) : Fin (Fin.filterCount P) :=
  (Fin.filterNumbering P).backward ⟨v, (Fin.mem_filterList P).mpr hv⟩

theorem Fin.filterElem_filterIndex {v : Fin n} (hv : P v) :
    Fin.filterElem P (Fin.filterIndex P hv) = v := by
  unfold Fin.filterElem Fin.filterIndex
  rw [(Fin.filterNumbering P).rightInv]

theorem Fin.filterIndex_filterElem (i : Fin (Fin.filterCount P)) :
    Fin.filterIndex P (Fin.filterElem_prop P i) = i :=
  (Fin.filterNumbering P).leftInv i

theorem Fin.filterIndex_eq {v v' : Fin n} (hv : P v) (hv' : P v')
    (e : Fin.filterIndex P hv = Fin.filterIndex P hv') : v = v' := by
  rw [← Fin.filterElem_filterIndex P hv, ← Fin.filterElem_filterIndex P hv', e]

theorem Fin.filterIndex_congr {v v' : Fin n} (hv : P v) (hv' : P v') (e : v = v') :
    Fin.filterIndex P hv = Fin.filterIndex P hv' := by
  subst e
  rfl

theorem Fin.filterElem_injective : Function.Injective (Fin.filterElem P) := fun i j e => by
  rw [← Fin.filterIndex_filterElem P i, ← Fin.filterIndex_filterElem P j]
  exact Fin.filterIndex_congr P _ _ e

end FinFilter

variable {R : RawConstellation σ} {S : Bool → Nat → Prop} (δ : PresentedDiagram R S) (k : Nat)

/-- **The number of copies of the star at `k`** in `δ`: of its vertices labelled `k`. -/
abbrev PresentedDiagram.copyCount : Nat :=
  Fin.filterCount (fun u => δ.presentation.map.vertex u = k)

/-- The copy numbered `i`, in the order of the vertices. -/
def PresentedDiagram.copy (i : Fin (δ.copyCount k)) : Fin δ.presentation.graph.vertexCount :=
  Fin.filterElem _ i

theorem PresentedDiagram.copy_label (i : Fin (δ.copyCount k)) :
    δ.presentation.map.vertex (δ.copy k i) = k :=
  Fin.filterElem_prop (fun u => δ.presentation.map.vertex u = k) i

/-- The number of a copy. -/
def PresentedDiagram.copyIndex {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = k) : Fin (δ.copyCount k) :=
  Fin.filterIndex (fun u => δ.presentation.map.vertex u = k) hu

theorem PresentedDiagram.copy_copyIndex {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = k) : δ.copy k (δ.copyIndex k hu) = u :=
  Fin.filterElem_filterIndex (fun u => δ.presentation.map.vertex u = k) hu

theorem PresentedDiagram.copyIndex_copy (i : Fin (δ.copyCount k)) :
    δ.copyIndex k (δ.copy_label k i) = i :=
  Fin.filterIndex_filterElem (fun u => δ.presentation.map.vertex u = k) i

theorem PresentedDiagram.copyIndex_eq {u u' : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = k) (hu' : δ.presentation.map.vertex u' = k)
    (e : δ.copyIndex k hu = δ.copyIndex k hu') : u = u' :=
  Fin.filterIndex_eq (fun u => δ.presentation.map.vertex u = k) hu hu' e

theorem PresentedDiagram.copyIndex_congr {u u' : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = k) (hu' : δ.presentation.map.vertex u' = k)
    (e : u = u') : δ.copyIndex k hu = δ.copyIndex k hu' :=
  Fin.filterIndex_congr (fun u => δ.presentation.map.vertex u = k) hu hu' e

theorem PresentedDiagram.copy_injective : Function.Injective (δ.copy k) :=
  Fin.filterElem_injective (fun u => δ.presentation.map.vertex u = k)

/-- A ray is linkable exactly when, by references, it is dual to a ray. -/
theorem RawConstellation.rayLinkableAt_iff_refs {Φ : RawConstellation σ} {j q : Nat} :
    Φ.RayLinkableAt S j q ↔ ∃ v, Φ.rayRef j q = some v ∧
      ∃ (b : Nat × Nat) (w : Term σ), Φ.rayRef b.1 b.2 = some w ∧ Dual S v w := by
  constructor
  · rintro ⟨r, rfl, k, s, hd⟩
    exact ⟨r.value, r.rayRef_eq, (k, s.index.val), s.value, s.rayRef_eq, hd⟩
  · rintro ⟨v, hv, ⟨b1, b2⟩, w, hw, hd⟩
    obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
    obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hw
    exact ⟨r, hr, b1, s, hd⟩

/-! ### Substitutions at one scope -/

/-- An equation is satisfied when its two sides have one value. -/
theorem ScopedEquation.satisfied_mk {V : Type} (θ : V → Nat → ScopedTerm σ V)
    (l r : ScopedTerm σ V) :
    ScopedEquation.Satisfied θ ⟨l, r⟩ ↔ ScopedTerm.subst θ l = ScopedTerm.subst θ r :=
  Iff.rfl

/-- **Substituting at a scope where the substitution is another one moved along `f`.** -/
theorem ScopedTerm.subst_fromTerm_mapScope {V W : Type} (f : V → W)
    (θ : W → Nat → ScopedTerm σ W) (θ' : V → Nat → ScopedTerm σ V) {w : W} {a : V}
    (hθ : ∀ v, θ w v = ScopedTerm.mapScope f (θ' a v)) (u : Term σ) :
    ScopedTerm.subst θ (ScopedTerm.fromTerm w u) =
      ScopedTerm.mapScope f (ScopedTerm.subst θ' (ScopedTerm.fromTerm a u)) := by
  induction u with
  | var v => exact hθ v
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.mapScope f
          (ScopedTerm.subst θ' (ScopedTerm.fromTerm a (args i))))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **Substituting across scopes after a substitution**, at a scope where the two compose to
`θ'`. -/
theorem ScopedTerm.substAcross_subst_fromTerm {V W : Type} (ζ : V → Nat → ScopedTerm σ W)
    (θ : V → Nat → ScopedTerm σ V) (θ' : W → Nat → ScopedTerm σ W) {w : V} {a : W}
    (hθ : ∀ v, θ' a v = ScopedTerm.substAcross ζ (θ w v)) (u : Term σ) :
    ScopedTerm.substAcross ζ (ScopedTerm.subst θ (ScopedTerm.fromTerm w u)) =
      ScopedTerm.subst θ' (ScopedTerm.fromTerm a u) := by
  induction u with
  | var v => exact (hθ v).symm
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross ζ
          (ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i)))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst θ' (ScopedTerm.fromTerm a (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **An instance at another scope**: if a substitution gives each variable of `u` at `w` the
value of `μ` of it at `w'`, it gives `u` at `w` the value of `u[μ]` at `w'`. -/
theorem ScopedTerm.subst_fromTerm_instance {V : Type} (θ : V → Nat → ScopedTerm σ V) {w w' : V}
    (μ : Nat → Term σ) {u : Term σ}
    (hθ : ∀ v, u.HasVar v → θ w v = ScopedTerm.subst θ (ScopedTerm.fromTerm w' (μ v))) :
    ScopedTerm.subst θ (ScopedTerm.fromTerm w u) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm w' (Term.subst μ u)) := by
  induction u with
  | var v => exact hθ v rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst θ
          (ScopedTerm.fromTerm w' (Term.subst μ (args i))))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun v hv => hθ v ⟨i, hv⟩)

/-- **An equation `u = u[X := s]` with `X` the only variable of `u`, which occurs, solves `X`**:
it gives `X` at `w` the value of `s` at `w'`. -/
theorem ScopedTerm.var_eq_of_subst_fromTerm_instance {V : Type} (θ : V → Nat → ScopedTerm σ V)
    {w w' : V} {X : Nat} (s : Term σ) {u : Term σ} (hX : u.HasVar X)
    (hvars : ∀ v, u.HasVar v → v = X)
    (h : ScopedTerm.subst θ (ScopedTerm.fromTerm w u) =
      ScopedTerm.subst θ (ScopedTerm.fromTerm w' (Term.subst (fun _ => s) u))) :
    θ w X = ScopedTerm.subst θ (ScopedTerm.fromTerm w' s) := by
  induction u with
  | var v =>
      have hv : v = X := hX
      subst hv
      exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hX
      have h' : ScopedTerm.app head (fun i => ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i))) =
          ScopedTerm.app head (fun i => ScopedTerm.subst θ
            (ScopedTerm.fromTerm w' (Term.subst (fun _ => s) (args i)))) := h
      have hargs := eq_of_heq (ScopedTerm.app.inj h').2
      exact ih i hi (fun v hv => hvars v ⟨i, hv⟩) (congrFun hargs i)

end Helpers

/-! ## The fusion -/

/-- The ray a fusion puts in place of the partner: `y[X := t]`, every variable of `y`
replaced by `t`. -/
def wireFusedRay (y t : Term σ) : Term σ := Term.subst (fun _ => t) y

/-- **`R'` fuses the wire at `iw` into its partner at `ik`**, for the selection `S`.
- The wire: the star at `iw` has two rays, `x` at `px` and `y` at `py`, whose only
  variable is `X`, which occurs in `x`.
- The partner: `x` is dual to the ray `z` at the position `pz` of the star at `ik`, and
  `R` has at most one partner per ray, so `z` is `x`'s only partner and `x` is `z`'s.
- The link's equation is `X = t`: the colour-erased `z` is the colour-erased `x` with `t`,
  a plain term, put for `X`.
- The fusion: `R'` has no star at `iw`, replaces `z` by `y' = y[X := t]` in the star at
  `ik`, and keeps every other star.
- The identification: every ray dual to `y` is dual to `y'`.

Nothing else is asked of the other stars, which may include other wires. -/
structure RawConstellation.WireFusion (R R' : RawConstellation σ) (S : Bool → Nat → Prop)
    (iw px py ik pz X : Nat) (x y z t : Term σ) : Prop where
  /-- The wire and its partner are different stars. -/
  ne : iw ≠ ik
  /-- The wire's two positions differ. -/
  pxy : px ≠ py
  /-- The wire has two rays. -/
  wire_two : (R iw).map Sigma.fst = some 2
  /-- `x` is at `px`. -/
  x_ref : R.rayRef iw px = some x
  /-- `y` is at `py`. -/
  y_ref : R.rayRef iw py = some y
  /-- `z` is at the position `pz` of the partner. -/
  z_ref : R.rayRef ik pz = some z
  /-- `R'` has no star at `iw`. -/
  wire_none : R' iw = none
  /-- The fused star has as many rays as the partner. -/
  partner_shape : (R' ik).map Sigma.fst = (R ik).map Sigma.fst
  /-- It has `y'` at `pz`. -/
  partner_ref : R'.rayRef ik pz = some (wireFusedRay y t)
  /-- And the partner's other rays. -/
  partner_other : ∀ q, q ≠ pz → R'.rayRef ik q = R.rayRef ik q
  /-- Every other star stays. -/
  other : ∀ j, j ≠ iw → j ≠ ik → R' j = R j
  /-- `x` and `z` are linked. -/
  link : Dual S x z
  /-- `R` has at most one partner per ray. -/
  atMostOnePartner : R.AtMostOnePartner S
  /-- `X` occurs in `x`. -/
  x_hasVar : x.HasVar X
  /-- It is `x`'s only variable. -/
  x_vars : ∀ v, x.HasVar v → v = X
  /-- And `y`'s. -/
  y_vars : ∀ v, y.HasVar v → v = X
  /-- `t` is plain. -/
  plain : PlainTerm t
  /-- The link's equation is `X = t`. -/
  link_eq : Term.underlying z = Term.subst (fun _ => t) (Term.underlying x)
  /-- Every ray dual to `y` is dual to `y'`. -/
  identification : ∀ {j : Nat} (s : IndexedRay R j), Dual S y s.value →
    Dual S (wireFusedRay y t) s.value

/-- Where an occurrence of a fused constellation comes from: the occurrence `ik` at the
position `pz` from the wire `iw`, every other from itself. -/
def unfuseOcc (iw ik pz j q : Nat) : Nat := if j = ik ∧ q = pz then iw else j

/-- And the position: `pz` at `ik` from `py`, every other from itself. -/
def unfusePos (py ik pz j q : Nat) : Nat := if j = ik ∧ q = pz then py else q

/-- And the ray: `y` at `(ik, pz)`, every other ray itself. -/
def unfuseValue (ik pz j q : Nat) (y v : Term σ) : Term σ := if j = ik ∧ q = pz then y else v

/-- Where an occurrence goes in a fused constellation: the wire `iw` to the partner `ik`,
every other occurrence to itself. -/
def fuseOcc (iw ik j : Nat) : Nat := if j = iw then ik else j

/-- And a position: the wire's to `pz`, every other position to itself. -/
def fusePos (iw pz j q : Nat) : Nat := if j = iw then pz else q

/-- And a ray: the wire's to `y'`, every other ray to itself. -/
def fuseValue (iw j : Nat) (y' v : Term σ) : Term σ := if j = iw then y' else v

section Unfuse

variable {iw py ik pz j q : Nat} {y v : Term σ}

theorem fuseOcc_of_wire (hj : j = iw) : fuseOcc iw ik j = ik := by
  unfold fuseOcc; exact ite_eq_left hj

theorem fuseOcc_of_ne (hj : j ≠ iw) : fuseOcc iw ik j = j := by
  unfold fuseOcc; exact ite_eq_right hj

theorem fusePos_of_wire (hj : j = iw) : fusePos iw pz j q = pz := by
  unfold fusePos; exact ite_eq_left hj

theorem fusePos_of_ne (hj : j ≠ iw) : fusePos iw pz j q = q := by
  unfold fusePos; exact ite_eq_right hj

theorem fuseValue_of_wire (hj : j = iw) : fuseValue iw j y v = y := by
  unfold fuseValue; exact ite_eq_left hj

theorem fuseValue_of_ne (hj : j ≠ iw) : fuseValue iw j y v = v := by
  unfold fuseValue; exact ite_eq_right hj

theorem unfuseOcc_of_moved (hm : j = ik ∧ q = pz) : unfuseOcc iw ik pz j q = iw := by
  unfold unfuseOcc; exact ite_eq_left hm

theorem unfuseOcc_of_kept (hm : ¬ (j = ik ∧ q = pz)) : unfuseOcc iw ik pz j q = j := by
  unfold unfuseOcc; exact ite_eq_right hm

theorem unfusePos_of_moved (hm : j = ik ∧ q = pz) : unfusePos py ik pz j q = py := by
  unfold unfusePos; exact ite_eq_left hm

theorem unfusePos_of_kept (hm : ¬ (j = ik ∧ q = pz)) : unfusePos py ik pz j q = q := by
  unfold unfusePos; exact ite_eq_right hm

theorem unfuseValue_of_moved (hm : j = ik ∧ q = pz) : unfuseValue ik pz j q y v = y := by
  unfold unfuseValue; exact ite_eq_left hm

theorem unfuseValue_of_kept (hm : ¬ (j = ik ∧ q = pz)) : unfuseValue ik pz j q y v = v := by
  unfold unfuseValue; exact ite_eq_right hm

end Unfuse

/-- **The fused constellation**: no star at `iw`, the star at `ik` with `y'` at `pz`, every other
star kept. -/
def RawConstellation.fuseWireAt (R : RawConstellation σ) (iw ik pz : Nat) (y' : Term σ) :
    RawConstellation σ :=
  fun j => if j = iw then none else if j = ik then
    (R ik).map fun s => ⟨s.1, fun q => if q.val = pz then y' else s.2 q⟩ else R j

/-- **The rays of the fused constellation**: none at `iw`, `y'` at `(ik, pz)` if the partner has
a ray there, and every other ray kept. -/
theorem RawConstellation.rayRef_fuseWireAt (R : RawConstellation σ) {iw ik : Nat} (pz : Nat)
    (y' : Term σ) (hne : iw ≠ ik) (j q : Nat) :
    (R.fuseWireAt iw ik pz y').rayRef j q =
      if j = iw then none else if j = ik ∧ q = pz then (R.rayRef ik pz).map fun _ => y'
      else R.rayRef j q := by
  by_cases hj : j = iw
  · subst hj
    rw [ite_eq_left rfl]
    unfold RawConstellation.rayRef RawConstellation.fuseWireAt
    rw [ite_eq_left rfl]
  · rw [ite_eq_right hj]
    by_cases hk : j = ik
    · subst hk
      unfold RawConstellation.rayRef RawConstellation.fuseWireAt
      rw [ite_eq_right hj, ite_eq_left rfl]
      cases R j with
      | none => by_cases hq : q = pz <;> simp [hq]
      | some s =>
          by_cases hq : q = pz
          · subst hq
            by_cases hlt : q < s.1 <;> simp [hlt]
          · by_cases hlt : q < s.1 <;> simp [hlt, hq]
    · rw [ite_eq_right (fun hc => hk hc.1)]
      unfold RawConstellation.rayRef RawConstellation.fuseWireAt
      rw [ite_eq_right hj, ite_eq_right hk]

/-- **`fuseWireAt` is a fusion**, given the conditions on the wire, its partner and the
identification: the fields about the shape of `R'` hold by construction. -/
theorem RawConstellation.WireFusion.of_fuseWireAt {R : RawConstellation σ} {S : Bool → Nat → Prop}
    {iw px py ik pz X : Nat} {x y z t : Term σ} (ne : iw ≠ ik) (pxy : px ≠ py)
    (wire_two : (R iw).map Sigma.fst = some 2) (x_ref : R.rayRef iw px = some x)
    (y_ref : R.rayRef iw py = some y) (z_ref : R.rayRef ik pz = some z) (link : Dual S x z)
    (atMostOnePartner : R.AtMostOnePartner S) (x_hasVar : x.HasVar X)
    (x_vars : ∀ v, x.HasVar v → v = X) (y_vars : ∀ v, y.HasVar v → v = X) (plain : PlainTerm t)
    (link_eq : Term.underlying z = Term.subst (fun _ => t) (Term.underlying x))
    (identification : ∀ {j : Nat} (s : IndexedRay R j), Dual S y s.value →
      Dual S (wireFusedRay y t) s.value) :
    R.WireFusion (R.fuseWireAt iw ik pz (wireFusedRay y t)) S iw px py ik pz X x y z t := by
  have hk : R.fuseWireAt iw ik pz (wireFusedRay y t) ik =
      (R ik).map fun s => ⟨s.1, fun q => if q.val = pz then wireFusedRay y t else s.2 q⟩ := by
    unfold RawConstellation.fuseWireAt
    rw [ite_eq_right (fun e => ne e.symm), ite_eq_left rfl]
  have kref := R.rayRef_fuseWireAt pz (wireFusedRay y t) ne ik
  refine ⟨ne, pxy, wire_two, x_ref, y_ref, z_ref, ?_, ?_, ?_, ?_, ?_, link, atMostOnePartner,
    x_hasVar, x_vars, y_vars, plain, link_eq, identification⟩
  · unfold RawConstellation.fuseWireAt
    rw [ite_eq_left rfl]
  · rw [hk]
    cases R ik <;> rfl
  · rw [kref, ite_eq_right (fun e => ne e.symm), ite_eq_left ⟨rfl, rfl⟩, z_ref]
    rfl
  · intro q hq
    rw [kref, ite_eq_right (fun e => ne e.symm), ite_eq_right (fun hc => hq hc.2)]
  · intro j hj hj'
    unfold RawConstellation.fuseWireAt
    rw [ite_eq_right hj, ite_eq_right hj']

namespace RawConstellation.WireFusion

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop} {iw px py ik pz X : Nat}
  {x y z t : Term σ}

/-! ### Rays -/

section Rays

variable (h : R.WireFusion R' S iw px py ik pz X x y z t)
include h

/-- The wire's rays are `x` and `y`. -/
theorem wire_ref {q : Nat} {v : Term σ} (hq : R.rayRef iw q = some v) :
    (q = px ∧ v = x) ∨ (q = py ∧ v = y) := by
  have hlt : ∀ {q : Nat} {v : Term σ}, R.rayRef iw q = some v → q < 2 := by
    intro q v hq
    obtain ⟨r, hr, -⟩ := RawConstellation.exists_ray_of_rayRef hq
    have h2 := h.wire_two
    rw [r.found] at h2
    have hc : r.count = 2 := Option.some.inj h2
    rw [← hr, ← hc]
    exact r.index.isLt
  have hx := hlt h.x_ref
  have hy := hlt h.y_ref
  have hq' := hlt hq
  have hpxy := h.pxy
  rcases (by omega : q = px ∨ q = py) with rfl | rfl
  · exact .inl ⟨rfl, Option.some.inj (hq.symm.trans h.x_ref)⟩
  · exact .inr ⟨rfl, Option.some.inj (hq.symm.trans h.y_ref)⟩

/-- The wire occurs in `R`. -/
theorem wire_occurs : Occurs R iw := RawConstellation.isSome_of_rayRef h.x_ref

/-- The partner occurs in `R`. -/
theorem partner_occurs : Occurs R ik := RawConstellation.isSome_of_rayRef h.z_ref

/-- **`R'` has the rays of `R` away from the wire and from `(ik, pz)`.** -/
theorem ref_eq {j q : Nat} (hj : j ≠ iw) (hjq : ¬ (j = ik ∧ q = pz)) :
    R'.rayRef j q = R.rayRef j q := by
  by_cases hk : j = ik
  · subst hk
    exact h.partner_other q fun hq => hjq ⟨rfl, hq⟩
  · unfold RawConstellation.rayRef
    rw [h.other j hj hk]

/-- `R'` has no ray at the wire. -/
theorem ref_wire (q : Nat) : R'.rayRef iw q = none := by
  unfold RawConstellation.rayRef
  rw [h.wire_none]

/-- An occurrence of `R` other than the wire occurs in `R'`. -/
theorem occurs_fused {j : Nat} (hj : j ≠ iw) (hocc : Occurs R j) : Occurs R' j := by
  by_cases hk : j = ik
  · subst hk
    unfold Occurs
    have hs := h.partner_shape
    cases h' : R' j with
    | none =>
        rw [h'] at hs
        unfold Occurs at hocc
        cases h'' : R j with
        | none => rw [h''] at hocc; cases hocc
        | some s => rw [h''] at hs; cases hs
    | some s => rfl
  · unfold Occurs at hocc ⊢
    rw [h.other j hj hk]
    exact hocc

/-- An occurrence of `R'` occurs in `R`, and is not the wire. -/
theorem occurs_unfused {j : Nat} (hocc : Occurs R' j) : j ≠ iw ∧ Occurs R j := by
  have hj : j ≠ iw := by
    rintro rfl
    unfold Occurs at hocc
    rw [h.wire_none] at hocc
    cases hocc
  refine ⟨hj, ?_⟩
  by_cases hk : j = ik
  · subst hk
    exact h.partner_occurs
  · unfold Occurs at hocc ⊢
    rw [← h.other j hj hk]
    exact hocc

/-- **Undoing the fusion of a ray**: `y'` comes from `y`, and every other ray stays. -/
theorem descend {s : Term σ} (hd : Dual S (wireFusedRay y t) s) : Dual S y s := by
  have hy : HasSelectedColour S y := HasSelectedColour.of_subst_plain (fun _ => h.plain) hd.1
  have hd' : Dual S (Term.subst (fun _ => t) y) (Term.subst Term.var s) := by
    rw [Term.subst_var]
    exact hd
  exact SourceDualDescent.dual_of_subst S _ _ y s hy hd.2.1 hd'

/-- **`x`'s partners are at `(ik, pz)`.** -/
theorem x_partner {a : Nat × Nat} {v : Term σ} (ha : R.rayRef a.1 a.2 = some v)
    (hd : Dual S x v) : a = (ik, pz) :=
  ((RawConstellation.atMostOnePartner_iff_refs.mp h.atMostOnePartner) (iw, px) (ik, pz) a x z v
    h.x_ref h.z_ref ha h.link hd).symm

/-- **`z`'s partners are at `(iw, px)`.** -/
theorem z_partner {a : Nat × Nat} {v : Term σ} (ha : R.rayRef a.1 a.2 = some v)
    (hd : Dual S z v) : a = (iw, px) :=
  ((RawConstellation.atMostOnePartner_iff_refs.mp h.atMostOnePartner) (ik, pz) (iw, px) a z x v
    h.z_ref h.x_ref ha h.link.symm hd).symm

/-- **`y`'s partners are away from the wire and from `z`.** -/
theorem y_partner {a : Nat × Nat} {v : Term σ} (ha : R.rayRef a.1 a.2 = some v)
    (hd : Dual S y v) : a.1 ≠ iw ∧ a ≠ (ik, pz) := by
  refine ⟨fun ha1 => ?_, fun ha2 => ?_⟩
  · have ha' : R.rayRef iw a.2 = some v := ha1 ▸ ha
    rcases h.wire_ref ha' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := h.x_partner (a := (iw, py)) h.y_ref hd.symm
      exact h.ne (congrArg Prod.fst this)
    · exact not_dual_self S _ hd
  · subst ha2
    have hv : v = z := Option.some.inj (ha.symm.trans h.z_ref)
    subst hv
    have := h.z_partner (a := (iw, py)) h.y_ref hd.symm
    exact h.pxy (congrArg Prod.snd this).symm

/-- **A ray dual to `y` is dual to `y'`, and conversely**, at a reference of `R`. -/
theorem dual_fused_iff {a : Nat × Nat} {v : Term σ} (ha : R.rayRef a.1 a.2 = some v) :
    Dual S (wireFusedRay y t) v ↔ Dual S y v := by
  refine ⟨h.descend, fun hd => ?_⟩
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
  exact h.identification s hd

/-- **Two references of `R'`, back in `R`.** A reference of `R'` other than `(ik, pz)` has
the ray of `R` there; at `(ik, pz)`, `y'` comes from `y` at `(iw, py)`. -/
theorem ref_unfuse {j q : Nat} {v : Term σ} (hv : R'.rayRef j q = some v) :
    R.rayRef (unfuseOcc iw ik pz j q) (unfusePos py ik pz j q) =
      some (unfuseValue ik pz j q y v) := by
  by_cases hm : j = ik ∧ q = pz
  · rw [unfuseOcc_of_moved hm, unfusePos_of_moved hm, unfuseValue_of_moved hm]
    exact h.y_ref
  · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm, unfuseValue_of_kept hm]
    have hj : j ≠ iw := by
      rintro rfl
      rw [h.ref_wire] at hv
      cases hv
    rw [← h.ref_eq hj hm]
    exact hv

/-- The ray of `R'` at `(ik, pz)` is `y'`. -/
theorem fused_value {v : Term σ} (hv : R'.rayRef ik pz = some v) : v = wireFusedRay y t :=
  Option.some.inj (hv.symm.trans h.partner_ref)

/-- **Duality in `R'` is duality in `R`, with `y` for `y'`.** -/
theorem dual_unfuse_iff {j q j' q' : Nat} {v w : Term σ} (hv : R'.rayRef j q = some v)
    (hw : R'.rayRef j' q' = some w) :
    Dual S v w ↔ Dual S (unfuseValue ik pz j q y v) (unfuseValue ik pz j' q' y w) := by
  have hv' := h.ref_unfuse hv
  have hw' := h.ref_unfuse hw
  by_cases hm : j = ik ∧ q = pz <;> by_cases hm' : j' = ik ∧ q' = pz
  · obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    rw [h.fused_value hv, h.fused_value hw, unfuseValue_of_moved ⟨rfl, rfl⟩]
    exact ⟨fun hd => (not_dual_self S _ hd).elim, fun hd => (not_dual_self S _ hd).elim⟩
  · rw [unfuseOcc_of_kept hm', unfusePos_of_kept hm', unfuseValue_of_kept hm'] at hw'
    rw [unfuseValue_of_moved hm, unfuseValue_of_kept hm']
    obtain ⟨rfl, rfl⟩ := hm
    rw [h.fused_value hv]
    exact h.dual_fused_iff (a := (j', q')) hw'
  · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm, unfuseValue_of_kept hm] at hv'
    rw [unfuseValue_of_kept hm, unfuseValue_of_moved hm']
    obtain ⟨rfl, rfl⟩ := hm'
    rw [h.fused_value hw]
    exact ⟨fun hd => ((h.dual_fused_iff (a := (j, q)) hv').mp hd.symm).symm,
      fun hd => ((h.dual_fused_iff (a := (j, q)) hv').mpr hd.symm).symm⟩
  · rw [unfuseValue_of_kept hm, unfuseValue_of_kept hm']

/-- An occurrence of `R'` with a ray is not the wire. -/
theorem ne_wire_of_ref {j q : Nat} {v : Term σ} (hv : R'.rayRef j q = some v) : j ≠ iw := by
  rintro rfl
  rw [h.ref_wire] at hv
  cases hv

/-- **`R'` has at most one partner per ray**, as `R` has: a partner of a ray of `R'` comes
from a partner of its ray back in `R`, and only `(ik, pz)` comes from `(iw, py)`. So the
condition on partners survives the fusion, for the next wire. -/
theorem atMostOnePartner_fused : R'.AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ v w w' ha hb hc hd hd'
  have key := RawConstellation.atMostOnePartner_iff_refs.mp h.atMostOnePartner
    (unfuseOcc iw ik pz a1 a2, unfusePos py ik pz a1 a2)
    (unfuseOcc iw ik pz b1 b2, unfusePos py ik pz b1 b2)
    (unfuseOcc iw ik pz c1 c2, unfusePos py ik pz c1 c2) _ _ _
    (h.ref_unfuse ha) (h.ref_unfuse hb) (h.ref_unfuse hc)
    ((h.dual_unfuse_iff ha hb).mp hd) ((h.dual_unfuse_iff ha hc).mp hd')
  have hb1 : b1 ≠ iw := h.ne_wire_of_ref hb
  have hc1 : c1 ≠ iw := h.ne_wire_of_ref hc
  rw [Prod.mk.injEq] at key
  by_cases mb : b1 = ik ∧ b2 = pz <;> by_cases mc : c1 = ik ∧ c2 = pz
  · rw [mb.1, mb.2, mc.1, mc.2]
  · rw [unfuseOcc_of_moved mb, unfuseOcc_of_kept mc] at key
    exact (hc1 key.1.symm).elim
  · rw [unfuseOcc_of_kept mb, unfuseOcc_of_moved mc] at key
    exact (hb1 key.1).elim
  · rw [unfuseOcc_of_kept mb, unfuseOcc_of_kept mc, unfusePos_of_kept mb,
      unfusePos_of_kept mc] at key
    rw [key.1, key.2]

/-- **A reference of `R` away from `x` and `z`, in `R'`**: `y` at `(iw, py)` goes to `y'` at
`(ik, pz)`, and every other ray stays. -/
theorem ref_fuse {j q : Nat} {v : Term σ} (hv : R.rayRef j q = some v)
    (hx : ¬ (j = iw ∧ q = px)) (hz : ¬ (j = ik ∧ q = pz)) :
    R'.rayRef (fuseOcc iw ik j) (fusePos iw pz j q) = some (fuseValue iw j (wireFusedRay y t) v) := by
  by_cases hj : j = iw
  · subst hj
    rcases h.wire_ref hv with ⟨hq, -⟩ | ⟨-, rfl⟩
    · exact (hx ⟨rfl, hq⟩).elim
    · rw [fuseOcc_of_wire rfl, fusePos_of_wire rfl, fuseValue_of_wire rfl]
      exact h.partner_ref
  · rw [fuseOcc_of_ne hj, fusePos_of_ne hj, fuseValue_of_ne hj, h.ref_eq hj hz]
    exact hv

/-- **Duality in `R` away from `x` and `z` is duality in `R'`, with `y'` for `y`.** -/
theorem dual_fuse {j q j' q' : Nat} {v w : Term σ} (hv : R.rayRef j q = some v)
    (hw : R.rayRef j' q' = some w) (hx : ¬ (j = iw ∧ q = px)) (hx' : ¬ (j' = iw ∧ q' = px))
    (hd : Dual S v w) :
    Dual S (fuseValue iw j (wireFusedRay y t) v) (fuseValue iw j' (wireFusedRay y t) w) := by
  have wire_y : ∀ {q : Nat} {u : Term σ}, R.rayRef iw q = some u → ¬ (iw = iw ∧ q = px) →
      u = y := by
    intro q u hu hq
    rcases h.wire_ref hu with ⟨hq', -⟩ | ⟨-, rfl⟩
    · exact (hq ⟨rfl, hq'⟩).elim
    · rfl
  by_cases hj : j = iw <;> by_cases hj' : j' = iw
  · subst hj
    subst hj'
    rw [wire_y hv hx, wire_y hw hx'] at hd
    exact (not_dual_self S _ hd).elim
  · subst hj
    rw [wire_y hv hx] at hd
    rw [fuseValue_of_wire rfl, fuseValue_of_ne hj']
    exact (h.dual_fused_iff (a := (j', q')) hw).mpr hd
  · subst hj'
    rw [wire_y hw hx'] at hd
    rw [fuseValue_of_ne hj, fuseValue_of_wire rfl]
    exact ((h.dual_fused_iff (a := (j, q)) hv).mpr hd.symm).symm
  · rw [fuseValue_of_ne hj, fuseValue_of_ne hj']
    exact hd

end Rays

end RawConstellation.WireFusion

/-! ## Inserting the wires

A diagram over `R'` gives one over `R` by inserting, at each copy of the fused star, a copy
of the wire: the copy's port at `pz` moves to the wire's `py`, and a new edge joins the
wire's `px` to the copy's `pz`. The vertices are the old ones (`Fin.castAdd`) and one wire
for each copy (`Fin.natAdd`), the edges the old ones and one for each copy. -/

section Insert

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

namespace PresentedDiagram

variable (δ : PresentedDiagram R' S) (ik pz py : Nat)

/-- Where a port of `δ` goes when the wires are inserted: a copy's port at `pz` to the
`py` of the wire inserted for it, every other port to its own vertex. -/
def insertVertex (p : RayPort δ.presentation.graph) :
    Fin (δ.presentation.graph.vertexCount + δ.copyCount ik) :=
  if hp : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz then
    Fin.natAdd _ (δ.copyIndex ik hp.1)
  else Fin.castAdd _ p.vertex

variable {δ ik pz} in
theorem insertVertex_of_moved {p : RayPort δ.presentation.graph}
    (hp : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz) :
    δ.insertVertex ik pz p = Fin.natAdd _ (δ.copyIndex ik hp.1) := by
  unfold insertVertex
  rw [dite_eq_left hp]

variable {δ ik pz} in
theorem insertVertex_of_kept {p : RayPort δ.presentation.graph}
    (hp : ¬ (δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz)) :
    δ.insertVertex ik pz p = Fin.castAdd _ p.vertex := by
  unfold insertVertex
  rw [dite_eq_right hp]

/-- **The graph with the wires inserted.** -/
abbrev insertGraph : FiniteMultigraph where
  vertexCount := δ.presentation.graph.vertexCount + δ.copyCount ik
  edgeCount := δ.presentation.graph.edgeCount + δ.copyCount ik
  source := Fin.addCases (motive := fun _ => Fin _)
    (fun e => δ.insertVertex ik pz (δ.presentation.leftPort e)) (fun i => Fin.natAdd _ i)
  target := Fin.addCases (motive := fun _ => Fin _)
    (fun e => δ.insertVertex ik pz (δ.presentation.rightPort e))
    (fun i => Fin.castAdd _ (δ.copy ik i))

/-- Where a port of `δ` goes, as a port of the graph with the wires inserted. -/
def insertPort (p : RayPort δ.presentation.graph) : RayPort (δ.insertGraph ik pz) :=
  ⟨δ.insertVertex ik pz p, unfusePos py ik pz (δ.presentation.map.vertex p.vertex) p.position⟩

theorem insertGraph_source_old (e : Fin δ.presentation.graph.edgeCount) :
    (δ.insertGraph ik pz).source (Fin.castAdd _ e) =
      δ.insertVertex ik pz (δ.presentation.leftPort e) :=
  Fin.addCases_left (motive := fun _ => Fin _)
    (left := fun e => δ.insertVertex ik pz (δ.presentation.leftPort e))
    (right := fun i => Fin.natAdd _ i) e

theorem insertGraph_target_old (e : Fin δ.presentation.graph.edgeCount) :
    (δ.insertGraph ik pz).target (Fin.castAdd _ e) =
      δ.insertVertex ik pz (δ.presentation.rightPort e) :=
  Fin.addCases_left (motive := fun _ => Fin _)
    (left := fun e => δ.insertVertex ik pz (δ.presentation.rightPort e))
    (right := fun i => Fin.castAdd _ (δ.copy ik i)) e

theorem insertGraph_source_new (i : Fin (δ.copyCount ik)) :
    (δ.insertGraph ik pz).source (Fin.natAdd _ i) = Fin.natAdd _ i :=
  Fin.addCases_right (motive := fun _ => Fin _)
    (left := fun e => δ.insertVertex ik pz (δ.presentation.leftPort e))
    (right := fun i => Fin.natAdd _ i) i

theorem insertGraph_target_new (i : Fin (δ.copyCount ik)) :
    (δ.insertGraph ik pz).target (Fin.natAdd _ i) = Fin.castAdd _ (δ.copy ik i) :=
  Fin.addCases_right (motive := fun _ => Fin _)
    (left := fun e => δ.insertVertex ik pz (δ.presentation.rightPort e))
    (right := fun i => Fin.castAdd _ (δ.copy ik i)) i

variable {δ ik pz py}

/-- **Different ports go to different ports.** -/
theorem insertPort_injective {p p' : RayPort δ.presentation.graph}
    (e : δ.insertPort ik pz py p = δ.insertPort ik pz py p') : p = p' := by
  unfold PresentedDiagram.insertPort at e
  rw [RayPort.mk.injEq] at e
  obtain ⟨ev, ep⟩ := e
  obtain ⟨a, q⟩ := p
  obtain ⟨a', q'⟩ := p'
  dsimp only at ev ep ⊢
  by_cases hm : δ.presentation.map.vertex a = ik ∧ q = pz <;>
    by_cases hm' : δ.presentation.map.vertex a' = ik ∧ q' = pz
  · rw [insertVertex_of_moved (p := ⟨a, q⟩) hm, insertVertex_of_moved (p := ⟨a', q'⟩) hm'] at ev
    rw [δ.copyIndex_eq ik hm.1 hm'.1 (Fin.natAdd_injective' ev), hm.2, hm'.2]
  · rw [insertVertex_of_moved (p := ⟨a, q⟩) hm, insertVertex_of_kept (p := ⟨a', q'⟩) hm'] at ev
    exact (Fin.castAdd_ne_natAdd _ _ ev.symm).elim
  · rw [insertVertex_of_kept (p := ⟨a, q⟩) hm, insertVertex_of_moved (p := ⟨a', q'⟩) hm'] at ev
    exact (Fin.castAdd_ne_natAdd _ _ ev).elim
  · rw [insertVertex_of_kept (p := ⟨a, q⟩) hm, insertVertex_of_kept (p := ⟨a', q'⟩) hm'] at ev
    rw [unfusePos_of_kept hm, unfusePos_of_kept hm'] at ep
    have ha : a = a' := Fin.castAdd_injective' ev
    subst ha
    subst ep
    rfl

/-- **No port goes to an inserted wire's `px`**: the ports moved to a wire are at its `py`. -/
theorem insertPort_ne_new_left {px : Nat} (hpxy : px ≠ py) (p : RayPort δ.presentation.graph)
    (i : Fin (δ.copyCount ik)) : δ.insertPort ik pz py p ≠ ⟨Fin.natAdd _ i, px⟩ := by
  intro e
  unfold PresentedDiagram.insertPort at e
  rw [RayPort.mk.injEq] at e
  by_cases hm : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · rw [unfusePos_of_moved hm] at e
    exact hpxy e.2.symm
  · rw [insertVertex_of_kept hm] at e
    exact Fin.castAdd_ne_natAdd _ _ e.1

/-- **Nor to a copy's `pz`**: that port is moved to the wire. -/
theorem insertPort_ne_new_right (p : RayPort δ.presentation.graph) (i : Fin (δ.copyCount ik)) :
    δ.insertPort ik pz py p ≠ ⟨Fin.castAdd _ (δ.copy ik i), pz⟩ := by
  intro e
  unfold PresentedDiagram.insertPort at e
  rw [RayPort.mk.injEq] at e
  by_cases hm : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · rw [insertVertex_of_moved hm] at e
    exact Fin.castAdd_ne_natAdd _ _ e.1.symm
  · rw [insertVertex_of_kept hm, unfusePos_of_kept hm] at e
    apply hm
    rw [Fin.castAdd_injective' e.1]
    exact ⟨δ.copy_label ik i, e.2⟩

/-- An old vertex is joined to where its ports go. -/
theorem walk_insertVertex (p : RayPort δ.presentation.graph) :
    (δ.insertGraph ik pz).Walk (Fin.castAdd _ p.vertex) (δ.insertVertex ik pz p) := by
  by_cases hm : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · rw [insertVertex_of_moved hm]
    refine .step (Fin.natAdd _ (δ.copyIndex ik hm.1)) (.inr ⟨?_, ?_⟩) (.refl _)
    · rw [insertGraph_target_new, δ.copy_copyIndex]
    · exact (insertGraph_source_new _ _ _ _).symm
  · rw [insertVertex_of_kept hm]
    exact .refl _

variable (δ ik pz)

/-- **The inserted graph is connected**, as `δ`'s is: a walk of `δ` goes through the inserted
wires, and each wire is joined to its copy. -/
theorem insert_connected : (δ.insertGraph ik pz).Connected := by
  have old : ∀ a b : Fin δ.presentation.graph.vertexCount,
      (δ.insertGraph ik pz).Walk (Fin.castAdd _ a) (Fin.castAdd _ b) := by
    intro a b
    induction δ.connected.2 a b with
    | refl => exact .refl _
    | @step e u v w adjacent _ ih =>
        have hl := walk_insertVertex (ik := ik) (pz := pz) (δ.presentation.leftPort e)
        have hr := walk_insertVertex (ik := ik) (pz := pz) (δ.presentation.rightPort e)
        have he : (δ.insertGraph ik pz).Walk (δ.insertVertex ik pz (δ.presentation.leftPort e))
            (δ.insertVertex ik pz (δ.presentation.rightPort e)) :=
          .step (Fin.castAdd _ e) (.inl ⟨(insertGraph_source_old _ _ _ _).symm,
            (insertGraph_target_old _ _ _ _).symm⟩) (.refl _)
        rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hl.trans (he.trans hr.symm)).trans ih
        · exact (hr.trans (he.symm.trans hl.symm)).trans ih
  refine ⟨Nat.lt_of_lt_of_le δ.connected.1 (Nat.le_add_right _ _), fun u v => ?_⟩
  have toOld : ∀ u : Fin (δ.insertGraph ik pz).vertexCount,
      ∃ a, (δ.insertGraph ik pz).Walk u (Fin.castAdd _ a) := by
    intro u
    rcases Fin.castAdd_or_natAdd u with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨a, .refl _⟩
    · exact ⟨δ.copy ik i, .step (Fin.natAdd _ i)
        (.inl ⟨(insertGraph_source_new _ _ _ _).symm, (insertGraph_target_new _ _ _ _).symm⟩)
        (.refl _)⟩
  obtain ⟨a, ha⟩ := toOld u
  obtain ⟨b, hb⟩ := toOld v
  exact (ha.trans (old a b)).trans hb.symm

end PresentedDiagram

namespace RawConstellation.WireFusion

variable {iw px py ik pz X : Nat} {x y z t : Term σ}
  (h : R.WireFusion R' S iw px py ik pz X x y z t)

/-- **An edge of `R'`, back in `R`**: an end at `(ik, pz)`, at `y'`, goes to `y` at
`(iw, py)`; every other end stays. -/
noncomputable def unfuseEdge (d : DependencyEdge R' S) : DependencyEdge R S where
  source := unfuseOcc iw ik pz d.source d.left.index.val
  target := unfuseOcc iw ik pz d.target d.right.index.val
  left := R.rayOfRef (h.ref_unfuse d.left.rayRef_eq)
  right := R.rayOfRef (h.ref_unfuse d.right.rayRef_eq)
  dual := by
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact (h.dual_unfuse_iff d.left.rayRef_eq d.right.rayRef_eq).mp d.dual

/-- **The wire's link**, from `x` at `(iw, px)` to `z` at `(ik, pz)`. -/
noncomputable def wireEdge : DependencyEdge R S where
  source := iw
  target := ik
  left := R.rayOfRef h.x_ref
  right := R.rayOfRef h.z_ref
  dual := by
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact h.link

theorem unfuseEdge_left_index (d : DependencyEdge R' S) :
    (h.unfuseEdge d).left.index.val = unfusePos py ik pz d.source d.left.index.val :=
  RawConstellation.rayOfRef_index R (h.ref_unfuse d.left.rayRef_eq)

theorem unfuseEdge_right_index (d : DependencyEdge R' S) :
    (h.unfuseEdge d).right.index.val = unfusePos py ik pz d.target d.right.index.val :=
  RawConstellation.rayOfRef_index R (h.ref_unfuse d.right.rayRef_eq)

theorem unfuseEdge_left_value (d : DependencyEdge R' S) :
    (h.unfuseEdge d).left.value = unfuseValue ik pz d.source d.left.index.val y d.left.value :=
  RawConstellation.rayOfRef_value R (h.ref_unfuse d.left.rayRef_eq)

theorem unfuseEdge_right_value (d : DependencyEdge R' S) :
    (h.unfuseEdge d).right.value = unfuseValue ik pz d.target d.right.index.val y d.right.value :=
  RawConstellation.rayOfRef_value R (h.ref_unfuse d.right.rayRef_eq)

theorem wireEdge_left_index : h.wireEdge.left.index.val = px :=
  RawConstellation.rayOfRef_index R h.x_ref

theorem wireEdge_right_index : h.wireEdge.right.index.val = pz :=
  RawConstellation.rayOfRef_index R h.z_ref

theorem wireEdge_left_value : h.wireEdge.left.value = x := RawConstellation.rayOfRef_value R h.x_ref

theorem wireEdge_right_value : h.wireEdge.right.value = z := RawConstellation.rayOfRef_value R h.z_ref

variable (δ : PresentedDiagram R' S)

/-- **The homomorphism of the graph with the wires inserted** into `R`: old vertices keep
their labels, inserted ones are labelled `iw`; old edges are moved back
(`unfuseEdge`), inserted ones are the wire's link. -/
noncomputable def insertMap : GraphHomomorphism R S (δ.insertGraph ik pz) where
  vertex := Fin.addCases (motive := fun _ => Nat) (fun a => δ.presentation.map.vertex a)
    (fun _ => iw)
  vertexDefined := by
    intro v
    rcases Fin.castAdd_or_natAdd v with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · rw [Fin.addCases_left]
      exact (h.occurs_unfused (δ.presentation.map.vertexDefined a)).2
    · rw [Fin.addCases_right]
      exact h.wire_occurs
  edge := Fin.addCases (motive := fun _ => DependencyEdge R S)
    (fun e => h.unfuseEdge (δ.presentation.map.edge e)) (fun _ => h.wireEdge)
  preservesSource := by
    intro E
    rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
    · show (Fin.addCases (motive := fun _ => DependencyEdge R S)
          (fun e => h.unfuseEdge (δ.presentation.map.edge e)) (fun _ => h.wireEdge)
          (Fin.castAdd _ e)).source =
        Fin.addCases (motive := fun _ => Nat) (fun a => δ.presentation.map.vertex a) (fun _ => iw)
          (Fin.addCases (motive := fun _ => Fin _)
            (fun e => δ.insertVertex ik pz (δ.presentation.leftPort e)) (fun i => Fin.natAdd _ i)
            (Fin.castAdd _ e))
      rw [Fin.addCases_left, Fin.addCases_left]
      show unfuseOcc iw ik pz (δ.presentation.map.edge e).source
          (δ.presentation.map.edge e).left.index.val = _
      by_cases hm : δ.presentation.map.vertex (δ.presentation.leftPort e).vertex = ik ∧
          (δ.presentation.leftPort e).position = pz
      · rw [PresentedDiagram.insertVertex_of_moved hm, Fin.addCases_right]
        refine unfuseOcc_of_moved ⟨?_, hm.2⟩
        rw [δ.presentation.map.preservesSource e]
        exact hm.1
      · rw [PresentedDiagram.insertVertex_of_kept hm, Fin.addCases_left]
        rw [unfuseOcc_of_kept (q := (δ.presentation.map.edge e).left.index.val) fun hc =>
          hm ⟨(δ.presentation.map.preservesSource e).symm.trans hc.1, hc.2⟩]
        exact δ.presentation.map.preservesSource e
    · show (Fin.addCases (motive := fun _ => DependencyEdge R S)
          (fun e => h.unfuseEdge (δ.presentation.map.edge e)) (fun _ => h.wireEdge)
          (Fin.natAdd _ i)).source =
        Fin.addCases (motive := fun _ => Nat) (fun a => δ.presentation.map.vertex a) (fun _ => iw)
          (Fin.addCases (motive := fun _ => Fin _)
            (fun e => δ.insertVertex ik pz (δ.presentation.leftPort e)) (fun i => Fin.natAdd _ i)
            (Fin.natAdd _ i))
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      rfl
  preservesTarget := by
    intro E
    rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
    · show (Fin.addCases (motive := fun _ => DependencyEdge R S)
          (fun e => h.unfuseEdge (δ.presentation.map.edge e)) (fun _ => h.wireEdge)
          (Fin.castAdd _ e)).target =
        Fin.addCases (motive := fun _ => Nat) (fun a => δ.presentation.map.vertex a) (fun _ => iw)
          (Fin.addCases (motive := fun _ => Fin _)
            (fun e => δ.insertVertex ik pz (δ.presentation.rightPort e))
            (fun i => Fin.castAdd _ (δ.copy ik i)) (Fin.castAdd _ e))
      rw [Fin.addCases_left, Fin.addCases_left]
      show unfuseOcc iw ik pz (δ.presentation.map.edge e).target
          (δ.presentation.map.edge e).right.index.val = _
      by_cases hm : δ.presentation.map.vertex (δ.presentation.rightPort e).vertex = ik ∧
          (δ.presentation.rightPort e).position = pz
      · rw [PresentedDiagram.insertVertex_of_moved hm, Fin.addCases_right]
        refine unfuseOcc_of_moved ⟨?_, hm.2⟩
        rw [δ.presentation.map.preservesTarget e]
        exact hm.1
      · rw [PresentedDiagram.insertVertex_of_kept hm, Fin.addCases_left]
        rw [unfuseOcc_of_kept (q := (δ.presentation.map.edge e).right.index.val) fun hc =>
          hm ⟨(δ.presentation.map.preservesTarget e).symm.trans hc.1, hc.2⟩]
        exact δ.presentation.map.preservesTarget e
    · show (Fin.addCases (motive := fun _ => DependencyEdge R S)
          (fun e => h.unfuseEdge (δ.presentation.map.edge e)) (fun _ => h.wireEdge)
          (Fin.natAdd _ i)).target =
        Fin.addCases (motive := fun _ => Nat) (fun a => δ.presentation.map.vertex a) (fun _ => iw)
          (Fin.addCases (motive := fun _ => Fin _)
            (fun e => δ.insertVertex ik pz (δ.presentation.rightPort e))
            (fun i => Fin.castAdd _ (δ.copy ik i)) (Fin.natAdd _ i))
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
      exact (δ.copy_label ik i).symm

/-- The presentation with the wires inserted. -/
noncomputable abbrev insertPresentation : DiagramPresentation R S := ⟨δ.insertGraph ik pz, h.insertMap δ⟩

/-! ### The ports of the inserted presentation -/

theorem insert_label_old (a : Fin δ.presentation.graph.vertexCount) :
    (h.insertMap δ).vertex (Fin.castAdd _ a) = δ.presentation.map.vertex a :=
  Fin.addCases_left (motive := fun _ => Nat) (left := fun a => δ.presentation.map.vertex a)
    (right := fun _ => iw) a

theorem insert_label_new (i : Fin (δ.copyCount ik)) :
    (h.insertMap δ).vertex (Fin.natAdd _ i) = iw :=
  Fin.addCases_right (motive := fun _ => Nat) (left := fun a => δ.presentation.map.vertex a)
    (right := fun _ => iw) i

theorem insert_label_insertVertex (p : RayPort δ.presentation.graph) :
    (h.insertMap δ).vertex (δ.insertVertex ik pz p) =
      unfuseOcc iw ik pz (δ.presentation.map.vertex p.vertex) p.position := by
  by_cases hm : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · rw [PresentedDiagram.insertVertex_of_moved hm, h.insert_label_new, unfuseOcc_of_moved hm]
  · rw [PresentedDiagram.insertVertex_of_kept hm, h.insert_label_old, unfuseOcc_of_kept hm]

theorem insert_edge_old (e : Fin δ.presentation.graph.edgeCount) :
    (h.insertMap δ).edge (Fin.castAdd _ e) = h.unfuseEdge (δ.presentation.map.edge e) :=
  Fin.addCases_left (motive := fun _ => DependencyEdge R S)
    (left := fun e => h.unfuseEdge (δ.presentation.map.edge e)) (right := fun _ => h.wireEdge) e

theorem insert_edge_new (i : Fin (δ.copyCount ik)) :
    (h.insertMap δ).edge (Fin.natAdd _ i) = h.wireEdge :=
  Fin.addCases_right (motive := fun _ => DependencyEdge R S)
    (left := fun e => h.unfuseEdge (δ.presentation.map.edge e)) (right := fun _ => h.wireEdge) i

/-- **An old edge uses the ports its ends go to.** -/
theorem insert_leftPort_old (e : Fin δ.presentation.graph.edgeCount) :
    (h.insertPresentation δ).leftPort (Fin.castAdd _ e) =
      δ.insertPort ik pz py (δ.presentation.leftPort e) := by
  show RayPort.mk ((δ.insertGraph ik pz).source (Fin.castAdd _ e))
      ((h.insertMap δ).edge (Fin.castAdd _ e)).left.index.val = RayPort.mk _ _
  rw [PresentedDiagram.insertGraph_source_old, h.insert_edge_old, RayPort.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [h.unfuseEdge_left_index]
  exact congrArg (fun j => unfusePos py ik pz j (δ.presentation.map.edge e).left.index.val)
    (δ.presentation.map.preservesSource e)

theorem insert_rightPort_old (e : Fin δ.presentation.graph.edgeCount) :
    (h.insertPresentation δ).rightPort (Fin.castAdd _ e) =
      δ.insertPort ik pz py (δ.presentation.rightPort e) := by
  show RayPort.mk ((δ.insertGraph ik pz).target (Fin.castAdd _ e))
      ((h.insertMap δ).edge (Fin.castAdd _ e)).right.index.val = RayPort.mk _ _
  rw [PresentedDiagram.insertGraph_target_old, h.insert_edge_old, RayPort.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [h.unfuseEdge_right_index]
  exact congrArg (fun j => unfusePos py ik pz j (δ.presentation.map.edge e).right.index.val)
    (δ.presentation.map.preservesTarget e)

/-- **An inserted edge joins the wire's `px` to the copy's `pz`.** -/
theorem insert_leftPort_new (i : Fin (δ.copyCount ik)) :
    (h.insertPresentation δ).leftPort (Fin.natAdd _ i) = ⟨Fin.natAdd _ i, px⟩ := by
  show RayPort.mk ((δ.insertGraph ik pz).source (Fin.natAdd _ i))
      ((h.insertMap δ).edge (Fin.natAdd _ i)).left.index.val = RayPort.mk _ _
  rw [PresentedDiagram.insertGraph_source_new, h.insert_edge_new, RayPort.mk.injEq]
  exact ⟨rfl, h.wireEdge_left_index⟩

theorem insert_rightPort_new (i : Fin (δ.copyCount ik)) :
    (h.insertPresentation δ).rightPort (Fin.natAdd _ i) = ⟨Fin.castAdd _ (δ.copy ik i), pz⟩ := by
  show RayPort.mk ((δ.insertGraph ik pz).target (Fin.natAdd _ i))
      ((h.insertMap δ).edge (Fin.natAdd _ i)).right.index.val = RayPort.mk _ _
  rw [PresentedDiagram.insertGraph_target_new, h.insert_edge_new, RayPort.mk.injEq]
  exact ⟨rfl, h.wireEdge_right_index⟩

/-! ### The inserted diagram -/

/-- **The inserted ray links are simple**, as `δ`'s are. -/
theorem insert_simple : SimpleRayLinks (h.insertPresentation δ) := by
  refine ⟨fun E => ?_, fun E F hEF => ?_⟩
  · rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
    · rw [h.insert_leftPort_old, h.insert_rightPort_old]
      exact fun he => δ.rayLinksSimple.1 e (PresentedDiagram.insertPort_injective he)
    · rw [h.insert_leftPort_new, h.insert_rightPort_new]
      exact fun he => Fin.castAdd_ne_natAdd _ _ (congrArg RayPort.vertex he).symm
  · rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases Fin.castAdd_or_natAdd F with ⟨f, rfl⟩ | ⟨j, rfl⟩
    · rw [h.insert_leftPort_old, h.insert_rightPort_old, h.insert_leftPort_old,
        h.insert_rightPort_old]
      have hef : e ≠ f := fun hef => hEF (congrArg _ hef)
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact δ.rayLinksSimple.2 e f hef
          (.inl ⟨PresentedDiagram.insertPort_injective h1, PresentedDiagram.insertPort_injective h2⟩)
      · exact δ.rayLinksSimple.2 e f hef
          (.inr ⟨PresentedDiagram.insertPort_injective h1, PresentedDiagram.insertPort_injective h2⟩)
    · rw [h.insert_leftPort_old, h.insert_rightPort_old, h.insert_leftPort_new]
      rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact PresentedDiagram.insertPort_ne_new_left h.pxy _ j h1
      · exact PresentedDiagram.insertPort_ne_new_left h.pxy _ j h2
    · rw [h.insert_leftPort_old, h.insert_rightPort_old, h.insert_leftPort_new]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact PresentedDiagram.insertPort_ne_new_left h.pxy _ i h1.symm
      · exact PresentedDiagram.insertPort_ne_new_left h.pxy _ i h1.symm
    · rw [h.insert_leftPort_new, h.insert_rightPort_new, h.insert_leftPort_new,
        h.insert_rightPort_new]
      have hij : i ≠ j := fun hij => hEF (congrArg _ hij)
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hij (Fin.natAdd_injective' (congrArg RayPort.vertex h1))
      · exact Fin.castAdd_ne_natAdd _ _ (congrArg RayPort.vertex h1).symm

/-- **The diagram over `R` with the wires inserted** at the copies of the fused star of a
diagram `δ` over `R'`. -/
noncomputable abbrev insertWires : PresentedDiagram R S where
  presentation := h.insertPresentation δ
  connected := δ.insert_connected ik pz
  rayLinksSimple := h.insert_simple δ

/-! ### Ports, ray-injectivity and saturation -/

/-- An old edge uses a port exactly when it is where a port of the edge in `δ` goes. -/
theorem insert_portUsedBy_old (P : RayPort (h.insertPresentation δ).graph)
    (e : Fin δ.presentation.graph.edgeCount) :
    PortUsedBy (presentedDiagramOver (h.insertWires δ)) P (Fin.castAdd _ e) ↔
      ∃ p, P = δ.insertPort ik pz py p ∧ PortUsedBy (presentedDiagramOver δ) p e := by
  show ((h.insertPresentation δ).leftPort (Fin.castAdd _ e) = P ∨
      (h.insertPresentation δ).rightPort (Fin.castAdd _ e) = P) ↔ _
  rw [h.insert_leftPort_old, h.insert_rightPort_old]
  constructor
  · rintro (hP | hP)
    · exact ⟨_, hP.symm, .inl rfl⟩
    · exact ⟨_, hP.symm, .inr rfl⟩
  · rintro ⟨p, rfl, hp | hp⟩
    · exact .inl (congrArg _ hp)
    · exact .inr (congrArg _ hp)

/-- An inserted edge uses its wire's `px` and its copy's `pz`. -/
theorem insert_portUsedBy_new (P : RayPort (h.insertPresentation δ).graph)
    (i : Fin (δ.copyCount ik)) :
    PortUsedBy (presentedDiagramOver (h.insertWires δ)) P (Fin.natAdd _ i) ↔
      P = ⟨Fin.natAdd _ i, px⟩ ∨ P = ⟨Fin.castAdd _ (δ.copy ik i), pz⟩ := by
  show ((h.insertPresentation δ).leftPort (Fin.natAdd _ i) = P ∨
      (h.insertPresentation δ).rightPort (Fin.natAdd _ i) = P) ↔ _
  rw [h.insert_leftPort_new, h.insert_rightPort_new]
  exact or_congr eq_comm eq_comm

/-- **The inserted diagram is ray-injective exactly when `δ` is.** -/
theorem insert_rayInjective_iff :
    DiagramRayInjective (presentedDiagramOver (h.insertWires δ)) ↔
      DiagramRayInjective (presentedDiagramOver δ) := by
  constructor
  · intro hi p e f he hf
    have := hi (δ.insertPort ik pz py p) (Fin.castAdd _ e) (Fin.castAdd _ f)
      ((h.insert_portUsedBy_old δ _ e).mpr ⟨p, rfl, he⟩)
      ((h.insert_portUsedBy_old δ _ f).mpr ⟨p, rfl, hf⟩)
    exact Fin.castAdd_injective' this
  · intro hi P E F hE hF
    rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases Fin.castAdd_or_natAdd F with ⟨f, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨p, rfl, hp⟩ := (h.insert_portUsedBy_old δ _ e).mp hE
      obtain ⟨p', hpp', hp'⟩ := (h.insert_portUsedBy_old δ _ f).mp hF
      have := PresentedDiagram.insertPort_injective hpp'
      subst this
      rw [hi p e f hp hp']
    · obtain ⟨p, rfl, -⟩ := (h.insert_portUsedBy_old δ _ e).mp hE
      rcases (h.insert_portUsedBy_new δ _ j).mp hF with hP | hP
      · exact (PresentedDiagram.insertPort_ne_new_left h.pxy p j hP).elim
      · exact (PresentedDiagram.insertPort_ne_new_right p j hP).elim
    · obtain ⟨p, rfl, -⟩ := (h.insert_portUsedBy_old δ _ f).mp hF
      rcases (h.insert_portUsedBy_new δ _ i).mp hE with hP | hP
      · exact (PresentedDiagram.insertPort_ne_new_left h.pxy p i hP).elim
      · exact (PresentedDiagram.insertPort_ne_new_right p i hP).elim
    · rcases (h.insert_portUsedBy_new δ _ i).mp hE with hP | hP <;>
        rcases (h.insert_portUsedBy_new δ _ j).mp hF with hP' | hP'
      · rw [hP] at hP'
        exact congrArg _ (Fin.natAdd_injective' (congrArg RayPort.vertex hP'))
      · rw [hP] at hP'
        exact (Fin.castAdd_ne_natAdd _ _ (congrArg RayPort.vertex hP').symm).elim
      · rw [hP] at hP'
        exact (Fin.castAdd_ne_natAdd _ _ (congrArg RayPort.vertex hP')).elim
      · rw [hP] at hP'
        exact congrArg _ (δ.copy_injective ik
          (Fin.castAdd_injective' (congrArg RayPort.vertex hP')))

/-- **A port goes to a port that an edge uses exactly when an edge of `δ` uses it.** -/
theorem insert_portIncident_insertPort (p : RayPort δ.presentation.graph) :
    PortIncident (presentedDiagramOver (h.insertWires δ)) (δ.insertPort ik pz py p) ↔
      PortIncident (presentedDiagramOver δ) p := by
  constructor
  · rintro ⟨E, hE⟩
    rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨p', hpp', hp'⟩ := (h.insert_portUsedBy_old δ _ e).mp hE
      rw [PresentedDiagram.insertPort_injective hpp']
      exact ⟨e, hp'⟩
    · rcases (h.insert_portUsedBy_new δ _ i).mp hE with hP | hP
      · exact (PresentedDiagram.insertPort_ne_new_left h.pxy p i hP).elim
      · exact (PresentedDiagram.insertPort_ne_new_right p i hP).elim
  · rintro ⟨e, he⟩
    exact ⟨Fin.castAdd _ e, (h.insert_portUsedBy_old δ _ e).mpr ⟨p, rfl, he⟩⟩

/-- **Every port of the inserted diagram** is where a port of `δ` goes, or an end of an
inserted edge, or a port of a wire with no ray. -/
theorem insert_port_cases (P : RayPort (h.insertPresentation δ).graph) :
    (∃ p, P = δ.insertPort ik pz py p) ∨
      (∃ i, P = ⟨Fin.natAdd _ i, px⟩ ∨ P = ⟨Fin.castAdd _ (δ.copy ik i), pz⟩) ∨
      (∃ i, P.vertex = Fin.natAdd _ i ∧ P.position ≠ px ∧ P.position ≠ py) := by
  obtain ⟨V, q⟩ := P
  rcases Fin.castAdd_or_natAdd V with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · by_cases hm : δ.presentation.map.vertex a = ik ∧ q = pz
    · refine .inr (.inl ⟨δ.copyIndex ik hm.1, .inr ?_⟩)
      rw [δ.copy_copyIndex, hm.2]
    · refine .inl ⟨⟨a, q⟩, ?_⟩
      unfold PresentedDiagram.insertPort
      rw [PresentedDiagram.insertVertex_of_kept (p := ⟨a, q⟩) hm, unfusePos_of_kept hm]
  · by_cases hx : q = px
    · exact .inr (.inl ⟨i, .inl (by rw [hx])⟩)
    · by_cases hy : q = py
      · refine .inl ⟨⟨δ.copy ik i, pz⟩, ?_⟩
        have hm : δ.presentation.map.vertex (δ.copy ik i) = ik ∧ pz = pz := ⟨δ.copy_label ik i, rfl⟩
        unfold PresentedDiagram.insertPort
        rw [PresentedDiagram.insertVertex_of_moved (p := ⟨δ.copy ik i, pz⟩) hm,
          unfusePos_of_moved hm, δ.copyIndex_copy, hy]
      · exact .inr (.inr ⟨i, rfl, hx, hy⟩)

end RawConstellation.WireFusion

/-! ### Linkable rays across a fusion -/

namespace RawConstellation.WireFusion

variable {iw px py ik pz X : Nat} {x y z t : Term σ}
  (h : R.WireFusion R' S iw px py ik pz X x y z t)
include h

/-- **A ray of `R'` is linkable exactly when its ray back in `R` is.** -/
theorem rayLinkableAt_unfuse_iff {j q : Nat} (hj : j ≠ iw) :
    R.RayLinkableAt S (unfuseOcc iw ik pz j q) (unfusePos py ik pz j q) ↔
      R'.RayLinkableAt S j q := by
  rw [RawConstellation.rayLinkableAt_iff_refs, RawConstellation.rayLinkableAt_iff_refs]
  constructor
  · rintro ⟨u, hu, ⟨b1, b2⟩, w, hw, hd⟩
    by_cases hm : j = ik ∧ q = pz
    · rw [unfuseOcc_of_moved hm, unfusePos_of_moved hm] at hu
      have hu' : u = y := Option.some.inj (hu.symm.trans h.y_ref)
      subst hu'
      obtain ⟨hb1, hb2⟩ := h.y_partner (a := (b1, b2)) hw hd
      have hw' : R'.rayRef b1 b2 = some w := by
        rw [h.ref_eq hb1 fun hc => hb2 (Prod.ext hc.1 hc.2)]
        exact hw
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨_, h.partner_ref, (b1, b2), w, hw', (h.dual_fused_iff (a := (b1, b2)) hw).mpr hd⟩
    · rw [unfuseOcc_of_kept hm, unfusePos_of_kept hm] at hu
      have hu' : R'.rayRef j q = some u := by rw [h.ref_eq hj hm]; exact hu
      refine ⟨u, hu', ?_⟩
      by_cases hb : b1 = iw
      · subst hb
        rcases h.wire_ref hw with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · have := h.x_partner (a := (j, q)) hu hd.symm
          exact (hm ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩).elim
        · exact ⟨(ik, pz), _, h.partner_ref,
            ((h.dual_fused_iff (a := (j, q)) hu).mpr hd.symm).symm⟩
      · by_cases hbz : b1 = ik ∧ b2 = pz
        · obtain ⟨rfl, rfl⟩ := hbz
          have hw' : w = z := Option.some.inj (hw.symm.trans h.z_ref)
          subst hw'
          exact (hj (congrArg Prod.fst (h.z_partner (a := (j, q)) hu hd.symm))).elim
        · exact ⟨(b1, b2), w, by rw [h.ref_eq hb hbz]; exact hw, hd⟩
  · rintro ⟨v, hv, ⟨b1, b2⟩, w, hw, hd⟩
    exact ⟨_, h.ref_unfuse hv, (_, _), _, h.ref_unfuse hw, (h.dual_unfuse_iff hv hw).mp hd⟩

/-- **The wire has no ray away from `px` and `py`.** -/
theorem not_rayLinkableAt_wire {q : Nat} (hx : q ≠ px) (hy : q ≠ py) :
    ¬ R.RayLinkableAt S iw q := by
  rintro ⟨r, rfl, -⟩
  rcases h.wire_ref r.rayRef_eq with ⟨hq, -⟩ | ⟨hq, -⟩
  · exact hx hq
  · exact hy hq

end RawConstellation.WireFusion

namespace PresentedDiagram

variable (δ : PresentedDiagram R' S) (ik : Nat)

/-- **The substitution on the inserted diagram**: an old vertex's as in `θ'`, and every
variable of an inserted wire the value of `t` at its copy. -/
noncomputable def insertSubst (t : Term σ)
    (θ' : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount)) :
    Fin (δ.presentation.graph.vertexCount + δ.copyCount ik) → Nat →
      ScopedTerm σ (Fin (δ.presentation.graph.vertexCount + δ.copyCount ik)) :=
  Fin.addCases (motive := fun _ => Nat →
      ScopedTerm σ (Fin (δ.presentation.graph.vertexCount + δ.copyCount ik)))
    (fun a v => ScopedTerm.mapScope (Fin.castAdd _) (θ' a v))
    (fun i _ => ScopedTerm.mapScope (Fin.castAdd _)
      (ScopedTerm.subst θ' (ScopedTerm.fromTerm (δ.copy ik i) t)))

/-- **The substitution back on `δ`**: an old vertex's, with an inserted wire's variables read
at its copy. -/
noncomputable def restrictSubst
    (θ : Fin (δ.presentation.graph.vertexCount + δ.copyCount ik) → Nat →
      ScopedTerm σ (Fin (δ.presentation.graph.vertexCount + δ.copyCount ik))) :
    Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount) :=
  fun a v => ScopedTerm.substAcross
    (Fin.addCases (motive := fun _ => Nat → ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
      (fun b v => .var b v) (fun i v => .var (δ.copy ik i) v))
    (θ (Fin.castAdd _ a) v)

theorem insertSubst_old (t : Term σ) (θ' : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (a : Fin δ.presentation.graph.vertexCount) (v : Nat) :
    δ.insertSubst ik t θ' (Fin.castAdd _ a) v = ScopedTerm.mapScope (Fin.castAdd _) (θ' a v) := by
  unfold insertSubst
  rw [Fin.addCases_left]

theorem insertSubst_new (t : Term σ) (θ' : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (i : Fin (δ.copyCount ik)) (v : Nat) :
    δ.insertSubst ik t θ' (Fin.natAdd _ i) v = ScopedTerm.mapScope (Fin.castAdd _)
      (ScopedTerm.subst θ' (ScopedTerm.fromTerm (δ.copy ik i) t)) := by
  unfold insertSubst
  rw [Fin.addCases_right]

end PresentedDiagram

namespace RawConstellation.WireFusion

variable {iw px py ik pz X : Nat} {x y z t : Term σ}
  (h : R.WireFusion R' S iw px py ik pz X x y z t) (δ : PresentedDiagram R' S)

/-- **A port of the inserted diagram that is where a port of `δ` goes is linkable exactly
when that port is.** -/
theorem insert_linkable_insertPort (p : RayPort δ.presentation.graph) :
    (presentedDiagramOver (h.insertWires δ)).Linkable (δ.insertPort ik pz py p) ↔
      (presentedDiagramOver δ).Linkable p := by
  rw [PresentedDiagram.linkable_iff, PresentedDiagram.linkable_iff]
  show R.RayLinkableAt S ((h.insertMap δ).vertex (δ.insertVertex ik pz p))
      (unfusePos py ik pz (δ.presentation.map.vertex p.vertex) p.position) ↔ _
  rw [h.insert_label_insertVertex]
  exact h.rayLinkableAt_unfuse_iff
    (h.occurs_unfused (δ.presentation.map.vertexDefined p.vertex)).1

/-- **The inserted diagram is saturated exactly when `δ` is**, for ray-injective `δ`, by
#185's criterion: a port that no edge uses and that a link could use comes from one of
`δ`, and conversely. -/
theorem insert_saturated_iff (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (h.insertWires δ)),
        (h.insert_rayInjective_iff δ).mpr hi⟩ : RayInjectiveDiagram (quotientOfRaw R) S) ↔
      RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R') S) := by
  rw [rayInjectiveSaturated_iff_not_linkable, rayInjectiveSaturated_iff_not_linkable]
  constructor
  · intro hsat p hp hl
    exact hsat _ (fun hinc => hp ((h.insert_portIncident_insertPort δ p).mp hinc))
      ((h.insert_linkable_insertPort δ p).mpr hl)
  · intro hsat P hP hl
    rcases h.insert_port_cases δ P with ⟨p, rfl⟩ | ⟨i, hPi⟩ | ⟨i, hv, hx, hy⟩
    · exact hsat p (fun hinc => hP ((h.insert_portIncident_insertPort δ p).mpr hinc))
        ((h.insert_linkable_insertPort δ p).mp hl)
    · exact hP ⟨Fin.natAdd _ i, (h.insert_portUsedBy_new δ P i).mpr hPi⟩
    · have hl' := (PresentedDiagram.linkable_iff (h.insertWires δ) P).mp hl
      rw [hv, h.insert_label_new] at hl'
      exact h.not_rayLinkableAt_wire hx hy hl'

/-! ### Equations -/

include h in
/-- The colour-erased `y'` is the colour-erased `y` with `t` for its variables. -/
theorem underlying_fusedRay :
    Term.underlying (wireFusedRay y t) = Term.subst (fun _ => t) (Term.underlying y) := by
  unfold wireFusedRay
  rw [Term.underlying_subst, PlainTerm.underlying_eq h.plain]

/-- The underlying equation of an old edge. -/
theorem insert_equation_old (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver (h.insertWires δ)).underlyingEquation (Fin.castAdd _ e) =
      ⟨ScopedTerm.fromTerm (δ.insertVertex ik pz (δ.presentation.leftPort e))
          (Term.underlying (unfuseValue ik pz (δ.presentation.map.edge e).source
            (δ.presentation.map.edge e).left.index.val y (δ.presentation.map.edge e).left.value)),
        ScopedTerm.fromTerm (δ.insertVertex ik pz (δ.presentation.rightPort e))
          (Term.underlying (unfuseValue ik pz (δ.presentation.map.edge e).target
            (δ.presentation.map.edge e).right.index.val y
              (δ.presentation.map.edge e).right.value))⟩ := by
  show ScopedEquation.mk (ScopedTerm.fromTerm ((δ.insertGraph ik pz).source (Fin.castAdd _ e))
      (Term.underlying ((h.insertMap δ).edge (Fin.castAdd _ e)).left.value))
    (ScopedTerm.fromTerm ((δ.insertGraph ik pz).target (Fin.castAdd _ e))
      (Term.underlying ((h.insertMap δ).edge (Fin.castAdd _ e)).right.value)) = _
  rw [PresentedDiagram.insertGraph_source_old, PresentedDiagram.insertGraph_target_old,
    h.insert_edge_old, h.unfuseEdge_left_value, h.unfuseEdge_right_value]
  rfl

/-- The underlying equation of an inserted edge: `x` at the wire against `z` at its copy. -/
theorem insert_equation_new (i : Fin (δ.copyCount ik)) :
    (presentedDiagramOver (h.insertWires δ)).underlyingEquation (Fin.natAdd _ i) =
      ⟨ScopedTerm.fromTerm (Fin.natAdd _ i) (Term.underlying x),
        ScopedTerm.fromTerm (Fin.castAdd _ (δ.copy ik i)) (Term.underlying z)⟩ := by
  show ScopedEquation.mk (ScopedTerm.fromTerm ((δ.insertGraph ik pz).source (Fin.natAdd _ i))
      (Term.underlying ((h.insertMap δ).edge (Fin.natAdd _ i)).left.value))
    (ScopedTerm.fromTerm ((δ.insertGraph ik pz).target (Fin.natAdd _ i))
      (Term.underlying ((h.insertMap δ).edge (Fin.natAdd _ i)).right.value)) = _
  rw [PresentedDiagram.insertGraph_source_new, PresentedDiagram.insertGraph_target_new,
    h.insert_edge_new, h.wireEdge_left_value, h.wireEdge_right_value]
  rfl

include h in
/-- **At an end of an old edge, the inserted ray under `insertSubst θ'` is the ray under `θ'`**,
moved to the inserted scopes. -/
theorem insert_end_forward (θ' : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (a : Fin δ.presentation.graph.vertexCount) {j : Nat} (hj : j = δ.presentation.map.vertex a)
    (r : IndexedRay R' j) :
    ScopedTerm.subst (δ.insertSubst ik t θ') (ScopedTerm.fromTerm
        (δ.insertVertex ik pz ⟨a, r.index.val⟩)
        (Term.underlying (unfuseValue ik pz j r.index.val y r.value))) =
      ScopedTerm.mapScope (Fin.castAdd _)
        (ScopedTerm.subst θ' (ScopedTerm.fromTerm a (Term.underlying r.value))) := by
  by_cases hm : j = ik ∧ r.index.val = pz
  · have hm' : δ.presentation.map.vertex a = ik ∧ r.index.val = pz := ⟨hj ▸ hm.1, hm.2⟩
    rw [PresentedDiagram.insertVertex_of_moved (p := ⟨a, r.index.val⟩) hm',
      unfuseValue_of_moved hm]
    have hv : r.value = wireFusedRay y t := by
      have hr := r.rayRef_eq
      obtain ⟨hj1, hj2⟩ := hm
      subst hj1
      rw [hj2] at hr
      exact h.fused_value hr
    rw [hv, h.underlying_fusedRay]
    rw [ScopedTerm.subst_fromTerm_instance (δ.insertSubst ik t θ')
      (w' := Fin.castAdd _ (δ.copy ik (δ.copyIndex ik hm'.1))) (fun _ => t)
      (fun v _ => by
        rw [δ.insertSubst_new ik t, ScopedTerm.subst_fromTerm_mapScope (Fin.castAdd _) _ θ'
          (fun v => δ.insertSubst_old ik t θ' _ v)])]
    rw [ScopedTerm.subst_fromTerm_mapScope (Fin.castAdd _) _ θ'
      (fun v => δ.insertSubst_old ik t θ' _ v), δ.copy_copyIndex]
  · have hm' : ¬ (δ.presentation.map.vertex a = ik ∧ r.index.val = pz) :=
      fun hc => hm ⟨hj ▸ hc.1, hc.2⟩
    rw [PresentedDiagram.insertVertex_of_kept (p := ⟨a, r.index.val⟩) hm',
      unfuseValue_of_kept hm]
    exact ScopedTerm.subst_fromTerm_mapScope (Fin.castAdd _) _ θ'
      (fun v => δ.insertSubst_old ik t θ' a v) _

/-- **A solution of `δ` solves the inserted diagram**, by `insertSubst`: an inserted wire's
`X` takes the value of `t` at its copy, which solves its link `X = t`, and the rays moved to
the wire's `py` keep their values, `y[X := t]` being `y'`. -/
theorem insertWires_satisfied
    (θ' : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ' : ∀ e, ScopedEquation.Satisfied θ' ((presentedDiagramOver δ).underlyingEquation e)) :
    ∀ E, ScopedEquation.Satisfied (δ.insertSubst ik t θ')
      ((presentedDiagramOver (h.insertWires δ)).underlyingEquation E) := by
  intro E
  rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
  · rw [h.insert_equation_old]
    have e1 := h.insert_end_forward δ θ' _ (δ.presentation.map.preservesSource e)
      (δ.presentation.map.edge e).left
    have e2 := h.insert_end_forward δ θ' _ (δ.presentation.map.preservesTarget e)
      (δ.presentation.map.edge e).right
    exact e1.trans ((congrArg (ScopedTerm.mapScope (Fin.castAdd _)) (hθ' e)).trans e2.symm)
  · rw [h.insert_equation_new]
    have hc : ∀ v, ScopedTerm.subst (δ.insertSubst ik t θ')
        (ScopedTerm.fromTerm (Fin.castAdd (δ.copyCount ik) (δ.copy ik i)) v) =
          ScopedTerm.mapScope (Fin.castAdd _)
            (ScopedTerm.subst θ' (ScopedTerm.fromTerm (δ.copy ik i) v)) :=
      ScopedTerm.subst_fromTerm_mapScope (Fin.castAdd _) _ θ'
        (fun v => δ.insertSubst_old ik t θ' _ v)
    have e1 := ScopedTerm.subst_fromTerm_instance (δ.insertSubst ik t θ')
      (w := Fin.natAdd _ i) (w' := Fin.castAdd _ (δ.copy ik i)) (fun _ => t)
      (u := Term.underlying x)
      (fun v _ => by rw [δ.insertSubst_new ik t, hc])
    rw [← h.link_eq] at e1
    exact e1

include h in
/-- **At an end of an old edge, the inserted ray under a solution is the ray under
`restrictSubst`**, once moved back to `δ`'s scopes. The inserted edges' equations, `X = t`
at each wire, carry the value of `y` at a wire to that of `y'` at its copy. -/
theorem insert_end_backward
    (θ : Fin (δ.presentation.graph.vertexCount + δ.copyCount ik) → Nat →
      ScopedTerm σ (Fin (δ.presentation.graph.vertexCount + δ.copyCount ik)))
    (hθ : ∀ i : Fin (δ.copyCount ik), ScopedEquation.Satisfied θ
      ((presentedDiagramOver (h.insertWires δ)).underlyingEquation (Fin.natAdd _ i)))
    (a : Fin δ.presentation.graph.vertexCount) {j : Nat} (hj : j = δ.presentation.map.vertex a)
    (r : IndexedRay R' j) :
    ScopedTerm.substAcross
        (Fin.addCases (motive := fun _ => Nat →
            ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
          (fun b v => .var b v) (fun i v => .var (δ.copy ik i) v))
        (ScopedTerm.subst θ (ScopedTerm.fromTerm (δ.insertVertex ik pz ⟨a, r.index.val⟩)
          (Term.underlying (unfuseValue ik pz j r.index.val y r.value)))) =
      ScopedTerm.subst (δ.restrictSubst ik θ) (ScopedTerm.fromTerm a (Term.underlying r.value)) := by
  by_cases hm : j = ik ∧ r.index.val = pz
  · have hm' : δ.presentation.map.vertex a = ik ∧ r.index.val = pz := ⟨hj ▸ hm.1, hm.2⟩
    rw [PresentedDiagram.insertVertex_of_moved (p := ⟨a, r.index.val⟩) hm',
      unfuseValue_of_moved hm]
    have hv : r.value = wireFusedRay y t := by
      have hr := r.rayRef_eq
      obtain ⟨hj1, hj2⟩ := hm
      subst hj1
      rw [hj2] at hr
      exact h.fused_value hr
    rw [hv, h.underlying_fusedRay]
    have hX : θ (Fin.natAdd _ (δ.copyIndex ik hm'.1)) X = ScopedTerm.subst θ
        (ScopedTerm.fromTerm (Fin.castAdd _ (δ.copy ik (δ.copyIndex ik hm'.1))) t) := by
      have he' := hθ (δ.copyIndex ik hm'.1)
      rw [h.insert_equation_new] at he'
      have he : ScopedTerm.subst θ (ScopedTerm.fromTerm (Fin.natAdd _ (δ.copyIndex ik hm'.1))
          (Term.underlying x)) = ScopedTerm.subst θ (ScopedTerm.fromTerm
            (Fin.castAdd _ (δ.copy ik (δ.copyIndex ik hm'.1)))
            (Term.subst (fun _ => t) (Term.underlying x))) := by
        rw [← h.link_eq]
        exact he'
      exact ScopedTerm.var_eq_of_subst_fromTerm_instance θ t h.x_hasVar.underlying
        (fun v hv => h.x_vars v hv.of_underlying) he
    rw [ScopedTerm.subst_fromTerm_instance θ
      (w' := Fin.castAdd _ (δ.copy ik (δ.copyIndex ik hm'.1))) (fun _ => t)
      (fun v hv => by rw [h.y_vars v hv.of_underlying]; exact hX), δ.copy_copyIndex]
    exact ScopedTerm.substAcross_subst_fromTerm _ θ _ (fun v => rfl) _
  · have hm' : ¬ (δ.presentation.map.vertex a = ik ∧ r.index.val = pz) :=
      fun hc => hm ⟨hj ▸ hc.1, hc.2⟩
    rw [PresentedDiagram.insertVertex_of_kept (p := ⟨a, r.index.val⟩) hm',
      unfuseValue_of_kept hm]
    exact ScopedTerm.substAcross_subst_fromTerm _ θ _ (fun v => rfl) _

/-- **A solution of the inserted diagram gives one of `δ`**, by `restrictSubst`. -/
theorem satisfied_of_insertWires
    (θ : Fin (δ.presentation.graph.vertexCount + δ.copyCount ik) → Nat →
      ScopedTerm σ (Fin (δ.presentation.graph.vertexCount + δ.copyCount ik)))
    (hθ : ∀ E, ScopedEquation.Satisfied θ
      ((presentedDiagramOver (h.insertWires δ)).underlyingEquation E)) :
    ∀ e, ScopedEquation.Satisfied (δ.restrictSubst ik θ)
      ((presentedDiagramOver δ).underlyingEquation e) := by
  intro (e : Fin δ.presentation.graph.edgeCount)
  have he' := hθ (Fin.castAdd _ e)
  rw [h.insert_equation_old] at he'
  have e1 := h.insert_end_backward δ θ (fun i => hθ _) _ (δ.presentation.map.preservesSource e)
    (δ.presentation.map.edge e).left
  have e2 := h.insert_end_backward δ θ (fun i => hθ _) _ (δ.presentation.map.preservesTarget e)
    (δ.presentation.map.edge e).right
  exact e1.symm.trans ((congrArg (ScopedTerm.substAcross
    (Fin.addCases (motive := fun _ => Nat → ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
      (fun b v => .var b v) (fun i v => .var (δ.copy ik i) v))) he').trans e2)

/-- **The inserted diagram is correct exactly when `δ` is.** -/
theorem insert_correct_iff :
    (presentedDiagramOver (h.insertWires δ)).correct2022 ↔ (presentedDiagramOver δ).correct2022 :=
  ⟨fun ⟨θ, hθ⟩ => ⟨_, h.satisfied_of_insertWires δ θ hθ⟩,
    fun ⟨θ', hθ'⟩ => ⟨_, h.insertWires_satisfied δ θ' hθ'⟩⟩

end RawConstellation.WireFusion

end Insert

/-! ### Isomorphisms -/

section Isomorphisms

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **An isomorphism carries the use of a port by an edge.** -/
theorem DiagramOverIsomorphism.portUsedBy_forward {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A} (f : DiagramOverIsomorphism δ ε) {p : RayPort δ.graph}
    {e : Fin δ.graph.edgeCount} (hp : PortUsedBy δ p e) :
    PortUsedBy ε (mapRayPort f.vertex p) (f.edge.forward e) := by
  obtain ⟨hl, hr⟩ | ⟨hl, hr⟩ := f.rayLink e
  · rcases hp with hp | hp
    · exact Or.inl (hl.symm.trans (congrArg (mapRayPort f.vertex) hp))
    · exact Or.inr (hr.symm.trans (congrArg (mapRayPort f.vertex) hp))
  · rcases hp with hp | hp
    · exact Or.inr (hl.symm.trans (congrArg (mapRayPort f.vertex) hp))
    · exact Or.inl (hr.symm.trans (congrArg (mapRayPort f.vertex) hp))

namespace PresentedDiagram

/-- The vertex bijection of an isomorphism of diagrams presented on one raw constellation,
between their graphs. -/
def isoVertex {δ₁ δ₂ : PresentedDiagram R S}
    (ψ : DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂)) :
    IndexBijection (Fin δ₁.presentation.graph.vertexCount) (Fin δ₂.presentation.graph.vertexCount) :=
  ψ.vertex

/-- And its edge bijection. -/
def isoEdge {δ₁ δ₂ : PresentedDiagram R S}
    (ψ : DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂)) :
    IndexBijection (Fin δ₁.presentation.graph.edgeCount) (Fin δ₂.presentation.graph.edgeCount) :=
  ψ.edge

/-- An isomorphism keeps the labels, forward. -/
theorem iso_label_forward {δ₁ δ₂ : PresentedDiagram R S}
    (ψ : DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂))
    (a : Fin δ₁.presentation.graph.vertexCount) :
    δ₂.presentation.map.vertex ((isoVertex ψ).forward a) = δ₁.presentation.map.vertex a :=
  (ψ.starLabel a).symm

/-- And backward. -/
theorem iso_label_backward {δ₁ δ₂ : PresentedDiagram R S}
    (ψ : DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂))
    (b : Fin δ₂.presentation.graph.vertexCount) :
    δ₁.presentation.map.vertex ((isoVertex ψ).backward b) = δ₂.presentation.map.vertex b :=
  (ψ.starLabel _).trans (congrArg δ₂.presentation.map.vertex (ψ.vertex.rightInv b))

/-- An isomorphism carries each edge's ports to those of its image. -/
theorem iso_rayLink {δ₁ δ₂ : PresentedDiagram R S}
    (ψ : DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂))
    (e : Fin δ₁.presentation.graph.edgeCount) :
    SameUndirectedLink (mapRayPort (isoVertex ψ) (δ₁.presentation.leftPort e))
      (mapRayPort (isoVertex ψ) (δ₁.presentation.rightPort e))
      (δ₂.presentation.leftPort ((isoEdge ψ).forward e))
      (δ₂.presentation.rightPort ((isoEdge ψ).forward e)) :=
  ψ.rayLink e

variable {δ₁ δ₂ : PresentedDiagram R' S} (ik pz : Nat)

/-- **The inserted vertices, along a map of the old ones that keeps the labels**: an old
vertex goes where the map sends it, a wire to the wire of the image of its copy. -/
def insertVertexMap (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a) :
    Fin (δ₁.presentation.graph.vertexCount + δ₁.copyCount ik) →
      Fin (δ₂.presentation.graph.vertexCount + δ₂.copyCount ik) :=
  Fin.addCases (motive := fun _ => Fin _) (fun a => Fin.castAdd _ (f a))
    (fun i => Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i))))

variable {ik}

theorem insertVertexMap_old
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (a : Fin δ₁.presentation.graph.vertexCount) :
    insertVertexMap ik f hf (Fin.castAdd _ a) = Fin.castAdd _ (f a) :=
  Fin.addCases_left (motive := fun _ => Fin _) (left := fun a => Fin.castAdd _ (f a))
    (right := fun i => Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i)))) a

theorem insertVertexMap_new
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (i : Fin (δ₁.copyCount ik)) :
    insertVertexMap ik f hf (Fin.natAdd _ i) =
      Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i))) :=
  Fin.addCases_right (motive := fun _ => Fin _) (left := fun a => Fin.castAdd _ (f a))
    (right := fun i => Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i)))) i

/-- **Inserting commutes with the map**: the port a port goes to, moved along the map, is the
port its image goes to. -/
theorem insertVertexMap_insertVertex
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (p : RayPort δ₁.presentation.graph) :
    insertVertexMap ik f hf (δ₁.insertVertex ik pz p) =
      δ₂.insertVertex ik pz ⟨f p.vertex, p.position⟩ := by
  by_cases hm : δ₁.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · have hm' : δ₂.presentation.map.vertex (f p.vertex) = ik ∧ p.position = pz :=
      ⟨(hf _).trans hm.1, hm.2⟩
    rw [insertVertex_of_moved hm, insertVertex_of_moved (p := ⟨f p.vertex, p.position⟩) hm',
      insertVertexMap_new]
    congr 1
    exact δ₂.copyIndex_congr ik _ _ (congrArg f (δ₁.copy_copyIndex ik hm.1))
  · have hm' : ¬ (δ₂.presentation.map.vertex (f p.vertex) = ik ∧ p.position = pz) :=
      fun hc => hm ⟨(hf _).symm.trans hc.1, hc.2⟩
    rw [insertVertex_of_kept hm, insertVertex_of_kept (p := ⟨f p.vertex, p.position⟩) hm',
      insertVertexMap_old]

/-- **And so do the inserted ports.** -/
theorem insertVertexMap_insertPort (py : Nat)
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (p : RayPort δ₁.presentation.graph) :
    (⟨insertVertexMap ik f hf (δ₁.insertPort ik pz py p).vertex,
        (δ₁.insertPort ik pz py p).position⟩ : RayPort (δ₂.insertGraph ik pz)) =
      δ₂.insertPort ik pz py ⟨f p.vertex, p.position⟩ := by
  unfold insertPort
  rw [insertVertexMap_insertVertex pz f hf p]
  simp only [hf]

/-- The inserted edges, along maps of the old vertices and edges. -/
def insertEdgeMap (ik : Nat)
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (g : Fin δ₁.presentation.graph.edgeCount → Fin δ₂.presentation.graph.edgeCount) :
    Fin (δ₁.presentation.graph.edgeCount + δ₁.copyCount ik) →
      Fin (δ₂.presentation.graph.edgeCount + δ₂.copyCount ik) :=
  Fin.addCases (motive := fun _ => Fin _) (fun e => Fin.castAdd _ (g e))
    (fun i => Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i))))

theorem insertEdgeMap_old
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (g : Fin δ₁.presentation.graph.edgeCount → Fin δ₂.presentation.graph.edgeCount)
    (e : Fin δ₁.presentation.graph.edgeCount) :
    insertEdgeMap ik f hf g (Fin.castAdd _ e) = Fin.castAdd _ (g e) :=
  Fin.addCases_left (motive := fun _ => Fin _) (left := fun e => Fin.castAdd _ (g e))
    (right := fun i => Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i)))) e

theorem insertEdgeMap_new
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (g : Fin δ₁.presentation.graph.edgeCount → Fin δ₂.presentation.graph.edgeCount)
    (i : Fin (δ₁.copyCount ik)) :
    insertEdgeMap ik f hf g (Fin.natAdd _ i) =
      Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i))) :=
  Fin.addCases_right (motive := fun _ => Fin _) (left := fun e => Fin.castAdd _ (g e))
    (right := fun i => Fin.natAdd _ (δ₂.copyIndex ik ((hf _).trans (δ₁.copy_label ik i)))) i

/-- Maps of the old vertices and edges that are inverse give inverse maps of the inserted
ones. -/
theorem insertVertexMap_inverse
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (f' : Fin δ₂.presentation.graph.vertexCount → Fin δ₁.presentation.graph.vertexCount)
    (hf' : ∀ b, δ₁.presentation.map.vertex (f' b) = δ₂.presentation.map.vertex b)
    (hinv : ∀ a, f' (f a) = a) (V : Fin (δ₁.presentation.graph.vertexCount + δ₁.copyCount ik)) :
    insertVertexMap ik f' hf' (insertVertexMap ik f hf V) = V := by
  rcases Fin.castAdd_or_natAdd V with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · rw [insertVertexMap_old, insertVertexMap_old, hinv]
  · rw [insertVertexMap_new, insertVertexMap_new]
    congr 1
    rw [← δ₁.copyIndex_copy ik i]
    refine δ₁.copyIndex_congr ik _ _ ?_
    rw [δ₂.copy_copyIndex, hinv, δ₁.copyIndex_copy]

theorem insertEdgeMap_inverse
    (f : Fin δ₁.presentation.graph.vertexCount → Fin δ₂.presentation.graph.vertexCount)
    (hf : ∀ a, δ₂.presentation.map.vertex (f a) = δ₁.presentation.map.vertex a)
    (f' : Fin δ₂.presentation.graph.vertexCount → Fin δ₁.presentation.graph.vertexCount)
    (hf' : ∀ b, δ₁.presentation.map.vertex (f' b) = δ₂.presentation.map.vertex b)
    (hinv : ∀ a, f' (f a) = a)
    (g : Fin δ₁.presentation.graph.edgeCount → Fin δ₂.presentation.graph.edgeCount)
    (g' : Fin δ₂.presentation.graph.edgeCount → Fin δ₁.presentation.graph.edgeCount)
    (ginv : ∀ e, g' (g e) = e) (E : Fin (δ₁.presentation.graph.edgeCount + δ₁.copyCount ik)) :
    insertEdgeMap ik f' hf' g' (insertEdgeMap ik f hf g E) = E := by
  rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
  · rw [insertEdgeMap_old, insertEdgeMap_old, ginv]
  · rw [insertEdgeMap_new, insertEdgeMap_new]
    congr 1
    rw [← δ₁.copyIndex_copy ik i]
    refine δ₁.copyIndex_congr ik _ _ ?_
    rw [δ₂.copy_copyIndex, hinv, δ₁.copyIndex_copy]

end PresentedDiagram

namespace RawConstellation.WireFusion

variable {iw px py ik pz X : Nat} {x y z t : Term σ}
  (h : R.WireFusion R' S iw px py ik pz X x y z t)

/-- **Isomorphic diagrams over `R'` have isomorphic inserted diagrams**: an old vertex goes
where the isomorphism sends it, a wire to the wire of the image of its copy, and edges
likewise. -/
noncomputable def insertIsomorphism {δ₁ δ₂ : PresentedDiagram R' S}
    (ψ : DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂)) :
    DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)) where
  vertex :=
    { forward := PresentedDiagram.insertVertexMap (δ₁ := δ₁) (δ₂ := δ₂) ik (PresentedDiagram.isoVertex ψ).forward
        (PresentedDiagram.iso_label_forward ψ)
      backward := PresentedDiagram.insertVertexMap (δ₁ := δ₂) (δ₂ := δ₁) ik (PresentedDiagram.isoVertex ψ).backward
        (PresentedDiagram.iso_label_backward ψ)
      leftInv := PresentedDiagram.insertVertexMap_inverse _ _ _ _ (PresentedDiagram.isoVertex ψ).leftInv
      rightInv := PresentedDiagram.insertVertexMap_inverse _ _ _ _ (PresentedDiagram.isoVertex ψ).rightInv }
  edge :=
    { forward := PresentedDiagram.insertEdgeMap (δ₁ := δ₁) (δ₂ := δ₂) ik (PresentedDiagram.isoVertex ψ).forward
        (PresentedDiagram.iso_label_forward ψ) (PresentedDiagram.isoEdge ψ).forward
      backward := PresentedDiagram.insertEdgeMap (δ₁ := δ₂) (δ₂ := δ₁) ik (PresentedDiagram.isoVertex ψ).backward
        (PresentedDiagram.iso_label_backward ψ) (PresentedDiagram.isoEdge ψ).backward
      leftInv := PresentedDiagram.insertEdgeMap_inverse _ _ _ _ (PresentedDiagram.isoVertex ψ).leftInv _ _
        (PresentedDiagram.isoEdge ψ).leftInv
      rightInv := PresentedDiagram.insertEdgeMap_inverse _ _ _ _ (PresentedDiagram.isoVertex ψ).rightInv _ _
        (PresentedDiagram.isoEdge ψ).rightInv }
  starLabel V := by
    show (h.insertMap δ₁).vertex V = (h.insertMap δ₂).vertex
      (PresentedDiagram.insertVertexMap (δ₁ := δ₁) (δ₂ := δ₂) ik (PresentedDiagram.isoVertex ψ).forward
        (PresentedDiagram.iso_label_forward ψ) V)
    rcases Fin.castAdd_or_natAdd V with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · rw [PresentedDiagram.insertVertexMap_old, h.insert_label_old, h.insert_label_old]
      exact (PresentedDiagram.iso_label_forward ψ a).symm
    · rw [PresentedDiagram.insertVertexMap_new, h.insert_label_new, h.insert_label_new]
  rayLink E := by
    show SameUndirectedLink
      (mapRayPort _ ((h.insertPresentation δ₁).leftPort E))
      (mapRayPort _ ((h.insertPresentation δ₁).rightPort E))
      ((h.insertPresentation δ₂).leftPort (PresentedDiagram.insertEdgeMap (δ₁ := δ₁) (δ₂ := δ₂)
        ik (PresentedDiagram.isoVertex ψ).forward (PresentedDiagram.iso_label_forward ψ) (PresentedDiagram.isoEdge ψ).forward E))
      ((h.insertPresentation δ₂).rightPort (PresentedDiagram.insertEdgeMap (δ₁ := δ₁) (δ₂ := δ₂)
        ik (PresentedDiagram.isoVertex ψ).forward (PresentedDiagram.iso_label_forward ψ) (PresentedDiagram.isoEdge ψ).forward E))
    rcases Fin.castAdd_or_natAdd E with ⟨e, rfl⟩ | ⟨i, rfl⟩
    · rw [PresentedDiagram.insertEdgeMap_old, h.insert_leftPort_old, h.insert_rightPort_old,
        h.insert_leftPort_old, h.insert_rightPort_old]
      unfold mapRayPort
      simp only
      rw [PresentedDiagram.insertVertexMap_insertPort, PresentedDiagram.insertVertexMap_insertPort]
      exact SameUndirectedLink.map (δ₂.insertPort ik pz py) (PresentedDiagram.iso_rayLink ψ e)
    · rw [PresentedDiagram.insertEdgeMap_new, h.insert_leftPort_new, h.insert_rightPort_new,
        h.insert_leftPort_new, h.insert_rightPort_new]
      unfold mapRayPort
      simp only
      rw [PresentedDiagram.insertVertexMap_new, PresentedDiagram.insertVertexMap_old,
        δ₂.copy_copyIndex]
      exact SameUndirectedLink.refl _ _

/-! ### Restricting an isomorphism of inserted diagrams -/

variable (δ : PresentedDiagram R' S)

/-- An old vertex is not labelled `iw`: `R'` has no star there. -/
theorem insert_label_old_ne (a : Fin δ.presentation.graph.vertexCount) :
    (h.insertMap δ).vertex (Fin.castAdd _ a) ≠ iw := by
  rw [h.insert_label_old]
  exact (h.occurs_unfused (δ.presentation.map.vertexDefined a)).1

/-- **A vertex not labelled `iw` is old.** -/
theorem insert_val_lt (V : Fin (δ.presentation.graph.vertexCount + δ.copyCount ik))
    (hV : (h.insertMap δ).vertex V ≠ iw) : V.val < δ.presentation.graph.vertexCount := by
  rcases Fin.castAdd_or_natAdd V with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · rw [Fin.val_castAdd]
    exact a.isLt
  · rw [h.insert_label_new] at hV
    exact absurd rfl hV

/-- **No end of an old edge is at an inserted wire's `px`**, by labels: the ports of `δ` go to
ports labelled `iw` only at `py`. -/
theorem insert_insertPort_not_wire (p : RayPort δ.presentation.graph) :
    ¬ ((h.insertMap δ).vertex (δ.insertPort ik pz py p).vertex = iw ∧
      (δ.insertPort ik pz py p).position = px) := by
  rintro ⟨hl, hp⟩
  have hl' : (h.insertMap δ).vertex (δ.insertVertex ik pz p) = iw := hl
  have hp' : unfusePos py ik pz (δ.presentation.map.vertex p.vertex) p.position = px := hp
  rw [h.insert_label_insertVertex] at hl'
  by_cases hm : δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · rw [unfusePos_of_moved hm] at hp'
    exact h.pxy hp'.symm
  · rw [unfuseOcc_of_kept hm] at hl'
    exact (h.occurs_unfused (δ.presentation.map.vertexDefined p.vertex)).1 hl'

variable {δ}

/-- **The wire of a copy goes to the wire of its image**, under an isomorphism of the
inserted diagrams that sends the copy to an old vertex: the inserted edge at the copy's
`pz` goes to an edge at the image's `pz`, which only the image's inserted edge uses. -/
theorem iso_wire {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (i : Fin (δ₁.copyCount ik)) (b : Fin δ₂.presentation.graph.vertexCount)
    (hb : (PresentedDiagram.isoVertex Φ).forward (Fin.castAdd _ (δ₁.copy ik i)) = Fin.castAdd _ b)
    (hbk : δ₂.presentation.map.vertex b = ik) :
    (PresentedDiagram.isoVertex Φ).forward (Fin.natAdd _ i) =
      Fin.natAdd _ (δ₂.copyIndex ik hbk) := by
  have k := PresentedDiagram.iso_rayLink Φ (Fin.natAdd _ i)
  have hl : (h.insertPresentation δ₁).leftPort (Fin.natAdd _ i) = ⟨Fin.natAdd _ i, px⟩ :=
    h.insert_leftPort_new δ₁ i
  have hr : (h.insertPresentation δ₁).rightPort (Fin.natAdd _ i) =
      ⟨Fin.castAdd _ (δ₁.copy ik i), pz⟩ := h.insert_rightPort_new δ₁ i
  change SameUndirectedLink (mapRayPort _ ((h.insertPresentation δ₁).leftPort (Fin.natAdd _ i)))
    (mapRayPort _ ((h.insertPresentation δ₁).rightPort (Fin.natAdd _ i)))
    ((h.insertPresentation δ₂).leftPort ((PresentedDiagram.isoEdge Φ).forward (Fin.natAdd _ i)))
    ((h.insertPresentation δ₂).rightPort ((PresentedDiagram.isoEdge Φ).forward
      (Fin.natAdd _ i))) at k
  rw [hl, hr] at k
  unfold mapRayPort at k
  simp only at k
  rw [hb] at k
  have hwire : (h.insertMap δ₂).vertex ((PresentedDiagram.isoVertex Φ).forward (Fin.natAdd _ i)) =
      iw := by
    rw [PresentedDiagram.iso_label_forward Φ (Fin.natAdd _ i)]
    exact h.insert_label_new δ₁ i
  rcases Fin.castAdd_or_natAdd ((PresentedDiagram.isoEdge Φ).forward (Fin.natAdd _ i)) with
    ⟨f, hf⟩ | ⟨j, hj⟩
  · rw [hf, h.insert_leftPort_old, h.insert_rightPort_old] at k
    have hne := PresentedDiagram.insertPort_ne_new_right (δ := δ₂) (py := py) (ik := ik) (pz := pz)
    rcases k with ⟨-, k⟩ | ⟨-, k⟩
    · exact (hne _ (δ₂.copyIndex ik hbk) (by rw [δ₂.copy_copyIndex]; exact k.symm)).elim
    · exact (hne _ (δ₂.copyIndex ik hbk) (by rw [δ₂.copy_copyIndex]; exact k.symm)).elim
  · rw [hj, h.insert_leftPort_new, h.insert_rightPort_new] at k
    rcases k with ⟨k1, k2⟩ | ⟨k1, -⟩
    · have hv : (PresentedDiagram.isoVertex Φ).forward (Fin.natAdd _ i) = Fin.natAdd _ j :=
        congrArg RayPort.vertex k1
      have hbj : b = δ₂.copy ik j := Fin.castAdd_injective' (congrArg RayPort.vertex k2)
      rw [hv]
      congr 1
      rw [← δ₂.copyIndex_copy ik j]
      exact δ₂.copyIndex_congr ik _ _ hbj.symm
    · have hv : (PresentedDiagram.isoVertex Φ).forward (Fin.natAdd _ i) =
          Fin.castAdd _ (δ₂.copy ik j) := congrArg RayPort.vertex k1
      rw [hv, h.insert_label_old, δ₂.copy_label] at hwire
      exact (h.ne hwire.symm).elim

/-- The old vertex an old vertex goes to. -/
noncomputable def isoOldVertex {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (a : Fin δ₁.presentation.graph.vertexCount) : Fin δ₂.presentation.graph.vertexCount :=
  ⟨((PresentedDiagram.isoVertex Φ).forward (Fin.castAdd _ a)).val, h.insert_val_lt δ₂ _ (by
    rw [PresentedDiagram.iso_label_forward Φ]
    exact h.insert_label_old_ne δ₁ a)⟩

theorem castAdd_isoOldVertex {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (a : Fin δ₁.presentation.graph.vertexCount) :
    Fin.castAdd _ (h.isoOldVertex Φ a) = (PresentedDiagram.isoVertex Φ).forward (Fin.castAdd _ a) :=
  Fin.ext rfl

theorem isoOldVertex_label {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (a : Fin δ₁.presentation.graph.vertexCount) :
    δ₂.presentation.map.vertex (h.isoOldVertex Φ a) = δ₁.presentation.map.vertex a := by
  rw [← h.insert_label_old δ₂, h.castAdd_isoOldVertex, PresentedDiagram.iso_label_forward Φ,
    h.insert_label_old]

/-- **Inserting commutes with the isomorphism**, on the ports of `δ₁`. -/
theorem iso_insertPort {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (p : RayPort δ₁.presentation.graph) :
    mapRayPort (PresentedDiagram.isoVertex Φ) (δ₁.insertPort ik pz py p) =
      δ₂.insertPort ik pz py ⟨h.isoOldVertex Φ p.vertex, p.position⟩ := by
  unfold mapRayPort PresentedDiagram.insertPort
  rw [h.isoOldVertex_label]
  congr 1
  show (PresentedDiagram.isoVertex Φ).forward (δ₁.insertVertex ik pz p) = _
  by_cases hm : δ₁.presentation.map.vertex p.vertex = ik ∧ p.position = pz
  · have hm' : δ₂.presentation.map.vertex (h.isoOldVertex Φ p.vertex) = ik ∧ p.position = pz :=
      ⟨(h.isoOldVertex_label Φ _).trans hm.1, hm.2⟩
    rw [PresentedDiagram.insertVertex_of_moved hm,
      PresentedDiagram.insertVertex_of_moved (p := ⟨h.isoOldVertex Φ p.vertex, p.position⟩) hm']
    have hb : (PresentedDiagram.isoVertex Φ).forward
        (Fin.castAdd _ (δ₁.copy ik (δ₁.copyIndex ik hm.1))) =
          Fin.castAdd _ (h.isoOldVertex Φ p.vertex) := by
      rw [δ₁.copy_copyIndex, h.castAdd_isoOldVertex]
    rw [h.iso_wire Φ _ _ hb hm'.1]
  · have hm' : ¬ (δ₂.presentation.map.vertex (h.isoOldVertex Φ p.vertex) = ik ∧
        p.position = pz) := fun hc => hm ⟨(h.isoOldVertex_label Φ _).symm.trans hc.1, hc.2⟩
    rw [PresentedDiagram.insertVertex_of_kept hm,
      PresentedDiagram.insertVertex_of_kept (p := ⟨h.isoOldVertex Φ p.vertex, p.position⟩) hm',
      h.castAdd_isoOldVertex]

/-- **An old edge goes to an old edge**: its ends are not at a wire's `px`, and every inserted
edge has an end there. -/
theorem iso_val_lt_edge {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (e : Fin δ₁.presentation.graph.edgeCount) :
    ((PresentedDiagram.isoEdge Φ).forward (Fin.castAdd _ e)).val < δ₂.presentation.graph.edgeCount := by
  rcases Fin.castAdd_or_natAdd ((PresentedDiagram.isoEdge Φ).forward (Fin.castAdd _ e)) with
    ⟨f, hf⟩ | ⟨j, hj⟩
  · rw [hf, Fin.val_castAdd]
    exact f.isLt
  · exfalso
    have k := PresentedDiagram.iso_rayLink Φ (Fin.castAdd _ e)
    change SameUndirectedLink (mapRayPort _ ((h.insertPresentation δ₁).leftPort (Fin.castAdd _ e)))
      (mapRayPort _ ((h.insertPresentation δ₁).rightPort (Fin.castAdd _ e)))
      ((h.insertPresentation δ₂).leftPort ((PresentedDiagram.isoEdge Φ).forward (Fin.castAdd _ e)))
      ((h.insertPresentation δ₂).rightPort ((PresentedDiagram.isoEdge Φ).forward
        (Fin.castAdd _ e))) at k
    rw [hj, h.insert_leftPort_old, h.insert_rightPort_old, h.insert_leftPort_new,
      h.insert_rightPort_new, h.iso_insertPort Φ, h.iso_insertPort Φ] at k
    have hw : ∀ p, δ₂.insertPort ik pz py p ≠ ⟨Fin.natAdd _ j, px⟩ := fun p hp =>
      h.insert_insertPort_not_wire δ₂ p ⟨by rw [hp]; exact h.insert_label_new δ₂ j,
        by rw [hp]⟩
    rcases k with ⟨k, -⟩ | ⟨-, k⟩
    · exact hw _ k
    · exact hw _ k

/-- The old edge an old edge goes to. -/
noncomputable def isoOldEdge {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (e : Fin δ₁.presentation.graph.edgeCount) : Fin δ₂.presentation.graph.edgeCount :=
  ⟨((PresentedDiagram.isoEdge Φ).forward (Fin.castAdd _ e)).val, h.iso_val_lt_edge Φ e⟩

theorem castAdd_isoOldEdge {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (e : Fin δ₁.presentation.graph.edgeCount) :
    Fin.castAdd _ (h.isoOldEdge Φ e) = (PresentedDiagram.isoEdge Φ).forward (Fin.castAdd _ e) :=
  Fin.ext rfl

theorem isoOldVertex_symm {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (a : Fin δ₁.presentation.graph.vertexCount) :
    h.isoOldVertex Φ.symm (h.isoOldVertex Φ a) = a := by
  apply Fin.castAdd_injective' (m := δ₁.copyCount ik)
  rw [h.castAdd_isoOldVertex, h.castAdd_isoOldVertex]
  exact (PresentedDiagram.isoVertex Φ).leftInv _

theorem isoOldEdge_symm {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂)))
    (e : Fin δ₁.presentation.graph.edgeCount) :
    h.isoOldEdge Φ.symm (h.isoOldEdge Φ e) = e := by
  apply Fin.castAdd_injective' (m := δ₁.copyCount ik)
  rw [h.castAdd_isoOldEdge, h.castAdd_isoOldEdge]
  exact (PresentedDiagram.isoEdge Φ).leftInv _

/-- **An isomorphism of the inserted diagrams restricts to one of the diagrams**: it sends old
vertices and edges to old ones, and commutes with inserting. So inserting the wires is
injective on isomorphism classes. -/
noncomputable def isoRestrict {δ₁ δ₂ : PresentedDiagram R' S}
    (Φ : DiagramOverIsomorphism (presentedDiagramOver (h.insertWires δ₁))
      (presentedDiagramOver (h.insertWires δ₂))) :
    DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂) where
  vertex :=
    { forward := h.isoOldVertex Φ
      backward := h.isoOldVertex Φ.symm
      leftInv := h.isoOldVertex_symm Φ
      rightInv := h.isoOldVertex_symm Φ.symm }
  edge :=
    { forward := h.isoOldEdge Φ
      backward := h.isoOldEdge Φ.symm
      leftInv := h.isoOldEdge_symm Φ
      rightInv := h.isoOldEdge_symm Φ.symm }
  starLabel a := (h.isoOldVertex_label Φ a).symm
  rayLink := fun (e : Fin δ₁.presentation.graph.edgeCount) => by
    show SameUndirectedLink (mapRayPort _ (δ₁.presentation.leftPort e))
      (mapRayPort _ (δ₁.presentation.rightPort e)) (δ₂.presentation.leftPort (h.isoOldEdge Φ e))
      (δ₂.presentation.rightPort (h.isoOldEdge Φ e))
    have k := PresentedDiagram.iso_rayLink Φ (Fin.castAdd _ e)
    change SameUndirectedLink (mapRayPort _ ((h.insertPresentation δ₁).leftPort (Fin.castAdd _ e)))
      (mapRayPort _ ((h.insertPresentation δ₁).rightPort (Fin.castAdd _ e)))
      ((h.insertPresentation δ₂).leftPort ((PresentedDiagram.isoEdge Φ).forward (Fin.castAdd _ e)))
      ((h.insertPresentation δ₂).rightPort ((PresentedDiagram.isoEdge Φ).forward
        (Fin.castAdd _ e))) at k
    rw [← h.castAdd_isoOldEdge, h.insert_leftPort_old, h.insert_rightPort_old,
      h.insert_leftPort_old, h.insert_rightPort_old, h.iso_insertPort Φ, h.iso_insertPort Φ] at k
    exact SameUndirectedLink.of_map (f := δ₂.insertPort ik pz py)
      (fun _ _ e => PresentedDiagram.insertPort_injective e) k

end RawConstellation.WireFusion

end Isomorphisms

/-! ## Contracting the wires

In a ray-injective saturated diagram over `R`, every copy of the wire is joined at `px` to a
copy of the partner at `pz`, and every copy of the partner at `pz` to a copy of the wire
(`xEdge`, `zEdge`): those ports are linkable, so used by an edge, which is unique, and its
other end is at the ray's only partner. Contracting each such edge gives a diagram over `R'`
(`contractWires`), whose inserted diagram is the original one (`insertContractIsomorphism`). -/

section Contract

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- An edge uses a port, on the presentation's own graph: `PortUsedBy` on it, by definition. -/
def PresentedDiagram.PortUsed (δ : PresentedDiagram R S) (p : RayPort δ.presentation.graph)
    (e : Fin δ.presentation.graph.edgeCount) : Prop :=
  δ.presentation.leftPort e = p ∨ δ.presentation.rightPort e = p

theorem PresentedDiagram.portUsedBy_iff (δ : PresentedDiagram R S) (p : RayPort δ.presentation.graph)
    (e : Fin δ.presentation.graph.edgeCount) :
    δ.PortUsed p e ↔ δ.PortUsed p e :=
  Iff.rfl

/-- The other end of an edge, from one of its ports. -/
def PresentedDiagram.otherPort (δ : PresentedDiagram R S) (e : Fin δ.presentation.graph.edgeCount)
    (p : RayPort δ.presentation.graph) : RayPort δ.presentation.graph :=
  if δ.presentation.leftPort e = p then δ.presentation.rightPort e else δ.presentation.leftPort e

theorem PresentedDiagram.otherPort_spec (δ : PresentedDiagram R S)
    {e : Fin δ.presentation.graph.edgeCount} {p : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) :
    (δ.presentation.leftPort e = p ∧ δ.presentation.rightPort e = δ.otherPort e p) ∨
      (δ.presentation.rightPort e = p ∧ δ.presentation.leftPort e = δ.otherPort e p) := by
  unfold PresentedDiagram.otherPort
  by_cases hl : δ.presentation.leftPort e = p
  · rw [ite_eq_left hl]
    exact .inl ⟨hl, rfl⟩
  · rw [ite_eq_right hl]
    exact .inr ⟨hp.resolve_left hl, rfl⟩

/-- The ray at an edge's left end. -/
theorem PresentedDiagram.ref_leftPort (δ : PresentedDiagram R S)
    (e : Fin δ.presentation.graph.edgeCount) :
    R.rayRef (δ.presentation.map.vertex (δ.presentation.leftPort e).vertex)
      (δ.presentation.leftPort e).position = some (δ.presentation.map.edge e).left.value :=
  (congrArg (fun j => R.rayRef j (δ.presentation.map.edge e).left.index.val)
    (δ.presentation.map.preservesSource e)).symm.trans (δ.presentation.map.edge e).left.rayRef_eq

theorem PresentedDiagram.ref_rightPort (δ : PresentedDiagram R S)
    (e : Fin δ.presentation.graph.edgeCount) :
    R.rayRef (δ.presentation.map.vertex (δ.presentation.rightPort e).vertex)
      (δ.presentation.rightPort e).position = some (δ.presentation.map.edge e).right.value :=
  (congrArg (fun j => R.rayRef j (δ.presentation.map.edge e).right.index.val)
    (δ.presentation.map.preservesTarget e)).symm.trans (δ.presentation.map.edge e).right.rayRef_eq

/-- **An edge links the ray at one of its ports to the ray at its other end.** -/
theorem PresentedDiagram.dual_otherPort (δ : PresentedDiagram R S)
    {e : Fin δ.presentation.graph.edgeCount} {p : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) :
    ∃ v w, R.rayRef (δ.presentation.map.vertex p.vertex) p.position = some v ∧
      R.rayRef (δ.presentation.map.vertex (δ.otherPort e p).vertex) (δ.otherPort e p).position =
        some w ∧ Dual S v w := by
  rcases δ.otherPort_spec hp with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · rw [← hr, ← hl]
    exact ⟨_, _, δ.ref_leftPort e, δ.ref_rightPort e, (δ.presentation.map.edge e).dual⟩
  · rw [← hl, ← hr]
    exact ⟨_, _, δ.ref_rightPort e, δ.ref_leftPort e, (δ.presentation.map.edge e).dual.symm⟩

/-- **The ports of an edge differ.** -/
theorem PresentedDiagram.otherPort_ne (δ : PresentedDiagram R S)
    {e : Fin δ.presentation.graph.edgeCount} {p : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) : δ.otherPort e p ≠ p := by
  intro he
  rcases δ.otherPort_spec hp with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact δ.rayLinksSimple.1 e (hl.trans (he.symm.trans hr.symm))
  · exact δ.rayLinksSimple.1 e (hl.trans (he.trans hr.symm))

/-- **The other port of the other port is the port.** -/
theorem PresentedDiagram.otherPort_otherPort (δ : PresentedDiagram R S)
    {e : Fin δ.presentation.graph.edgeCount} {p : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) :
    δ.PortUsed (δ.otherPort e p) e ∧ δ.otherPort e (δ.otherPort e p) = p := by
  have hne := δ.otherPort_ne hp
  rcases δ.otherPort_spec hp with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · refine ⟨.inr hr, ?_⟩
    show (if δ.presentation.leftPort e = δ.otherPort e p then δ.presentation.rightPort e
      else δ.presentation.leftPort e) = p
    rw [ite_eq_right (fun h' => hne (h'.symm.trans hl))]
    exact hl
  · refine ⟨.inl hl, ?_⟩
    show (if δ.presentation.leftPort e = δ.otherPort e p then δ.presentation.rightPort e
      else δ.presentation.leftPort e) = p
    rw [ite_eq_left hl]
    exact hr

/-- **An edge that uses a port and its other port uses those two ports**, so another edge
using both is the same up to orientation. -/
theorem PresentedDiagram.portUsedBy_iff_otherPort (δ : PresentedDiagram R S)
    {e : Fin δ.presentation.graph.edgeCount} {p q : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) :
    δ.PortUsed q e ↔ q = p ∨ q = δ.otherPort e p := by
  constructor
  · intro hq
    rcases δ.otherPort_spec hp with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> rcases hq with hq | hq
    · exact .inl (hq.symm.trans hl)
    · exact .inr (hq.symm.trans hr)
    · exact .inr (hq.symm.trans hl)
    · exact .inl (hq.symm.trans hr)
  · rintro (rfl | rfl)
    · exact hp
    · exact (δ.otherPort_otherPort hp).1

namespace RawConstellation.WireFusion

variable {iw px py ik pz X : Nat} {x y z t : Term σ}
  (h : R.WireFusion R' S iw px py ik pz X x y z t)

include h in
/-- `x` is linkable. -/
theorem rayLinkableAt_x : R.RayLinkableAt S iw px :=
  RawConstellation.rayLinkableAt_iff_refs.mpr ⟨x, h.x_ref, (ik, pz), z, h.z_ref, h.link⟩

include h in
/-- `z` is linkable. -/
theorem rayLinkableAt_z : R.RayLinkableAt S ik pz :=
  RawConstellation.rayLinkableAt_iff_refs.mpr ⟨z, h.z_ref, (iw, px), x, h.x_ref, h.link.symm⟩

variable (δ : PresentedDiagram R S) (hi : DiagramRayInjective (presentedDiagramOver δ))
  (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
    RayInjectiveDiagram (quotientOfRaw R) S))

include hsat in
/-- **In a saturated diagram, a linkable port is used.** -/
theorem incident_of_linkable (p : RayPort δ.presentation.graph)
    (hl : R.RayLinkableAt S (δ.presentation.map.vertex p.vertex) p.position) :
    PortIncident (presentedDiagramOver δ) p :=
  Classical.byContradiction fun hp =>
    (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat p hp ((δ.linkable_iff p).mpr hl)

/-- **The edge at a copy of the wire's `px`.** -/
noncomputable def xEdge {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) : Fin δ.presentation.graph.edgeCount :=
  Classical.choose (incident_of_linkable δ hi hsat ⟨v, px⟩ (by rw [hv]; exact h.rayLinkableAt_x))

theorem xEdge_spec {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    δ.PortUsed ⟨v, px⟩ (h.xEdge δ hi hsat hv) :=
  Classical.choose_spec (incident_of_linkable δ hi hsat ⟨v, px⟩ (by rw [hv]; exact h.rayLinkableAt_x))

/-- **The edge at a copy of the partner's `pz`.** -/
noncomputable def zEdge {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) : Fin δ.presentation.graph.edgeCount :=
  Classical.choose (incident_of_linkable δ hi hsat ⟨u, pz⟩ (by rw [hu]; exact h.rayLinkableAt_z))

theorem zEdge_spec {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) :
    δ.PortUsed ⟨u, pz⟩ (h.zEdge δ hi hsat hu) :=
  Classical.choose_spec (incident_of_linkable δ hi hsat ⟨u, pz⟩ (by rw [hu]; exact h.rayLinkableAt_z))

include h in
/-- **The other end of an edge at a copy of `x` is a copy of `z`**: `z` is `x`'s only
partner. -/
theorem otherPort_x {e : Fin δ.presentation.graph.edgeCount} {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) (he : δ.PortUsed ⟨v, px⟩ e) :
    δ.presentation.map.vertex (δ.otherPort e ⟨v, px⟩).vertex = ik ∧
      (δ.otherPort e ⟨v, px⟩).position = pz := by
  obtain ⟨u, w, hu, hw, hd⟩ := δ.dual_otherPort he
  simp only [hv] at hu
  have hux : u = x := Option.some.inj (hu.symm.trans h.x_ref)
  subst hux
  have := h.x_partner (a := (_, _)) hw hd
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

include h in
/-- **The other end of an edge at a copy of `z` is a copy of `x`.** -/
theorem otherPort_z {e : Fin δ.presentation.graph.edgeCount} {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) (he : δ.PortUsed ⟨u, pz⟩ e) :
    δ.presentation.map.vertex (δ.otherPort e ⟨u, pz⟩).vertex = iw ∧
      (δ.otherPort e ⟨u, pz⟩).position = px := by
  obtain ⟨v, w, hv, hw, hd⟩ := δ.dual_otherPort he
  simp only [hu] at hv
  have hvz : v = z := Option.some.inj (hv.symm.trans h.z_ref)
  subst hvz
  have := h.z_partner (a := (_, _)) hw hd
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The copy of the partner a copy of the wire is joined to.** -/
noncomputable def partnerOf {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) : Fin δ.presentation.graph.vertexCount :=
  (δ.otherPort (h.xEdge δ hi hsat hv) ⟨v, px⟩).vertex

theorem partnerOf_label {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    δ.presentation.map.vertex (h.partnerOf δ hi hsat hv) = ik :=
  (h.otherPort_x δ hv (h.xEdge_spec δ hi hsat hv)).1

/-- **The copy of the wire a copy of the partner is joined to.** -/
noncomputable def wireOf {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) : Fin δ.presentation.graph.vertexCount :=
  (δ.otherPort (h.zEdge δ hi hsat hu) ⟨u, pz⟩).vertex

theorem wireOf_label {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) :
    δ.presentation.map.vertex (h.wireOf δ hi hsat hu) = iw :=
  (h.otherPort_z δ hu (h.zEdge_spec δ hi hsat hu)).1

theorem otherPort_xEdge {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    δ.otherPort (h.xEdge δ hi hsat hv) ⟨v, px⟩ = ⟨h.partnerOf δ hi hsat hv, pz⟩ :=
  RayPort.ext rfl (h.otherPort_x δ hv (h.xEdge_spec δ hi hsat hv)).2

theorem otherPort_zEdge {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) :
    δ.otherPort (h.zEdge δ hi hsat hu) ⟨u, pz⟩ = ⟨h.wireOf δ hi hsat hu, px⟩ :=
  RayPort.ext rfl (h.otherPort_z δ hu (h.zEdge_spec δ hi hsat hu)).2

/-- **The edge at a wire's `px` is the edge at its partner's `pz`.** -/
theorem zEdge_partnerOf {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    h.zEdge δ hi hsat (h.partnerOf_label δ hi hsat hv) = h.xEdge δ hi hsat hv := by
  have h1 := h.zEdge_spec δ hi hsat (h.partnerOf_label δ hi hsat hv)
  have h2 : δ.PortUsed ⟨h.partnerOf δ hi hsat hv, pz⟩ (h.xEdge δ hi hsat hv) := by
    have k := (δ.otherPort_otherPort (h.xEdge_spec δ hi hsat hv)).1
    rw [h.otherPort_xEdge δ hi hsat hv] at k
    exact k
  exact hi _ _ _ h1 h2

theorem wireOf_partnerOf {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    h.wireOf δ hi hsat (h.partnerOf_label δ hi hsat hv) = v := by
  have k := h.otherPort_zEdge δ hi hsat (h.partnerOf_label δ hi hsat hv)
  rw [h.zEdge_partnerOf δ hi hsat hv, ← h.otherPort_xEdge δ hi hsat hv,
    (δ.otherPort_otherPort (h.xEdge_spec δ hi hsat hv)).2] at k
  exact (congrArg RayPort.vertex k).symm

theorem xEdge_wireOf {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) :
    h.xEdge δ hi hsat (h.wireOf_label δ hi hsat hu) = h.zEdge δ hi hsat hu := by
  have h1 := h.xEdge_spec δ hi hsat (h.wireOf_label δ hi hsat hu)
  have h2 : δ.PortUsed ⟨h.wireOf δ hi hsat hu, px⟩ (h.zEdge δ hi hsat hu) := by
    have k := (δ.otherPort_otherPort (h.zEdge_spec δ hi hsat hu)).1
    rw [h.otherPort_zEdge δ hi hsat hu] at k
    exact k
  exact hi _ _ _ h1 h2

theorem partnerOf_wireOf {u : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) :
    h.partnerOf δ hi hsat (h.wireOf_label δ hi hsat hu) = u := by
  have k := h.otherPort_xEdge δ hi hsat (h.wireOf_label δ hi hsat hu)
  rw [h.xEdge_wireOf δ hi hsat hu, ← h.otherPort_zEdge δ hi hsat hu,
    (δ.otherPort_otherPort (h.zEdge_spec δ hi hsat hu)).2] at k
  exact (congrArg RayPort.vertex k).symm

theorem partnerOf_congr {v v' : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) (hv' : δ.presentation.map.vertex v' = iw) (e : v = v') :
    h.partnerOf δ hi hsat hv = h.partnerOf δ hi hsat hv' := by
  subst e
  rfl

theorem wireOf_congr {u u' : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) (hu' : δ.presentation.map.vertex u' = ik) (e : u = u') :
    h.wireOf δ hi hsat hu = h.wireOf δ hi hsat hu' := by
  subst e
  rfl

theorem zEdge_congr {u u' : Fin δ.presentation.graph.vertexCount}
    (hu : δ.presentation.map.vertex u = ik) (hu' : δ.presentation.map.vertex u' = ik) (e : u = u') :
    h.zEdge δ hi hsat hu = h.zEdge δ hi hsat hu' := by
  subst e
  rfl

/-- **An edge with an end at a wire's `px`**: the edges that the contraction consumes. -/
def WireEnd (e : Fin δ.presentation.graph.edgeCount) : Prop :=
  (δ.presentation.map.vertex (δ.presentation.leftPort e).vertex = iw ∧
      (δ.presentation.leftPort e).position = px) ∨
    (δ.presentation.map.vertex (δ.presentation.rightPort e).vertex = iw ∧
      (δ.presentation.rightPort e).position = px)

instance : DecidablePred (WireEnd (iw := iw) (px := px) δ) := fun _ => by
  unfold WireEnd
  infer_instance

/-- **A wire end's edge is its wire's `xEdge`.** -/
theorem wireEnd_cases {e : Fin δ.presentation.graph.edgeCount}
    (he : WireEnd (iw := iw) (px := px) δ e) :
    ∃ (v : Fin δ.presentation.graph.vertexCount) (hv : δ.presentation.map.vertex v = iw),
      h.xEdge δ hi hsat hv = e := by
  rcases he with ⟨hl, hp⟩ | ⟨hr, hp⟩
  · refine ⟨_, hl, hi ⟨(δ.presentation.leftPort e).vertex, px⟩ _ _ (h.xEdge_spec δ hi hsat hl)
      (.inl (RayPort.ext rfl hp))⟩
  · refine ⟨_, hr, hi ⟨(δ.presentation.rightPort e).vertex, px⟩ _ _ (h.xEdge_spec δ hi hsat hr)
      (.inr (RayPort.ext rfl hp))⟩

/-- **Every `xEdge` is a wire end.** -/
theorem wireEnd_xEdge {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    WireEnd (iw := iw) (px := px) δ (h.xEdge δ hi hsat hv) := by
  rcases h.xEdge_spec δ hi hsat hv with hl | hr
  · exact .inl ⟨by rw [hl]; exact hv, by rw [hl]⟩
  · exact .inr ⟨by rw [hr]; exact hv, by rw [hr]⟩

include h hi hsat in
/-- **The ports of an edge that is no wire end**: at a copy of the wire, the port is `py`; at a
copy of the partner, it is not `pz`, which the wire's edge uses. -/
theorem port_of_not_wireEnd {e : Fin δ.presentation.graph.edgeCount}
    (he : ¬ WireEnd (iw := iw) (px := px) δ e) {p : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) :
    ¬ (δ.presentation.map.vertex p.vertex = iw ∧ p.position = px) ∧
      ¬ (δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz) := by
  refine ⟨fun hc => he ?_, fun hc => he ?_⟩
  · rcases hp with hp | hp
    · exact .inl (hp ▸ hc)
    · exact .inr (hp ▸ hc)
  · have he' : h.zEdge δ hi hsat hc.1 = e :=
      hi ⟨p.vertex, pz⟩ _ _ (h.zEdge_spec δ hi hsat hc.1) (by rw [← hc.2]; exact hp)
    rw [← he', ← h.xEdge_wireOf δ hi hsat hc.1]
    exact h.wireEnd_xEdge δ hi hsat _


/-! ### The contracted diagram -/

/-- **An edge of `R` away from `x` and `z`, in `R'`**: an end at `y` moves to `y'`. -/
noncomputable def fuseEdge (d : DependencyEdge R S)
    (hl : ¬ (d.source = iw ∧ d.left.index.val = px)) (hl' : ¬ (d.source = ik ∧ d.left.index.val = pz))
    (hr : ¬ (d.target = iw ∧ d.right.index.val = px))
    (hr' : ¬ (d.target = ik ∧ d.right.index.val = pz)) : DependencyEdge R' S where
  source := fuseOcc iw ik d.source
  target := fuseOcc iw ik d.target
  left := R'.rayOfRef (h.ref_fuse d.left.rayRef_eq hl hl')
  right := R'.rayOfRef (h.ref_fuse d.right.rayRef_eq hr hr')
  dual := by
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact h.dual_fuse d.left.rayRef_eq d.right.rayRef_eq hl hr d.dual

theorem fuseEdge_left_index (d : DependencyEdge R S)
    (hl : ¬ (d.source = iw ∧ d.left.index.val = px)) (hl' : ¬ (d.source = ik ∧ d.left.index.val = pz))
    (hr : ¬ (d.target = iw ∧ d.right.index.val = px))
    (hr' : ¬ (d.target = ik ∧ d.right.index.val = pz)) :
    (h.fuseEdge d hl hl' hr hr').left.index.val = fusePos iw pz d.source d.left.index.val :=
  RawConstellation.rayOfRef_index R' (h.ref_fuse d.left.rayRef_eq hl hl')

theorem fuseEdge_right_index (d : DependencyEdge R S)
    (hl : ¬ (d.source = iw ∧ d.left.index.val = px)) (hl' : ¬ (d.source = ik ∧ d.left.index.val = pz))
    (hr : ¬ (d.target = iw ∧ d.right.index.val = px))
    (hr' : ¬ (d.target = ik ∧ d.right.index.val = pz)) :
    (h.fuseEdge d hl hl' hr hr').right.index.val = fusePos iw pz d.target d.right.index.val :=
  RawConstellation.rayOfRef_index R' (h.ref_fuse d.right.rayRef_eq hr hr')

theorem fuseEdge_left_value (d : DependencyEdge R S)
    (hl : ¬ (d.source = iw ∧ d.left.index.val = px)) (hl' : ¬ (d.source = ik ∧ d.left.index.val = pz))
    (hr : ¬ (d.target = iw ∧ d.right.index.val = px))
    (hr' : ¬ (d.target = ik ∧ d.right.index.val = pz)) :
    (h.fuseEdge d hl hl' hr hr').left.value = fuseValue iw d.source (wireFusedRay y t) d.left.value :=
  RawConstellation.rayOfRef_value R' (h.ref_fuse d.left.rayRef_eq hl hl')

theorem fuseEdge_right_value (d : DependencyEdge R S)
    (hl : ¬ (d.source = iw ∧ d.left.index.val = px)) (hl' : ¬ (d.source = ik ∧ d.left.index.val = pz))
    (hr : ¬ (d.target = iw ∧ d.right.index.val = px))
    (hr' : ¬ (d.target = ik ∧ d.right.index.val = pz)) :
    (h.fuseEdge d hl hl' hr hr').right.value =
      fuseValue iw d.target (wireFusedRay y t) d.right.value :=
  RawConstellation.rayOfRef_value R' (h.ref_fuse d.right.rayRef_eq hr hr')

/-- The number of vertices that are no copy of the wire. -/
abbrev keptCount : Nat :=
  Fin.filterCount (fun v : Fin δ.presentation.graph.vertexCount => δ.presentation.map.vertex v ≠ iw)

/-- The vertex numbered `a` among them. -/
def keptVertex (a : Fin (keptCount (iw := iw) δ)) : Fin δ.presentation.graph.vertexCount :=
  Fin.filterElem _ a

/-- The number of a vertex that is no copy of the wire. -/
def keptIndex {v : Fin δ.presentation.graph.vertexCount} (hv : δ.presentation.map.vertex v ≠ iw) :
    Fin (keptCount (iw := iw) δ) :=
  Fin.filterIndex (fun v : Fin δ.presentation.graph.vertexCount => δ.presentation.map.vertex v ≠ iw) hv

theorem keptVertex_label (a : Fin (keptCount (iw := iw) δ)) :
    δ.presentation.map.vertex (keptVertex δ a) ≠ iw :=
  Fin.filterElem_prop (fun v : Fin δ.presentation.graph.vertexCount => δ.presentation.map.vertex v ≠ iw) a

theorem keptVertex_keptIndex {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v ≠ iw) : keptVertex δ (keptIndex δ hv) = v :=
  Fin.filterElem_filterIndex (fun v : Fin δ.presentation.graph.vertexCount =>
    δ.presentation.map.vertex v ≠ iw) hv

theorem keptIndex_keptVertex (a : Fin (keptCount (iw := iw) δ)) :
    keptIndex δ (keptVertex_label δ a) = a :=
  Fin.filterIndex_filterElem (fun v : Fin δ.presentation.graph.vertexCount =>
    δ.presentation.map.vertex v ≠ iw) a

theorem keptIndex_congr {v v' : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v ≠ iw) (hv' : δ.presentation.map.vertex v' ≠ iw) (e : v = v') :
    keptIndex δ hv = keptIndex δ hv' :=
  Fin.filterIndex_congr _ hv hv' e

theorem keptIndex_eq {v v' : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v ≠ iw) (hv' : δ.presentation.map.vertex v' ≠ iw)
    (e : keptIndex δ hv = keptIndex δ hv') : v = v' :=
  Fin.filterIndex_eq _ hv hv' e

theorem keptVertex_injective : Function.Injective (keptVertex (iw := iw) δ) :=
  Fin.filterElem_injective _

/-- The number of edges that are no wire end. -/
abbrev keptEdgeCount : Nat :=
  Fin.filterCount (fun e : Fin δ.presentation.graph.edgeCount => ¬ WireEnd (iw := iw) (px := px) δ e)

/-- The edge numbered `e'` among them. -/
def keptEdge (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) : Fin δ.presentation.graph.edgeCount :=
  Fin.filterElem _ e'

/-- The number of an edge that is no wire end. -/
def keptEdgeIndex {e : Fin δ.presentation.graph.edgeCount}
    (he : ¬ WireEnd (iw := iw) (px := px) δ e) : Fin (keptEdgeCount (iw := iw) (px := px) δ) :=
  Fin.filterIndex (fun e : Fin δ.presentation.graph.edgeCount =>
    ¬ WireEnd (iw := iw) (px := px) δ e) he

theorem keptEdge_prop (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    ¬ WireEnd (iw := iw) (px := px) δ (keptEdge δ e') :=
  Fin.filterElem_prop (fun e : Fin δ.presentation.graph.edgeCount =>
    ¬ WireEnd (iw := iw) (px := px) δ e) e'

theorem keptEdge_keptEdgeIndex {e : Fin δ.presentation.graph.edgeCount}
    (he : ¬ WireEnd (iw := iw) (px := px) δ e) : keptEdge δ (keptEdgeIndex δ he) = e :=
  Fin.filterElem_filterIndex (fun e : Fin δ.presentation.graph.edgeCount =>
    ¬ WireEnd (iw := iw) (px := px) δ e) he

theorem keptEdge_injective : Function.Injective (keptEdge (iw := iw) (px := px) δ) :=
  Fin.filterElem_injective _

/-- **Where a vertex goes when the wires are contracted**: a copy of the wire to the copy of
the partner it is joined to, every other vertex to itself. -/
noncomputable def contractVertex (v : Fin δ.presentation.graph.vertexCount) :
    Fin (keptCount (iw := iw) δ) :=
  if hv : δ.presentation.map.vertex v = iw then
    keptIndex δ (v := h.partnerOf δ hi hsat hv) (by
      rw [h.partnerOf_label δ hi hsat hv]
      exact fun e => h.ne e.symm)
  else keptIndex δ hv

theorem contractVertex_of_wire {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    h.contractVertex δ hi hsat v = keptIndex δ (v := h.partnerOf δ hi hsat hv) (by
      rw [h.partnerOf_label δ hi hsat hv]
      exact fun e => h.ne e.symm) := by
  unfold contractVertex
  rw [dite_eq_left hv]

theorem contractVertex_of_ne {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v ≠ iw) :
    h.contractVertex δ hi hsat v = keptIndex δ hv := by
  unfold contractVertex
  rw [dite_eq_right hv]

/-- The label of where a vertex goes: the wire's goes to the partner's. -/
theorem label_contractVertex (v : Fin δ.presentation.graph.vertexCount) :
    δ.presentation.map.vertex (keptVertex δ (h.contractVertex δ hi hsat v)) =
      fuseOcc iw ik (δ.presentation.map.vertex v) := by
  by_cases hv : δ.presentation.map.vertex v = iw
  · rw [h.contractVertex_of_wire δ hi hsat hv, keptVertex_keptIndex, h.partnerOf_label,
      fuseOcc_of_wire hv]
  · rw [h.contractVertex_of_ne δ hi hsat hv, keptVertex_keptIndex, fuseOcc_of_ne hv]

/-- **The contracted graph**: the vertices that are no copy of the wire, and the edges that are
no wire end, each end of which goes where its vertex goes. -/
noncomputable abbrev contractGraph : FiniteMultigraph where
  vertexCount := keptCount (iw := iw) δ
  edgeCount := keptEdgeCount (iw := iw) (px := px) δ
  source e' := h.contractVertex δ hi hsat (δ.presentation.graph.source (keptEdge δ e'))
  target e' := h.contractVertex δ hi hsat (δ.presentation.graph.target (keptEdge δ e'))

include h hi hsat in
/-- The left end of a kept edge is no end of `x` or `z`. -/
theorem kept_left (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    ¬ ((δ.presentation.map.edge (keptEdge δ e')).source = iw ∧
        (δ.presentation.map.edge (keptEdge δ e')).left.index.val = px) ∧
      ¬ ((δ.presentation.map.edge (keptEdge δ e')).source = ik ∧
        (δ.presentation.map.edge (keptEdge δ e')).left.index.val = pz) := by
  obtain ⟨h1, h2⟩ := h.port_of_not_wireEnd δ hi hsat (keptEdge_prop δ e')
    (p := δ.presentation.leftPort (keptEdge δ e')) (.inl rfl)
  exact ⟨fun hc => h1 ⟨(δ.presentation.map.preservesSource _).symm.trans hc.1, hc.2⟩,
    fun hc => h2 ⟨(δ.presentation.map.preservesSource _).symm.trans hc.1, hc.2⟩⟩

include h hi hsat in
theorem kept_right (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    ¬ ((δ.presentation.map.edge (keptEdge δ e')).target = iw ∧
        (δ.presentation.map.edge (keptEdge δ e')).right.index.val = px) ∧
      ¬ ((δ.presentation.map.edge (keptEdge δ e')).target = ik ∧
        (δ.presentation.map.edge (keptEdge δ e')).right.index.val = pz) := by
  obtain ⟨h1, h2⟩ := h.port_of_not_wireEnd δ hi hsat (keptEdge_prop δ e')
    (p := δ.presentation.rightPort (keptEdge δ e')) (.inr rfl)
  exact ⟨fun hc => h1 ⟨(δ.presentation.map.preservesTarget _).symm.trans hc.1, hc.2⟩,
    fun hc => h2 ⟨(δ.presentation.map.preservesTarget _).symm.trans hc.1, hc.2⟩⟩

/-- The fused link of a kept edge. -/
noncomputable def keptLink (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    DependencyEdge R' S :=
  h.fuseEdge (δ.presentation.map.edge (keptEdge δ e')) (h.kept_left δ hi hsat e').1
    (h.kept_left δ hi hsat e').2 (h.kept_right δ hi hsat e').1 (h.kept_right δ hi hsat e').2

/-- **The homomorphism of the contracted graph into `R'`**: each vertex keeps its label, each
kept edge its link, with `y'` for `y`. -/
noncomputable def contractMap : GraphHomomorphism R' S (h.contractGraph δ hi hsat) where
  vertex a := δ.presentation.map.vertex (keptVertex δ a)
  vertexDefined a := h.occurs_fused (keptVertex_label δ a) (δ.presentation.map.vertexDefined _)
  edge := h.keptLink δ hi hsat
  preservesSource e' := by
    show fuseOcc iw ik (δ.presentation.map.edge (keptEdge δ e')).source = _
    rw [δ.presentation.map.preservesSource]
    exact (h.label_contractVertex δ hi hsat _).symm
  preservesTarget e' := by
    show fuseOcc iw ik (δ.presentation.map.edge (keptEdge δ e')).target = _
    rw [δ.presentation.map.preservesTarget]
    exact (h.label_contractVertex δ hi hsat _).symm

/-- The contracted presentation. -/
noncomputable abbrev contractPresentation : DiagramPresentation R' S :=
  ⟨h.contractGraph δ hi hsat, h.contractMap δ hi hsat⟩

/-- **Where a port goes**: a wire's `py` to its partner's `pz`, every other port to itself. -/
noncomputable def contractPort (p : RayPort δ.presentation.graph) :
    RayPort (h.contractGraph δ hi hsat) :=
  ⟨h.contractVertex δ hi hsat p.vertex, fusePos iw pz (δ.presentation.map.vertex p.vertex) p.position⟩

theorem contract_leftPort (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    (h.contractPresentation δ hi hsat).leftPort e' =
      h.contractPort δ hi hsat (δ.presentation.leftPort (keptEdge δ e')) := by
  show RayPort.mk ((h.contractGraph δ hi hsat).source e') (h.keptLink δ hi hsat e').left.index.val = _
  unfold keptLink
  rw [h.fuseEdge_left_index]
  exact congrArg (fun j => RayPort.mk _ (fusePos iw pz j _))
    (δ.presentation.map.preservesSource (keptEdge δ e'))

theorem contract_rightPort (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    (h.contractPresentation δ hi hsat).rightPort e' =
      h.contractPort δ hi hsat (δ.presentation.rightPort (keptEdge δ e')) := by
  show RayPort.mk ((h.contractGraph δ hi hsat).target e') (h.keptLink δ hi hsat e').right.index.val = _
  unfold keptLink
  rw [h.fuseEdge_right_index]
  exact congrArg (fun j => RayPort.mk _ (fusePos iw pz j _))
    (δ.presentation.map.preservesTarget (keptEdge δ e'))

/-- **Different ports of kept edges go to different ports.** -/
theorem contractPort_injective {p p' : RayPort δ.presentation.graph}
    (hp : ¬ (δ.presentation.map.vertex p.vertex = iw ∧ p.position = px) ∧
      ¬ (δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz))
    (hp' : ¬ (δ.presentation.map.vertex p'.vertex = iw ∧ p'.position = px) ∧
      ¬ (δ.presentation.map.vertex p'.vertex = ik ∧ p'.position = pz))
    (hpy : δ.presentation.map.vertex p.vertex = iw → R.rayRef iw p.position ≠ none)
    (hpy' : δ.presentation.map.vertex p'.vertex = iw → R.rayRef iw p'.position ≠ none)
    (e : h.contractPort δ hi hsat p = h.contractPort δ hi hsat p') : p = p' := by
  have at_py : ∀ {p : RayPort δ.presentation.graph},
      ¬ (δ.presentation.map.vertex p.vertex = iw ∧ p.position = px) →
      (δ.presentation.map.vertex p.vertex = iw → R.rayRef iw p.position ≠ none) →
      δ.presentation.map.vertex p.vertex = iw → p.position = py := by
    intro p hx hpy hw
    cases hr : R.rayRef iw p.position with
    | none => exact (hpy hw hr).elim
    | some u =>
        rcases h.wire_ref hr with ⟨hq, -⟩ | ⟨hq, -⟩
        · exact (hx ⟨hw, hq⟩).elim
        · exact hq
  unfold contractPort at e
  rw [RayPort.mk.injEq] at e
  obtain ⟨ev, ep⟩ := e
  obtain ⟨a, q⟩ := p
  obtain ⟨a', q'⟩ := p'
  dsimp only at ev ep hp hp' hpy hpy' ⊢
  have ne_ik : ik ≠ iw := fun e => h.ne e.symm
  by_cases ha : δ.presentation.map.vertex a = iw <;>
    by_cases ha' : δ.presentation.map.vertex a' = iw
  · rw [h.contractVertex_of_wire δ hi hsat ha, h.contractVertex_of_wire δ hi hsat ha'] at ev
    have := keptIndex_eq δ _ _ ev
    have haa : a = a' := by
      rw [← h.wireOf_partnerOf δ hi hsat ha, ← h.wireOf_partnerOf δ hi hsat ha']
      exact h.wireOf_congr δ hi hsat _ _ this
    subst haa
    have e1 : q = py := at_py (p := ⟨a, q⟩) hp.1 hpy ha
    have e2 : q' = py := at_py (p := ⟨a, q'⟩) hp'.1 hpy' ha'
    rw [e1, e2]
  · rw [h.contractVertex_of_wire δ hi hsat ha, h.contractVertex_of_ne δ hi hsat ha'] at ev
    have := keptIndex_eq δ _ _ ev
    rw [fusePos_of_wire ha, fusePos_of_ne ha'] at ep
    exact (hp'.2 ⟨this ▸ h.partnerOf_label δ hi hsat ha, ep.symm⟩).elim
  · rw [h.contractVertex_of_ne δ hi hsat ha, h.contractVertex_of_wire δ hi hsat ha'] at ev
    have := keptIndex_eq δ _ _ ev
    rw [fusePos_of_ne ha, fusePos_of_wire ha'] at ep
    exact (hp.2 ⟨this.symm ▸ h.partnerOf_label δ hi hsat ha', ep⟩).elim
  · rw [h.contractVertex_of_ne δ hi hsat ha, h.contractVertex_of_ne δ hi hsat ha'] at ev
    rw [fusePos_of_ne ha, fusePos_of_ne ha'] at ep
    rw [keptIndex_eq δ _ _ ev, ep]

include h hi hsat in
/-- The hypotheses of `contractPort_injective` hold at the ends of a kept edge. -/
theorem kept_port {e : Fin δ.presentation.graph.edgeCount}
    (he : ¬ WireEnd (iw := iw) (px := px) δ e) {p : RayPort δ.presentation.graph}
    (hp : δ.PortUsed p e) :
    (¬ (δ.presentation.map.vertex p.vertex = iw ∧ p.position = px) ∧
      ¬ (δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz)) ∧
    (δ.presentation.map.vertex p.vertex = iw → R.rayRef iw p.position ≠ none) := by
  refine ⟨h.port_of_not_wireEnd δ hi hsat he hp, fun hw hn => ?_⟩
  rcases hp with hp | hp
  · subst hp
    rw [← hw, δ.ref_leftPort] at hn
    cases hn
  · subst hp
    rw [← hw, δ.ref_rightPort] at hn
    cases hn

/-- **A wire end's two vertices go to one vertex.** -/
theorem contractVertex_wireEnd {e : Fin δ.presentation.graph.edgeCount}
    (he : WireEnd (iw := iw) (px := px) δ e) :
    h.contractVertex δ hi hsat (δ.presentation.graph.source e) =
      h.contractVertex δ hi hsat (δ.presentation.graph.target e) := by
  obtain ⟨v, hv, rfl⟩ := h.wireEnd_cases δ hi hsat he
  have hk : δ.presentation.map.vertex (h.partnerOf δ hi hsat hv) ≠ iw := by
    rw [h.partnerOf_label δ hi hsat hv]
    exact fun e => h.ne e.symm
  have hv' : h.contractVertex δ hi hsat v =
      h.contractVertex δ hi hsat (h.partnerOf δ hi hsat hv) := by
    rw [h.contractVertex_of_wire δ hi hsat hv, h.contractVertex_of_ne δ hi hsat hk]
  have k := δ.otherPort_spec (h.xEdge_spec δ hi hsat hv)
  rw [h.otherPort_xEdge δ hi hsat hv] at k
  rcases k with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · have hs : δ.presentation.graph.source (h.xEdge δ hi hsat hv) = v := congrArg RayPort.vertex hl
    have ht : δ.presentation.graph.target (h.xEdge δ hi hsat hv) = h.partnerOf δ hi hsat hv :=
      congrArg RayPort.vertex hr
    rw [hs, ht, hv']
  · have hs : δ.presentation.graph.source (h.xEdge δ hi hsat hv) = h.partnerOf δ hi hsat hv :=
      congrArg RayPort.vertex hl
    have ht : δ.presentation.graph.target (h.xEdge δ hi hsat hv) = v := congrArg RayPort.vertex hr
    rw [hs, ht, hv']

/-- **The contracted graph is connected**, as `δ`'s is: a walk of `δ` goes to a walk, a wire
end's two ends going to one vertex. -/
theorem contract_connected : (h.contractGraph δ hi hsat).Connected := by
  have step : ∀ u v : Fin δ.presentation.graph.vertexCount, δ.presentation.graph.Walk u v →
      (h.contractGraph δ hi hsat).Walk (h.contractVertex δ hi hsat u) (h.contractVertex δ hi hsat v) := by
    intro u v w
    induction w with
    | refl => exact .refl _
    | @step e u v w adjacent _ ih =>
        by_cases he : WireEnd (iw := iw) (px := px) δ e
        · have := h.contractVertex_wireEnd δ hi hsat he
          rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [this]; exact ih
          · rw [← this]; exact ih
        · have hs : (h.contractGraph δ hi hsat).source (keptEdgeIndex δ he) =
              h.contractVertex δ hi hsat (δ.presentation.graph.source e) := by
            show h.contractVertex δ hi hsat (δ.presentation.graph.source (keptEdge δ _)) = _
            rw [keptEdge_keptEdgeIndex]
          have ht : (h.contractGraph δ hi hsat).target (keptEdgeIndex δ he) =
              h.contractVertex δ hi hsat (δ.presentation.graph.target e) := by
            show h.contractVertex δ hi hsat (δ.presentation.graph.target (keptEdge δ _)) = _
            rw [keptEdge_keptEdgeIndex]
          rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .step (keptEdgeIndex δ he) (.inl ⟨hs.symm, ht.symm⟩) ih
          · exact .step (keptEdgeIndex δ he) (.inr ⟨ht.symm, hs.symm⟩) ih
  have onto : ∀ a : Fin (keptCount (iw := iw) δ), h.contractVertex δ hi hsat (keptVertex δ a) = a :=
    fun a => by rw [h.contractVertex_of_ne δ hi hsat (keptVertex_label δ a), keptIndex_keptVertex]
  refine ⟨?_, fun a b => ?_⟩
  · have := (h.contractVertex δ hi hsat ⟨0, δ.connected.1⟩).isLt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · rw [← onto a, ← onto b]
    exact step _ _ (δ.connected.2 _ _)

/-- **The contracted ray links are simple**, as `δ`'s are: ports of kept edges go to different
ports. -/
theorem contract_simple : SimpleRayLinks (h.contractPresentation δ hi hsat) := by
  have kl := fun e' => h.kept_port δ hi hsat (keptEdge_prop δ e')
    (p := δ.presentation.leftPort (keptEdge δ e')) (.inl rfl)
  have kr := fun e' => h.kept_port δ hi hsat (keptEdge_prop δ e')
    (p := δ.presentation.rightPort (keptEdge δ e')) (.inr rfl)
  refine ⟨fun e' he => ?_, fun e' f' hef hs => ?_⟩
  · rw [h.contract_leftPort, h.contract_rightPort] at he
    exact δ.rayLinksSimple.1 _ (h.contractPort_injective δ hi hsat (kl e').1 (kr e').1 (kl e').2
      (kr e').2 he)
  · rw [h.contract_leftPort, h.contract_rightPort, h.contract_leftPort, h.contract_rightPort] at hs
    have hef' : keptEdge δ e' ≠ keptEdge δ f' := fun e => hef (keptEdge_injective δ e)
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact δ.rayLinksSimple.2 _ _ hef' (.inl
        ⟨h.contractPort_injective δ hi hsat (kl e').1 (kl f').1 (kl e').2 (kl f').2 h1,
          h.contractPort_injective δ hi hsat (kr e').1 (kr f').1 (kr e').2 (kr f').2 h2⟩)
    · exact δ.rayLinksSimple.2 _ _ hef' (.inr
        ⟨h.contractPort_injective δ hi hsat (kl e').1 (kr f').1 (kl e').2 (kr f').2 h1,
          h.contractPort_injective δ hi hsat (kr e').1 (kl f').1 (kr e').2 (kl f').2 h2⟩)

/-- **The diagram over `R'` with the wires contracted**: each copy of the wire merged into the
copy of the partner it is joined to, which carries the wire's other edge at `y'`. -/
noncomputable abbrev contractWires : PresentedDiagram R' S where
  presentation := h.contractPresentation δ hi hsat
  connected := h.contract_connected δ hi hsat
  rayLinksSimple := h.contract_simple δ hi hsat

/-! ### Inserting the wires back -/

/-- The copies of the partner in the contracted diagram are copies of the partner in `δ`. -/
theorem contract_copy_label (i : Fin ((h.contractWires δ hi hsat).copyCount ik)) :
    δ.presentation.map.vertex (keptVertex δ ((h.contractWires δ hi hsat).copy ik i)) = ik :=
  (h.contractWires δ hi hsat).copy_label ik i

/-- **The vertices of the contracted diagram with the wires inserted, in `δ`**: an old vertex
is itself, an inserted wire the copy of the wire that its copy of the partner is joined to. -/
noncomputable def reinsertVertex :
    Fin (keptCount (iw := iw) δ + (h.contractWires δ hi hsat).copyCount ik) →
      Fin δ.presentation.graph.vertexCount :=
  Fin.addCases (motive := fun _ => Fin δ.presentation.graph.vertexCount) (fun a => keptVertex δ a)
    (fun i => h.wireOf δ hi hsat (h.contract_copy_label δ hi hsat i))

/-- And the edges: an old edge is itself, an inserted one the edge at its copy's `pz`. -/
noncomputable def reinsertEdge :
    Fin (keptEdgeCount (iw := iw) (px := px) δ + (h.contractWires δ hi hsat).copyCount ik) →
      Fin δ.presentation.graph.edgeCount :=
  Fin.addCases (motive := fun _ => Fin δ.presentation.graph.edgeCount) (fun e' => keptEdge δ e')
    (fun i => h.zEdge δ hi hsat (h.contract_copy_label δ hi hsat i))

theorem reinsertVertex_old (a : Fin (keptCount (iw := iw) δ)) :
    h.reinsertVertex δ hi hsat (Fin.castAdd _ a) = keptVertex δ a := by
  unfold reinsertVertex
  rw [Fin.addCases_left]

theorem reinsertVertex_new (i : Fin ((h.contractWires δ hi hsat).copyCount ik)) :
    h.reinsertVertex δ hi hsat (Fin.natAdd _ i) =
      h.wireOf δ hi hsat (h.contract_copy_label δ hi hsat i) := by
  unfold reinsertVertex
  rw [Fin.addCases_right]

theorem reinsertEdge_old (e' : Fin (keptEdgeCount (iw := iw) (px := px) δ)) :
    h.reinsertEdge δ hi hsat (Fin.castAdd _ e') = keptEdge δ e' := by
  unfold reinsertEdge
  rw [Fin.addCases_left]

theorem reinsertEdge_new (i : Fin ((h.contractWires δ hi hsat).copyCount ik)) :
    h.reinsertEdge δ hi hsat (Fin.natAdd _ i) =
      h.zEdge δ hi hsat (h.contract_copy_label δ hi hsat i) := by
  unfold reinsertEdge
  rw [Fin.addCases_right]

/-- The number, in the contracted diagram, of the copy of the partner that a copy of the wire
is joined to. -/
noncomputable def partnerCopyIndex {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) : Fin ((h.contractWires δ hi hsat).copyCount ik) :=
  (h.contractWires δ hi hsat).copyIndex ik (u := keptIndex δ (v := h.partnerOf δ hi hsat hv) (by
    rw [h.partnerOf_label δ hi hsat hv]
    exact fun e => h.ne e.symm)) (by
      show δ.presentation.map.vertex (keptVertex δ (keptIndex δ _)) = ik
      rw [keptVertex_keptIndex, h.partnerOf_label δ hi hsat hv])

theorem keptVertex_partnerCopyIndex {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = iw) :
    keptVertex δ ((h.contractWires δ hi hsat).copy ik (h.partnerCopyIndex δ hi hsat hv)) =
      h.partnerOf δ hi hsat hv := by
  unfold partnerCopyIndex
  rw [PresentedDiagram.copy_copyIndex, keptVertex_keptIndex]

theorem reinsertVertex_injective : Function.Injective (h.reinsertVertex δ hi hsat) := by
  have ne_ik : ik ≠ iw := fun e => h.ne e.symm
  have new_eq : ∀ i j, h.wireOf δ hi hsat (h.contract_copy_label δ hi hsat i) =
      h.wireOf δ hi hsat (h.contract_copy_label δ hi hsat j) → i = j := by
    intro i j e
    have e' := h.partnerOf_congr δ hi hsat (h.wireOf_label δ hi hsat _)
      (h.wireOf_label δ hi hsat _) e
    rw [h.partnerOf_wireOf, h.partnerOf_wireOf] at e'
    exact (h.contractWires δ hi hsat).copy_injective ik (keptVertex_injective δ e')
  intro V W e
  rcases Fin.castAdd_or_natAdd V with ⟨a, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Fin.castAdd_or_natAdd W with ⟨b, rfl⟩ | ⟨j, rfl⟩
  · rw [h.reinsertVertex_old, h.reinsertVertex_old] at e
    rw [keptVertex_injective δ e]
  · rw [h.reinsertVertex_old, h.reinsertVertex_new] at e
    exact (keptVertex_label δ a (e ▸ h.wireOf_label δ hi hsat _)).elim
  · rw [h.reinsertVertex_new, h.reinsertVertex_old] at e
    exact (keptVertex_label δ b (e.symm ▸ h.wireOf_label δ hi hsat _)).elim
  · rw [h.reinsertVertex_new, h.reinsertVertex_new] at e
    rw [new_eq i j e]

theorem reinsertVertex_surjective (v : Fin δ.presentation.graph.vertexCount) :
    ∃ V, h.reinsertVertex δ hi hsat V = v := by
  by_cases hv : δ.presentation.map.vertex v = iw
  · refine ⟨Fin.natAdd _ (h.partnerCopyIndex δ hi hsat hv), ?_⟩
    rw [h.reinsertVertex_new]
    rw [h.wireOf_congr δ hi hsat _ (h.partnerOf_label δ hi hsat hv)
      (h.keptVertex_partnerCopyIndex δ hi hsat hv), h.wireOf_partnerOf]
  · exact ⟨Fin.castAdd _ (keptIndex δ hv), by rw [h.reinsertVertex_old, keptVertex_keptIndex]⟩

theorem reinsertEdge_injective : Function.Injective (h.reinsertEdge δ hi hsat) := by
  have ne_ik : ik ≠ iw := fun e => h.ne e.symm
  intro E F e
  rcases Fin.castAdd_or_natAdd E with ⟨e', rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Fin.castAdd_or_natAdd F with ⟨f', rfl⟩ | ⟨j, rfl⟩
  · rw [h.reinsertEdge_old, h.reinsertEdge_old] at e
    rw [keptEdge_injective δ e]
  · rw [h.reinsertEdge_old, h.reinsertEdge_new, ← h.xEdge_wireOf] at e
    exact (keptEdge_prop δ e' (e ▸ h.wireEnd_xEdge δ hi hsat _)).elim
  · rw [h.reinsertEdge_new, h.reinsertEdge_old, ← h.xEdge_wireOf] at e
    exact (keptEdge_prop δ f' (e.symm ▸ h.wireEnd_xEdge δ hi hsat _)).elim
  · rw [h.reinsertEdge_new, h.reinsertEdge_new] at e
    have hu := h.zEdge_spec δ hi hsat (h.contract_copy_label δ hi hsat j)
    rw [← e] at hu
    rcases (δ.portUsedBy_iff_otherPort (h.zEdge_spec δ hi hsat
      (h.contract_copy_label δ hi hsat i))).mp hu with hq | hq
    · have := congrArg RayPort.vertex hq
      exact congrArg _ ((h.contractWires δ hi hsat).copy_injective ik
        (keptVertex_injective δ this)).symm
    · rw [h.otherPort_zEdge] at hq
      have := congrArg (fun p : RayPort δ.presentation.graph => δ.presentation.map.vertex p.vertex) hq
      simp only at this
      rw [h.contract_copy_label δ hi hsat j, h.wireOf_label] at this
      exact (ne_ik this).elim

theorem reinsertEdge_surjective (e : Fin δ.presentation.graph.edgeCount) :
    ∃ E, h.reinsertEdge δ hi hsat E = e := by
  by_cases he : WireEnd (iw := iw) (px := px) δ e
  · obtain ⟨v, hv, rfl⟩ := h.wireEnd_cases δ hi hsat he
    refine ⟨Fin.natAdd _ (h.partnerCopyIndex δ hi hsat hv), ?_⟩
    rw [h.reinsertEdge_new, h.zEdge_congr δ hi hsat _ (h.partnerOf_label δ hi hsat hv)
      (h.keptVertex_partnerCopyIndex δ hi hsat hv), h.zEdge_partnerOf]
  · exact ⟨Fin.castAdd _ (keptEdgeIndex δ he), by rw [h.reinsertEdge_old, keptEdge_keptEdgeIndex]⟩

/-- **A port of a kept edge, contracted and moved back by inserting the wires, is itself.** -/
theorem reinsert_port {p : RayPort δ.presentation.graph}
    (hp : (¬ (δ.presentation.map.vertex p.vertex = iw ∧ p.position = px) ∧
      ¬ (δ.presentation.map.vertex p.vertex = ik ∧ p.position = pz)) ∧
      (δ.presentation.map.vertex p.vertex = iw → R.rayRef iw p.position ≠ none)) :
    (⟨h.reinsertVertex δ hi hsat ((h.contractWires δ hi hsat).insertVertex ik pz
        (h.contractPort δ hi hsat p)),
      ((h.contractWires δ hi hsat).insertPort ik pz py (h.contractPort δ hi hsat p)).position⟩ :
        RayPort δ.presentation.graph) = p := by
  obtain ⟨⟨hx, hz⟩, hpy⟩ := hp
  obtain ⟨a, q⟩ := p
  dsimp only at hx hz hpy
  unfold PresentedDiagram.insertPort contractPort
  dsimp only
  by_cases ha : δ.presentation.map.vertex a = iw
  · have hq : q = py := by
      cases hr : R.rayRef iw q with
      | none => exact (hpy ha hr).elim
      | some u =>
          rcases h.wire_ref hr with ⟨hq, -⟩ | ⟨hq, -⟩
          · exact (hx ⟨ha, hq⟩).elim
          · exact hq
    have hm : (h.contractWires δ hi hsat).presentation.map.vertex (h.contractVertex δ hi hsat a) = ik ∧
        fusePos iw pz (δ.presentation.map.vertex a) q = pz := by
      refine ⟨?_, fusePos_of_wire ha⟩
      show δ.presentation.map.vertex (keptVertex δ (h.contractVertex δ hi hsat a)) = ik
      rw [h.label_contractVertex, fuseOcc_of_wire ha]
    rw [PresentedDiagram.insertVertex_of_moved (δ := h.contractWires δ hi hsat)
      (p := ⟨h.contractVertex δ hi hsat a, fusePos iw pz (δ.presentation.map.vertex a) q⟩) hm,
      unfusePos_of_moved hm, h.reinsertVertex_new]
    refine RayPort.ext ?_ hq.symm
    show h.wireOf δ hi hsat _ = a
    rw [h.wireOf_congr δ hi hsat _ (h.partnerOf_label δ hi hsat ha) (by
      rw [PresentedDiagram.copy_copyIndex, h.contractVertex_of_wire δ hi hsat ha,
        keptVertex_keptIndex]), h.wireOf_partnerOf]
  · have hm : ¬ ((h.contractWires δ hi hsat).presentation.map.vertex
        (h.contractVertex δ hi hsat a) = ik ∧ fusePos iw pz (δ.presentation.map.vertex a) q = pz) := by
      intro hc
      apply hz
      have hc1 : δ.presentation.map.vertex (keptVertex δ (h.contractVertex δ hi hsat a)) = ik := hc.1
      rw [h.label_contractVertex, fuseOcc_of_ne ha] at hc1
      rw [fusePos_of_ne ha] at hc
      exact ⟨hc1, hc.2⟩
    rw [PresentedDiagram.insertVertex_of_kept (δ := h.contractWires δ hi hsat)
      (p := ⟨h.contractVertex δ hi hsat a, fusePos iw pz (δ.presentation.map.vertex a) q⟩) hm,
      unfusePos_of_kept hm, h.reinsertVertex_old, h.contractVertex_of_ne δ hi hsat ha,
      keptVertex_keptIndex, fusePos_of_ne ha]

/-- **Inserting the wires into the contraction gives the diagram back**, up to isomorphism. -/
noncomputable def insertContractIsomorphism :
    DiagramOverIsomorphism (presentedDiagramOver (h.insertWires (h.contractWires δ hi hsat)))
      (presentedDiagramOver δ) where
  vertex := IndexBijection.ofBijective (h.reinsertVertex δ hi hsat)
    (h.reinsertVertex_injective δ hi hsat) (h.reinsertVertex_surjective δ hi hsat)
  edge := IndexBijection.ofBijective (h.reinsertEdge δ hi hsat)
    (h.reinsertEdge_injective δ hi hsat) (h.reinsertEdge_surjective δ hi hsat)
  starLabel V := by
    show (h.insertMap (h.contractWires δ hi hsat)).vertex V =
      δ.presentation.map.vertex (h.reinsertVertex δ hi hsat V)
    rcases Fin.castAdd_or_natAdd V with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · rw [h.insert_label_old, h.reinsertVertex_old]
      rfl
    · rw [h.insert_label_new, h.reinsertVertex_new, h.wireOf_label]
  rayLink E := by
    show SameUndirectedLink
      (⟨h.reinsertVertex δ hi hsat
        ((h.insertPresentation (h.contractWires δ hi hsat)).leftPort E).vertex,
        ((h.insertPresentation (h.contractWires δ hi hsat)).leftPort E).position⟩ :
          RayPort δ.presentation.graph)
      ⟨h.reinsertVertex δ hi hsat
        ((h.insertPresentation (h.contractWires δ hi hsat)).rightPort E).vertex,
        ((h.insertPresentation (h.contractWires δ hi hsat)).rightPort E).position⟩
      (δ.presentation.leftPort (h.reinsertEdge δ hi hsat E))
      (δ.presentation.rightPort (h.reinsertEdge δ hi hsat E))
    rcases Fin.castAdd_or_natAdd E with ⟨e', rfl⟩ | ⟨i, rfl⟩
    · rw [h.insert_leftPort_old, h.insert_rightPort_old, h.reinsertEdge_old]
      have hl : (h.contractWires δ hi hsat).presentation.leftPort e' =
          h.contractPort δ hi hsat (δ.presentation.leftPort (keptEdge δ e')) :=
        h.contract_leftPort δ hi hsat e'
      have hr : (h.contractWires δ hi hsat).presentation.rightPort e' =
          h.contractPort δ hi hsat (δ.presentation.rightPort (keptEdge δ e')) :=
        h.contract_rightPort δ hi hsat e'
      rw [hl, hr]
      have kl := h.kept_port δ hi hsat (keptEdge_prop δ e')
        (p := δ.presentation.leftPort (keptEdge δ e')) (.inl rfl)
      have kr := h.kept_port δ hi hsat (keptEdge_prop δ e')
        (p := δ.presentation.rightPort (keptEdge δ e')) (.inr rfl)
      exact .inl ⟨h.reinsert_port δ hi hsat kl, h.reinsert_port δ hi hsat kr⟩
    · rw [h.insert_leftPort_new, h.insert_rightPort_new, h.reinsertEdge_new, h.reinsertVertex_new,
        h.reinsertVertex_old]
      have k := δ.otherPort_spec (h.zEdge_spec δ hi hsat (h.contract_copy_label δ hi hsat i))
      rw [h.otherPort_zEdge] at k
      rcases k with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · rw [hl, hr]
        exact .inr ⟨rfl, rfl⟩
      · rw [hl, hr]
        exact .inl ⟨rfl, rfl⟩

end RawConstellation.WireFusion

end Contract

/-! ## Classes -/

section Classes

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

namespace RawConstellation.WireFusion

variable {iw px py ik pz X : Nat} {x y z t : Term σ}
  (h : R.WireFusion R' S iw px py ik pz X x y z t)

/-- **A correct saturated class over `R'`, with the wires inserted**: the class of its
representative on the raw constellation with the wires inserted, which is ray-injective,
saturated and correct as the representative is. -/
noncomputable def insertClass (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (h.insertWires c.onRaw)),
      (h.insert_rayInjective_iff c.onRaw).mpr c.onRaw_rayInjective⟩,
    (h.insert_saturated_iff c.onRaw c.onRaw_rayInjective).mpr c.onRaw_saturated,
    (h.insert_correct_iff c.onRaw).mpr c.onRaw_correct⟩

/-- **The inserted class is that of any representative, with the wires inserted**: isomorphic
diagrams have isomorphic inserted diagrams (`insertIsomorphism`). -/
theorem insertClass_class (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S)
    (δ : PresentedDiagram R' S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    (h.insertClass c).val.val = sourceDiagramOf (presentedDiagramOver (h.insertWires δ)) := by
  obtain ⟨f⟩ := Quotient.exact (c.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso (h.insertIsomorphism f)

/-- **Inserting the wires is injective on classes**: an isomorphism of inserted diagrams
restricts to one of the diagrams (`isoRestrict`). -/
theorem insertClass_injective : Function.Injective h.insertClass := by
  intro c c' e
  obtain ⟨Φ⟩ := Quotient.exact (congrArg (fun d => d.val.val) e)
  exact Subtype.ext (Subtype.ext (c.onRaw_class.symm.trans
    ((sourceDiagram_eq_of_iso (h.isoRestrict Φ)).trans c'.onRaw_class)))

/-- **A class over `R` with the wires contracted**, from any representative on the raw
constellation: the contraction is ray-injective, saturated and correct, since inserting the
wires back gives the representative up to isomorphism (`insertContractIsomorphism`). -/
noncomputable def contractClassOf (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (δ : PresentedDiagram R S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S :=
  have hi := c.rayInjective_of_class hδ
  have hsat := c.saturated_of_class hδ
  have hiso : sourceDiagramOf (presentedDiagramOver (h.insertWires (h.contractWires δ hi hsat))) =
      c.val.val := (sourceDiagram_eq_of_iso (h.insertContractIsomorphism δ hi hsat)).trans hδ
  have hi' := (h.insert_rayInjective_iff (h.contractWires δ hi hsat)).mp
    (c.rayInjective_of_class hiso)
  ⟨⟨sourceDiagramOf (presentedDiagramOver (h.contractWires δ hi hsat)), hi'⟩,
    (h.insert_saturated_iff (h.contractWires δ hi hsat) hi').mp (c.saturated_of_class hiso),
    (h.insert_correct_iff (h.contractWires δ hi hsat)).mp (c.correct_of_class hiso)⟩

/-- **Inserting the wires back into a contracted class gives the class.** -/
theorem insertClass_contractClassOf (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (δ : PresentedDiagram R S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    h.insertClass (h.contractClassOf c δ hδ) = c := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [h.insertClass_class _ _ rfl]
  exact (sourceDiagram_eq_of_iso (h.insertContractIsomorphism δ _ _)).trans hδ

/-- **The contracted class does not depend on the representative**, nor on the choices made
to match the wires with the partners: inserting the wires is injective on classes. -/
theorem contractClassOf_eq (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (δ δ' : PresentedDiagram R S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    (hδ' : sourceDiagramOf (presentedDiagramOver δ') = c.val.val) :
    h.contractClassOf c δ hδ = h.contractClassOf c δ' hδ' :=
  h.insertClass_injective ((h.insertClass_contractClassOf c δ hδ).trans
    (h.insertClass_contractClassOf c δ' hδ').symm)

/-- **A class over `R` with the wires contracted**, from its representative on the raw
constellation. -/
noncomputable def contractClass (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S :=
  h.contractClassOf c c.onRaw c.onRaw_class

/-- **The contracted class is that of any representative, with the wires contracted.** -/
theorem contractClass_class (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (δ : PresentedDiagram R S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    (h.contractClass c).val.val = sourceDiagramOf (presentedDiagramOver
      (h.contractWires δ (c.rayInjective_of_class hδ) (c.saturated_of_class hδ))) := by
  rw [contractClass, h.contractClassOf_eq c c.onRaw δ c.onRaw_class hδ]
  rfl

theorem insertClass_contractClass (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    h.insertClass (h.contractClass c) = c :=
  h.insertClass_contractClassOf c c.onRaw c.onRaw_class

theorem contractClass_insertClass (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) :
    h.contractClass (h.insertClass c) = c :=
  h.insertClass_injective (h.insertClass_contractClass _)

/-- **Fusing a wire into its partner keeps the correct saturated classes, one to one**: a class
over `R` goes to its contraction over `R'`, and back by inserting the wires. On classes the
correspondence depends neither on the representative nor on any solution
(`contractClass_class`, `insertClass_class`): it is the class of the contraction of any
representative. So two classes over `R` with one contraction are equal. -/
noncomputable def classBijection :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S) where
  forward := h.contractClass
  backward := h.insertClass
  leftInv := h.insertClass_contractClass
  rightInv := h.contractClass_insertClass

/-- **Two classes over `R` whose contractions are one class are one class.** -/
theorem contractClass_injective : Function.Injective h.contractClass := fun c c' e => by
  rw [← h.insertClass_contractClass c, ← h.insertClass_contractClass c', e]

include h in
/-- **Exactly one class over `R` exactly when over `R'`.** -/
theorem singleClass_iff : R.SingleClass S ↔ R'.SingleClass S :=
  ⟨fun ⟨d, hd⟩ => ⟨h.contractClass d, fun d' => by
      rw [← h.contractClass_insertClass d', hd (h.insertClass d')]⟩,
    fun ⟨d, hd⟩ => ⟨h.insertClass d, fun d' => by
      rw [← h.insertClass_contractClass d', hd (h.contractClass d')]⟩⟩

include h in
/-- **Finitely many classes over `R` exactly when over `R'`.** -/
theorem finiteClasses_iff : R.FiniteClasses S ↔ R'.FiniteClasses S :=
  ⟨fun ⟨L, hL⟩ => ⟨L.map h.contractClass, fun d => by
      rw [← h.contractClass_insertClass d]
      exact List.mem_map_of_mem (hL _)⟩,
    fun ⟨L, hL⟩ => ⟨L.map h.insertClass, fun d => by
      rw [← h.insertClass_contractClass d]
      exact List.mem_map_of_mem (hL _)⟩⟩

include h in
/-- **No class over `R` exactly when none over `R'`.** -/
theorem noClass_iff : R.NoClass S ↔ R'.NoClass S :=
  ⟨fun hR d => hR (h.insertClass d), fun hR' d => hR' (h.contractClass d)⟩

end RawConstellation.WireFusion

end Classes

end TranscendentalSyntax.SourceStellar
