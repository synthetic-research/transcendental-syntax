import TranscendentalSyntax.PresentationSaturation

/-!
# Codes for diagrams

#135, gate 4 (countability). A diagram presented on a raw constellation `Φ` is
finite data: its graph, the occurrence labelling each vertex, and the ray
position at each end of each edge. Everything else (which stars the rays lie in,
the duality of each link, connectedness, simple links) is determined by these or
is a proof. So a presented diagram has a list of numbers as a code
(`PresentedDiagram.code`), and equal codes give equal diagrams
(`PresentedDiagram.code_injective`).

A class of diagrams over `Φ`'s constellation (`SourceDiagram`) is coded by the
code of a representative, renamed onto `Φ` (`DiagramOver.represent`). Classes
with equal codes are equal (`SourceDiagram.code_injective`), so the classes are
countable (`SourceDiagram.natCode_injective`), with lists of numbers coded as
numbers by `listCode`.

The code depends on the choices of representatives; only its injectivity is
used. Gate 4 uses it to place the execution's classes in a constellation; the
codes themselves are calibrated in `Calibration.ConstellationPresentations`.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Lists of numbers as numbers -/

private theorem two_pow_succ_mul (a y : Nat) : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]

/-- `2^a (2b + 1)` determines `a` and `b`. -/
theorem pow_mul_odd_inj : ∀ {a b c d : Nat},
    2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) → a = c ∧ b = d
  | 0, b, 0, d, h => by
      simp only [Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
  | 0, b, c + 1, d, h => by
      rw [two_pow_succ_mul] at h
      simp only [Nat.pow_zero, Nat.one_mul] at h
      generalize 2 ^ c * (2 * d + 1) = x at h
      omega
  | a + 1, b, 0, d, h => by
      rw [two_pow_succ_mul] at h
      simp only [Nat.pow_zero, Nat.one_mul] at h
      generalize 2 ^ a * (2 * b + 1) = x at h
      omega
  | a + 1, b, c + 1, d, h => by
      rw [two_pow_succ_mul, two_pow_succ_mul] at h
      obtain ⟨hac, hbd⟩ := pow_mul_odd_inj (Nat.eq_of_mul_eq_mul_left (by decide) h)
      exact ⟨congrArg (· + 1) hac, hbd⟩

/-- A **list of numbers as a number**: `[]` is `0`, and `a :: l` is
`2^a (2c + 1)` for the code `c` of `l`. -/
def listCode : List Nat → Nat
  | [] => 0
  | a :: l => 2 ^ a * (2 * listCode l + 1)

/-- **Different lists have different codes.** -/
theorem listCode_injective : ∀ {l l' : List Nat}, listCode l = listCode l' → l = l'
  | [], [], _ => rfl
  | [], b :: l', h => by
      have := Nat.mul_pos (Nat.two_pow_pos b) (by omega : 0 < 2 * listCode l' + 1)
      change 0 = 2 ^ b * (2 * listCode l' + 1) at h
      omega
  | a :: l, [], h => by
      have := Nat.mul_pos (Nat.two_pow_pos a) (by omega : 0 < 2 * listCode l + 1)
      change 2 ^ a * (2 * listCode l + 1) = 0 at h
      omega
  | a :: l, b :: l', h => by
      obtain ⟨hab, hl⟩ := pow_mul_odd_inj h
      rw [hab, listCode_injective hl]

/-! ## Presented diagrams -/

section Presented

variable {σ : Signature} {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **An indexed ray is determined by its position**: its star is the one at its
index. -/
theorem IndexedRay.ext_position {i : Nat} {r s : IndexedRay Φ i}
    (h : r.index.val = s.index.val) : r = s := by
  obtain ⟨c, st, f, k⟩ := r
  obtain ⟨c', st', f', k'⟩ := s
  have hstar : (⟨c, st⟩ : RawStar σ) = ⟨c', st'⟩ := Option.some.inj (f.symm.trans f')
  injection hstar with hc hst
  subst hc
  cases hst
  cases Fin.ext h
  rfl

/-- **A dependency edge is determined by its ends' indices and ray positions.** -/
theorem DependencyEdge.ext_positions {d d' : DependencyEdge Φ A} (hs : d.source = d'.source)
    (ht : d.target = d'.target) (hl : d.left.index.val = d'.left.index.val)
    (hr : d.right.index.val = d'.right.index.val) : d = d' := by
  obtain ⟨s, t, l, r, hd⟩ := d
  obtain ⟨s', t', l', r', hd'⟩ := d'
  dsimp only at hs ht hl hr
  subst hs ht
  cases IndexedRay.ext_position hl
  cases IndexedRay.ext_position hr
  rfl

/-- The **code** of a diagram presented on `Φ`: its numbers of vertices and edges,
the two ends of each edge in the graph, the occurrence labelling each vertex, and
the ray positions at the two ends of each edge. -/
def PresentedDiagram.code (δ : PresentedDiagram Φ A) : List Nat :=
  [δ.presentation.graph.vertexCount, δ.presentation.graph.edgeCount] ++
    (List.ofFn (fun e => (δ.presentation.graph.source e).val) ++
    (List.ofFn (fun e => (δ.presentation.graph.target e).val) ++
    (List.ofFn δ.presentation.map.vertex ++
    (List.ofFn (fun e => (δ.presentation.map.edge e).left.index.val) ++
    List.ofFn (fun e => (δ.presentation.map.edge e).right.index.val)))))

private theorem ofFn_inj {n : Nat} {f g : Fin n → Nat} (h : List.ofFn f = List.ofFn g) :
    f = g := by
  funext i
  have hi : (List.ofFn f)[i.val]'(by simp) = (List.ofFn g)[i.val]'(by simp) := by
    simp only [h]
  simpa using hi

private theorem fin_fun_ext {m n : Nat} {f g : Fin m → Fin n}
    (h : List.ofFn (fun e => (f e).val) = List.ofFn (fun e => (g e).val)) : f = g := by
  funext e
  exact Fin.ext (congrFun (ofFn_inj h) e)

/-- **Diagrams presented on `Φ` with equal codes are equal.** -/
theorem PresentedDiagram.code_injective {δ ε : PresentedDiagram Φ A} (h : δ.code = ε.code) :
    δ = ε := by
  obtain ⟨⟨⟨n, m, src, tgt⟩, ⟨vtx, vdef, edge, ps, pt⟩⟩, conn, simple⟩ := δ
  obtain ⟨⟨⟨n', m', src', tgt'⟩, ⟨vtx', vdef', edge', ps', pt'⟩⟩, conn', simple'⟩ := ε
  unfold PresentedDiagram.code at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hn, hm, h⟩ := h
  subst hn hm
  obtain ⟨hsrc, h⟩ := List.append_inj h (by simp)
  obtain ⟨htgt, h⟩ := List.append_inj h (by simp)
  obtain ⟨hvtx, h⟩ := List.append_inj h (by simp)
  obtain ⟨hl, hr⟩ := List.append_inj h (by simp)
  cases fin_fun_ext hsrc
  cases fin_fun_ext htgt
  cases ofFn_inj hvtx
  have hedge : edge = edge' := funext fun e =>
    DependencyEdge.ext_positions ((ps e).trans (ps' e).symm) ((pt e).trans (pt' e).symm)
      (congrFun (ofFn_inj hl) e) (congrFun (ofFn_inj hr) e)
  cases hedge
  rfl

end Presented

/-! ## Classes of diagrams -/

section Classes

variable {σ : Signature} {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

/-- A diagram over `Φ`'s constellation, renamed onto `Φ` itself. -/
noncomputable def DiagramOver.onRaw (δ : DiagramOver (quotientOfRaw Φ) A) : PresentedDiagram Φ A :=
  (δ.represent rfl).presentedDiagram δ.diagram

/-- Renaming onto `Φ` keeps the class. -/
theorem DiagramOver.onRaw_class (δ : DiagramOver (quotientOfRaw Φ) A) :
    sourceDiagramOf (presentedDiagramOver δ.onRaw) = sourceDiagramOf δ :=
  sourceDiagram_eq_of_iso (δ.transportFixesIsomorphism (δ.represent_fixes rfl))

/-- A chosen representative of a class. -/
noncomputable def SourceDiagram.rep (d : SourceDiagram (quotientOfRaw Φ) A) :
    DiagramOver (quotientOfRaw Φ) A :=
  Classical.choose (Quotient.exists_rep d)

theorem SourceDiagram.rep_class (d : SourceDiagram (quotientOfRaw Φ) A) :
    sourceDiagramOf d.rep = d :=
  Classical.choose_spec (Quotient.exists_rep d)

/-- The **code of a class**: the code of a representative, renamed onto `Φ`. -/
noncomputable def SourceDiagram.code (d : SourceDiagram (quotientOfRaw Φ) A) : List Nat :=
  d.rep.onRaw.code

/-- **Classes with equal codes are equal.** -/
theorem SourceDiagram.code_injective {d d' : SourceDiagram (quotientOfRaw Φ) A}
    (h : d.code = d'.code) : d = d' := by
  have h' : d.rep.onRaw = d'.rep.onRaw := PresentedDiagram.code_injective h
  calc d = sourceDiagramOf d.rep := d.rep_class.symm
    _ = sourceDiagramOf (presentedDiagramOver d.rep.onRaw) := (DiagramOver.onRaw_class _).symm
    _ = sourceDiagramOf (presentedDiagramOver d'.rep.onRaw) := by rw [h']
    _ = sourceDiagramOf d'.rep := DiagramOver.onRaw_class _
    _ = d' := d'.rep_class

/-- A class's code as a number. -/
noncomputable def SourceDiagram.natCode (d : SourceDiagram (quotientOfRaw Φ) A) : Nat :=
  listCode d.code

/-- **The classes are countable**: different classes have different numbers. -/
theorem SourceDiagram.natCode_injective {d d' : SourceDiagram (quotientOfRaw Φ) A}
    (h : d.natCode = d'.natCode) : d = d' :=
  SourceDiagram.code_injective (listCode_injective h)

end Classes

end TranscendentalSyntax.SourceStellar
