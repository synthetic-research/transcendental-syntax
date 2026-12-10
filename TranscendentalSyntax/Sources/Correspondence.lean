import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Sources.ES2022

/-!
# ES2022's diagrams are the library's interactions

A constellation `Φ` translates into a programme (`programme Φ`): each ray into an item
(`Ray.toItem`), an uncoloured ray into a term and a coloured ray `c(t)` into the literal with the
polarity of `c` as sign, the underlying symbol of `c` as symbol and `t` as argument. Fix a
selection `A` closed under `op` (the paper's Choice 2, F2), with underlying symbols `⌊A⌋`.

* **Duality is complementarity** (`dual_iff`): two rays are dual for `A` (ES2022,
  Definition 2.11) exactly when their items are complementary literals on `⌊A⌋`.
* **Diagrams are admissible interactions.** A diagram on `A` over `Φ` gives an interaction
  admissible on `⌊A⌋` (`Diagram.toInteraction_admissible`), and an interaction admissible on `⌊A⌋`
  gives a diagram (`Diagram.ofInteraction`). The interaction of the diagram of an interaction is
  that interaction (`Diagram.toInteraction_ofInteraction`), and the diagram of the interaction of
  a diagram is isomorphic to it (`Diagram.ofInteraction_toInteraction`).
* **Isomorphism agrees** (`Diagram.isomorphic_iff`): two diagrams are isomorphic (the paper's
  Definition 2.6 (def:diagram)) exactly when their interactions are. `Interaction.Iso` misbehaves
  on interactions whose links repeat or name missing instances; the agreement holds on the
  interactions of diagrams, which are the admissible ones (`isomorphic_ofInteraction_iff`).
* **Correctness is solvability** (`Diagram.solves_equations_iff`,
  `Diagram.correct_iff_solvable`): ES2022's underlying problem (Definitions 2.21 and 2.23) and the
  equations of the interaction have the same solutions.
* **Actualisation is the resolvent** (`Diagram.actualisationWith_map`): with the same
  substitution, the actualisation (Definition 2.23) is the resolvent, item by item; with their
  own principal solutions they are variants (`Diagram.actualisation_variant`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v

variable {Symbol : Type u}

/-! ## Rays as items -/

namespace Ray

/-- The item of a ray: an uncoloured ray is a term, and a coloured ray `c(t)` is the literal
with the polarity of `c` as its sign, the underlying symbol of `c` as its symbol and `t` as its
argument. -/
def toItem : Ray Symbol → Item Symbol
  | .uncoloured t => .term t
  | .coloured c t => .literal ⟨c.polarity, c.symbol, t⟩

/-- The ray of an item, inverse to `toItem`. -/
def ofItem : Item Symbol → Ray Symbol
  | .term t => .uncoloured t
  | .literal a => .coloured ⟨a.sign, a.symbol⟩ a.arg

@[simp] theorem ofItem_toItem (r : Ray Symbol) : ofItem r.toItem = r := by
  cases r <;> rfl

@[simp] theorem toItem_ofItem (x : Item Symbol) : (ofItem x).toItem = x := by
  cases x <;> rfl

theorem toItem_injective {r r' : Ray Symbol} (h : r.toItem = r'.toItem) : r = r' := by
  rw [← ofItem_toItem r, h, ofItem_toItem]

theorem toItem_eq_literal {r : Ray Symbol} {a : Literal Symbol} :
    r.toItem = .literal a ↔ r = .coloured ⟨a.sign, a.symbol⟩ a.arg := by
  constructor
  · intro h
    rw [← ofItem_toItem r, h]
    rfl
  · rintro rfl
    rfl

theorem toItem_subst (θ : Nat → Term Symbol) (r : Ray Symbol) :
    (r.subst θ).toItem = r.toItem.subst θ := by
  cases r <;> rfl

theorem toItem_rename (f : Nat → Nat) (r : Ray Symbol) :
    (r.rename f).toItem = r.toItem.rename f :=
  toItem_subst _ r

end Ray

/-- The programme of a constellation: each star as the clause of the items of its rays. -/
def programme {ι : Type v} (Φ : ι → Star Symbol) (i : ι) : Clause Symbol :=
  (Φ i).map Ray.toItem

theorem programme_getElem? {ι : Type v} (Φ : ι → Star Symbol) (i : ι) (k : Nat) :
    (programme Φ i)[k]? = (Φ i)[k]?.map Ray.toItem := by
  simp [programme]

theorem programme_length {ι : Type v} (Φ : ι → Star Symbol) (i : ι) :
    (programme Φ i).length = (Φ i).length := by
  simp [programme]

/-! ## Duality is complementarity -/

/-- Dual rays are coloured, and their items are complementary literals whose symbol is an
underlying symbol of the selection. -/
theorem Dual.toItem {A : Colour Symbol → Prop} {r r' : Ray Symbol} (h : Dual A r r') :
    ∃ a b : Literal Symbol, r.toItem = .literal a ∧ r'.toItem = .literal b ∧
      underlyingSymbols A a.symbol ∧ a.Complementary b := by
  cases r with
  | uncoloured _ => cases h
  | coloured c t =>
      cases r' with
      | uncoloured _ => cases h
      | coloured c' t' =>
          obtain ⟨hc, -, hop, hu⟩ := h
          subst hop
          exact ⟨_, _, rfl, rfl, ⟨c'.op, hc, rfl⟩, Sign.flip_ne _, rfl, alphaUnifiable_iff.mp hu⟩

/-- **Duality is complementarity.** For a selection `A` closed under `op`, two rays are dual
for `A` exactly when their items are complementary literals whose symbol is an underlying
symbol of `A`. -/
theorem dual_iff {A : Colour Symbol → Prop} (hA : OpClosed A) {r r' : Ray Symbol} :
    Dual A r r' ↔ ∃ a b : Literal Symbol, r.toItem = .literal a ∧ r'.toItem = .literal b ∧
      underlyingSymbols A a.symbol ∧ a.Complementary b := by
  refine ⟨Dual.toItem, ?_⟩
  rintro ⟨a, b, ha, hb, hs, hsign, hsym, hu⟩
  rw [Ray.toItem_eq_literal] at ha hb
  subst ha hb
  refine ⟨(hA.mem_iff _).mpr hs, (hA.mem_iff _).mpr ?_, ?_, alphaUnifiable_iff.mpr hu⟩
  · show underlyingSymbols A b.symbol
    rw [← hsym]
    exact hs
  · have hb' : b.sign = a.sign.flip := Sign.ne_iff_eq_flip.mp hsign
    simp only [Colour.op, hb', Sign.flip_flip, hsym]

/-! ## Diagrams as interactions -/

namespace Port

/-- The occurrence of a port: the number of its vertex and its position. -/
def toOccurrence {n : Nat} (p : Port n) : Occurrence :=
  ⟨p.vertex.val, p.position⟩

theorem toOccurrence_injective {n : Nat} {p q : Port n}
    (h : p.toOccurrence = q.toOccurrence) : p = q := by
  obtain ⟨⟨v, hv⟩, j⟩ := p
  obtain ⟨⟨w, hw⟩, k⟩ := q
  simp only [toOccurrence, Occurrence.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

end Port

/-- Paths in a multigraph compose. -/
theorem Joined.trans {n m : Nat} {ends : Fin m → Port n × Port n} {u v w : Fin n}
    (h : Joined ends u v) (h' : Joined ends v w) : Joined ends u w := by
  induction h' with
  | refl => exact h
  | step e _ hvw ih => exact .step e ih hvw

/-- Paths in a multigraph reverse. -/
theorem Joined.symm {n m : Nat} {ends : Fin m → Port n × Port n} {v w : Fin n}
    (h : Joined ends v w) : Joined ends w v := by
  induction h with
  | refl => exact .refl _
  | step e _ hvw ih => exact (Joined.step e (.refl _) hvw.symm).trans ih

namespace Diagram

variable {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

/-- The link of an edge: the occurrences of its two ports. -/
def link (δ : Diagram Φ A) (e : Fin δ.edgeCount) : Link :=
  ((δ.ends e).1.toOccurrence, (δ.ends e).2.toOccurrence)

/-- The interaction of a diagram: its vertices as instances, each the index of its star, and
its edges as links. -/
def toInteraction (δ : Diagram Φ A) : Interaction ι where
  instances := List.ofFn δ.star
  links := List.ofFn δ.link

theorem length_instances (δ : Diagram Φ A) :
    δ.toInteraction.instances.length = δ.vertexCount :=
  List.length_ofFn

theorem instances_getElem? (δ : Diagram Φ A) (n : Nat) :
    δ.toInteraction.instances[n]? =
      if h : n < δ.vertexCount then some (δ.star ⟨n, h⟩) else none :=
  List.getElem?_ofFn

theorem mem_links {δ : Diagram Φ A} {l : Link} :
    l ∈ δ.toInteraction.links ↔ ∃ e, δ.link e = l :=
  List.mem_ofFn

theorem link_eq_iff {δ : Diagram Φ A} {e : Fin δ.edgeCount} {p q : Port δ.vertexCount} :
    δ.link e = (p.toOccurrence, q.toOccurrence) ↔ δ.ends e = (p, q) := by
  constructor
  · intro h
    simp only [link, Prod.mk.injEq] at h
    exact Prod.ext (Port.toOccurrence_injective h.1) (Port.toOccurrence_injective h.2)
  · intro h
    simp only [link, h]

/-- The item at an occurrence of the interaction of a diagram: the item of the ray at the port
it names. -/
theorem item_eq (δ : Diagram Φ A) (o : Occurrence) :
    δ.toInteraction.item (programme Φ) o =
      if h : o.inst < δ.vertexCount then (δ.ray ⟨⟨o.inst, h⟩, o.pos⟩).map Ray.toItem
      else none := by
  unfold Interaction.item
  rw [instances_getElem?]
  split
  · simp [ray, programme_getElem?]
  · rfl

theorem item_toOccurrence (δ : Diagram Φ A) (p : Port δ.vertexCount) :
    δ.toInteraction.item (programme Φ) p.toOccurrence = (δ.ray p).map Ray.toItem := by
  rw [item_eq]
  split
  · rfl
  · rename_i h
    exact absurd p.vertex.isLt h

theorem literal_toOccurrence (δ : Diagram Φ A) (p : Port δ.vertexCount) :
    δ.toInteraction.literal (programme Φ) p.toOccurrence =
      (δ.ray p).bind fun r => r.toItem.literal? := by
  unfold Interaction.literal
  rw [item_toOccurrence]
  cases δ.ray p <;> rfl

theorem literal_of_ray {δ : Diagram Φ A} {p : Port δ.vertexCount} {r : Ray Symbol}
    {a : Literal Symbol} (hr : δ.ray p = some r) (ha : r.toItem = .literal a) :
    δ.toInteraction.literal (programme Φ) p.toOccurrence = some a := by
  rw [literal_toOccurrence, hr]
  simp [ha]

/-- The argument at the port of a coloured ray, renamed by its vertex. -/
theorem argument_of_ray {δ : Diagram Φ A} {p : Port δ.vertexCount} {c : Colour Symbol}
    {t : Term Symbol} (hr : δ.ray p = some (.coloured c t)) :
    δ.toInteraction.argument (programme Φ) p.toOccurrence =
      some (t.rename (slot p.vertex)) := by
  unfold Interaction.argument
  rw [literal_of_ray hr rfl]
  rfl

/-- An occurrence is linked exactly when its port is not free. -/
theorem mem_endpoints_toOccurrence (δ : Diagram Φ A) (p : Port δ.vertexCount) :
    p.toOccurrence ∈ δ.toInteraction.endpoints ↔ ¬ δ.Free p := by
  rw [Interaction.mem_endpoints]
  constructor
  · rintro ⟨l, hl, ho⟩ hfree
    obtain ⟨e, rfl⟩ := mem_links.mp hl
    rcases ho with ho | ho
    · exact (hfree e).1 (Port.toOccurrence_injective ho).symm
    · exact (hfree e).2 (Port.toOccurrence_injective ho).symm
  · intro h
    refine Classical.byContradiction fun hn => h fun e => ⟨fun h₁ => hn ?_, fun h₂ => hn ?_⟩
    · exact ⟨δ.link e, mem_links.mpr ⟨e, rfl⟩, Or.inl (by simp only [link, h₁])⟩
    · exact ⟨δ.link e, mem_links.mpr ⟨e, rfl⟩, Or.inr (by simp only [link, h₂])⟩

/-- Two edges whose links share an occurrence are the same edge: ray-injectivity. -/
theorem edge_eq_of_link {δ : Diagram Φ A} {e e' : Fin δ.edgeCount} {o : Occurrence}
    (h : o = (δ.link e).1 ∨ o = (δ.link e).2) (h' : o = (δ.link e').1 ∨ o = (δ.link e').2) :
    e = e' := by
  simp only [link] at h h'
  have h'' : ∀ p : Port δ.vertexCount, o = p.toOccurrence →
      ((δ.ends e').1 = p ∨ (δ.ends e').2 = p) := fun p hp =>
    h'.imp (fun h => Port.toOccurrence_injective (h.symm.trans hp))
      (fun h => Port.toOccurrence_injective (h.symm.trans hp))
  rcases h with h | h
  · exact δ.rayInjective e e' _ (Or.inl rfl) (h'' _ h)
  · exact δ.rayInjective e e' _ (Or.inr rfl) (h'' _ h)

/-- The occurrences of the interaction of a diagram are each in at most one link. -/
theorem endpoints_nodup (δ : Diagram Φ A) : δ.toInteraction.endpoints.Nodup := by
  unfold Interaction.endpoints List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨e, rfl⟩ := mem_links.mp hl
    rw [List.pairwise_pair]
    intro h
    have hp := Port.toOccurrence_injective h
    obtain ⟨r, r', hr, hr', hd⟩ := δ.dual_ends e
    rw [hp, hr'] at hr
    cases hr
    exact not_dual_self A _ hd
  · show List.Pairwise _ (List.ofFn δ.link)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx y hy hxy
    simp only [List.getElem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    subst hxy
    have := edge_eq_of_link hx hy
    simp only [Fin.mk.injEq] at this
    omega

/-- A path of the diagram is a path between instances of its interaction. -/
theorem reaches_of_joined (δ : Diagram Φ A) {v w : Fin δ.vertexCount}
    (h : Joined δ.ends v w) : δ.toInteraction.Reaches v.val w.val := by
  induction h with
  | refl => exact .refl _
  | step e _ hvw ih =>
      refine .tail ih ⟨δ.link e, mem_links.mpr ⟨e, rfl⟩, ?_⟩
      rcases hvw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨by simp [link, Port.toOccurrence, h₁], by simp [link, Port.toOccurrence, h₂]⟩
      · exact Or.inr ⟨by simp [link, Port.toOccurrence, h₁], by simp [link, Port.toOccurrence, h₂]⟩

/-- **A diagram is an admissible interaction.** The interaction of a diagram on `A` is
admissible on the underlying symbols of `A`. -/
theorem toInteraction_admissible (δ : Diagram Φ A) :
    δ.toInteraction.Admissible (programme Φ) (underlyingSymbols A) where
  nonempty := by
    rw [← List.length_pos_iff, length_instances]
    exact δ.nonempty
  complementary := by
    intro l hl
    obtain ⟨e, rfl⟩ := mem_links.mp hl
    obtain ⟨r, r', hr, hr', hd⟩ := δ.dual_ends e
    obtain ⟨a, b, ha, hb, hs, hc⟩ := hd.toItem
    exact ⟨a, b, literal_of_ray hr ha, literal_of_ray hr' hb, hs, hc⟩
  disjoint := δ.endpoints_nodup
  connected := by
    intro n hn
    rw [length_instances] at hn
    exact δ.reaches_of_joined (δ.connected ⟨0, δ.nonempty⟩ ⟨n, hn⟩)

end Diagram

/-! ## Admissible interactions as diagrams -/

section OfInteraction

variable {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

/-- A literal of the programme of `Φ` at an occurrence is the item of a ray of `Φ`. -/
theorem ray_of_literal {δ : Interaction ι} {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal (programme Φ) o = some a) :
    ∃ (ho : o.inst < δ.instances.length) (r : Ray Symbol),
      (Φ (δ.instances[o.inst]'ho))[o.pos]? = some r ∧ r.toItem = .literal a := by
  obtain ⟨i, hi, hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  obtain ⟨ho, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [programme_getElem?, Option.map_eq_some_iff] at hk
  obtain ⟨r, hr, hra⟩ := hk
  exact ⟨ho, r, hr, hra⟩

/-- In an interaction whose occurrences are each in at most one link, two links that share an
occurrence have the same index. -/
theorem index_eq_of_nodup {δ : Interaction ι} (hnd : δ.endpoints.Nodup) {i j : Nat}
    (hi : i < δ.links.length) (hj : j < δ.links.length) {o : Occurrence}
    (ho : o = δ.links[i].1 ∨ o = δ.links[i].2) (ho' : o = δ.links[j].1 ∨ o = δ.links[j].2) :
    i = j := by
  unfold Interaction.endpoints List.Nodup at hnd
  rw [List.pairwise_flatMap] at hnd
  have hp := List.pairwise_iff_getElem.mp hnd.2
  have hmem : ∀ (k : Nat) (hk : k < δ.links.length), (o = δ.links[k].1 ∨ o = δ.links[k].2) →
      o ∈ [δ.links[k].1, δ.links[k].2] := by
    intro k hk h
    rcases h with rfl | rfl <;> simp
  refine Classical.byContradiction fun hij => ?_
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hp i j hi hj hlt o (hmem i hi ho) o (hmem j hj ho') rfl
  · exact hp j i hj hi hlt o (hmem j hj ho') o (hmem i hi ho) rfl

/-- A path between instances of an interaction is a path of any multigraph whose edges have
the links of the interaction as ends. -/
theorem joined_of_reaches {δ : Interaction ι}
    {ends : Fin δ.links.length → Port δ.instances.length × Port δ.instances.length}
    (hends : ∀ e : Fin δ.links.length, (ends e).1.toOccurrence = δ.links[e.1].1 ∧
      (ends e).2.toOccurrence = δ.links[e.1].2)
    (hlt : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length) {n m : Nat} (h : δ.Reaches n m) :
    ∀ (hn : n < δ.instances.length) (hm : m < δ.instances.length),
      Joined ends ⟨n, hn⟩ ⟨m, hm⟩ := by
  induction h with
  | refl => exact fun _ _ => .refl _
  | @tail m k _ hadj ih =>
      intro hn hk
      obtain ⟨l, hl, hcase⟩ := hadj
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hl
      have hm : m < δ.instances.length := by
        rcases hcase with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact h₁ ▸ hlt _ (Interaction.mem_endpoints.mpr ⟨_, hl, Or.inl rfl⟩)
        · exact h₂ ▸ hlt _ (Interaction.mem_endpoints.mpr ⟨_, hl, Or.inr rfl⟩)
      obtain ⟨he₁, he₂⟩ := hends ⟨d, hd⟩
      have hv₁ : (ends ⟨d, hd⟩).1.vertex.val = δ.links[d].1.inst :=
        congrArg Occurrence.inst he₁
      have hv₂ : (ends ⟨d, hd⟩).2.vertex.val = δ.links[d].2.inst :=
        congrArg Occurrence.inst he₂
      refine .step ⟨d, hd⟩ (ih hn hm) ?_
      rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨Fin.ext (hv₁.trans h₁), Fin.ext (hv₂.trans h₂)⟩
      · exact Or.inr ⟨Fin.ext (hv₁.trans h₁), Fin.ext (hv₂.trans h₂)⟩

/-- The port of an occurrence of an existing instance. -/
def portOf (δ : Interaction ι) (o : Occurrence) (h : o.inst < δ.instances.length) :
    Port δ.instances.length :=
  ⟨⟨o.inst, h⟩, o.pos⟩

/-- The ports of the two ends of a link of an admissible interaction. -/
def endsOf {P : ι → Clause Symbol} {B : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P B) (e : Fin δ.links.length) :
    Port δ.instances.length × Port δ.instances.length :=
  (portOf δ δ.links[e.1].1 (h.inst_lt_of_mem_endpoints
      (Interaction.mem_endpoints.mpr ⟨_, List.getElem_mem e.2, Or.inl rfl⟩)),
    portOf δ δ.links[e.1].2 (h.inst_lt_of_mem_endpoints
      (Interaction.mem_endpoints.mpr ⟨_, List.getElem_mem e.2, Or.inr rfl⟩)))

theorem endsOf_toOccurrence {P : ι → Clause Symbol} {B : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P B) (e : Fin δ.links.length) :
    (endsOf h e).1.toOccurrence = δ.links[e.1].1 ∧ (endsOf h e).2.toOccurrence = δ.links[e.1].2 :=
  ⟨rfl, rfl⟩

/-- The diagram of an interaction admissible on the underlying symbols of a selection `A`
closed under `op`: its instances as vertices, each labelled by its index, and its links as
edges. -/
def Diagram.ofInteraction (hA : OpClosed A) (δ : Interaction ι)
    (h : δ.Admissible (programme Φ) (underlyingSymbols A)) : Diagram Φ A where
  vertexCount := δ.instances.length
  edgeCount := δ.links.length
  star v := δ.instances[v.1]'v.2
  ends := endsOf h
  dependency e := by
    obtain ⟨a, b, ha, hb, hs, hc⟩ := h.complementary _ (List.getElem_mem e.2)
    obtain ⟨ho, r, hr, hra⟩ := ray_of_literal ha
    obtain ⟨ho', r', hr', hrb⟩ := ray_of_literal hb
    exact ⟨r, r', hr, hr', (dual_iff hA).mpr ⟨a, b, hra, hrb, hs, hc⟩⟩
  nonempty := List.length_pos_iff.mpr h.nonempty
  connected v w := by
    have hpos : 0 < δ.instances.length := List.length_pos_iff.mpr h.nonempty
    have hj : ∀ u : Fin δ.instances.length, Joined (endsOf h) ⟨0, hpos⟩ u := fun u =>
      joined_of_reaches (endsOf_toOccurrence h) (fun _ => h.inst_lt_of_mem_endpoints)
        (h.connected u.1 u.2) hpos u.2
    exact (hj v).symm.trans (hj w)
  rayInjective e e' p h₁ h₂ := by
    have hp : ∀ d : Fin δ.links.length, ((endsOf h d).1 = p ∨ (endsOf h d).2 = p) →
        p.toOccurrence = δ.links[d.1].1 ∨ p.toOccurrence = δ.links[d.1].2 := by
      intro d hd
      rcases hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Fin.ext (index_eq_of_nodup h.disjoint e.2 e'.2 (hp e h₁) (hp e' h₂))

end OfInteraction

/-! ## Round trips -/

namespace Diagram

variable {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

theorem links_getElem (δ : Diagram Φ A) (i : Nat) (hi : i < δ.toInteraction.links.length) :
    δ.toInteraction.links[i] = δ.link ⟨i, by simpa [toInteraction] using hi⟩ :=
  List.getElem_ofFn _

/-- The interaction of the diagram of an admissible interaction is that interaction. -/
theorem toInteraction_ofInteraction (hA : OpClosed A) (δ : Interaction ι)
    (h : δ.Admissible (programme Φ) (underlyingSymbols A)) :
    (ofInteraction hA δ h).toInteraction = δ := by
  show Interaction.mk (List.ofFn fun v : Fin δ.instances.length => δ.instances[v.1])
    (List.ofFn fun e : Fin δ.links.length => δ.links[e.1]) = δ
  rw [List.ofFn_getElem, List.ofFn_getElem]

/-- The diagram of the interaction of a diagram is isomorphic to it, by renumbering nothing. -/
def ofInteractionIso (hA : OpClosed A) (δ : Diagram Φ A) :
    Iso (ofInteraction hA δ.toInteraction δ.toInteraction_admissible) δ where
  vertex v := Fin.cast (length_instances δ) v
  vertexInv v := Fin.cast (length_instances δ).symm v
  edge e := Fin.cast List.length_ofFn e
  edgeInv e := Fin.cast List.length_ofFn.symm e
  vertexInv_vertex _ := rfl
  vertex_vertexInv _ := rfl
  edgeInv_edge _ := rfl
  edge_edgeInv _ := rfl
  star v := (List.getElem_ofFn _).symm
  ends e := by
    have h := δ.links_getElem e.1 e.2
    exact Or.inl (Prod.ext (Port.toOccurrence_injective (congrArg Prod.fst h).symm)
      (Port.toOccurrence_injective (congrArg Prod.snd h).symm))

theorem ofInteraction_toInteraction (hA : OpClosed A) (δ : Diagram Φ A) :
    Isomorphic (ofInteraction hA δ.toInteraction δ.toInteraction_admissible) δ :=
  ⟨ofInteractionIso hA δ⟩

/-! ## Isomorphism -/

/-- A map of vertices, on vertex numbers: the identity beyond the vertices. -/
def vertexNumber {n n' : Nat} (f : Fin n → Fin n') (k : Nat) : Nat :=
  if h : k < n then (f ⟨k, h⟩).val else k

theorem vertexNumber_of_lt {n n' : Nat} (f : Fin n → Fin n') {k : Nat} (h : k < n) :
    vertexNumber f k = (f ⟨k, h⟩).val := by
  simp [vertexNumber, h]

theorem vertexNumber_val {n n' : Nat} (f : Fin n → Fin n') (v : Fin n) :
    vertexNumber f v.val = (f v).val :=
  vertexNumber_of_lt f v.isLt

/-- An edge whose ends are those of another edge, up to a map of vertices, links the images of
the occurrences of the other's link. -/
theorem linked_of_sameEnds {δ δ' : Diagram Φ A} (f : Fin δ.vertexCount → Fin δ'.vertexCount)
    {e : Fin δ.edgeCount} {e' : Fin δ'.edgeCount}
    (h : SameEnds (δ'.ends e') (mapEnds f (δ.ends e))) :
    δ'.toInteraction.Linked ((δ.link e).1.relabel (vertexNumber f))
      ((δ.link e).2.relabel (vertexNumber f)) := by
  have h₁ : (δ.link e).1.relabel (vertexNumber f) = ((δ.ends e).1.map f).toOccurrence := by
    simp [link, Occurrence.relabel, Port.toOccurrence, Port.map, vertexNumber_val]
  have h₂ : (δ.link e).2.relabel (vertexNumber f) = ((δ.ends e).2.map f).toOccurrence := by
    simp [link, Occurrence.relabel, Port.toOccurrence, Port.map, vertexNumber_val]
  rw [h₁, h₂]
  rcases h with h | h
  · exact Or.inl (mem_links.mpr ⟨e', link_eq_iff.mpr h⟩)
  · exact Or.inr (mem_links.mpr ⟨e', link_eq_iff.mpr h⟩)

/-- An isomorphism of diagrams is an isomorphism of their interactions. -/
def Iso.toInteraction {δ δ' : Diagram Φ A} (φ : Iso δ δ') :
    Interaction.Iso δ.toInteraction δ'.toInteraction where
  toFun := vertexNumber φ.vertex
  invFun := vertexNumber φ.vertexInv
  toFun_lt n hn := by
    rw [length_instances] at hn ⊢
    rw [vertexNumber_of_lt _ hn]
    exact (φ.vertex _).isLt
  invFun_lt m hm := by
    rw [length_instances] at hm ⊢
    rw [vertexNumber_of_lt _ hm]
    exact (φ.vertexInv _).isLt
  left_inv n hn := by
    rw [length_instances] at hn
    rw [vertexNumber_of_lt _ hn, vertexNumber_val, φ.vertexInv_vertex]
  right_inv m hm := by
    rw [length_instances] at hm
    rw [vertexNumber_of_lt _ hm, vertexNumber_val, φ.vertex_vertexInv]
  label n hn := by
    rw [length_instances] at hn
    rw [vertexNumber_of_lt _ hn, instances_getElem?, instances_getElem?]
    simp [hn, φ.star]
  links_fwd l hl := by
    obtain ⟨e, rfl⟩ := mem_links.mp hl
    exact linked_of_sameEnds φ.vertex (φ.ends e)
  links_bwd l hl := by
    obtain ⟨e, rfl⟩ := mem_links.mp hl
    exact linked_of_sameEnds φ.vertexInv (φ.symm.ends e)

/-- Two edges with the same ends are the same edge: ray-injectivity. -/
theorem eq_of_sameEnds (δ : Diagram Φ A) {d d' : Fin δ.edgeCount}
    (h : SameEnds (δ.ends d) (δ.ends d')) : d = d' := by
  rcases h with h | h
  · exact δ.rayInjective d d' (δ.ends d).1 (Or.inl rfl) (Or.inl (by rw [h]))
  · exact δ.rayInjective d d' (δ.ends d).1 (Or.inl rfl) (Or.inr (by rw [h]))

theorem mapEnds_mapEnds {n n' n'' : Nat} (f : Fin n → Fin n') (g : Fin n' → Fin n'')
    (a : Port n × Port n) : mapEnds g (mapEnds f a) = mapEnds (g ∘ f) a :=
  rfl

theorem mapEnds_of_eq_id {n : Nat} {f : Fin n → Fin n} (hf : ∀ v, f v = v)
    (a : Port n × Port n) : mapEnds f a = a := by
  obtain ⟨⟨v, j⟩, ⟨w, k⟩⟩ := a
  simp [mapEnds, Port.map, hf]

/-- An isomorphism of the interactions of two diagrams gives an isomorphism of the diagrams:
its instance maps are the vertex maps, and each edge goes to the edge whose link is the image
of its link. -/
theorem isomorphic_of_interaction {δ δ' : Diagram Φ A}
    (ψ : Interaction.Iso δ.toInteraction δ'.toInteraction) : Isomorphic δ δ' := by
  have hlt : ∀ v : Fin δ.vertexCount, ψ.toFun v.val < δ'.vertexCount := fun v => by
    have := ψ.toFun_lt v.val (by rw [length_instances]; exact v.isLt)
    rwa [length_instances] at this
  have hlt' : ∀ w : Fin δ'.vertexCount, ψ.invFun w.val < δ.vertexCount := fun w => by
    have := ψ.invFun_lt w.val (by rw [length_instances]; exact w.isLt)
    rwa [length_instances] at this
  let f : Fin δ.vertexCount → Fin δ'.vertexCount := fun v => ⟨ψ.toFun v.val, hlt v⟩
  let g : Fin δ'.vertexCount → Fin δ.vertexCount := fun w => ⟨ψ.invFun w.val, hlt' w⟩
  have hgf : ∀ v, g (f v) = v := fun v =>
    Fin.ext (ψ.left_inv v.val (by rw [length_instances]; exact v.isLt))
  have hfg : ∀ w, f (g w) = w := fun w =>
    Fin.ext (ψ.right_inv w.val (by rw [length_instances]; exact w.isLt))
  have hfwd : ∀ d : Fin δ.edgeCount, ∃ d' : Fin δ'.edgeCount,
      SameEnds (δ'.ends d') (mapEnds f (δ.ends d)) := by
    intro d
    have hl := ψ.links_fwd (δ.link d) (mem_links.mpr ⟨d, rfl⟩)
    have h₁ : (δ.link d).1.relabel ψ.toFun = ((δ.ends d).1.map f).toOccurrence := rfl
    have h₂ : (δ.link d).2.relabel ψ.toFun = ((δ.ends d).2.map f).toOccurrence := rfl
    rw [h₁, h₂] at hl
    rcases hl with hl | hl
    · obtain ⟨d', hd'⟩ := mem_links.mp hl
      exact ⟨d', Or.inl (link_eq_iff.mp hd')⟩
    · obtain ⟨d', hd'⟩ := mem_links.mp hl
      exact ⟨d', Or.inr (link_eq_iff.mp hd')⟩
  have hbwd : ∀ d' : Fin δ'.edgeCount, ∃ d : Fin δ.edgeCount,
      SameEnds (δ.ends d) (mapEnds g (δ'.ends d')) := by
    intro d'
    have hl := ψ.links_bwd (δ'.link d') (mem_links.mpr ⟨d', rfl⟩)
    have h₁ : (δ'.link d').1.relabel ψ.invFun = ((δ'.ends d').1.map g).toOccurrence := rfl
    have h₂ : (δ'.link d').2.relabel ψ.invFun = ((δ'.ends d').2.map g).toOccurrence := rfl
    rw [h₁, h₂] at hl
    rcases hl with hl | hl
    · obtain ⟨d, hd⟩ := mem_links.mp hl
      exact ⟨d, Or.inl (link_eq_iff.mp hd)⟩
    · obtain ⟨d, hd⟩ := mem_links.mp hl
      exact ⟨d, Or.inr (link_eq_iff.mp hd)⟩
  refine ⟨{
    vertex := f
    vertexInv := g
    edge := fun d => Classical.choose (hfwd d)
    edgeInv := fun d' => Classical.choose (hbwd d')
    vertexInv_vertex := hgf
    vertex_vertexInv := hfg
    edgeInv_edge := fun d => ?_
    edge_edgeInv := fun d' => ?_
    star := fun v => ?_
    ends := fun d => Classical.choose_spec (hfwd d) }⟩
  · have h₁ := Classical.choose_spec (hfwd d)
    have h₂ := Classical.choose_spec (hbwd (Classical.choose (hfwd d)))
    have h₃ := h₂.trans (h₁.map g)
    rw [mapEnds_mapEnds, mapEnds_of_eq_id (f := g ∘ f) hgf] at h₃
    exact δ.eq_of_sameEnds h₃
  · have h₁ := Classical.choose_spec (hbwd d')
    have h₂ := Classical.choose_spec (hfwd (Classical.choose (hbwd d')))
    have h₃ := h₂.trans (h₁.map f)
    rw [mapEnds_mapEnds, mapEnds_of_eq_id (f := f ∘ g) hfg] at h₃
    exact δ'.eq_of_sameEnds h₃
  · have h := ψ.label v.val (by rw [length_instances]; exact v.isLt)
    rw [instances_getElem?, instances_getElem?] at h
    simpa [hlt v, v.isLt] using h

/-- **Isomorphism agrees.** Two diagrams are isomorphic exactly when their interactions are. -/
theorem isomorphic_iff {δ δ' : Diagram Φ A} :
    Isomorphic δ δ' ↔ Interaction.Isomorphic δ.toInteraction δ'.toInteraction :=
  ⟨fun ⟨φ⟩ => ⟨φ.toInteraction⟩, fun ⟨ψ⟩ => isomorphic_of_interaction ψ⟩

/-- Two interactions admissible on the underlying symbols of `A` are isomorphic exactly when
their diagrams are. -/
theorem isomorphic_ofInteraction_iff (hA : OpClosed A) {δ δ' : Interaction ι}
    (h : δ.Admissible (programme Φ) (underlyingSymbols A))
    (h' : δ'.Admissible (programme Φ) (underlyingSymbols A)) :
    Isomorphic (ofInteraction hA δ h) (ofInteraction hA δ' h') ↔ Interaction.Isomorphic δ δ' := by
  rw [isomorphic_iff, toInteraction_ofInteraction, toInteraction_ofInteraction]

/-! ## Correctness is solvability -/

/-- **Correctness is solvability.** The equations of the interaction of a diagram have the
solutions of its underlying problem. -/
theorem solves_equations_iff (δ : Diagram Φ A) (θ : Nat → Term Symbol) :
    FiniteUnification.Solves (δ.toInteraction.equations (programme Φ)) θ ↔
      FiniteUnification.Solves δ.problem θ := by
  rw [solves_problem_iff]
  constructor
  · intro h e c t c' t' hr hr'
    exact h _ (Interaction.mem_equations_of_mem_links (mem_links.mpr ⟨e, rfl⟩)
      (argument_of_ray hr) (argument_of_ray hr'))
  · intro h q hq
    obtain ⟨l, hl, h₁, h₂⟩ := Interaction.mem_equations.mp hq
    obtain ⟨e, rfl⟩ := mem_links.mp hl
    obtain ⟨c, t, c', t', hr, hr', -⟩ := δ.coloured_ends e
    have hq₁ : q.1 = t.rename (slot (δ.ends e).1.vertex) :=
      Option.some.inj (h₁.symm.trans (argument_of_ray hr))
    have hq₂ : q.2 = t'.rename (slot (δ.ends e).2.vertex) :=
      Option.some.inj (h₂.symm.trans (argument_of_ray hr'))
    rw [hq₁, hq₂]
    exact h e c t c' t' hr hr'

theorem correct_iff_solvable (δ : Diagram Φ A) :
    δ.Correct ↔ δ.toInteraction.Solvable (programme Φ) :=
  exists_congr fun θ => (solves_equations_iff δ θ).symm

theorem principal_iff (δ : Diagram Φ A) (μ : Nat → Term Symbol) :
    FiniteUnification.Principal δ.problem μ ↔
      FiniteUnification.Principal (δ.toInteraction.equations (programme Φ)) μ := by
  simp only [FiniteUnification.Principal, solves_equations_iff]

/-! ## Actualisation is the resolvent -/

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- The ports of a diagram are the occurrences of its interaction, in the same order. -/
theorem ports_map (δ : Diagram Φ A) :
    δ.ports.map Port.toOccurrence = δ.toInteraction.occurrences (programme Φ) := by
  unfold ports Interaction.occurrences
  rw [List.map_flatMap, length_instances, ← map_val_finRange, List.flatMap_map]
  congr 1
  funext v
  rw [instances_getElem?]
  simp [programme, Port.toOccurrence, v.isLt]

/-- The free ports of a diagram are the unlinked occurrences of its interaction, in the same
order. -/
theorem freePorts_map (δ : Diagram Φ A) :
    δ.freePorts.map Port.toOccurrence = δ.toInteraction.unlinked (programme Φ) := by
  unfold freePorts Interaction.unlinked
  rw [← ports_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  by_cases hf : δ.Free p
  · have : p.toOccurrence ∉ δ.toInteraction.endpoints :=
      fun h => (mem_endpoints_toOccurrence δ p).mp h hf
    simp [hf, this]
  · have : p.toOccurrence ∈ δ.toInteraction.endpoints :=
      (mem_endpoints_toOccurrence δ p).mpr hf
    simp [hf, this]

/-- **Actualisation is the resolvent.** With the same substitution, the items of the rays of
the actualisation are the resolvent, item by item. -/
theorem actualisationWith_map (δ : Diagram Φ A) (ψ : Nat → Term Symbol) :
    (δ.actualisationWith ψ).map Ray.toItem = δ.toInteraction.resolventWith (programme Φ) ψ := by
  unfold actualisationWith Interaction.resolventWith
  rw [← freePorts_map, List.filterMap_map, List.map_filterMap]
  congr 1
  funext p
  simp only [Function.comp, item_toOccurrence]
  cases δ.ray p with
  | none => rfl
  | some r => simp [Ray.toItem_subst, Ray.toItem_rename, Port.toOccurrence]

/-- The actualisation of a diagram, with the certified unifier's solution, and the resolvent of
its interaction are variants. -/
theorem actualisation_variant [DecidableEq Symbol] (δ : Diagram Φ A) :
    Clause.Variant (δ.actualisation.map Ray.toItem) (δ.toInteraction.resolvent (programme Φ)) := by
  unfold actualisation Interaction.resolvent
  rw [actualisationWith_map]
  by_cases hc : δ.Correct
  · obtain ⟨μ, hμ⟩ := correct_iff_solution.mp hc
    obtain ⟨ν, hν⟩ := Interaction.solvable_iff_unifier.mp ((correct_iff_solvable δ).mp hc)
    rw [hμ, hν]
    exact Interaction.resolventWith_variant ((principal_iff δ μ).mp (solution_principal hμ))
      (Interaction.unifier_principal hν)
  · have hμ : δ.solution = none := by
      cases h : δ.solution with
      | none => rfl
      | some μ => exact absurd (correct_iff_solution.mpr ⟨μ, h⟩) hc
    have hν : δ.toInteraction.unifier (programme Φ) = none := by
      cases h : δ.toInteraction.unifier (programme Φ) with
      | none => rfl
      | some ν =>
          exact absurd ((correct_iff_solvable δ).mpr
            (Interaction.solvable_iff_unifier.mpr ⟨ν, h⟩)) hc
    rw [hμ, hν]
    exact Clause.Variant.refl _

end Diagram

end ES2022

end TranscendentalSyntax
