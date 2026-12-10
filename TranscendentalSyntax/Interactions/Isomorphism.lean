import TranscendentalSyntax.Interactions.Interaction

/-!
# Isomorphism of interactions

Two interactions over the same family are *isomorphic* when a bijection of their
instances preserves the family index of each instance and carries links to links,
positions included. An isomorphism may exchange two instances of one index, but
never two positions of one clause. Execution counts isomorphism classes; this is
the convention of the paper (Definitions 2.6 and 2.8) and of Maestracci's thesis
(Definitions 405 and 419).
-/

namespace TranscendentalSyntax

universe u

namespace Interaction

variable {ι : Type u}

/-- An isomorphism of interactions: mutually inverse maps between their instance
numbers that preserve each instance's index and carry links to links.

It relates the two link lists by membership, through maps that are unconstrained outside the
instance ranges, so on its own it preserves neither disjointness nor the existence of the linked
instances:
* with identity maps, `⟨is, ls⟩` is isomorphic to `⟨is, l :: ls⟩` for every link `l ∈ ls`;
* with both maps `fun _ => 0`, `⟨[i], [(⟨0, 0⟩, ⟨0, 1⟩)]⟩` is isomorphic to
  `⟨[i], [(⟨0, 0⟩, ⟨0, 1⟩), (⟨5, 0⟩, ⟨5, 1⟩)]⟩`, whose second link names no instance.

Among interactions whose links are disjoint and name existing occurrences, admissible ones in
particular, it is the paper's isomorphism (Definition 2.6): a bijection on instances and on links
that preserves the family index of each instance and the positions of each link. It then maps the
linked occurrences of one side bijectively onto those of the other (`Iso.endpoints_perm`, in
`Interactions/Invariance.lean`). Execution relates accepted interactions only, so it is
unaffected. -/
structure Iso (δ δ' : Interaction ι) where
  toFun : Nat → Nat
  invFun : Nat → Nat
  toFun_lt : ∀ n < δ.instances.length, toFun n < δ'.instances.length
  invFun_lt : ∀ m < δ'.instances.length, invFun m < δ.instances.length
  left_inv : ∀ n < δ.instances.length, invFun (toFun n) = n
  right_inv : ∀ m < δ'.instances.length, toFun (invFun m) = m
  label : ∀ n < δ.instances.length, δ'.instances[toFun n]? = δ.instances[n]?
  links_fwd : ∀ l ∈ δ.links, δ'.Linked (l.1.relabel toFun) (l.2.relabel toFun)
  links_bwd : ∀ l ∈ δ'.links, δ.Linked (l.1.relabel invFun) (l.2.relabel invFun)

/-- Isomorphic interactions. -/
def Isomorphic (δ δ' : Interaction ι) : Prop :=
  Nonempty (Iso δ δ')

namespace Iso

/-- The identity isomorphism. -/
def refl (δ : Interaction ι) : Iso δ δ where
  toFun := id
  invFun := id
  toFun_lt := fun _ h => h
  invFun_lt := fun _ h => h
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  label := fun _ _ => rfl
  links_fwd := fun l hl => Or.inl (by simpa [Occurrence.relabel] using hl)
  links_bwd := fun l hl => Or.inl (by simpa [Occurrence.relabel] using hl)

/-- The inverse isomorphism. -/
def symm {δ δ' : Interaction ι} (e : Iso δ δ') : Iso δ' δ where
  toFun := e.invFun
  invFun := e.toFun
  toFun_lt := e.invFun_lt
  invFun_lt := e.toFun_lt
  left_inv := e.right_inv
  right_inv := e.left_inv
  label := fun m hm => by
    have := e.label (e.invFun m) (e.invFun_lt m hm)
    rw [e.right_inv m hm] at this
    exact this.symm
  links_fwd := e.links_bwd
  links_bwd := e.links_fwd

/-- The composite of two isomorphisms. -/
def trans {δ δ' δ'' : Interaction ι} (e : Iso δ δ') (e' : Iso δ' δ'') : Iso δ δ'' where
  toFun := e'.toFun ∘ e.toFun
  invFun := e.invFun ∘ e'.invFun
  toFun_lt := fun n hn => e'.toFun_lt _ (e.toFun_lt n hn)
  invFun_lt := fun m hm => e.invFun_lt _ (e'.invFun_lt m hm)
  left_inv := fun n hn => by
    simp only [Function.comp]
    rw [e'.left_inv _ (e.toFun_lt n hn), e.left_inv n hn]
  right_inv := fun m hm => by
    simp only [Function.comp]
    rw [e.right_inv _ (e'.invFun_lt m hm), e'.right_inv m hm]
  label := fun n hn => by
    simp only [Function.comp]
    rw [e'.label _ (e.toFun_lt n hn), e.label n hn]
  links_fwd := fun l hl => by
    rcases e.links_fwd l hl with h | h
    · exact e'.links_fwd _ h
    · exact (e'.links_fwd _ h).symm
  links_bwd := fun l hl => by
    rcases e'.links_bwd l hl with h | h
    · exact e.links_bwd _ h
    · exact (e.links_bwd _ h).symm

end Iso

theorem Isomorphic.refl (δ : Interaction ι) : Isomorphic δ δ :=
  ⟨Iso.refl δ⟩

theorem Isomorphic.symm {δ δ' : Interaction ι} (h : Isomorphic δ δ') : Isomorphic δ' δ :=
  h.elim fun e => ⟨e.symm⟩

theorem Isomorphic.trans {δ δ' δ'' : Interaction ι} (h : Isomorphic δ δ')
    (h' : Isomorphic δ' δ'') : Isomorphic δ δ'' :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

end Interaction

end TranscendentalSyntax
