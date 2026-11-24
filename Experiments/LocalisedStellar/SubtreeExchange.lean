import TranscendentalSyntax.LocatedSoundness

/-!
# The localised stellar model: exchanging two subtrees

The relocation of the stable sites that exchanges the sequent addresses below two apart addresses,
for the bracketings of the localised stellar model ((V0) in #58, C3). Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**What it proves.** The exchange of the subtrees below `s` and `t` (`swapReloc s t`) sends the
address at a route below `s` to the one at the same route below `t`, and back, and keeps every other
site, when the two subtrees are apart; otherwise it is the identity. When they are apart:
- it is an involution (`swapReloc_map_map`);
- it moves the subtree below `s` onto the one below `t`, in the sense of the main library's
  `SiteRelocation.MovesBelow` (`swapReloc_movesBelow`), and maps each subtree into the other
  (`swapReloc_below`);
- it keeps every site outside the two (`swapReloc_fix`).
The main library's `SiteRelocation.swap` exchanges two sites, not two subtrees.

A conclusion index is fresh for a placement when it is above every index of its addresses:
`freshIndex` is one (`lt_freshIndex`), so the subtree below the root of that conclusion is apart
from those of the placement.

**Its contract here.** None of the items of `LocalisedStellar.Core`: only the main library's
addresses, stable sites and relocations.

**Changes from the research proofs.** The exchange is defined here by the route of a site below an
address, chosen classically, which is unique (`route_eq_choose`); the probe computes it from the
routes' prefixes. The statements about `swapReloc` are the probe's, under the same names. The
probe's `relocTrans`, one relocation after another, is the main library's `SiteRelocation.comp`,
with its arguments in the other order.

**Scope.** Sequent addresses as the main library has them; the sites that are not addresses
(`StableSite.position`) are kept.

Statements of the research probe `Probe/BlockFactsRelocation.lean` (its exchange of two subtrees and
its fresh index), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Exchanging two subtrees -/

section Exchange

variable {s t : SequentVertex}

/-- **The address at the route `π` below an address is below it.** -/
theorem below_address {u : SequentVertex} (π : List Branch) :
    Below u (.address (u.1, u.2 ++ π)) :=
  ⟨π, rfl⟩

/-- **The route from an address down to a site below it is unique.** -/
theorem route_eq_choose {u : SequentVertex} {π : List Branch}
    (h : Below u (.address (u.1, u.2 ++ π))) : h.choose = π :=
  (List.append_cancel_left
    (congrArg Prod.snd (StableSite.address.inj h.choose_spec))).symm

open Classical in
/-- **The exchange of the subtrees below `s` and `t`**, route by route; every other site is kept. -/
noncomputable def swapSite (s t : SequentVertex) (ℓ : StableSite) : StableSite :=
  if h : Below s ℓ then .address (t.1, t.2 ++ h.choose)
  else if h : Below t ℓ then .address (s.1, s.2 ++ h.choose) else ℓ

theorem swapSite_source (s t : SequentVertex) (π : List Branch) :
    swapSite s t (.address (s.1, s.2 ++ π)) = .address (t.1, t.2 ++ π) := by
  have h : Below s (.address (s.1, s.2 ++ π)) := below_address π
  rw [swapSite, dite_eq_left h, route_eq_choose]

theorem swapSite_target (hap : Apart (Below s) (Below t)) (π : List Branch) :
    swapSite s t (.address (t.1, t.2 ++ π)) = .address (s.1, s.2 ++ π) := by
  have h : Below t (.address (t.1, t.2 ++ π)) := below_address π
  rw [swapSite, dite_eq_right (fun h' => hap _ h' h), dite_eq_left h, route_eq_choose]

theorem swapSite_of_not_below {ℓ : StableSite} (hs : ¬ Below s ℓ) (ht : ¬ Below t ℓ) :
    swapSite s t ℓ = ℓ := by
  rw [swapSite, dite_eq_right hs, dite_eq_right ht]

/-- **The exchange is an involution**, when the two subtrees are apart. -/
theorem swapSite_swapSite (hap : Apart (Below s) (Below t)) (ℓ : StableSite) :
    swapSite s t (swapSite s t ℓ) = ℓ := by
  by_cases hs : Below s ℓ
  · obtain ⟨π, rfl⟩ := hs
    rw [swapSite_source, swapSite_target hap]
  · by_cases ht : Below t ℓ
    · obtain ⟨π, rfl⟩ := ht
      rw [swapSite_target hap, swapSite_source]
    · rw [swapSite_of_not_below hs ht, swapSite_of_not_below hs ht]

open Classical in
/-- **The relocation exchanging the subtrees below `s` and `t`**, when they are apart; the identity
otherwise. -/
noncomputable def swapReloc (s t : SequentVertex) : SiteRelocation where
  map ℓ := if Apart (Below s) (Below t) then swapSite s t ℓ else ℓ
  injective {ℓ ℓ'} h := by
    have h' : (if Apart (Below s) (Below t) then swapSite s t ℓ else ℓ) =
        (if Apart (Below s) (Below t) then swapSite s t ℓ' else ℓ') := h
    by_cases hap : Apart (Below s) (Below t)
    · rw [ite_eq_left hap, ite_eq_left hap] at h'
      rw [← swapSite_swapSite hap ℓ, h', swapSite_swapSite hap]
    · rwa [ite_eq_right hap, ite_eq_right hap] at h'

theorem swapReloc_map (hap : Apart (Below s) (Below t)) (ℓ : StableSite) :
    (swapReloc s t).map ℓ = swapSite s t ℓ :=
  ite_eq_left hap

/-- **It is an involution.** -/
theorem swapReloc_map_map (hap : Apart (Below s) (Below t)) (ℓ : StableSite) :
    (swapReloc s t).map ((swapReloc s t).map ℓ) = ℓ := by
  rw [swapReloc_map hap, swapReloc_map hap, swapSite_swapSite hap]

/-- **It moves the subtree below `s` onto the one below `t`.** -/
theorem swapReloc_movesBelow (hap : Apart (Below s) (Below t)) :
    (swapReloc s t).MovesBelow s t :=
  fun π => by rw [swapReloc_map hap, swapSite_source]

/-- **It keeps every site outside the two subtrees.** -/
theorem swapReloc_fix (hap : Apart (Below s) (Below t)) {ℓ : StableSite} (hs : ¬ Below s ℓ)
    (ht : ¬ Below t ℓ) : (swapReloc s t).map ℓ = ℓ := by
  rw [swapReloc_map hap, swapSite_of_not_below hs ht]

/-- **It sends the subtree below `s` into the one below `t`, and back.** -/
theorem swapReloc_below (hap : Apart (Below s) (Below t)) {ℓ : StableSite} :
    (Below s ℓ → Below t ((swapReloc s t).map ℓ)) ∧
      (Below t ℓ → Below s ((swapReloc s t).map ℓ)) := by
  rw [swapReloc_map hap]
  refine ⟨fun ⟨π, e⟩ => ?_, fun ⟨π, e⟩ => ?_⟩
  · subst e
    rw [swapSite_source]
    exact below_address π
  · subst e
    rw [swapSite_target hap]
    exact below_address π

end Exchange

/-! ## A fresh conclusion index -/

section Fresh

/-- **A conclusion index above every index of the placement.** -/
def freshIndex (Θ : Placement) : Nat :=
  Θ.foldr (fun c n => max (c.2.1 + 1) n) 0

theorem lt_freshIndex : ∀ {Θ : Placement} {c : Formula × SequentVertex}, c ∈ Θ →
    c.2.1 < freshIndex Θ
  | d :: Θ, c, h => by
      show c.2.1 < max (d.2.1 + 1) (freshIndex Θ)
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := lt_freshIndex h
        omega

end Fresh

end TranscendentalSyntax.MLL.LocalisedStellar
