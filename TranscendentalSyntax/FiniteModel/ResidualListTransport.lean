import TranscendentalSyntax.FiniteModel.PrincipalActualisation
import TranscendentalSyntax.FiniteModel.Residual

/-!
# Study 21 — Transport of ordered indexed residual lists

Uniform post-substitution changes only surviving ray addresses.
All port occurrences and their list positions remain intact.
-/

namespace TranscendentalSyntax
namespace ResidualListTransport

variable {Symbol : Type}

def instantiateRay (θ : Nat → Term Symbol) (ray : Ray Symbol) : Ray Symbol :=
  {ray with address := Term.subst θ ray.address}

def instantiateList (θ : Nat → Term Symbol)
    (rs : List (Port × Ray Symbol)) : List (Port × Ray Symbol) :=
  rs.map (fun item => (item.1, instantiateRay θ item.2))

private theorem map_filterMap (xs : List α) (f : α → Option β)
    (g : β → γ) :
    (xs.filterMap f).map g =
      xs.filterMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hfx : f x with
      | none => simp [List.filterMap_cons, hfx, ih]
      | some y => simp [List.filterMap_cons, hfx, ih]

private theorem map_flatMap (xs : List α) (f : α → List β)
    (g : β → γ) :
    (xs.flatMap f).map g =
      xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [List.flatMap_cons, List.map_append, ih]

theorem residualWith_postcompose
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol) (θ : Nat → Term Symbol) :
    OccurrenceResidual.residualWith catalog d
        (fun occ x => Term.subst θ (ρ occ x)) =
      instantiateList θ
        (OccurrenceResidual.residualWith catalog d ρ) := by
  unfold OccurrenceResidual.residualWith instantiateList
  rw [map_flatMap]
  congr 1
  funext occ
  cases hsource : d.instances[occ]? with
  | none => simp [hsource]
  | some template =>
      cases hcatalog : catalog[template]? with
      | none => simp [hsource, hcatalog]
      | some rays =>
          simp only [hsource, hcatalog]
          rw [map_filterMap]
          congr 1
          funext rayIndex
          by_cases hused : OccurrenceResidual.portUsed d ⟨occ, rayIndex⟩
          · simp [hused]
          · cases hray : rays[rayIndex]? with
            | none => simp [hused, hray]
            | some raw =>
                cases raw with
                | mk colour positive address =>
                    simp [hused, hray, instantiateRay, Term.subst_comp]

theorem instantiateList_ports
    (θ : Nat → Term Symbol) (rs : List (Port × Ray Symbol)) :
    (instantiateList θ rs).map Prod.fst = rs.map Prod.fst := by
  simp [instantiateList, List.map_map]

theorem instantiateList_length
    (θ : Nat → Term Symbol) (rs : List (Port × Ray Symbol)) :
    (instantiateList θ rs).length = rs.length := by
  simp [instantiateList]

end ResidualListTransport
end TranscendentalSyntax
