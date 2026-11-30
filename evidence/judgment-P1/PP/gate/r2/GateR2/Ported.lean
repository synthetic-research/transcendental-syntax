import Experiments.LocalisedStellar.TermCategoryLists

/-!
# The gate's R2 regression: the ported side

The forms that the plan promises for `GateR2.Research`'s declarations: `hM` is dropped, R1's
statements are written out, and the retained arguments are unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.GateR2

def direct (f g : FamHom [0] [1, 2]) :
    TermCategory.Hom (ctxOfList [0]) (ctxOfList [1, 2]) ×
      TermCategory.Hom (ctxOfList [0]) (ctxOfList [1, 2]) :=
  (homOfFamHom f, homOfFamHom g)

def directBack (a b : TermCategory.Hom (ctxOfList [3]) (ctxOfList [4, 5])) :
    FamHom [3] [4, 5] × FamHom [3] [4, 5] :=
  (famHomOfHom a, famHomOfHom b)

def nested (f g : FamHom [0] [1, 2]) : FamHom [0] [1, 2] × FamHom [0] [1, 2] :=
  (famHomOfHom (homOfFamHom f), famHomOfHom (homOfFamHom g))

theorem directType (f g : FamHom [0] [1, 2]) :
    homOfFamHom f = homOfFamHom g → homOfFamHom g = homOfFamHom f :=
  fun h => h.symm

theorem unfold : ∀ (f g : FamHom [0] [1, 2]),
    homOfFamHom f = homOfFamHom g → homOfFamHom g = homOfFamHom f :=
  fun _ _ h => h.symm

theorem subst (f g : FamHom [0] [1, 2]) :
    homOfFamHom f = homOfFamHom g → homOfFamHom g = homOfFamHom f :=
  fun h => h.symm

theorem outer (f g : FamHom [0] [1, 2]) :
    homOfFamHom f = homOfFamHom g → homOfFamHom g = homOfFamHom f :=
  fun h => h.symm

end TranscendentalSyntax.MLL.LocalisedStellar.GateR2
