import Experiments.LocalisedStellar.TermCategoryLists

/-!
# The gate's R2 regression: planted mismatches

`GateR2.Ported` with one retained argument changed in each declaration: the second application
takes `f` (or `a`) where the research form takes `g` (or `b`). The comparison must fail on every row.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.GateR2

def direct (f g : FamHom [0] [1, 2]) :
    TermCategory.Hom (ctxOfList [0]) (ctxOfList [1, 2]) ×
      TermCategory.Hom (ctxOfList [0]) (ctxOfList [1, 2]) :=
  (homOfFamHom f, homOfFamHom f)

def directBack (a b : TermCategory.Hom (ctxOfList [3]) (ctxOfList [4, 5])) :
    FamHom [3] [4, 5] × FamHom [3] [4, 5] :=
  (famHomOfHom a, famHomOfHom a)

def nested (f g : FamHom [0] [1, 2]) : FamHom [0] [1, 2] × FamHom [0] [1, 2] :=
  (famHomOfHom (homOfFamHom f), famHomOfHom (homOfFamHom f))

theorem directType (f g : FamHom [0] [1, 2]) :
    homOfFamHom f = homOfFamHom g → homOfFamHom f = homOfFamHom f :=
  fun _ => rfl

theorem unfold : ∀ (f g : FamHom [0] [1, 2]),
    homOfFamHom f = homOfFamHom g → homOfFamHom f = homOfFamHom f :=
  fun _ _ _ => rfl

theorem subst (f g : FamHom [0] [1, 2]) :
    homOfFamHom f = homOfFamHom g → homOfFamHom f = homOfFamHom f :=
  fun _ => rfl

theorem outer (f g : FamHom [0] [1, 2]) :
    homOfFamHom f = homOfFamHom g → homOfFamHom f = homOfFamHom f :=
  fun _ => rfl

end TranscendentalSyntax.MLL.LocalisedStellar.GateR2
