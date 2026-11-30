import Probe.R00BridgeStatements

/-!
# The gate's R2 regression: the research side

Test declarations for R2's erasure in `GateHashes.lean` (the `hM` argument of `homOfFamHom` and
`famHomOfHom`), written as the research writes them. `GateR2.Ported` has the forms the plan
promises, and `GateR2.Planted` has the same declarations with one retained argument changed in each.

The retained arguments are distinguishable: the implicit lists are `[0]` and `[1, 2]` (or `[3]` and
`[4, 5]`), and each declaration takes two homs. An erasure at the wrong position, or a second
erasure, therefore changes the hash.

- `direct`, `directBack`, `nested`: direct applications in a value, one nested in a retained
  argument of another.
- `directType`: direct applications in a type, as in E12's `fst_appendIso`, `indexDotX_eq` and
  `indexDotX_comp`.
- `unfold`: applications that R1 introduces, from an inlined statement's own body.
- `subst`: applications in the arguments of an inlined statement, which R1 substitutes into its body.
- `outer`: the same one level down: an inlined body passes applications to another inlined statement.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.GateR2

/-- Direct applications of `homOfFamHom` in a value. -/
def direct (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]) :
    ProbeFamM.Hom (ctxOfList [0]) (ctxOfList [1, 2]) ×
      ProbeFamM.Hom (ctxOfList [0]) (ctxOfList [1, 2]) :=
  (homOfFamHom hM f, homOfFamHom hM g)

/-- Direct applications of `famHomOfHom` in a value. -/
def directBack (hM : MIffInMStatement) (a b : ProbeFamM.Hom (ctxOfList [3]) (ctxOfList [4, 5])) :
    FamHom [3] [4, 5] × FamHom [3] [4, 5] :=
  (famHomOfHom hM a, famHomOfHom hM b)

/-- A direct application in a retained argument of another. -/
def nested (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]) :
    FamHom [0] [1, 2] × FamHom [0] [1, 2] :=
  (famHomOfHom hM (homOfFamHom hM f), famHomOfHom hM (homOfFamHom hM g))

/-- Direct applications in a type. -/
theorem directType (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]) :
    homOfFamHom hM f = homOfFamHom hM g → homOfFamHom hM g = homOfFamHom hM f :=
  fun h => h.symm

/-- An inlined statement whose own body applies `homOfFamHom`. -/
def UnfoldStatement : Prop :=
  ∀ (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]),
    homOfFamHom hM f = homOfFamHom hM g → homOfFamHom hM g = homOfFamHom hM f

/-- Applications that R1 introduces. -/
theorem unfold : UnfoldStatement :=
  fun _ _ _ h => h.symm

/-- An inlined statement over two homs. -/
def SubstStatement (x y : ProbeFamM.Hom (ctxOfList [0]) (ctxOfList [1, 2])) : Prop :=
  x = y → y = x

/-- Applications in the arguments of an inlined statement. -/
theorem subst (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]) :
    SubstStatement (homOfFamHom hM f) (homOfFamHom hM g) :=
  fun h => h.symm

/-- An inlined statement whose body passes applications to another inlined statement. -/
def OuterStatement (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]) : Prop :=
  SubstStatement (homOfFamHom hM f) (homOfFamHom hM g)

/-- Applications passed from one inlined body to another. -/
theorem outer (hM : MIffInMStatement) (f g : FamHom [0] [1, 2]) : OuterStatement hM f g :=
  fun h => h.symm

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.GateR2
