import Probe.R00LemmaS
import Probe.R00Fox

/-!
# Research probe (#58, C3): the axioms of the headline theorems of review 29's R00 probe

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`. Each `#print axioms` below is expected to report a subset
of `propext`, `Classical.choice` and `Quot.sound`.
-/

open TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

-- Lemma S
#print axioms TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.lemmaS
#print axioms TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.placed_literal_star_holds_other
#print axioms TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.placed_input_exists
#print axioms TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00.placed_negPar_input_unique

-- the category C
#print axioms PresDelta.ucomp
#print axioms PresEps.ucomp
#print axioms presDelta_idt
#print axioms presEps_idt
#print axioms StarPoly.ucomp_assoc

-- Fox's theorem
#print axioms Cotensor.fox
#print axioms Cotensor.fox_eps
#print axioms Cotensor.fox_delta
#print axioms Cotensor.parObj
#print axioms Cotensor.pair_eq_parArrow
#print axioms Cotensor.parArrow_idt
#print axioms Cotensor.parArrow_ucomp

-- Theorem T, abstractly
#print axioms Cotensor.no_terminal
