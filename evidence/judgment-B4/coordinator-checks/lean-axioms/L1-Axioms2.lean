import Probe.ReusableUniqueness
import Probe.ReusablePayloads
import Probe.AdmissibleSeparation
open TranscendentalSyntax.MLL.ProbeR00
example : D4Statement := d4
example : D4PayloadStatement := copy_payloads
example : D4SignStatement := copy_signs
#print axioms d4
#print axioms copy_payloads
#print axioms copy_signs
#print axioms counitCocomm_unique
#print axioms commParComonoid_unique
#print axioms counit_discrete
#print axioms commParComonoid_noPlain
#print axioms d4_proved
#print axioms d4_forward
#print axioms d2a
#print axioms d2_admissible
#print axioms fact0
