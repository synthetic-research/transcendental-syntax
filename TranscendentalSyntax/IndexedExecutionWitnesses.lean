import TranscendentalSyntax.AlphaClass
import TranscendentalSyntax.SpanningCertificate

namespace TranscendentalSyntax
namespace IndexedExecutionWitnesses

structure Candidate (Symbol : Type) (catalog : List (Star Symbol)) where
  certificate : TreeGeneration.SpanningCertificate Symbol
  catalogue : certificate.templates = catalog
  wellFormed : ScopedUnification.WellFormedLinks catalog certificate.diagram

end IndexedExecutionWitnesses
end TranscendentalSyntax
