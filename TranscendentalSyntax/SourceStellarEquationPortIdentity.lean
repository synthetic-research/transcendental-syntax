import TranscendentalSyntax.SourceStellarEquationGraphTransport

/-!
# Ray-port identity determines source ray term

For a fixed raw source constellation, selecting the same ray position
at the same star index must select the same term, regardless of the
proof objects in a dependency edge. This elementary fact is required
to relate the actual equations of two isomorphic diagrams.

This file does not assert full graph-isomorphism invariance.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Raw-star membership is proof-irrelevant: if two indexed rays
reference the same source star and ray position, they denote the
same term. Not an equality of dependency-edge identities. -/
theorem IndexedRay.value_eq_of_position
    {σ : Signature} {Φ : RawConstellation σ} {i : Nat}
    (r s : IndexedRay Φ i)
    (hpos : r.index.val = s.index.val) :
    r.value = s.value := by
  cases r with
  | mk n star hr j =>
      cases s with
      | mk m other hs k =>
          have hstar : (⟨n, star⟩ : RawStar σ) =
              ⟨m, other⟩ :=
            Option.some.inj (hr.symm.trans hs)
          cases hstar
          have hj : j = k := Fin.ext hpos
          cases hj
          rfl

end TranscendentalSyntax.SourceStellar
