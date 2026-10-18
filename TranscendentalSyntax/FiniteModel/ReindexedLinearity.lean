import TranscendentalSyntax.FiniteModel.TraceLinearity

/-!
# Injectivity of readdressing actual ray positions

The reindexing operation is partial: an original occurrence absent from
the discovery list has no valid new port. Whenever two original ports
are both successfully reindexed, equality of their new ports implies
equality of their old ports.

Consequently four-way separation of ray pairs is preserved by every
successful occurrence reindexing. This is an essential bridge from
source ray-injectivity to freshness of operational tree endpoints.

These are port-level statements, not yet the full CertifiedTree compiler.
-/

namespace TranscendentalSyntax
namespace ReindexedLinearity

/-- A successful port translation carries an exact occurrence position
    and leaves the ray position unchanged. -/
theorem movePort_components (order : List Nat) (p moved : Port)
    (h : FiniteReindexing.movePort order p = some moved) :
    ∃ i, FiniteReindexing.position order p.occurrence = some i ∧
      moved = ⟨i,p.ray⟩ := by
  unfold FiniteReindexing.movePort at h
  cases hp : FiniteReindexing.position order p.occurrence with
  | none =>
      simp [hp] at h
  | some i =>
      refine ⟨i,rfl,?_⟩
      simpa [hp] using h.symm

/-- Two distinct source ray positions cannot collapse to one new port
    through the finite discovery-order map. -/
theorem movePort_injective (order : List Nat)
    (p q movedP movedQ : Port)
    (hp : FiniteReindexing.movePort order p = some movedP)
    (hq : FiniteReindexing.movePort order q = some movedQ)
    (heq : movedP = movedQ) : p = q := by
  obtain ⟨i,hi,hpi⟩ := movePort_components order p movedP hp
  obtain ⟨j,hj,hqj⟩ := movePort_components order q movedQ hq
  have hindex : i = j := by
    have h := congrArg Port.occurrence (hpi.symm.trans (heq.trans hqj))
    simpa using h
  have hocc : p.occurrence = q.occurrence := by
    apply FiniteReindexing.position_injective order
      p.occurrence q.occurrence i hi
    simpa [hindex] using hj
  have hray : p.ray = q.ray := by
    have h := congrArg Port.ray (hpi.symm.trans (heq.trans hqj))
    simpa using h
  cases p with
  | mk op rp =>
      cases q with
      | mk oq rq =>
          cases hocc
          cases hray
          rfl

/-- Successful transport of both pairs preserves all four port
    inequalities, not just different child occurrence indices. -/
theorem separated_transport (order : List Nat)
    (a b c d a' b' c' d' : Port)
    (hsep : TraceLinearity.Separated (a,b) (c,d))
    (ha : FiniteReindexing.movePort order a = some a')
    (hb : FiniteReindexing.movePort order b = some b')
    (hc : FiniteReindexing.movePort order c = some c')
    (hd : FiniteReindexing.movePort order d = some d') :
    TraceLinearity.Separated (a',b') (c',d') := by
  obtain ⟨hac,had,hbc,hbd⟩ := hsep
  exact ⟨
    fun h => hac (movePort_injective order a c a' c' ha hc h),
    fun h => had (movePort_injective order a d a' d' ha hd h),
    fun h => hbc (movePort_injective order b c b' c' hb hc h),
    fun h => hbd (movePort_injective order b d b' d' hb hd h)⟩

end ReindexedLinearity
end TranscendentalSyntax
