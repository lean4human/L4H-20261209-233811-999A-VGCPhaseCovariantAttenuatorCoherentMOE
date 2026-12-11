-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.QuantumChannels.PhaseCovariantAttenuatorCoherentRefutation

open D5.S3.Quantum.QuantumChannels
open D5.S3.Quantum.QuantumChannels.FockAttenuator

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply PhaseCovariantAttenuatorCoherentRefutation.result
  unfold PhaseCovariantAttenuatorCoherentRefutation.claim
  intro η hη p
  have hU : VGCPhaseAttenuator.IsBeamSplitter η (BeamSplitter.beamSplitter η hη) := by
    intro m n
    have hs : (Real.sqrt η) ^ 2 + (Real.sqrt (1 - η)) ^ 2 = 1 := by
      rw [Real.sq_sqrt hη.1, Real.sq_sqrt (by linarith [hη.2])]
      ring
    change BeamSplitter.beamSplitter η hη (BeamSplitter.fockPair m n) =
      BeamSplitter.fockExpansion (Real.sqrt η) (Real.sqrt (1 - η)) m n
    exact BeamSplitter.beamUnitary_fock _ _ hs m n
  obtain ⟨α, hα⟩ := h η hη p.weight ⟨p.nonneg, p.normalized⟩
  refine ⟨α, ?_⟩
  intro ρ
  exact hα (BeamSplitter.beamSplitter η hη) hU ρ.operator ⟨ρ.positive, ρ.trace_one⟩
