-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.QuantumChannels.PhaseCovariantAttenuatorCoherentRefutation

open D5.S3.Quantum.QuantumChannels
open D5.S3.Quantum.QuantumChannels.FockAttenuator

private theorem tensor_eq (v w : VGCPhaseAttenuator.FockSpace) :
    VGCPhaseAttenuator.tensor v w = BeamSplitter.tensor v w := by
  apply lp.ext
  funext n
  rfl

private theorem fockPair_eq (m n : ℕ) :
    VGCPhaseAttenuator.fockPair m n = BeamSplitter.fockPair m n := by
  unfold VGCPhaseAttenuator.fockPair
  rw [tensor_eq] <;> rfl

private theorem fockExpansion_eq (t r : ℝ) (m n : ℕ) :
    VGCPhaseAttenuator.fockExpansion t r m n = BeamSplitter.fockExpansion t r m n := by
  unfold VGCPhaseAttenuator.fockExpansion BeamSplitter.fockExpansion
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [fockPair_eq] <;> push_cast <;> rfl

private theorem beamSplitter_isBeamSplitter (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    VGCPhaseAttenuator.IsBeamSplitter η (BeamSplitter.beamSplitter η hη) := by
  intro m n
  rw [fockPair_eq, fockExpansion_eq, BeamSplitter.beamSplitter, BeamSplitter.beamUnitary_fock]

private theorem coherentOperator_eq (α : ℂ) :
    VGCPhaseAttenuator.coherentOperator α = (Attenuator.coherentDensity α).operator := by
  have hcoherent : VGCPhaseAttenuator.coherent α = BeamSplitter.coherent α := by
    apply lp.ext
    funext n
    rfl
  unfold VGCPhaseAttenuator.coherentOperator
  rw [hcoherent] <;> rfl

private theorem output_eq (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (p : Attenuator.ProbabilityVector) (ρ : Attenuator.DensityOperator) :
    VGCPhaseAttenuator.output (BeamSplitter.beamSplitter η hη) p.weight ρ.operator =
      (Attenuator.attenuator η hη p ρ).operator := by
  calc
    _ = Attenuator.attenuatorOperator η hη p ρ := by
      unfold VGCPhaseAttenuator.output Attenuator.attenuatorOperator DisplacementCovariance.mixture
      apply tsum_congr
      intro q
      unfold Attenuator.outputVector
      let rankOneTerm (x : VGCPhaseAttenuator.TwoModeSpace) : VGCPhaseAttenuator.Operator :=
        let v : VGCPhaseAttenuator.FockSpace :=
          (Real.sqrt (p.weight q.1) : ℂ) • ((BeamSplitter.beamSplitter η hη) x) q.2.2
        InnerProductSpace.rankOne ℂ v v
      have hterm (v w : VGCPhaseAttenuator.FockSpace) :
          rankOneTerm (VGCPhaseAttenuator.tensor v w) =
            rankOneTerm (BeamSplitter.tensor v w) :=
        congrArg rankOneTerm (tensor_eq v w)
      exact hterm _ _
    _ = _ := rfl

private theorem entropy_eq (T : VGCPhaseAttenuator.Operator) :
    VGCPhaseAttenuator.entropy T = Entropy.vonNeumannEntropy T := rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply PhaseCovariantAttenuatorCoherentRefutation.result
  unfold PhaseCovariantAttenuatorCoherentRefutation.claim
  intro η hη p
  obtain ⟨α, hα⟩ := h η hη p.weight ⟨p.nonneg, p.normalized⟩
  refine ⟨α, ?_⟩
  intro ρ
  have hρ : VGCPhaseAttenuator.IsDensity ρ.operator := ⟨ρ.positive, ρ.trace_one⟩
  have hle := hα (BeamSplitter.beamSplitter η hη)
    (beamSplitter_isBeamSplitter η hη) ρ.operator hρ
  simpa only [coherentOperator_eq α,
    output_eq η hη p (Attenuator.coherentDensity α),
    output_eq η hη p ρ, entropy_eq] using hle
