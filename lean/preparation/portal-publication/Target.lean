import Mathlib

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexOrder

noncomputable abbrev VGCPhaseAttenuator.FockSpace := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev VGCPhaseAttenuator.TwoModeSpace := lp (fun _ : ℕ => VGCPhaseAttenuator.FockSpace) 2
abbrev VGCPhaseAttenuator.Operator :=
  VGCPhaseAttenuator.FockSpace →L[ℂ] VGCPhaseAttenuator.FockSpace

noncomputable def VGCPhaseAttenuator.fock (n : ℕ) : VGCPhaseAttenuator.FockSpace :=
  lp.single 2 n 1

/-- The outer coordinate of the two-mode space is the environment mode. -/
noncomputable def VGCPhaseAttenuator.tensor
    (v w : VGCPhaseAttenuator.FockSpace) : VGCPhaseAttenuator.TwoModeSpace := by
  exact ⟨fun n => w n • v, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hs := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) w
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    exact (hs.summable.mul_right (‖v‖ ^ 2)).congr (fun n => by rw [norm_smul, mul_pow])⟩

noncomputable def VGCPhaseAttenuator.fockPair (m n : ℕ) : VGCPhaseAttenuator.TwoModeSpace :=
  VGCPhaseAttenuator.tensor (VGCPhaseAttenuator.fock m) (VGCPhaseAttenuator.fock n)

noncomputable def VGCPhaseAttenuator.fockExpansion
    (t r : ℝ) (m n : ℕ) : VGCPhaseAttenuator.TwoModeSpace :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    (((m.choose i : ℝ) * (n.choose j : ℝ) * t ^ (i : ℕ) * r ^ (m - i) *
        (-r) ^ (j : ℕ) * t ^ (n - j) *
        Real.sqrt ((i + j : ℕ).factorial : ℝ) *
        Real.sqrt ((m - i + (n - j) : ℕ).factorial : ℝ) /
        (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) : ℂ) •
      VGCPhaseAttenuator.fockPair (i + j) (m - i + (n - j))

/-- The action on every occupation pair characterizes the beam splitter on the full space. -/
def VGCPhaseAttenuator.IsBeamSplitter (η : ℝ)
    (U : VGCPhaseAttenuator.TwoModeSpace ≃ₗᵢ[ℂ] VGCPhaseAttenuator.TwoModeSpace) : Prop :=
  ∀ m n : ℕ, U (VGCPhaseAttenuator.fockPair m n) =
    VGCPhaseAttenuator.fockExpansion (Real.sqrt η) (Real.sqrt (1 - η)) m n

def VGCPhaseAttenuator.IsProbability (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ HasSum p 1

def VGCPhaseAttenuator.IsDensity (ρ : VGCPhaseAttenuator.Operator) : Prop :=
  ρ.IsPositive ∧
    HasSum (fun n => (inner ℂ (VGCPhaseAttenuator.fock n) (ρ (VGCPhaseAttenuator.fock n))).re) 1

noncomputable def VGCPhaseAttenuator.coherentCoeff (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

noncomputable def VGCPhaseAttenuator.coherent (α : ℂ) : VGCPhaseAttenuator.FockSpace := by
  have hnorm (n : ℕ) :
      ‖VGCPhaseAttenuator.coherentCoeff α n‖ ^ 2 =
        Real.exp (-‖α‖ ^ 2 / 2) ^ 2 * (‖α‖ ^ 2) ^ n / (n.factorial : ℝ) := by
    rw [VGCPhaseAttenuator.coherentCoeff, norm_div, norm_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n.factorial), pow_right_comm ‖α‖ n 2]
  have hseries : HasSum (fun n : ℕ => (‖α‖ ^ 2) ^ n / (n.factorial : ℝ))
      (Real.exp (‖α‖ ^ 2)) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (‖α‖ ^ 2))
  have hs := hseries.mul_left (Real.exp (-‖α‖ ^ 2 / 2) ^ 2)
  have he : Real.exp (-‖α‖ ^ 2 / 2) ^ 2 * Real.exp (‖α‖ ^ 2) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hsum : HasSum (fun n : ℕ => ‖VGCPhaseAttenuator.coherentCoeff α n‖ ^ 2) 1 := by
    have hs' : HasSum (fun n : ℕ => ‖VGCPhaseAttenuator.coherentCoeff α n‖ ^ 2)
        (Real.exp (-‖α‖ ^ 2 / 2) ^ 2 * Real.exp (‖α‖ ^ 2)) :=
      HasSum.congr_fun hs (fun n => by rw [hnorm]; ring)
    rwa [he] at hs'
  exact ⟨VGCPhaseAttenuator.coherentCoeff α, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum.summable)⟩

noncomputable def VGCPhaseAttenuator.coherentOperator (α : ℂ) : VGCPhaseAttenuator.Operator :=
  InnerProductSpace.rankOne ℂ (VGCPhaseAttenuator.coherent α) (VGCPhaseAttenuator.coherent α)

/-- The partial-trace output, expanded using the columns of the positive square root of the input. -/
noncomputable def VGCPhaseAttenuator.output
    (U : VGCPhaseAttenuator.TwoModeSpace ≃ₗᵢ[ℂ] VGCPhaseAttenuator.TwoModeSpace)
    (p : ℕ → ℝ) (ρ : VGCPhaseAttenuator.Operator) : VGCPhaseAttenuator.Operator := by
  letI : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := ⟨⟨lp.single 2 0 1, 0, by
    intro h
    have hc := congrArg (fun v : lp (fun _ : ℕ => ℂ) 2 => v 0) h
    simpa [lp.single_apply] using hc⟩⟩
  letI : IsometricContinuousFunctionalCalculus ℝ
      ((lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  -- Use the restriction of the complex scalar action required by the real CFC.
  letI : Module ℝ VGCPhaseAttenuator.Operator :=
    Module.complexToReal VGCPhaseAttenuator.Operator
  letI := IsScalarTower.complexToReal
    (M := VGCPhaseAttenuator.Operator) (E := VGCPhaseAttenuator.Operator)
  letI := SMulCommClass.complexToReal
    (M := VGCPhaseAttenuator.Operator) (E := VGCPhaseAttenuator.Operator)
  letI : NonUnitalIsometricContinuousFunctionalCalculus ℝ
      ((lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus
  let v (q : ℕ × ℕ × ℕ) : VGCPhaseAttenuator.FockSpace :=
    (Real.sqrt (p q.1) : ℂ) •
      (U (VGCPhaseAttenuator.tensor (CFC.sqrt ρ (VGCPhaseAttenuator.fock q.2.1))
        (VGCPhaseAttenuator.fock q.1))) q.2.2
  exact ∑' q, InnerProductSpace.rankOne ℂ (v q) (v q)

/-- Extended output entropy as the infimum of diagonal entropies over complete bases. -/
noncomputable def VGCPhaseAttenuator.entropy (T : VGCPhaseAttenuator.Operator) : ℝ≥0∞ :=
  ⨅ b : HilbertBasis ℕ ℂ VGCPhaseAttenuator.FockSpace,
    ∑' n : ℕ, ENNReal.ofReal (Real.negMulLog ((inner ℂ (b n) (T (b n))).re))

/-- Van Herstraeten, Guha and Cerf, Conjecture 2, arXiv:2312.15623v2, Section IV.B. -/
def wishpool_target_prop : Prop :=
  ∀ (η : ℝ) (_ : η ∈ Set.Icc (0 : ℝ) 1) (p : ℕ → ℝ), VGCPhaseAttenuator.IsProbability p →
    ∃ α : ℂ,
      ∀ (U : VGCPhaseAttenuator.TwoModeSpace ≃ₗᵢ[ℂ] VGCPhaseAttenuator.TwoModeSpace),
        VGCPhaseAttenuator.IsBeamSplitter η U →
        ∀ ρ : VGCPhaseAttenuator.Operator, VGCPhaseAttenuator.IsDensity ρ →
          VGCPhaseAttenuator.entropy
              (VGCPhaseAttenuator.output U p (VGCPhaseAttenuator.coherentOperator α)) ≤
            VGCPhaseAttenuator.entropy (VGCPhaseAttenuator.output U p ρ)
