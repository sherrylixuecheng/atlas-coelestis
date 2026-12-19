import Coelestis.AdvancedQuantum.LandauLevels

/-!
# QA-42 · Square-integrable states at every planar Landau energy

For a spinless particle with positive charge and mass in a positive uniform field, use
the symmetric gauge from QA-37. The antiholomorphic Gaussian monomials
`(x - iy)^n exp(-eB (x^2 + y^2)/(4ħ))` solve the pointwise equation at energy
`ħ(eB/m)(n + 1/2)`. The lowering operator differentiates the monomial, the
raising operator multiplies by `x - iy`, and QA-37 gives the Hamiltonian factorization.
Their norms coincide with those of the holomorphic Gaussian monomials in QA-37.
The operator domain, spectral completeness and torus multiplicities are separate questions.
-/

open Complex Constants

namespace Coelestis.AdvancedQuantum

/-- One symmetric-gauge wave function at cyclotron index `n`. -/
noncomputable def landauExcitedState (e B : ℝ) (n : ℕ) (x y : ℝ) : ℂ :=
  ((x : ℂ) - I * y) ^ n *
    (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) : ℂ)

private theorem contDiff_landauExcitedState (e B : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (Function.uncurry (landauExcitedState e B n)) := by
  have hx : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hg : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (p.1 ^ 2 + p.2 ^ 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  exact ((hx.sub (contDiff_const.mul hy)).pow n).mul hg

private theorem gaussian_hasDerivAt (b t c : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (-b * (s ^ 2 + c)) : ℂ))
      ((Real.exp (-b * (t ^ 2 + c)) * (-b * (2 * t)) : ℝ) : ℂ) t := by
  have h : HasDerivAt (fun s : ℝ => -b * (s ^ 2 + c)) (-b * (2 * t)) t := by
    simpa using (((hasDerivAt_pow 2 t).add_const c).const_mul (-b))
  exact h.exp.ofReal_comp

private theorem excitedState_derivatives (e B : ℝ) (n : ℕ) (x y : ℝ) :
    let z := (x : ℂ) - I * y
    let g : ℂ := Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2))
    let b : ℂ := (e * B / (4 * (ℏ : ℝ)) : ℝ)
    HasDerivAt (fun t => landauExcitedState e B n t y)
      (n * z ^ (n - 1) * g - z ^ n * g * b * (2 * x)) x ∧
    HasDerivAt (fun t => landauExcitedState e B n x t)
      (n * z ^ (n - 1) * (-I) * g - z ^ n * g * b * (2 * y)) y := by
  dsimp only
  have hx := ((Complex.ofRealCLM.hasDerivAt.sub_const (I * y)).pow n).mul
    (gaussian_hasDerivAt (e * B / (4 * (ℏ : ℝ))) x (y ^ 2))
  have hy := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul I |>.const_sub (x : ℂ)).pow n
  have hg := gaussian_hasDerivAt (e * B / (4 * (ℏ : ℝ))) y (x ^ 2)
  conv at hg =>
    congr
    · ext s
      rw [add_comm (s ^ 2) (x ^ 2)]
    · rw [add_comm (y ^ 2) (x ^ 2)]
  constructor
  · convert hx using 1
    · rfl
    · simp only [Complex.ofRealCLM_apply, Pi.pow_apply]
      push_cast
      ring
  · convert hy.mul hg using 1
    · rfl
    · simp only [Complex.ofRealCLM_apply, Pi.pow_apply]
      push_cast
      ring

private theorem ladderLower_landauExcitedState (e B : ℝ) (n : ℕ) :
    ladderLower (1 / 2) e B (landauExcitedState e B (n + 1)) =
      fun x y => ((ladderScale e B : ℂ) * (-(2 * I * (ℏ : ℝ))) * (n + 1 : ℕ)) *
        landauExcitedState e B n x y := by
  funext x y
  obtain ⟨hx, hy⟩ := excitedState_derivatives e B (n + 1) x y
  rw [ladderLower, kineticX_apply_of_hasDerivAt hx, kineticY_apply_of_hasDerivAt hy]
  simp only [Nat.add_sub_cancel, landauExcitedState]
  generalize Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) = g
  generalize (↑x - I * ↑y : ℂ) ^ (n + 1) = p
  have hbar : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

private theorem ladderRaise_landauExcitedState (e B : ℝ) (n : ℕ) (x y : ℝ) :
    ladderRaise (1 / 2) e B (landauExcitedState e B n) x y =
      (ladderScale e B : ℂ) * I * e * B * landauExcitedState e B (n + 1) x y := by
  obtain ⟨hx, hy⟩ := excitedState_derivatives e B n x y
  rw [ladderRaise, kineticX_apply_of_hasDerivAt hx, kineticY_apply_of_hasDerivAt hy]
  simp only [landauExcitedState, pow_succ]
  generalize Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) = g
  generalize (↑x - I * ↑y : ℂ) ^ n = p
  generalize (↑x - I * ↑y : ℂ) ^ (n - 1) = q
  have hbar : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

private theorem ladderRaise_const_mul (α e B : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) :
    ladderRaise α e B (fun u v => c * ψ u v) x y = c * ladderRaise α e B ψ x y := by
  simp only [ladderRaise, kineticX, kineticY, partialX, partialY, deriv_const_mul_field']
  ring

/-- The symmetric-gauge pointwise Hamiltonian equation at every Landau energy. -/
theorem magneticHamiltonian_landauExcitedState (m e B : ℝ) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) (x y : ℝ) :
    magneticHamiltonian (1 / 2) m e B (landauExcitedState e B n) x y =
      landauLevel m e B n * landauExcitedState e B n x y := by
  cases n with
  | zero =>
    have heq : landauExcitedState e B 0 = lowestLevelState e B 0 := by
      funext u v
      simp [landauExcitedState, lowestLevelState]
    rw [heq]
    exact magneticHamiltonian_lowestLevelState m e B hCharge hField 0 x y
  | succ n =>
    rw [magneticHamiltonian_eq_ladder (1 / 2) m e B hCharge hField
      (contDiff_landauExcitedState e B (n + 1)), ladderLower_landauExcitedState,
      ladderRaise_const_mul, ladderRaise_landauExcitedState]
    have hCoeff : ((ladderScale e B : ℂ) * (-(2 * I * (ℏ : ℝ))) * (n + 1 : ℕ)) *
        ((ladderScale e B : ℂ) * I * e * B) = (↑(n + 1 : ℕ) : ℂ) := by
      calc
        _ = (ladderScale e B : ℂ) ^ 2 * (2 * (ℏ : ℝ) * e * B) * (↑(n + 1 : ℕ) : ℂ) := by
          ring_nf
          rw [I_sq]
          ring
        _ = _ := by rw [ladderScale_sq e B hCharge hField, one_mul]
    rw [← mul_assoc _ _ (landauExcitedState e B (n + 1) x y), hCoeff]
    simp only [landauLevel]
    push_cast
    ring

/-- Each state is square integrable with respect to planar Lebesgue measure. -/
theorem landauExcitedState_memLp (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    MeasureTheory.MemLp (Function.uncurry (landauExcitedState e B n)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
  have hnorm (p : ℝ × ℝ) :
      ‖Function.uncurry (landauExcitedState e B n) p‖ =
        ‖Function.uncurry (lowestLevelState e B n) p‖ := by
    simp only [Function.uncurry, landauExcitedState, lowestLevelState, norm_mul, norm_pow]
    have hz : (↑p.1 - I * ↑p.2 : ℂ) = star ((p.1 : ℂ) + I * p.2) := by
      simp [sub_eq_add_neg]
    rw [hz, norm_star]
  exact (lowestLevelState_memLp e B hCharge hField n).of_le
    (contDiff_landauExcitedState e B n).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (hnorm p).le)

/-- The value at `(1, 0)` is positive real. -/
private theorem landauExcitedState_ne_zero (e B : ℝ) (n : ℕ) :
    landauExcitedState e B n ≠ 0 := by
  intro h
  have hv := congrFun (congrFun h 1) 0
  simp [landauExcitedState] at hv

/-- Every explicit state represents a nonzero class in planar `L²`. -/
theorem landauExcitedState_toLp_ne_zero (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    (landauExcitedState_memLp e B hCharge hField n).toLp
      (Function.uncurry (landauExcitedState e B n)) ≠ 0 := by
  intro h
  have hAE := (landauExcitedState_memLp e B hCharge hField n).coeFn_toLp.symm.trans
    (MeasureTheory.Lp.eq_zero_iff_ae_eq_zero.mp h)
  have hZero := MeasureTheory.Measure.eq_of_ae_eq hAE
    (contDiff_landauExcitedState e B n).continuous continuous_const
  apply landauExcitedState_ne_zero e B n
  funext x y
  exact congrFun hZero (x, y)

end Coelestis.AdvancedQuantum
