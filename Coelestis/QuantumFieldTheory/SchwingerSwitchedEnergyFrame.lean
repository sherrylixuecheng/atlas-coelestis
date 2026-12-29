import Coelestis.QuantumFieldTheory.SchwingerDiracPairEvolution

/-!
# Switched-field endpoint energy-frame errors (QF-25)

For a crossing channel, kinetic momentum is negative at switch-on
and positive at switch-off. In the corresponding negative-energy
eigenvectors of the two-level Dirac Hamiltonian, the small diabatic
component is bounded by transverse mass divided by the magnitude of
the endpoint momentum. This follows from one row of the eigenvalue
equation and the unit normalization.

The leakage of each physical endpoint vector into the orthogonal
component of the reflection-fixed scattering frame is bounded by
this explicit momentum term and the lower-component norm of the
incoming solution at the relevant time. The finite-time comparison
uses abrupt switching and fixed endpoint energy bases as in
Cohen and McGady, arXiv:0807.1117, Sec. II, equations (7)–(10).
The bounds are for channels crossing the gap inside the pulse.
Uniform tails over transverse momenta and the contributions from
noncrossing and near-endpoint channels require separate estimates.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- For normalized negative-energy endpoint eigenvectors, the overlap
with the orthogonal state in each scattering frame is bounded by the
incoming lower-component tail plus the endpoint energy-basis error.
The first two spinors are the physical endpoint eigenvectors. The
last two give incoming-mode values at the start and reflected end. -/
theorem schwinger_switched_energy_frame_leakage (p₀ p₁ M : ℝ)
    (hp₀ : p₀ < 0) (hp₁ : 0 < p₁) (x₀ y₀ x₁ y₁ u₀ v₀ u₁ v₁ : ℂ)
    (hNorm₀ : Complex.normSq x₀ + Complex.normSq y₀ = 1)
    (hNorm₁ : Complex.normSq x₁ + Complex.normSq y₁ = 1)
    (hFrame₀ : Complex.normSq u₀ + Complex.normSq v₀ = 1)
    (hFrame₁ : Complex.normSq u₁ + Complex.normSq v₁ = 1)
    (hEigen₀ : (M : ℂ) * x₀ - (p₀ : ℂ) * y₀ =
      -(Real.sqrt (p₀ ^ 2 + M ^ 2) : ℂ) * y₀)
    (hEigen₁ : (p₁ : ℂ) * x₁ + (M : ℂ) * y₁ =
      -(Real.sqrt (p₁ ^ 2 + M ^ 2) : ℂ) * x₁) :
    ‖v₀ * x₀ - u₀ * y₀‖ ≤ ‖v₀‖ + |M| / (-p₀) ∧
    ‖star u₁ * x₁ - star v₁ * y₁‖ ≤ ‖v₁‖ + |M| / p₁ := by
  have unit (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
    rw [← Complex.sq_norm, ← Complex.sq_norm] at h
    constructor <;> nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  obtain ⟨hx₀, _⟩ := unit x₀ y₀ hNorm₀
  obtain ⟨_, hy₁⟩ := unit x₁ y₁ hNorm₁
  obtain ⟨hu₀, _⟩ := unit u₀ v₀ hFrame₀
  obtain ⟨hu₁, _⟩ := unit u₁ v₁ hFrame₁
  have hsmall (p E : ℝ) (hp : 0 < p) (hE : 0 ≤ E) (z w : ℂ) (hw : ‖w‖ ≤ 1)
      (h : ((E + p : ℝ) : ℂ) * z = -(M : ℂ) * w) : ‖z‖ ≤ |M| / p := by
    have heq := congrArg (fun z : ℂ => ‖z‖) h
    rw [norm_mul, Complex.norm_of_nonneg (add_nonneg hE hp.le), norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs] at heq
    apply (le_div_iff₀ hp).2
    calc
      ‖z‖ * p ≤ (E + p) * ‖z‖ := by
        rw [mul_comm ‖z‖ p]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (norm_nonneg z)
      _ = |M| * ‖w‖ := heq
      _ ≤ |M| := mul_le_of_le_one_right (abs_nonneg _) hw
  have hy₀ : ‖y₀‖ ≤ |M| / (-p₀) := by
    apply hsmall (-p₀) (Real.sqrt (p₀ ^ 2 + M ^ 2)) (neg_pos.mpr hp₀)
      (Real.sqrt_nonneg _) y₀ x₀ hx₀
    push_cast
    linear_combination hEigen₀
  have hx₁ : ‖x₁‖ ≤ |M| / p₁ := by
    apply hsmall p₁ (Real.sqrt (p₁ ^ 2 + M ^ 2)) hp₁
      (Real.sqrt_nonneg _) x₁ y₁ hy₁
    push_cast
    linear_combination hEigen₁
  constructor
  · calc
      _ ≤ ‖v₀ * x₀‖ + ‖u₀ * y₀‖ := norm_sub_le _ _
      _ ≤ ‖v₀‖ + ‖y₀‖ := by
        simp only [norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx₀)
          (mul_le_of_le_one_left (norm_nonneg _) hu₀)
      _ ≤ _ := add_le_add (le_refl ‖v₀‖) hy₀
  · calc
      _ ≤ ‖star u₁ * x₁‖ + ‖star v₁ * y₁‖ := norm_sub_le _ _
      _ ≤ ‖x₁‖ + ‖v₁‖ := by
        simp only [norm_mul, Complex.star_def, Complex.norm_conj]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hu₁)
          (mul_le_of_le_one_right (norm_nonneg _) hy₁)
      _ ≤ _ := by linarith

end Coelestis.QuantumFieldTheory
