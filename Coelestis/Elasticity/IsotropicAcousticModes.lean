import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Isotropic elastic plane-wave modes (EA-24)

For a unit propagation direction in a homogeneous isotropic solid, the
Christoffel tensor is the shear term plus a rank-one longitudinal term.
Decomposing a polarization into its parallel and perpendicular parts gives
the complete list of acoustic eigenvalues and the nonnegative wave speeds.
The acoustic eigenproblem is the starting point of this result.
-/

namespace Coelestis.Elasticity

open Matrix

/-- Action of the isotropic acoustic tensor, without division by mass density. -/
def isotropicAcousticAction (lam μ : ℝ) (n u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => μ * u i + (lam + μ) * (n ⬝ᵥ u) * n i

/-- The longitudinal and transverse polarizations carry the two Lamé eigenvalues. -/
theorem isotropic_acoustic_polarizations (lam μ : ℝ) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) :
    isotropicAcousticAction lam μ n n = (lam + 2 * μ) • n ∧
      ∀ u, n ⬝ᵥ u = 0 → isotropicAcousticAction lam μ n u = μ • u := by
  constructor
  · ext i
    simp only [isotropicAcousticAction, hn, Pi.smul_apply, smul_eq_mul]
    ring
  · intro u hu
    ext i
    simp [isotropicAcousticAction, hu]

/-- A nonzero polarization in the isotropic acoustic eigenproblem has squared speed
either longitudinal or transverse. The speeds are its nonnegative square roots. -/
theorem isotropic_acoustic_speed (lam μ : ℝ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c)
    {n u : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hu : u ≠ 0)
    (hmode : isotropicAcousticAction lam μ n u = (ρ * c ^ 2) • u) :
    c = Real.sqrt ((lam + 2 * μ) / ρ) ∨ c = Real.sqrt (μ / ρ) := by
  have hroot (a : ℝ) (ha : ρ * c ^ 2 = a) : c = Real.sqrt (a / ρ) := by
    rw [← ha, mul_comm ρ, mul_div_cancel_right₀ _ hρ.ne', Real.sqrt_sq hc]
  by_cases hdot : n ⬝ᵥ u = 0
  · right
    apply hroot
    have h := (isotropic_acoustic_polarizations lam μ hn).2 u hdot
    exact (smul_left_injective ℝ hu) (hmode.symm.trans h)
  · left
    apply hroot
    have h := congrArg (fun x => n ⬝ᵥ x) hmode
    change n ⬝ᵥ (μ • u + ((lam + μ) * (n ⬝ᵥ u)) • n) =
      n ⬝ᵥ ((ρ * c ^ 2) • u) at h
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, hn] at h
    simp only [smul_eq_mul, mul_one] at h
    apply mul_right_cancel₀ hdot
    linarith

end Coelestis.Elasticity
