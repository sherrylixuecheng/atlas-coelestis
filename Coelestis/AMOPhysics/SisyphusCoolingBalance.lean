import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite phase balance for lin ⊥ lin Sisyphus cooling (AM-39, a subresult of AM-23)

Dalibard and Cohen-Tannoudji, JOSA B 6, 2023–2045 (1989), Sec. IV.
Use the reduced two-ground-state model for the low-saturation, red-detuned
(J_g=1/2\to J_e=3/2) transition. Inputs are (d=|\delta|), the linewidth
(\Gamma), the saturation parameter (s), Planck's reduced constant (\hbar)
and the wave number (k). The linearized force in Eq. (4.23), the pumping
time from Eq. (4.14a), and the retained force-fluctuation diffusion term
in Eq. (4.34) give the local coefficient formulas below.

The finite model samples (\sin^2(2kz)) at four equally spaced phases
(0,\pi/4,\pi/2,3\pi/4). Summing the first two powers of those samples
produces moments (1/2) and (3/8). Their substitution cancels saturation
from friction, and the ratio of diffusion to friction yields (k_B T)
using the equilibrium prescription of Eq. (4.30).

The optical Bloch reduction, derivation of the local coefficients, continuous
wavelength averaging, other diffusion terms, recoil corrections, and the
validity of the low-velocity and large-detuning approximations lie outside
this finite model.
-/

namespace Coelestis.AMOPhysics

/-- Four samples of the squared sine entering the local coefficients. -/
noncomputable def sisyphusPhase : Fin 4 → ℝ := ![0, 1 / 2, 1, 1 / 2]

/-- Population relaxation time in the reduced two-state rate equation. -/
noncomputable def sisyphusPumpingTime (Γ s : ℝ) : ℝ := 9 / (2 * Γ * s)

/-- Finite phase average of the positive coefficient of the opposing force. -/
noncomputable def sisyphusFriction (ℏ k d Γ s : ℝ) : ℝ :=
  (∑ j : Fin 4, (4 / 3) * ℏ * k ^ 2 * d * s * sisyphusPumpingTime Γ s *
    sisyphusPhase j) / 4

/-- Finite phase average of the retained dipole-force fluctuation diffusion. -/
noncomputable def sisyphusDiffusion (ℏ k d Γ s : ℝ) : ℝ :=
  (∑ j : Fin 4, 2 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s * sisyphusPhase j ^ 2) / 4

/-- The finite average gives saturation-independent friction and diffusion linear in saturation. -/
theorem sisyphus_friction_diffusion (ℏ k d Γ s : ℝ) (hΓ : 0 < Γ) (hs : 0 < s) :
    sisyphusFriction ℏ k d Γ s = 3 * ℏ * k ^ 2 * d / Γ ∧
    sisyphusDiffusion ℏ k d Γ s = 3 / 4 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s := by
  constructor
  · simp [sisyphusFriction, sisyphusPumpingTime, sisyphusPhase, Fin.sum_univ_succ]
    field_simp [ne_of_gt hΓ, ne_of_gt hs]
    ring
  · simp [sisyphusDiffusion, sisyphusPhase, Fin.sum_univ_succ]
    ring

/-- The balance energy and its exact strict sub-Doppler criterion in the finite model. -/
theorem sisyphus_balance_below_doppler (ℏ k d Γ s : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : 0 < d) (hΓ : 0 < Γ) (hs : 0 < s) :
    sisyphusDiffusion ℏ k d Γ s / sisyphusFriction ℏ k d Γ s = ℏ * (d * s / 4) ∧
    (sisyphusDiffusion ℏ k d Γ s / sisyphusFriction ℏ k d Γ s < ℏ * (Γ / 2) ↔
      d * s < 2 * Γ) := by
  obtain ⟨hF, hD⟩ := sisyphus_friction_diffusion ℏ k d Γ s hΓ hs
  have hTemperature :
      sisyphusDiffusion ℏ k d Γ s / sisyphusFriction ℏ k d Γ s = ℏ * (d * s / 4) := by
    rw [hF, hD]
    field_simp [ne_of_gt hℏ, ne_of_gt hk, ne_of_gt hd, ne_of_gt hΓ]
  refine ⟨hTemperature, ?_⟩
  rw [hTemperature, mul_lt_mul_iff_right₀ hℏ]
  constructor <;> intro h <;> linarith

end Coelestis.AMOPhysics
