import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# AM-30 · Laser rate equations: threshold, clamping and linear output

Single-mode laser with a homogeneously broadened four-level gain medium, pumped at a constant
rate. The population inversion `N` (number of inverted atoms) and the photon number `n` of the
lasing mode obey the coupled rate equations

  `dN/dt = R − N/τ − G N n`,   `dn/dt = G N n − n/τ_c`,

with pump rate `R` (inversions created per unit time), upper-level lifetime `τ` (inversion decays
at rate `1/τ`), stimulated-emission gain coefficient `G` (per inverted atom, per photon, per unit
time; in the Einstein picture of SP-04 it is proportional to the B coefficient) and cavity photon
lifetime `τ_c`. All of `τ, G, τ_c` are positive hypotheses; `R` is positive where it is needed.
The threshold inversion is `N_th = 1/(G τ_c)` and the threshold pump `R_th = N_th/τ`.

Stated, for the steady states (both right-hand sides zero):
* classification: every steady state is `(Rτ, 0)` or `(N_th, τ_c (R − R_th))`, and the lasing
  branch has `n ≥ 0` iff `R ≥ R_th`;
* inversion clamping: any steady state with `n ≠ 0` has `N = N_th`, independent of `R`;
* below threshold (`0 < R < R_th`) the only physical steady state (`N, n ≥ 0`) is `(Rτ, 0)`;
* above threshold the physical steady states are exactly the two distinct points above, the
  lasing photon number `τ_c (R − R_th)` has slope `τ_c` in `R`, and total cavity loss `n/τ_c`
  equals `R − R_th`. This is the output rate when all cavity loss is through the output coupler;
* linear stability data: the Jacobian `rateJacobian` has the partial derivatives of the two
  right-hand sides as entries; a real 2×2 matrix with negative trace and positive determinant
  has only eigenvalues (over `ℂ`) of negative real part; this holds at the non-lasing state
  below threshold and at the lasing state above threshold, while above threshold the non-lasing
  state has negative determinant and the positive eigenvalue `G R τ − 1/τ_c`.

Proof sketch: `dn/dt = n (G N − 1/τ_c) = 0` forces `n = 0` or `N = N_th`, and the first
equation then fixes the other variable. The eigenvalue lemma solves `z² − T z + D = 0`
in real and imaginary parts.

Not covered: spontaneous emission into the lasing mode (soft threshold), the threshold point
`R = R_th` itself in the stability statements, nonlinear (Lyapunov or global) stability, relaxation
oscillations, linewidth, multimode operation, spatial hole burning, and the derivation of the rate
equations from the Einstein coefficients or the Maxwell–Bloch equations.
-/

namespace Coelestis.AMOPhysics

/-- Right-hand side of the inversion equation `dN/dt = R − N/τ − G N n`. -/
noncomputable def inversionRate (R τ G N n : ℝ) : ℝ := R - N / τ - G * N * n

/-- Right-hand side of the photon-number equation `dn/dt = G N n − n/τ_c`. -/
noncomputable def photonRate (G τc N n : ℝ) : ℝ := G * N * n - n / τc

/-- Threshold inversion `N_th = 1/(G τ_c)`: gain equals cavity loss. -/
noncomputable def thresholdInversion (G τc : ℝ) : ℝ := 1 / (G * τc)

/-- Threshold pump rate `R_th = N_th/τ`. -/
noncomputable def thresholdPump (τ G τc : ℝ) : ℝ := thresholdInversion G τc / τ

/-- Photon number on the lasing branch, `τ_c (R − R_th)`. -/
noncomputable def lasingPhotonNumber (R τ G τc : ℝ) : ℝ := τc * (R - thresholdPump τ G τc)

/-- `(N, n)` is a steady state: both right-hand sides vanish. -/
def IsSteadyState (R τ G τc N n : ℝ) : Prop :=
  inversionRate R τ G N n = 0 ∧ photonRate G τc N n = 0

/-- Jacobian of `(N, n) ↦ (dN/dt, dn/dt)` at `(N, n)`, rows `(dN/dt, dn/dt)`, columns `(N, n)`. -/
noncomputable def rateJacobian (τ G τc N n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / τ - G * n, -(G * N); G * n, G * N - 1 / τc]

/-- Classification of all steady states: non-lasing `(Rτ, 0)` or lasing `(N_th, τ_c (R − R_th))`. -/
theorem steadyState_iff (R τ G τc N n : ℝ) (hLife : 0 < τ) (hGain : 0 < G) (hCavity : 0 < τc) :
    IsSteadyState R τ G τc N n ↔
      (N = R * τ ∧ n = 0) ∨
        (N = thresholdInversion G τc ∧ n = lasingPhotonNumber R τ G τc) := by
  sorry

/-- The lasing branch has non-negative photon number iff the pump is at or above threshold. -/
theorem lasingPhotonNumber_nonneg_iff (R τ G τc : ℝ) (hCavity : 0 < τc) :
    0 ≤ lasingPhotonNumber R τ G τc ↔ thresholdPump τ G τc ≤ R := by
  sorry

/-- Gain clamping: in any steady state with photons present the inversion is `N_th`. -/
theorem inversion_clamped (R τ G τc N n : ℝ) (hLife : 0 < τ) (hGain : 0 < G) (hCavity : 0 < τc)
    (hSteady : IsSteadyState R τ G τc N n) (hPhotons : n ≠ 0) :
    N = thresholdInversion G τc := by
  sorry

/-- Below threshold the only physical steady state is the non-lasing one, `n = 0`, `N = Rτ`. -/
theorem below_threshold_unique (R τ G τc N n : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hBelow : R < thresholdPump τ G τc)
    (hSteady : IsSteadyState R τ G τc N n) (hPhotonsNonneg : 0 ≤ n) :
    N = R * τ ∧ n = 0 := by
  sorry

/-- Above threshold the physical steady states (`N, n ≥ 0`) are exactly the non-lasing state
`(Rτ, 0)` and the lasing state `(N_th, τ_c (R − R_th))`, and these are distinct. -/
theorem above_threshold_steadyStates (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hAbove : thresholdPump τ G τc < R) :
    {p : ℝ × ℝ | IsSteadyState R τ G τc p.1 p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} =
        {(R * τ, 0), (thresholdInversion G τc, lasingPhotonNumber R τ G τc)} ∧
      (R * τ, (0 : ℝ)) ≠ (thresholdInversion G τc, lasingPhotonNumber R τ G τc) := by
  sorry

/-- Above threshold the lasing photon number is affine in the pump with slope `τ_c`, and the
total cavity photon loss rate `n/τ_c` equals `R − R_th`. -/
theorem lasing_output_linear (R τ G τc : ℝ) (hCavity : 0 < τc) :
    HasDerivAt (fun R' => lasingPhotonNumber R' τ G τc) τc R ∧
      lasingPhotonNumber R τ G τc / τc = R - thresholdPump τ G τc := by
  sorry

/-- The entries of `rateJacobian` are the partial derivatives of the two right-hand sides. -/
theorem rateJacobian_hasDerivAt (R τ G τc N n : ℝ) :
    HasDerivAt (fun N' => inversionRate R τ G N' n) (rateJacobian τ G τc N n 0 0) N ∧
      HasDerivAt (fun n' => inversionRate R τ G N n') (rateJacobian τ G τc N n 0 1) n ∧
      HasDerivAt (fun N' => photonRate G τc N' n) (rateJacobian τ G τc N n 1 0) N ∧
      HasDerivAt (fun n' => photonRate G τc N n') (rateJacobian τ G τc N n 1 1) n := by
  sorry

/-- Trace–determinant criterion: a real 2×2 matrix with negative trace and positive determinant
has only eigenvalues (over `ℂ`) with negative real part. -/
theorem eigenvalue_re_neg_of_trace_neg_det_pos (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hTrace : A.trace < 0) (hDet : 0 < A.det) (z : ℂ)
    (hEigen : Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin z) :
    z.re < 0 := by
  sorry

/-- Below threshold the non-lasing state `(Rτ, 0)` has negative trace and positive determinant,
so both eigenvalues have negative real part (linearly stable). -/
theorem nonlasing_stable_below (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hBelow : R < thresholdPump τ G τc) :
    (rateJacobian τ G τc (R * τ) 0).trace < 0 ∧ 0 < (rateJacobian τ G τc (R * τ) 0).det ∧
      ∀ z : ℂ, Module.End.HasEigenvalue
        ((rateJacobian τ G τc (R * τ) 0).map Complex.ofReal).mulVecLin z → z.re < 0 := by
  sorry

/-- Above threshold the non-lasing state `(Rτ, 0)` is a saddle: the Jacobian has negative
determinant and the positive real eigenvalue `G R τ − 1/τ_c`. -/
theorem nonlasing_unstable_above (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hAbove : thresholdPump τ G τc < R) :
    0 < G * (R * τ) - 1 / τc ∧ (rateJacobian τ G τc (R * τ) 0).det < 0 ∧
      Module.End.HasEigenvalue (rateJacobian τ G τc (R * τ) 0).mulVecLin
        (G * (R * τ) - 1 / τc) := by
  sorry

/-- Above threshold the lasing state `(N_th, τ_c (R − R_th))` has negative trace and positive
determinant, so both eigenvalues have negative real part (linearly stable). -/
theorem lasing_stable_above (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hAbove : thresholdPump τ G τc < R) :
    (rateJacobian τ G τc (thresholdInversion G τc) (lasingPhotonNumber R τ G τc)).trace < 0 ∧
      0 < (rateJacobian τ G τc (thresholdInversion G τc) (lasingPhotonNumber R τ G τc)).det ∧
      ∀ z : ℂ, Module.End.HasEigenvalue
        ((rateJacobian τ G τc (thresholdInversion G τc)
          (lasingPhotonNumber R τ G τc)).map Complex.ofReal).mulVecLin z → z.re < 0 := by
  sorry

end Coelestis.AMOPhysics
