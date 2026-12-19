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

Proved, for the steady states (both right-hand sides zero):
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
  unfold IsSteadyState inversionRate photonRate lasingPhotonNumber thresholdPump
    thresholdInversion
  have hτ := hLife.ne'
  have hG := hGain.ne'
  have hc := hCavity.ne'
  constructor
  · rintro ⟨hInv, hPhot⟩
    have hFactor : n * (G * N * τc - 1) = 0 := by
      field_simp at hPhot
      linear_combination hPhot
    rcases mul_eq_zero.mp hFactor with hZero | hThresh
    · left
      subst hZero
      refine ⟨?_, rfl⟩
      field_simp at hInv
      linear_combination -hInv
    · right
      have hN : N = 1 / (G * τc) := by
        field_simp
        linear_combination hThresh
      refine ⟨hN, ?_⟩
      subst hN
      field_simp at hInv ⊢
      linear_combination -hInv
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · constructor
      · field_simp
        ring
      · ring
    · constructor
      · field_simp
        ring
      · field_simp
        ring

/-- The lasing branch has non-negative photon number iff the pump is at or above threshold. -/
theorem lasingPhotonNumber_nonneg_iff (R τ G τc : ℝ) (hCavity : 0 < τc) :
    0 ≤ lasingPhotonNumber R τ G τc ↔ thresholdPump τ G τc ≤ R := by
  unfold lasingPhotonNumber
  constructor
  · intro h
    have := nonneg_of_mul_nonneg_right (by linarith [h] : 0 ≤ τc * (R - thresholdPump τ G τc))
      hCavity
    linarith
  · intro h
    exact mul_nonneg hCavity.le (by linarith)

/-- Gain clamping: in any steady state with photons present the inversion is `N_th`. -/
theorem inversion_clamped (R τ G τc N n : ℝ) (hLife : 0 < τ) (hGain : 0 < G) (hCavity : 0 < τc)
    (hSteady : IsSteadyState R τ G τc N n) (hPhotons : n ≠ 0) :
    N = thresholdInversion G τc := by
  rcases (steadyState_iff R τ G τc N n hLife hGain hCavity).mp hSteady with h | h
  · exact absurd h.2 hPhotons
  · exact h.1

/-- Below threshold the only physical steady state is the non-lasing one, `n = 0`, `N = Rτ`. -/
theorem below_threshold_unique (R τ G τc N n : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hBelow : R < thresholdPump τ G τc)
    (hSteady : IsSteadyState R τ G τc N n) (hPhotonsNonneg : 0 ≤ n) :
    N = R * τ ∧ n = 0 := by
  rcases (steadyState_iff R τ G τc N n hLife hGain hCavity).mp hSteady with h | ⟨_, hn⟩
  · exact h
  · have := (lasingPhotonNumber_nonneg_iff R τ G τc hCavity).mp (hn ▸ hPhotonsNonneg)
    exact absurd this (not_le.mpr hBelow)

/-- Above threshold the physical steady states (`N, n ≥ 0`) are exactly the non-lasing state
`(Rτ, 0)` and the lasing state `(N_th, τ_c (R − R_th))`, and these are distinct. -/
theorem above_threshold_steadyStates (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hAbove : thresholdPump τ G τc < R) :
    {p : ℝ × ℝ | IsSteadyState R τ G τc p.1 p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} =
        {(R * τ, 0), (thresholdInversion G τc, lasingPhotonNumber R τ G τc)} ∧
      (R * τ, (0 : ℝ)) ≠ (thresholdInversion G τc, lasingPhotonNumber R τ G τc) := by
  have hThPos : 0 < thresholdPump τ G τc := by
    unfold thresholdPump thresholdInversion; positivity
  have hR : 0 < R := hThPos.trans hAbove
  have hLasPos : 0 < lasingPhotonNumber R τ G τc := by
    unfold lasingPhotonNumber; exact mul_pos hCavity (by linarith)
  refine ⟨?_, ?_⟩
  · ext ⟨N, n⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rw [steadyState_iff R τ G τc N n hLife hGain hCavity]
    constructor
    · rintro ⟨h, -, -⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, by positivity, le_rfl⟩
      · refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, hLasPos.le⟩
        unfold thresholdInversion; positivity
  · intro h
    have := (Prod.mk.injEq _ _ _ _ ▸ h).2
    linarith

/-- Above threshold the lasing photon number is affine in the pump with slope `τ_c`, and the
total cavity photon loss rate `n/τ_c` equals `R − R_th`. -/
theorem lasing_output_linear (R τ G τc : ℝ) (hCavity : 0 < τc) :
    HasDerivAt (fun R' => lasingPhotonNumber R' τ G τc) τc R ∧
      lasingPhotonNumber R τ G τc / τc = R - thresholdPump τ G τc := by
  refine ⟨?_, ?_⟩
  · unfold lasingPhotonNumber
    simpa using ((hasDerivAt_id R).sub_const (thresholdPump τ G τc)).const_mul τc
  · unfold lasingPhotonNumber
    field_simp

/-- The entries of `rateJacobian` are the partial derivatives of the two right-hand sides. -/
theorem rateJacobian_hasDerivAt (R τ G τc N n : ℝ) :
    HasDerivAt (fun N' => inversionRate R τ G N' n) (rateJacobian τ G τc N n 0 0) N ∧
      HasDerivAt (fun n' => inversionRate R τ G N n') (rateJacobian τ G τc N n 0 1) n ∧
      HasDerivAt (fun N' => photonRate G τc N' n) (rateJacobian τ G τc N n 1 0) N ∧
      HasDerivAt (fun n' => photonRate G τc N n') (rateJacobian τ G τc N n 1 1) n := by
  simp only [rateJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    inversionRate, photonRate]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_const N R).sub ((hasDerivAt_id N).div_const τ)).sub
      (((hasDerivAt_id N).const_mul G).mul_const n))
    convert h using 1
    · funext x; simp only [Pi.sub_apply, id]
    · ring
  · have h := (((hasDerivAt_const n R).sub (hasDerivAt_const n (N / τ))).sub
      ((hasDerivAt_id n).const_mul (G * N)))
    convert h using 1
    · funext x; simp only [Pi.sub_apply, id]
    · ring
  · have h := (((hasDerivAt_id N).const_mul G).mul_const n).sub (hasDerivAt_const N (n / τc))
    convert h using 1
    · funext x; simp only [Pi.sub_apply, id]
    · ring
  · have h := ((hasDerivAt_id n).const_mul (G * N)).sub ((hasDerivAt_id n).div_const τc)
    convert h using 1
    · funext x; simp only [Pi.sub_apply, id]
    · ring

/-- Trace–determinant criterion: a real 2×2 matrix with negative trace and positive determinant
has only eigenvalues (over `ℂ`) with negative real part. -/
theorem eigenvalue_re_neg_of_trace_neg_det_pos (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hTrace : A.trace < 0) (hDet : 0 < A.det) (z : ℂ)
    (hEigen : Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin z) :
    z.re < 0 := by
  obtain ⟨v, hv⟩ := hEigen.exists_hasEigenvector
  have hApply := hv.apply_eq_smul
  have hNe : v ≠ 0 := hv.2
  rw [Matrix.mulVecLin_apply] at hApply
  have h0 := congrFun hApply 0
  have h1 := congrFun hApply 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Matrix.trace_fin_two] at hTrace
  rw [Matrix.det_fin_two] at hDet
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  -- the characteristic polynomial vanishes at `z`
  have hChar : z ^ 2 - (a + d) * z + (a * d - b * c) = 0 := by
    by_contra hNonzero
    apply hNe
    have hv0 : (z ^ 2 - (a + d) * z + (a * d - b * c)) * v 0 = 0 := by
      linear_combination (↑d - z) * h0 - ↑b * h1
    have hv1 : (z ^ 2 - (a + d) * z + (a * d - b * c)) * v 1 = 0 := by
      linear_combination (↑a - z) * h1 - ↑c * h0
    ext i
    fin_cases i
    · simpa [hNonzero] using hv0
    · simpa [hNonzero] using hv1
  have hRe := congrArg Complex.re hChar
  have hIm := congrArg Complex.im hChar
  simp [pow_two] at hRe hIm
  by_cases hy : z.im = 0
  · rw [hy] at hRe
    by_contra hNonneg
    push Not at hNonneg
    nlinarith [mul_nonneg hNonneg hNonneg]
  · have : z.re * 2 = a + d := by
      have := mul_left_cancel₀ hy (by linear_combination hIm : z.im * (z.re * 2) = z.im * (a + d))
      exact this
    linarith

/-- Below threshold the non-lasing state `(Rτ, 0)` has negative trace and positive determinant,
so both eigenvalues have negative real part (linearly stable). -/
theorem nonlasing_stable_below (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hBelow : R < thresholdPump τ G τc) :
    (rateJacobian τ G τc (R * τ) 0).trace < 0 ∧ 0 < (rateJacobian τ G τc (R * τ) 0).det ∧
      ∀ z : ℂ, Module.End.HasEigenvalue
        ((rateJacobian τ G τc (R * τ) 0).map Complex.ofReal).mulVecLin z → z.re < 0 := by
  have hKey : R * τ * (G * τc) < 1 := by
    unfold thresholdPump thresholdInversion at hBelow
    rw [lt_div_iff₀ hLife, lt_div_iff₀ (by positivity)] at hBelow
    exact hBelow
  have hGap : G * (R * τ) - 1 / τc < 0 := by
    rw [sub_neg, lt_div_iff₀ hCavity]
    linarith
  have hTrace : (rateJacobian τ G τc (R * τ) 0).trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [rateJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, sub_zero, neg_div]
    have : 0 < 1 / τ := by positivity
    linarith
  have hDet : 0 < (rateJacobian τ G τc (R * τ) 0).det := by
    rw [Matrix.det_fin_two]
    simp only [rateJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, sub_zero, neg_div]
    have hInvLife : 0 < 1 / τ := by positivity
    nlinarith [mul_pos hInvLife (neg_pos.mpr hGap)]
  exact ⟨hTrace, hDet, eigenvalue_re_neg_of_trace_neg_det_pos _ hTrace hDet⟩

/-- Above threshold the non-lasing state `(Rτ, 0)` is a saddle: the Jacobian has negative
determinant and the positive real eigenvalue `G R τ − 1/τ_c`. -/
theorem nonlasing_unstable_above (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hAbove : thresholdPump τ G τc < R) :
    0 < G * (R * τ) - 1 / τc ∧ (rateJacobian τ G τc (R * τ) 0).det < 0 ∧
      Module.End.HasEigenvalue (rateJacobian τ G τc (R * τ) 0).mulVecLin
        (G * (R * τ) - 1 / τc) := by
  have hThPos : 0 < thresholdPump τ G τc := by
    unfold thresholdPump thresholdInversion; positivity
  have hR : 0 < R := hThPos.trans hAbove
  have hKey : 1 < R * τ * (G * τc) := by
    unfold thresholdPump thresholdInversion at hAbove
    rw [div_lt_iff₀ hLife, div_lt_iff₀ (by positivity)] at hAbove
    exact hAbove
  have hGap : 0 < G * (R * τ) - 1 / τc := by
    rw [sub_pos, div_lt_iff₀ hCavity]
    linarith
  refine ⟨hGap, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [rateJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, sub_zero, neg_div]
    have hInvLife : 0 < 1 / τ := by positivity
    nlinarith [mul_pos hInvLife hGap]
  · set μ := G * (R * τ) - 1 / τc with hμ
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ![-(G * (R * τ)), 1 / τ + μ])
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      ext i
      fin_cases i
      · simp [rateJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [rateJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hμ]
    · intro hZero
      have := congrFun hZero 0
      simp at this
      rcases this with h | h | h
      · exact hGain.ne' h
      · exact hR.ne' h
      · exact hLife.ne' h

/-- Above threshold the lasing state `(N_th, τ_c (R − R_th))` has negative trace and positive
determinant, so both eigenvalues have negative real part (linearly stable). -/
theorem lasing_stable_above (R τ G τc : ℝ) (hLife : 0 < τ) (hGain : 0 < G)
    (hCavity : 0 < τc) (hAbove : thresholdPump τ G τc < R) :
    (rateJacobian τ G τc (thresholdInversion G τc) (lasingPhotonNumber R τ G τc)).trace < 0 ∧
      0 < (rateJacobian τ G τc (thresholdInversion G τc) (lasingPhotonNumber R τ G τc)).det ∧
      ∀ z : ℂ, Module.End.HasEigenvalue
        ((rateJacobian τ G τc (thresholdInversion G τc)
          (lasingPhotonNumber R τ G τc)).map Complex.ofReal).mulVecLin z → z.re < 0 := by
  have hLasPos : 0 < lasingPhotonNumber R τ G τc := by
    unfold lasingPhotonNumber; exact mul_pos hCavity (by linarith)
  set n := lasingPhotonNumber R τ G τc
  have hClamp : G * thresholdInversion G τc = 1 / τc := by
    unfold thresholdInversion; field_simp
  have hTrace : (rateJacobian τ G τc (thresholdInversion G τc) n).trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [rateJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, neg_div]
    rw [hClamp]
    have : 0 < 1 / τ := by positivity
    have : 0 < G * n := mul_pos hGain hLasPos
    linarith
  have hDet : 0 < (rateJacobian τ G τc (thresholdInversion G τc) n).det := by
    rw [Matrix.det_fin_two]
    simp only [rateJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, neg_div]
    rw [hClamp]
    have : 0 < 1 / τc := by positivity
    have : 0 < G * n := mul_pos hGain hLasPos
    nlinarith
  exact ⟨hTrace, hDet, eigenvalue_re_neg_of_trace_neg_det_pos _ hTrace hDet⟩

end Coelestis.AMOPhysics
