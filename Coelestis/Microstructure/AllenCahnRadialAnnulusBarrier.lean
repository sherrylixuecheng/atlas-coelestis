import Coelestis.Microstructure.AllenCahnRadialTrapping

/-!
# MK-14 · Shift and amplitude barriers on a fixed radial annulus

The scalar Allen–Cahn equation in diffusive scaling has the tanh
standing wave `allenCahnWave ε`. For a spherical reference radius
following mean-curvature speed `R' = -m/R`, this module constructs
differential upper and lower barriers on a fixed positive annulus.
The construction uses horizontal shift `δ exp((2m/a²+4)t)` and
amplitude correction `ε²`. Near the shifted interface the time shift
dominates the radial residual and the possibly adverse reaction.
Away from the shifted interface a quantitative tanh tail bound makes
the radial error smaller than the favorable reaction correction.

The same tail estimate orders both barriers against pure Dirichlet
values −1 and +1 at the inner and outer boundaries, when the shifted
centres stay separated from those boundaries. The Allen–Cahn
sharp-interface context is Evans, Soner and Souganidis (1992),
`evans1992phase`, doi:10.1002/cpa.3160450903, and Chen (1992),
`chen1992generation`, doi:10.1016/0022-0396(92)90146-e.
The result concerns explicit classical barriers before extinction
while the reference radius stays within the annulus.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Microstructure

/-- Positive time-dependent horizontal displacement of each annulus barrier. -/
noncomputable def allenCahnAnnulusMargin (a m δ t : ℝ) : ℝ :=
  δ * Real.exp ((2 * (m / a ^ 2) + 4) * t)

/-- Choose `σ = 1` for the upper barrier and `σ = -1` for the lower one. -/
noncomputable def allenCahnAnnulusBarrier (ε a m δ σ : ℝ) (R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  allenCahnWave ε (p.2 - R p.1 + σ * allenCahnAnnulusMargin a m δ p.1) + σ * ε ^ 2

/-- Radial Allen–Cahn residual at positive spatial radius. -/
noncomputable def allenCahnAnnulusResidual (ε m : ℝ) (u : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => u (s, x)) t -
    (deriv (deriv (fun y => u (t, y))) x + m / x * deriv (fun y => u (t, y)) x +
      1 / ε ^ 2 * (u (t, x) - u (t, x) ^ 3))

private theorem annulus_tanh_gap (w : ℝ) :
    1 - Real.tanh w ^ 2 = 1 / Real.cosh w ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp [(Real.cosh_pos w).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq w]

private theorem annulus_wave_slope (ε z : ℝ) :
    deriv (allenCahnWave ε) z = (1 - allenCahnWave ε z ^ 2) / (Real.sqrt 2 * ε) := by
  let w := Real.sqrt 2 * ε
  have h := (Stoodfast.Fields.Mechanics.hasDerivAt_tanh' (z / w)).comp z
    ((hasDerivAt_id' z).div_const w)
  change HasDerivAt (fun x : ℝ => Real.tanh (x / w)) _ z at h
  change deriv (fun x : ℝ => Real.tanh (x / w)) z = (1 - Real.tanh (z / w) ^ 2) / w
  rw [h.deriv, annulus_tanh_gap]
  simp [div_eq_mul_inv]

private theorem annulus_wave_odd (ε z : ℝ) :
    allenCahnWave ε (-z) = -allenCahnWave ε z := by
  unfold allenCahnWave
  rw [neg_div, Real.tanh_neg]

private theorem annulus_wave_mono (ε : ℝ) (hε : 0 < ε) : StrictMono (allenCahnWave ε) :=
  strictMono_of_deriv_pos (allenCahnWave_deriv_pos hε)

private theorem cosh_ge_half_sq (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x := by
  let y := |x| / 2
  have hy : 0 ≤ y := by unfold y; positivity
  have hyS := Real.self_le_sinh_iff.mpr hy
  have hYS : y ^ 2 ≤ Real.sinh y ^ 2 := pow_le_pow_left₀ hy hyS 2
  have hDouble : 2 * y = |x| := by unfold y; ring
  rw [← Real.cosh_abs x, ← hDouble, Real.cosh_two_mul, ← sq_abs x, ← hDouble]
  nlinarith [Real.cosh_sq_sub_sinh_sq y]


/-- Beyond distance δ the profile is within ε² of its corresponding
pure phase, with slope at most ε. -/
theorem allenCahn_annulus_wave_tail (ε δ z : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hThin : 4 * ε ≤ δ ^ 2) (hz : δ ≤ |z|) :
    1 - allenCahnWave ε z ^ 2 ≤ ε ^ 2 ∧ deriv (allenCahnWave ε) z ≤ ε := by
  let w := Real.sqrt 2 * ε
  have hw : 0 < w := by unfold w; positivity
  have hSqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hwSq : w ^ 2 = 2 * ε ^ 2 := by unfold w; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hzSq : δ ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hδ.le hz 2
  have hBig : δ ^ 2 / (4 * ε ^ 2) ≤ Real.cosh (z / w) := calc
    _ ≤ z ^ 2 / (4 * ε ^ 2) := div_le_div_of_nonneg_right hzSq (by positivity)
    _ = (z / w) ^ 2 / 2 := by rw [div_pow, hwSq]; ring
    _ ≤ _ := cosh_ge_half_sq _
  have hScale : 1 ≤ ε * Real.cosh (z / w) := by
    have hThin' : 1 ≤ δ ^ 2 / (4 * ε) := (le_div_iff₀ (by positivity)).mpr (by simpa using hThin)
    have hInv : 1 / ε ≤ δ ^ 2 / (4 * ε ^ 2) := by
      rw [show δ ^ 2 / (4 * ε ^ 2) = (δ ^ 2 / (4 * ε)) / ε by ring]
      exact div_le_div_of_nonneg_right hThin' hε.le
    have h := (div_le_iff₀ hε).mp (hInv.trans hBig)
    linarith
  have hGap : 1 - allenCahnWave ε z ^ 2 ≤ ε ^ 2 := by
    change 1 - Real.tanh (z / w) ^ 2 ≤ ε ^ 2
    rw [annulus_tanh_gap]
    apply (div_le_iff₀ (by positivity : 0 < Real.cosh (z / w) ^ 2)).mpr
    rw [← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hScale 2
  refine ⟨hGap, ?_⟩
  rw [annulus_wave_slope]
  apply (div_le_iff₀ hw).mpr
  apply hGap.trans
  unfold w
  nlinarith [mul_nonneg (sub_nonneg.mpr hSqrt) (sq_nonneg ε)]

private theorem annulus_tail_right (ε δ z : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hThin : 4 * ε ≤ δ ^ 2) (hz : δ ≤ z) : 1 - ε ^ 2 ≤ allenCahnWave ε z := by
  have hPos : 0 ≤ allenCahnWave ε z := by
    simpa [allenCahnWave] using (annulus_wave_mono ε hε).monotone (hδ.le.trans hz)
  have hOne : allenCahnWave ε z ≤ 1 := (Real.tanh_lt_one _).le
  have hSq : allenCahnWave ε z ^ 2 ≤ allenCahnWave ε z := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hOne hPos
  have hTail := (allenCahn_annulus_wave_tail ε δ z hε hδ hThin (hz.trans (le_abs_self _))).1
  linarith

private theorem annulus_tail_left (ε δ z : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hThin : 4 * ε ≤ δ ^ 2) (hz : z ≤ -δ) : allenCahnWave ε z ≤ -1 + ε ^ 2 := by
  have h := annulus_tail_right ε δ (-z) hε hδ hThin (by linarith)
  rw [annulus_wave_odd] at h
  linarith

private theorem radial_offset_residual (ε m c : ℝ) (hε : 0 < ε)
    (r : ℝ → ℝ) (t x v : ℝ) (hr : HasDerivAt r v t) :
    allenCahnAnnulusResidual ε m (fun p => acRadialWave ε r p + c) t x =
      deriv (allenCahnWave ε) (x - r t) * (-v - m / x) +
        ((acRadialWave ε r (t, x) + c) ^ 3 - acRadialWave ε r (t, x) ^ 3 - c) / ε ^ 2 := by
  unfold allenCahnAnnulusResidual
  rw [deriv_add_const]
  have hSpace :
      deriv (fun y => acRadialWave ε r (t, y) + c) = deriv (fun y => acRadialWave ε r (t, y)) := by
    funext y
    exact deriv_add_const c
  rw [hSpace]
  have h := ac_radial_residual hε r t x v m hr
  linear_combination h

private theorem annulus_signed_residual_algebra (ε q s d v σ : ℝ)
    (hε : 0 < ε) (hσ : σ = -1 ∨ σ = 1) :
    σ * (s * (d + σ * v) + ((q + σ * ε ^ 2) ^ 3 - q ^ 3 - σ * ε ^ 2) / ε ^ 2) =
      s * (σ * d + v) + (3 * q ^ 2 - 1 + 3 * (σ * q) * ε ^ 2 + ε ^ 4) := by
  rcases hσ with h | h <;> rw [h] <;> field_simp [hε.ne'] <;> ring

set_option maxHeartbeats 650000 in
private theorem annulus_barrier_residual_identity (ε a m δ σ : ℝ) (R : ℝ → ℝ) (t x : ℝ)
    (hε : 0 < ε) (hσ : σ = -1 ∨ σ = 1)
    (hFlow : HasDerivAt R (-(m / R t)) t) :
    let η := allenCahnAnnulusMargin a m δ
    let z := x - R t + σ * η t
    let q := allenCahnWave ε z
    σ * allenCahnAnnulusResidual ε m (allenCahnAnnulusBarrier ε a m δ σ R) t x =
      deriv (allenCahnWave ε) z * (σ * (m / R t - m / x) + (2 * (m / a ^ 2) + 4) * η t) +
        (3 * q ^ 2 - 1 + 3 * (σ * q) * ε ^ 2 + ε ^ 4) := by
  let K := m / a ^ 2
  let η := allenCahnAnnulusMargin a m δ
  let z := x - R t + σ * η t
  let q := allenCahnWave ε z
  let s := deriv (allenCahnWave ε) z
  let d := m / R t - m / x
  have hη : HasDerivAt η ((2 * K + 4) * η t) t := by
    unfold η allenCahnAnnulusMargin K
    have h := (((hasDerivAt_id' t).const_mul (2 * (m / a ^ 2) + 4)).exp).const_mul δ
    convert h using 1
    <;> ring
  let r : ℝ → ℝ := fun u => R u - σ * η u
  have hr : HasDerivAt r (-(m / R t) - σ * ((2 * K + 4) * η t)) t :=
    hFlow.fun_sub (hη.const_mul σ)
  have hArg : x - r t = z := by unfold r z; ring
  have hFun : allenCahnAnnulusBarrier ε a m δ σ R =
      fun p => acRadialWave ε r p + σ * ε ^ 2 := by
    funext p
    change allenCahnWave ε (p.2 - R p.1 + σ * η p.1) + σ * ε ^ 2 =
      allenCahnWave ε (p.2 - (R p.1 - σ * η p.1)) + σ * ε ^ 2
    exact congrArg (fun y : ℝ => allenCahnWave ε y + σ * ε ^ 2) (by ring)
  change σ * allenCahnAnnulusResidual ε m (allenCahnAnnulusBarrier ε a m δ σ R) t x =
    s * (σ * d + (2 * K + 4) * η t) + (3 * q ^ 2 - 1 + 3 * (σ * q) * ε ^ 2 + ε ^ 4)
  have hRaw := radial_offset_residual ε m (σ * ε ^ 2) hε r t x _ hr
  have hWave : acRadialWave ε r (t, x) = q := by
    change allenCahnWave ε (x - r t) = allenCahnWave ε z
    exact congrArg (allenCahnWave ε) hArg
  have hDrift : -(-(m / R t) - σ * ((2 * K + 4) * η t)) - m / x =
      d + σ * ((2 * K + 4) * η t) := by unfold d; ring
  rw [hFun, hRaw, hArg, hWave, hDrift]
  exact annulus_signed_residual_algebra ε q s d ((2 * K + 4) * η t) σ hε hσ


private theorem annulus_drift_bounds (m a r x : ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hr : a ≤ r) (hx : a ≤ x) :
    |m / r - m / x| ≤ (m / a ^ 2) * |x - r| ∧ |m / r - m / x| ≤ m / a := by
  have hPosR : 0 < r := ha.trans_le hr
  have hPosX : 0 < x := ha.trans_le hx
  have hProd : a ^ 2 ≤ r * x := by
    rw [pow_two]
    exact mul_le_mul hr hx ha.le hPosR.le
  constructor
  · have hEq : m / r - m / x = (m / (r * x)) * (x - r) := by
      field_simp [hPosR.ne', hPosX.ne']
    rw [hEq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m / (r * x))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hm (by positivity) hProd) (abs_nonneg _)
  · have hLeft : m / r ≤ m / a := div_le_div_of_nonneg_left hm ha hr
    have hRight : m / x ≤ m / a := div_le_div_of_nonneg_left hm ha hx
    exact abs_le.mpr ⟨by linarith only [hRight, show 0 ≤ m / r by positivity],
      by linarith only [hLeft, show 0 ≤ m / x by positivity]⟩

set_option maxHeartbeats 900000 in
private theorem annulus_scalar_residual_nonneg (ε q s d K D η σ : ℝ)
    (hε : 0 < ε) (hSmall : ε ≤ 1 / 4) (hK : 0 ≤ K) (hD : 0 ≤ D) (hDrift : D * ε ≤ 1)
    (hη : ε ≤ η) (hσ : |σ| = 1) (hq : |q| ≤ 1) (hSq : q ^ 2 ≤ 1)
    (hSlope : 0 ≤ s) (hSlopeEq : s = (1 - q ^ 2) / (Real.sqrt 2 * ε))
    (hCases : |d| ≤ 2 * K * η ∨ (|d| ≤ D ∧ 1 - q ^ 2 ≤ ε ^ 2 ∧ s ≤ ε)) :
    0 ≤ s * (σ * d + (2 * K + 4) * η) + (3 * q ^ 2 - 1 + 3 * (σ * q) * ε ^ 2 + ε ^ 4) := by
  have hQSign : -1 ≤ σ * q := by
    have h : |σ * q| ≤ 1 := by simpa only [abs_mul, hσ, one_mul] using hq
    exact (abs_le.mp h).1
  have hReaction :
      3 * q ^ 2 - 1 - 3 * ε ^ 2 ≤ 3 * q ^ 2 - 1 + 3 * (σ * q) * ε ^ 2 + ε ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hQSign (sq_nonneg ε)
    nlinarith only [h, sq_nonneg (ε ^ 2)]
  have hEps2 : ε ^ 2 ≤ 1 / 16 := by
    nlinarith only [hSmall, mul_nonneg hε.le (sub_nonneg.mpr hSmall)]
  rcases hCases with hNear | ⟨hFar, hTail, hSlopeSmall⟩
  · have hDr : |σ * d| ≤ 2 * K * η := by
      rw [abs_mul, hσ, one_mul]
      exact hNear
    have hCoeff : 4 * η ≤ σ * d + (2 * K + 4) * η := by
      nlinarith only [(abs_le.mp hDr).1]
    have hSqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hScale : 2 ≤ 4 * η / (Real.sqrt 2 * ε) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hSqrt hε.le
      linarith only [h, hη]
    have hGain : 2 * (1 - q ^ 2) ≤ s * (4 * η) := calc
      _ ≤ (4 * η / (Real.sqrt 2 * ε)) * (1 - q ^ 2) :=
        mul_le_mul_of_nonneg_right hScale (sub_nonneg.mpr hSq)
      _ = _ := by rw [hSlopeEq]; ring
    have hMain := hGain.trans (mul_le_mul_of_nonneg_left hCoeff hSlope)
    nlinarith only [hMain, hReaction, sq_nonneg q, hEps2]
  · have hSigned : -D ≤ σ * d := by
      have h : |σ * d| ≤ D := by simpa only [abs_mul, hσ, one_mul] using hFar
      exact (abs_le.mp h).1
    have hηPos : 0 ≤ η := hε.le.trans hη
    have hRate : 0 ≤ (2 * K + 4) * η := by positivity
    have hNeg : -D ≤ σ * d + (2 * K + 4) * η := by linarith only [hSigned, hRate]
    have hGain := mul_le_mul_of_nonneg_left hNeg hSlope
    have hLoss := mul_le_mul_of_nonneg_left hSlopeSmall hD
    nlinarith only [hTail, hGain, hLoss, hDrift, hReaction, hEps2]

set_option maxHeartbeats 1600000 in

/-- The explicit shifted, amplitude-corrected profiles have their
respective differential barrier signs on the positive annulus. -/
theorem allenCahn_annulus_barrier_residual (ε a m δ σ : ℝ) (R : ℝ → ℝ) (t x : ℝ)
    (ha : 0 < a) (hm : 0 ≤ m) (hδ : 0 < δ) (hε : 0 < ε) (hSmall : ε ≤ 1 / 4)
    (hThin : 4 * ε ≤ δ ^ 2) (hDrift : m / a * ε ≤ 1) (hEpsδ : ε ≤ δ)
    (hσ : σ = -1 ∨ σ = 1) (ht : 0 ≤ t) (hx : a ≤ x) (hR : a ≤ R t)
    (hFlow : HasDerivAt R (-(m / R t)) t) :
    0 ≤ σ * allenCahnAnnulusResidual ε m (allenCahnAnnulusBarrier ε a m δ σ R) t x := by
  let K := m / a ^ 2
  let η := allenCahnAnnulusMargin a m δ
  let z := x - R t + σ * η t
  let q := allenCahnWave ε z
  let s := deriv (allenCahnWave ε) z
  let d := m / R t - m / x
  have hK : 0 ≤ K := by unfold K; positivity
  have hσAbs : |σ| = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hMargin : δ ≤ η t := by
    unfold η allenCahnAnnulusMargin
    have hExp : 1 ≤ Real.exp ((2 * (m / a ^ 2) + 4) * t) :=
      Real.one_le_exp (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hExp hδ.le]
  have hηPos : 0 < η t := hδ.trans_le hMargin
  have hSlope : 0 ≤ s := (allenCahnWave_deriv_pos hε z).le
  have hQSq : q ^ 2 ≤ 1 := (Real.tanh_sq_lt_one _).le
  have hqAbs : |q| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hResidual : σ * allenCahnAnnulusResidual ε m (allenCahnAnnulusBarrier ε a m δ σ R) t x =
      s * (σ * d + (2 * K + 4) * η t) + (3 * q ^ 2 - 1 + 3 * (σ * q) * ε ^ 2 + ε ^ 4) :=
    annulus_barrier_residual_identity ε a m δ σ R t x hε hσ hFlow
  rw [hResidual]
  apply annulus_scalar_residual_nonneg ε q s d K (m / a) (η t) σ hε hSmall hK
    (by positivity) hDrift (hEpsδ.trans hMargin) hσAbs hqAbs hQSq hSlope (annulus_wave_slope ε z)
  obtain ⟨hLocal, hGlobal⟩ := annulus_drift_bounds m a (R t) x ha hm hR hx
  by_cases hNear : |z| ≤ η t
  · left
    have hDist : |x - R t| ≤ 2 * η t := by
      rw [show x - R t = z - σ * η t by unfold z; ring]
      have hTri := abs_sub_le z 0 (σ * η t)
      simp only [sub_zero, zero_sub, abs_neg, abs_mul, hσAbs, one_mul, abs_of_nonneg hηPos.le] at hTri
      linarith only [hTri, hNear]
    have h := hLocal.trans (mul_le_mul_of_nonneg_left hDist hK)
    change |d| ≤ K * (2 * η t) at h
    nlinarith only [h]
  · right
    have hFar : δ ≤ |z| := hMargin.trans (lt_of_not_ge hNear).le
    exact ⟨hGlobal, allenCahn_annulus_wave_tail ε δ z hε hδ hThin hFar⟩

/-- Sufficient separation of the shifted centres gives the pure-phase
orders at both fixed boundaries. -/
theorem allenCahn_annulus_barrier_boundary (ε a b m δ : ℝ) (R : ℝ → ℝ) (t : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hThin : 4 * ε ≤ δ ^ 2)
    (hInner : a + allenCahnAnnulusMargin a m δ t + δ ≤ R t)
    (hOuter : R t + allenCahnAnnulusMargin a m δ t + δ ≤ b) :
    (allenCahnAnnulusBarrier ε a m δ (-1) R (t, a) ≤ -1 ∧
      -1 ≤ allenCahnAnnulusBarrier ε a m δ 1 R (t, a)) ∧
    (allenCahnAnnulusBarrier ε a m δ (-1) R (t, b) ≤ 1 ∧
      1 ≤ allenCahnAnnulusBarrier ε a m δ 1 R (t, b)) := by
  let η := allenCahnAnnulusMargin a m δ t
  have hη : 0 ≤ η := by unfold η allenCahnAnnulusMargin; positivity
  have hA : a - R t + η ≤ -δ := by linarith
  have hB : δ ≤ b - R t - η := by linarith
  have hbInner := annulus_tail_left ε δ (a - R t + η) hε hδ hThin hA
  have hbOuter := annulus_tail_right ε δ (b - R t - η) hε hδ hThin hB
  have hLow (z : ℝ) : -1 ≤ allenCahnWave ε z := (Real.neg_one_lt_tanh _).le
  have hUp (z : ℝ) : allenCahnWave ε z ≤ 1 := (Real.tanh_lt_one _).le
  change (allenCahnWave ε (a - R t + (-1) * η) + (-1) * ε ^ 2 ≤ -1 ∧
      -1 ≤ allenCahnWave ε (a - R t + 1 * η) + 1 * ε ^ 2) ∧
    (allenCahnWave ε (b - R t + (-1) * η) + (-1) * ε ^ 2 ≤ 1 ∧
      1 ≤ allenCahnWave ε (b - R t + 1 * η) + 1 * ε ^ 2)
  have hLeft : allenCahnWave ε (a - R t + (-1) * η) ≤ -1 + ε ^ 2 :=
    ((annulus_wave_mono ε hε).monotone (show a - R t + (-1) * η ≤ a - R t + η by linarith)).trans hbInner
  have hRight : 1 - ε ^ 2 ≤ allenCahnWave ε (b - R t + 1 * η) :=
    hbOuter.trans ((annulus_wave_mono ε hε).monotone
      (show b - R t - η ≤ b - R t + 1 * η by linarith))
  exact ⟨⟨by linarith, by linarith [hLow (a - R t + 1 * η), sq_nonneg ε]⟩,
    ⟨by linarith [hUp (b - R t + (-1) * η), sq_nonneg ε], by linarith⟩⟩

end Coelestis.Microstructure
