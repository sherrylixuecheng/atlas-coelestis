import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import DFT.Continuum.Line.GroundState.Neumann.Basis
import PDE.Parabolic.Heat.Spectral.HilbertEvolution
import PDE.Parabolic.Heat.Spectral.Interval

/-!
# FL-20 · Transverse shear with free-slip plates

Each horizontal mean shear component and each passive transverse amplitude at a fixed
horizontal wavenumber satisfies a scalar Neumann heat equation on the unit interval.
The diffusivity is `Pr` and the damping is zero for the mean or `Pr * k ^ 2` at
horizontal wavenumber `k`. The normalized cosine basis is the even Fourier basis
for the doubled interval. Spectral damping defines a strongly continuous
trajectory from arbitrary real interval `L²` data, and Gaussian bounds justify
positive-time differentiation and the Neumann traces.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Coelestis.ContinuumMechanics

local notation "Iμ" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "H" => Lp ℝ 2 Iμ

open DFT.Continuum.Line.GroundState HeatEquation

private noncomputable def shearFrequency (n : ℕ) : ℝ := (n : ℝ) * Real.pi

private noncomputable def shearAmplitude (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2

private noncomputable def shearShape (n j : ℕ) (z : ℝ) : ℝ :=
  shearAmplitude n * shearFrequency n ^ j *
    Real.cos (shearFrequency n * z + (j : ℝ) * (Real.pi / 2))

private noncomputable def shearRate (Pr d : ℝ) (n : ℕ) : ℝ :=
  Pr * shearFrequency n ^ 2 + d

private noncomputable def shearTerm (a : ℕ → ℝ) (Pr d : ℝ) (j n : ℕ) (t z : ℝ) : ℝ :=
  a n * Real.exp (-shearRate Pr d n * t) * shearShape n j z

private noncomputable def shearSeries (a : ℕ → ℝ) (Pr d : ℝ) (j : ℕ) (t z : ℝ) : ℝ :=
  ∑' n, shearTerm a Pr d j n t z

private noncomputable def shearMajorant (Pr τ : ℝ) (j n : ℕ) : ℝ :=
  shearFrequency n ^ j * Real.exp (-(shearFrequency n ^ 2) * (Pr * τ))

private theorem shearFrequency_nonneg (n : ℕ) : 0 ≤ shearFrequency n := by
  unfold shearFrequency
  positivity

private theorem shearRate_nonneg {Pr d : ℝ} (hPr : 0 ≤ Pr) (hd : 0 ≤ d) (n : ℕ) :
    0 ≤ shearRate Pr d n :=
  add_nonneg (mul_nonneg hPr (sq_nonneg _)) hd

private theorem shearAmplitude_nonneg (n : ℕ) : 0 ≤ shearAmplitude n := by
  unfold shearAmplitude
  split <;> positivity

private theorem shearAmplitude_le (n : ℕ) : shearAmplitude n ≤ 2 := by
  unfold shearAmplitude
  split
  · norm_num
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem summable_shearMajorant {Pr τ : ℝ} (hPr : 0 < Pr) (hτ : 0 < τ) (j : ℕ) :
    Summable (shearMajorant Pr τ j) := by
  apply (summable_nat_add_iff 1).mp
  change Summable (fun n : ℕ => shearMajorant Pr τ j (n + 1))
  exact summable_intervalHeatMajorant j (mul_pos hPr hτ)

private theorem shearShape_deriv (n j : ℕ) (z : ℝ) :
    HasDerivAt (shearShape n j) (shearShape n (j + 1) z) z := by
  unfold shearShape
  refine ((((hasDerivAt_id z).const_mul (shearFrequency n)).add_const
    ((j : ℝ) * (Real.pi / 2))).cos.const_mul
    (shearAmplitude n * shearFrequency n ^ j)).congr_deriv ?_
  simp only [id_eq, mul_one, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show shearFrequency n * z + ((j : ℝ) + 1) * (Real.pi / 2) =
    (shearFrequency n * z + (j : ℝ) * (Real.pi / 2)) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two]
  ring

private theorem shearShape_second (n : ℕ) (z : ℝ) :
    shearShape n 2 z = -(shearFrequency n ^ 2) * shearShape n 0 z := by
  unfold shearShape
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
  rw [show shearFrequency n * z + 2 * (Real.pi / 2) =
    shearFrequency n * z + Real.pi by ring, Real.cos_add_pi]
  ring

private theorem shearShape_neumann (n : ℕ) :
    shearShape n 1 0 = 0 ∧ shearShape n 1 1 = 0 := by
  simp only [shearShape, shearFrequency, Nat.cast_one, pow_one, one_mul, mul_zero,
    zero_add, mul_one, Real.cos_pi_div_two, Real.cos_add_pi_div_two,
    Real.sin_nat_mul_pi, neg_zero, and_self]

private theorem shearShape_norm_le (n j : ℕ) (z : ℝ) :
    ‖shearShape n j z‖ ≤ 2 * shearFrequency n ^ j := by
  unfold shearShape
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (shearAmplitude_nonneg n),
    Real.norm_of_nonneg (pow_nonneg (shearFrequency_nonneg n) j)]
  calc
    _ ≤ (shearAmplitude n * shearFrequency n ^ j) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (shearAmplitude_nonneg n) (pow_nonneg (shearFrequency_nonneg n) j))
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (shearAmplitude_le n)
        (pow_nonneg (shearFrequency_nonneg n) j)

private theorem shearMultiplier_bound {Pr d τ t : ℝ} (hPr : 0 ≤ Pr) (hd : 0 ≤ d)
    (hτ : 0 ≤ τ) (ht : τ ≤ t) (n : ℕ) :
    Real.exp (-shearRate Pr d n * t) ≤
      Real.exp (-(shearFrequency n ^ 2) * (Pr * τ)) := by
  apply Real.exp_le_exp.mpr
  calc
    -shearRate Pr d n * t ≤ -shearRate Pr d n * τ :=
      mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (shearRate_nonneg hPr hd n))
    _ ≤ -(shearFrequency n ^ 2) * (Pr * τ) := by
      unfold shearRate
      nlinarith [mul_nonneg hd hτ]

private theorem shearTerm_bound {a : ℕ → ℝ} {C Pr d τ t : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C)
    (hPr : 0 ≤ Pr) (hd : 0 ≤ d) (hτ : 0 ≤ τ) (ht : τ ≤ t) (j n : ℕ) (z : ℝ) :
    ‖shearTerm a Pr d j n t z‖ ≤ (2 * C) * shearMajorant Pr τ j n := by
  unfold shearTerm shearMajorant
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ (C * Real.exp (-(shearFrequency n ^ 2) * (Pr * τ))) *
        (2 * shearFrequency n ^ j) :=
      mul_le_mul (mul_le_mul (ha n) (shearMultiplier_bound hPr hd hτ ht n)
        (Real.exp_pos _).le hC) (shearShape_norm_le n j z) (norm_nonneg _)
        (mul_nonneg hC (Real.exp_pos _).le)
    _ = _ := by ring

private theorem shearTerm_time_bound {a : ℕ → ℝ} {C Pr d τ t : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C)
    (hPr : 0 ≤ Pr) (hd : 0 ≤ d) (hτ : 0 ≤ τ) (ht : τ ≤ t) (n : ℕ) (z : ℝ) :
    ‖-shearRate Pr d n * shearTerm a Pr d 0 n t z‖ ≤
      (2 * C) * (Pr * shearMajorant Pr τ 2 n + d * shearMajorant Pr τ 0 n) := by
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (shearRate_nonneg hPr hd n)]
  calc
    _ ≤ shearRate Pr d n * ((2 * C) * shearMajorant Pr τ 0 n) :=
      mul_le_mul_of_nonneg_left (shearTerm_bound hC ha hPr hd hτ ht 0 n z)
        (shearRate_nonneg hPr hd n)
    _ = _ := by unfold shearRate shearMajorant; ring

private theorem summable_shearTerm {a : ℕ → ℝ} {C Pr d t : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hPr : 0 < Pr) (hd : 0 ≤ d) (ht : 0 < t)
    (j : ℕ) (z : ℝ) : Summable (fun n => shearTerm a Pr d j n t z) :=
  ((summable_shearMajorant hPr ht j).mul_left (2 * C)).of_norm_bounded
    (fun n => shearTerm_bound hC ha hPr.le hd ht.le le_rfl j n z)

private theorem shearSeries_space {a : ℕ → ℝ} {C Pr d t : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hPr : 0 < Pr) (hd : 0 ≤ d) (ht : 0 < t)
    (j : ℕ) (z : ℝ) :
    HasDerivAt (shearSeries a Pr d j t) (shearSeries a Pr d (j + 1) t z) z := by
  exact hasDerivAt_tsum ((summable_shearMajorant hPr ht (j + 1)).mul_left (2 * C))
    (fun n x => (shearShape_deriv n j x).const_mul
      (a n * Real.exp (-shearRate Pr d n * t)))
    (fun n x => shearTerm_bound hC ha hPr.le hd ht.le le_rfl (j + 1) n x)
    (summable_shearTerm hC ha hPr hd ht j 0) z

private theorem shearTerm_deriv_time (a : ℕ → ℝ) (Pr d : ℝ) (n : ℕ) (t z : ℝ) :
    HasDerivAt (fun s => shearTerm a Pr d 0 n s z)
      (-shearRate Pr d n * shearTerm a Pr d 0 n t z) t := by
  unfold shearTerm
  refine (((((hasDerivAt_id t).const_mul (-shearRate Pr d n)).exp).const_mul
    (a n)).mul_const (shearShape n 0 z)).congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

private theorem shearSeries_time {a : ℕ → ℝ} {C Pr d t : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hPr : 0 < Pr) (hd : 0 ≤ d) (ht : 0 < t)
    (z : ℝ) :
    HasDerivAt (fun s => shearSeries a Pr d 0 s z)
      (Pr * shearSeries a Pr d 2 t z - d * shearSeries a Pr d 0 t z) t := by
  have hτ := half_pos ht
  have hsum := (((summable_shearMajorant hPr hτ 2).mul_left Pr).add
    ((summable_shearMajorant hPr hτ 0).mul_left d)).mul_left (2 * C)
  have h := hasDerivAt_tsum_of_isPreconnected hsum
    isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
    (fun n s _ => shearTerm_deriv_time a Pr d n s z)
    (fun n s hs => shearTerm_time_bound hC ha hPr.le hd hτ.le hs.le n z)
    (show t ∈ Ioi (t / 2) from half_lt_self ht)
    (summable_shearTerm hC ha hPr hd ht 0 z) (half_lt_self ht)
  refine h.congr_deriv ?_
  change (∑' n, -shearRate Pr d n * shearTerm a Pr d 0 n t z) = _
  have hterm (n : ℕ) : -shearRate Pr d n * shearTerm a Pr d 0 n t z =
      Pr * shearTerm a Pr d 2 n t z - d * shearTerm a Pr d 0 n t z := by
    unfold shearTerm
    rw [shearShape_second]
    unfold shearRate
    ring
  simp_rw [hterm]
  rw [((summable_shearTerm hC ha hPr hd ht 2 z).mul_left Pr).tsum_sub
    ((summable_shearTerm hC ha hPr hd ht 0 z).mul_left d), tsum_mul_left, tsum_mul_left]
  rfl

private theorem continuousOn_shearSeries {a : ℕ → ℝ} {C Pr d : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) (hPr : 0 < Pr) (hd : 0 ≤ d) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => shearSeries a Pr d j p.1 p.2) {p | 0 < p.1} := by
  apply continuousOn_of_locally_continuousOn
  intro p hp
  let τ := p.1 / 2
  have hτ : 0 < τ := half_pos hp
  have hc : ContinuousOn (fun r : ℝ × ℝ => shearSeries a Pr d j r.1 r.2)
      {r | τ ≤ r.1} := by
    have hlim : TendstoUniformlyOn
        (fun N (r : ℝ × ℝ) => ∑ n ∈ Finset.range N, shearTerm a Pr d j n r.1 r.2)
        (fun r => shearSeries a Pr d j r.1 r.2) atTop {r | τ ≤ r.1} :=
      tendstoUniformlyOn_tsum_nat ((summable_shearMajorant hPr hτ j).mul_left (2 * C))
        (fun n r hr => shearTerm_bound hC ha hPr.le hd hτ.le hr j n r.2)
    apply hlim.continuousOn
    apply Frequently.of_forall
    intro N
    apply continuousOn_finsetSum
    intro n _
    unfold shearTerm shearShape
    fun_prop
  refine ⟨{r | τ < r.1}, isOpen_lt continuous_const continuous_fst,
    (show τ < p.1 from half_lt_self hp), hc.mono ?_⟩
  intro r hr
  change τ ≤ r.1
  exact (show τ < r.1 from hr.2).le

private theorem shearBasis_coe (n : ℕ) : (cb n : ℝ → ℝ) =ᵐ[Iμ] shearShape n 0 := by
  rw [cb_apply]
  filter_upwards [SturmLiouville.toHL_ae (continuous_cn n)] with z hz
  rw [hz]
  cases n with
  | zero => simp [cn, shearShape, shearAmplitude, shearFrequency]
  | succ k => simp [cn, cs, shearShape, shearAmplitude, shearFrequency, mul_comm Real.pi]

private theorem shearCoefficient_bound (f : H) (n : ℕ) : ‖cb.repr f n‖ ≤ ‖f‖ := by
  rw [cb.repr_apply_apply]
  simpa only [cb.orthonormal.norm_eq_one n, one_mul] using norm_inner_le_norm (cb n) f

private theorem shearTrajectory_coe (Pr d : ℝ) (hPr : 0 < Pr) (hd : 0 ≤ d)
    (f : H) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    (spectralHeatEvolution cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f t : H)
      =ᵐ[Iμ] shearSeries (fun n => cb.repr f n) Pr d 0 t := by
  let modes := fun n =>
    (Real.exp (-shearRate Pr d n * (t : ℝ)) * cb.repr f n) • cb n
  have hsum : HasSum modes
      (spectralHeatEvolution cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f t : H) :=
    hasSum_spectralHeatEvolution cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f t
  have hNorm : Summable (fun n => ‖modes n‖) := by
    refine ((summable_shearMajorant hPr ht 0).mul_left ‖f‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    dsimp only [modes]
    rw [norm_smul, cb.orthonormal.norm_eq_one n, mul_one, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [shearMajorant, pow_zero, one_mul, mul_comm ‖f‖] using
      mul_le_mul (shearMultiplier_bound hPr.le hd ht.le le_rfl n)
        (shearCoefficient_bound f n) (norm_nonneg _) (Real.exp_pos _).le
  have hmode : ∀ᵐ z ∂Iμ, ∀ n, modes n z =
      shearTerm (fun n => cb.repr f n) Pr d 0 n t z := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_smul (Real.exp (-shearRate Pr d n * (t : ℝ)) *
      cb.repr f n) (cb n), shearBasis_coe n] with z h1 h2
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul, h2, shearTerm, mul_comm (cb.repr f n)]
  rw [← hsum.tsum_eq]
  filter_upwards [Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hNorm), hmode]
    with z h1 h2
  change ((∑' n, modes n) : H) z = _
  rw [h1]
  simp only [shearSeries, h2]

/-- Arbitrary initial tangential shear has a classical positive-time solution
with free-slip traces and a strongly continuous interval `L²` trajectory.
A single component represents either tangential horizontal mean component
or the passive transverse branch at nonzero horizontal wavenumber. -/
theorem rayleigh_benard_transverse_heat (Pr d : ℝ) (hPr : 0 < Pr) (hd : 0 ≤ d) (f : H) :
    ∃ (u : ℝ → ℝ → ℝ) (U : ℝ≥0 → H),
      Continuous U ∧ U 0 = f ∧ Tendsto U (𝓝 (0 : ℝ≥0)) (𝓝 f) ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) → U t =ᵐ[Iμ] u t) ∧
      (∀ t : ℝ≥0, ‖U t‖ ≤ ‖f‖) ∧
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (u p.1) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => u t p.2) p.1) {p | 0 < p.1} ∧
      (∀ t, 0 < t → ∀ z,
        DifferentiableAt ℝ (u t) z ∧ DifferentiableAt ℝ (deriv (u t)) z ∧
        HasDerivAt (fun s => u s z) (Pr * deriv (deriv (u t)) z - d * u t z) t) ∧
      ∀ t, 0 < t → deriv (u t) 0 = 0 ∧ deriv (u t) 1 = 0 := by
  let a : ℕ → ℝ := fun n => cb.repr f n
  let u := shearSeries a Pr d 0
  let U := spectralHeatEvolution cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f
  have ha : ∀ n, ‖a n‖ ≤ ‖f‖ := shearCoefficient_bound f
  have hC := norm_nonneg f
  have hU : Continuous U :=
    continuous_spectralHeatEvolution cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f
  have hU0 : U 0 = f :=
    spectralHeatEvolution_zero cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f
  have hdz (t : ℝ) (ht : 0 < t) (z : ℝ) :
      HasDerivAt (u t) (shearSeries a Pr d 1 t z) z :=
    shearSeries_space hC ha hPr hd ht 0 z
  have hdzEq (t : ℝ) (ht : 0 < t) : deriv (u t) = shearSeries a Pr d 1 t :=
    funext fun z => (hdz t ht z).deriv
  have hdzz (t : ℝ) (ht : 0 < t) (z : ℝ) :
      HasDerivAt (deriv (u t)) (shearSeries a Pr d 2 t z) z := by
    rw [hdzEq t ht]
    exact shearSeries_space hC ha hPr hd ht 1 z
  have hdt (t : ℝ) (ht : 0 < t) (z : ℝ) :
      HasDerivAt (fun s => u s z)
        (Pr * shearSeries a Pr d 2 t z - d * shearSeries a Pr d 0 t z) t :=
    shearSeries_time hC ha hPr hd ht z
  refine ⟨u, U, hU, hU0, hU0 ▸ hU.continuousAt.tendsto,
    fun _ ht => shearTrajectory_coe Pr d hPr hd f ht,
    norm_spectralHeatEvolution_le cb (shearRate Pr d) (shearRate_nonneg hPr.le hd) f,
    continuousOn_shearSeries hC ha hPr hd 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_shearSeries hC ha hPr hd 1).congr
      (fun p hp => (hdz p.1 hp p.2).deriv)
  · exact (continuousOn_shearSeries hC ha hPr hd 2).congr
      (fun p hp => (hdzz p.1 hp p.2).deriv)
  · exact (((continuousOn_shearSeries hC ha hPr hd 2).const_mul Pr).sub
      ((continuousOn_shearSeries hC ha hPr hd 0).const_mul d)).congr
      (fun p hp => (hdt p.1 hp p.2).deriv)
  · intro t ht z
    exact ⟨(hdz t ht z).differentiableAt, (hdzz t ht z).differentiableAt,
      (hdzz t ht z).deriv ▸ hdt t ht z⟩
  · intro t ht
    rw [hdzEq t ht]
    constructor
    · simp [shearSeries, shearTerm, fun n => (shearShape_neumann n).1]
    · simp [shearSeries, shearTerm, fun n => (shearShape_neumann n).2]

end Coelestis.ContinuumMechanics
