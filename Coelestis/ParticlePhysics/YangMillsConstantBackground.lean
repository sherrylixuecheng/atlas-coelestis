import Coelestis.ParticlePhysics.YangMillsOneLoopHeatKernel
import Coelestis.ParticlePhysics.AxialAnomalySpectralFlow
import Coelestis.AdvancedQuantum.LandauLevels
import Coelestis.RateTheory.InstantonRateLaplace
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false

/-!
# One-loop Yang–Mills in a covariantly constant background (PP-13)

For the one-loop beta function a covariantly constant background suffices. In that setting this
module derives, rather than assumes, the ingredients that `YangMillsOneLoopHeatKernel` took as
named inputs.

* **Fluctuation operator.** `gluon_fluctuation_operator`: the quadratic part of the Yang–Mills
  action plus the background-Feynman-gauge term is the quadratic form of `-D² δ_ρσ - 2 ad F_ρσ`,
  as an algebraic identity for any trace-skew covariant derivative whose commutator is the
  curvature; `gluon_fluctuation_operator_adjoint` discharges those hypotheses for `D_μ = ad A_μ`
  with constant `A_μ`.
* **Heat trace from the spectrum.** PP-10's guiding-centre count (`landau_degeneracy`) and the
  level sum `Σ e^{-s(2n+1)b} = 1/(2 sinh sb)` give the plane heat trace `(b/4πs)/sinh(sb)`
  (`landau_plane_heat_trace`); the free plane is a Gaussian integral (`free_plane_heat_trace`).
  The small-`s` expansions (`planeFactor_tendsto`, `tendsto_exp_second_order`) give the `s⁰`
  coefficient `Σ(-b²/6 + e²/2)`, which equals `seeleyDeWittA2 Ω E`
  (`constantBackground_heatKernel_coefficient`). QA-37's Landau levels are the
  covariant-Laplacian eigenvalues (`landauLevel_covariantLaplacian`).
* **Proper time.** Frullani's integral gives `log λ` (`properTime_log_eigenvalue`); the cutoff
  form `∫_{1/Λ²}^{1/μ²} ds/s = log(Λ²/μ²)` is `properTime_log` in `YangMillsOneLoopHeatKernel`.
* **Statistical weights.** A real Gaussian gives `½ log det A` (`boson_gaussian_weight`, from
  RT-13); in the exterior algebra `Π_i (Aθ)_i = det A · θ_1⋯θ_n`, the finite Berezin Gaussian
  (`grassmann_wedge_det`); a Dirac determinant gives `½ log |det D̸²|`
  (`dirac_determinant_weight`).

Setting: natural units; flat Euclidean 4-space; the constant abelian (Cartan) background is
diagonal, with field strength `b_j` in the `0–1` plane and spin couplings `e_j`.
Not covered: the continuum effective action as the limit of mode-truncated Gaussian integrals,
the reduction of a general covariantly constant SU(3) background to Cartan charge sectors, and the
Berezin integral as a linear functional on the whole exterior algebra (only the top-degree
identity is proved).
-/

namespace Coelestis.ParticlePhysics

open Filter Topology Matrix

section Fluctuation

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Field strength of background plus fluctuation, `F_μν + D_μ a_ν - D_ν a_μ + [a_μ, a_ν]`
  (coupling absorbed into the fields). -/
def fluctFieldStrength (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ) (a : Fin 4 → Matrix N N ℂ) (μ ν : Fin 4) :
    Matrix N N ℂ :=
  F μ ν + (D μ (a ν) - D ν (a μ)) + (a μ * a ν - a ν * a μ)

/-- Yang–Mills Lagrangian density `Σ_μν tr(F_μν F_μν)` of background plus fluctuation. -/
def ymDensity (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ) (a : Fin 4 → Matrix N N ℂ) : ℂ :=
  ∑ μ, ∑ ν, trace (fluctFieldStrength D F a μ ν * fluctFieldStrength D F a μ ν)

/-- Background-gauge condition `D_μ a_μ`; the gauge-fixing term is `tr((D_μ a_μ)²)`. -/
def backgroundGauge (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (a : Fin 4 → Matrix N N ℂ) : Matrix N N ℂ :=
  ∑ μ, D μ (a μ)

/-- **Gluon fluctuation operator from the second variation.** Given a covariant derivative that
  is skew for the trace pairing and whose commutator is the background curvature, the quadratic
  part of the Yang–Mills action plus the background-Feynman-gauge term (twice the gauge-fixing
  square) equals `-2 Σ_ν tr(a_ν (D² a_ν + 2 [F_νμ, a_μ]))`, i.e. the operator `-D² δ - 2 ad F`.
  The left side isolates the quadratic part as the even part minus the background and the
  quartic term. -/
theorem gluon_fluctuation_operator (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ)
    (hSkew : ∀ μ x y, trace (D μ x * y) = -trace (x * D μ y))
    (hCurv : ∀ μ ν x, D μ (D ν x) - D ν (D μ x) = F μ ν * x - x * F μ ν)
    (hAnti : ∀ μ ν, F ν μ = -F μ ν) (a : Fin 4 → Matrix N N ℂ) :
    (ymDensity D F a + ymDensity D F (-a)) / 2 - ymDensity D F 0
        - ∑ μ, ∑ ν, trace ((a μ * a ν - a ν * a μ) * (a μ * a ν - a ν * a μ))
        + 2 * trace (backgroundGauge D a * backgroundGauge D a) =
      -2 * ∑ ν, trace (a ν * (∑ ρ, D ρ (D ρ (a ν)) +
        (2 : ℂ) • ∑ μ, (F ν μ * a μ - a μ * F ν μ))) := by
  set K : Fin 4 → Fin 4 → ℂ := fun μ ν => trace (a ν * (F μ ν * a μ - a μ * F μ ν)) with hK
  -- even part of the action
  have hEven : ∀ μ ν,
      (trace (fluctFieldStrength D F a μ ν * fluctFieldStrength D F a μ ν) +
        trace (fluctFieldStrength D F (-a) μ ν * fluctFieldStrength D F (-a) μ ν)) / 2
        - trace (fluctFieldStrength D F 0 μ ν * fluctFieldStrength D F 0 μ ν)
        - trace ((a μ * a ν - a ν * a μ) * (a μ * a ν - a ν * a μ)) =
      2 * K μ ν + trace ((D μ (a ν) - D ν (a μ)) * (D μ (a ν) - D ν (a μ))) := by
    intro μ ν
    set L := D μ (a ν) - D ν (a μ)
    set C := a μ * a ν - a ν * a μ
    have hPos : fluctFieldStrength D F a μ ν = (F μ ν + C) + L := by
      simp only [fluctFieldStrength, L, C]; abel
    have hNeg : fluctFieldStrength D F (-a) μ ν = (F μ ν + C) - L := by
      simp only [fluctFieldStrength, L, C, Pi.neg_apply, map_neg, neg_mul_neg]; abel
    have hZero : fluctFieldStrength D F 0 μ ν = F μ ν := by
      simp [fluctFieldStrength]
    have hSq : ((F μ ν + C) + L) * ((F μ ν + C) + L) + ((F μ ν + C) - L) * ((F μ ν + C) - L) =
        (2 : ℂ) • (F μ ν * F μ ν + F μ ν * C + C * F μ ν + C * C + L * L) := by
      rw [two_smul]; noncomm_ring
    have hFC : trace (F μ ν * C) + trace (C * F μ ν) = 2 * K μ ν := by
      have h1 : trace (F μ ν * (a μ * a ν)) = trace (a ν * (F μ ν * a μ)) := by
        rw [← Matrix.mul_assoc, trace_mul_comm]
      have h2 : trace (F μ ν * (a ν * a μ)) = trace (a ν * (a μ * F μ ν)) := by
        rw [trace_mul_comm, Matrix.mul_assoc]
      rw [trace_mul_comm C, hK]
      simp only [C, Matrix.mul_sub, trace_sub, h1, h2]
      ring
    rw [hPos, hNeg, hZero, ← trace_add, hSq, trace_smul, smul_eq_mul]
    simp only [trace_add]
    linear_combination hFC
  have hSum := Finset.sum_congr rfl (fun μ (_ : μ ∈ Finset.univ) =>
    Finset.sum_congr rfl (fun ν (_ : ν ∈ Finset.univ) => hEven μ ν))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum] at hSum
  have hT1 : ∀ μ ν, trace (D μ (a ν) * D μ (a ν)) = -trace (a ν * D μ (D μ (a ν))) :=
    fun μ ν => hSkew μ (a ν) (D μ (a ν))
  have hT2 : ∀ μ ν, trace (D μ (a ν) * D ν (a μ)) =
      trace (D ν (a ν) * D μ (a μ)) - K μ ν := by
    intro μ ν
    have hc := hCurv μ ν (a μ)
    rw [hSkew μ (a ν) (D ν (a μ)),
      show D μ (D ν (a μ)) = D ν (D μ (a μ)) + (F μ ν * a μ - a μ * F μ ν) by rw [← hc]; abel,
      Matrix.mul_add, trace_add, hSkew ν (a ν) (D μ (a μ))]
    simp only [hK]
    ring
  have hTL : ∀ μ ν, trace ((D μ (a ν) - D ν (a μ)) * (D μ (a ν) - D ν (a μ))) =
      trace (D μ (a ν) * D μ (a ν)) + trace (D ν (a μ) * D ν (a μ))
        - 2 * trace (D μ (a ν) * D ν (a μ)) := by
    intro μ ν
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]
    rw [trace_mul_comm (D ν (a μ)) (D μ (a ν))]
    ring
  have hSwapSum : ∑ μ, ∑ ν, trace (a μ * D ν (D ν (a μ))) =
      ∑ μ, ∑ ν, trace (a ν * D μ (D μ (a ν))) := Finset.sum_comm
  have hG : trace (backgroundGauge D a * backgroundGauge D a) =
      ∑ μ, ∑ ν, trace (D ν (a ν) * D μ (a μ)) := by
    rw [backgroundGauge, Finset.sum_mul_sum, trace_sum, Finset.sum_comm]
    simp only [trace_sum]
  have hL : ∑ μ, ∑ ν, trace ((D μ (a ν) - D ν (a μ)) * (D μ (a ν) - D ν (a μ))) =
      -2 * ∑ μ, ∑ ν, trace (a ν * D μ (D μ (a ν)))
        - 2 * trace (backgroundGauge D a * backgroundGauge D a) + 2 * ∑ μ, ∑ ν, K μ ν := by
    simp only [hTL, Finset.sum_sub_distrib, Finset.sum_add_distrib, hSwapSum, hT2, hT1, hG,
      ← Finset.mul_sum, Finset.sum_neg_distrib]
    ring
  have hR : ∑ ν, trace (a ν * (∑ ρ, D ρ (D ρ (a ν)) +
        (2 : ℂ) • ∑ μ, (F ν μ * a μ - a μ * F ν μ))) =
      ∑ μ, ∑ ν, trace (a ν * D μ (D μ (a ν))) - 2 * ∑ μ, ∑ ν, K μ ν := by
    have hTerm : ∀ ν μ, trace (a ν * (F ν μ * a μ - a μ * F ν μ)) = -K μ ν := by
      intro ν μ
      rw [hAnti μ ν, hK]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, trace_sub, trace_neg]
      ring
    have s1 : ∑ ν, ∑ ρ, trace (a ν * D ρ (D ρ (a ν))) =
        ∑ μ, ∑ ν, trace (a ν * D μ (D μ (a ν))) := Finset.sum_comm
    have s2 : ∑ ν, ∑ μ, K μ ν = ∑ μ, ∑ ν, K μ ν := Finset.sum_comm
    simp only [Matrix.mul_add, trace_add, Finset.mul_sum, Matrix.mul_smul, trace_smul,
      trace_sum, smul_eq_mul, hTerm, Finset.sum_add_distrib]
    rw [s1]
    simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [s2]
    ring
  simp only [ymDensity]
  rw [hR]
  linear_combination hSum + hL

/-- Covariant derivative of a constant background `A_μ` acting in the adjoint:
  `D_μ x = [A_μ, x]`. -/
def adjointCovDeriv (A : Fin 4 → Matrix N N ℂ) (μ : Fin 4) : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ :=
  LinearMap.mulLeft ℂ (A μ) - LinearMap.mulRight ℂ (A μ)

/-- The background-Feynman-gauge gluon operator for a constant (in general non-abelian)
  background `A_μ`, with field strength `F_μν = [A_μ, A_ν]`: the hypotheses of
  `gluon_fluctuation_operator` are derived, not assumed. -/
theorem gluon_fluctuation_operator_adjoint (A : Fin 4 → Matrix N N ℂ)
    (a : Fin 4 → Matrix N N ℂ) :
    (ymDensity (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ) a +
        ymDensity (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ) (-a)) / 2
        - ymDensity (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ) 0
        - ∑ μ, ∑ ν, trace ((a μ * a ν - a ν * a μ) * (a μ * a ν - a ν * a μ))
        + 2 * trace (backgroundGauge (adjointCovDeriv A) a * backgroundGauge (adjointCovDeriv A) a) =
      -2 * ∑ ν, trace (a ν * (∑ ρ, adjointCovDeriv A ρ (adjointCovDeriv A ρ (a ν)) +
        (2 : ℂ) • ∑ μ, ((A ν * A μ - A μ * A ν) * a μ - a μ * (A ν * A μ - A μ * A ν)))) := by
  refine gluon_fluctuation_operator (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ)
    ?_ ?_ ?_ a
  · intro μ x y
    simp only [adjointCovDeriv, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
    rw [trace_mul_comm (A μ) (x * y), Matrix.mul_assoc]
    ring
  · intro μ ν x
    simp only [adjointCovDeriv, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    noncomm_ring
  · intro μ ν
    simp only [neg_sub]

end Fluctuation

/-! ## Proper-time representation -/

/-- **Frullani proper-time representation**: for `λ > 0`,
  `∫_ε^T (e^{-s} - e^{-sλ}) / s ds → log λ` as `ε → 0⁺`, `T → ∞`. -/
theorem properTime_log_eigenvalue (lam : ℝ) (hLam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ => ∫ s in p.1..p.2, s⁻¹ * (Real.exp (-s) - Real.exp (-(lam * s))))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log lam)) := by
  have hF := Frullani.tendsto_intervalIntegral (f := fun x : ℝ => Real.exp (-x)) (a := 1) (b := lam)
    (L := 1) (R := 0) ((Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn
      measurableSet_Ioi) one_pos hLam ?_ ?_
  · simpa [div_one, smul_eq_mul] using hF
  · have h := (continuous_neg.rexp.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  · simpa using Real.tendsto_exp_neg_atTop_nhds_zero

/-- Landau-level sum `Σ_n e^{-s(2n+1)b}`. -/
noncomputable def landauLevelSum (b s : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-(s * ((2 * n + 1) * b)))

/-- The geometric Landau sum: `Σ_n e^{-s(2n+1)b} = 1 / (2 sinh(s b))` for `b, s > 0`. -/
theorem landauLevelSum_eq (b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    landauLevelSum b s = 1 / (2 * Real.sinh (s * b)) := by
  have hr0 : 0 ≤ Real.exp (-(2 * s * b)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * s * b)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hTerm : ∀ n : ℕ, Real.exp (-(s * ((2 * n + 1) * b))) =
      Real.exp (-(s * b)) * Real.exp (-(2 * s * b)) ^ n := by
    intro n
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  rw [landauLevelSum]
  simp_rw [hTerm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, Real.sinh_eq]
  have hpos : 0 < Real.exp (s * b) := Real.exp_pos _
  have hE : Real.exp (-(2 * s * b)) = (Real.exp (-(s * b))) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hInv : Real.exp (-(s * b)) * Real.exp (s * b) = 1 := by
    rw [← Real.exp_add]; simp
  have hNe : Real.exp (s * b) - Real.exp (-(s * b)) ≠ 0 := by
    have : Real.exp (-(s * b)) < Real.exp (s * b) := Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hNe2 : 1 - Real.exp (-(2 * s * b)) ≠ 0 := by linarith
  rw [hE] at hNe2 ⊢
  field_simp
  have : Real.exp (-(s * b)) = (Real.exp (s * b))⁻¹ := by
    rw [← Real.exp_neg]
  rw [this]
  field_simp

private lemma sinh_taylor (x : ℝ) (hx : |x| ≤ 1) :
    |Real.sinh x - x - x ^ 3 / 6| ≤ |x| ^ 5 / 100 := by
  have h1 := Real.exp_bound hx (n := 5) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by simpa using hx) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h1 h2
  norm_num at h1 h2
  rw [Real.sinh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Small-argument expansion `x / sinh x = 1 - x²/6 + o(x²)`. -/
theorem tendsto_div_sinh :
    Tendsto (fun x : ℝ => (x / Real.sinh x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  set r : ℝ → ℝ := fun x => Real.sinh x / x - 1 - x ^ 2 / 6 with hr
  have hBound : ∀ x : ℝ, 0 < x → x ≤ 1 → |r x / x ^ 2| ≤ x ^ 2 / 100 := by
    intro x hx hx1
    have h := sinh_taylor x (by rw [abs_of_pos hx]; exact hx1)
    rw [abs_of_pos hx] at h
    have hEq : r x / x ^ 2 = (Real.sinh x - x - x ^ 3 / 6) / x ^ 3 := by
      simp only [hr]; field_simp
    rw [hEq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < x ^ 3), div_le_iff₀ (by positivity)]
    calc |Real.sinh x - x - x ^ 3 / 6| ≤ x ^ 5 / 100 := h
      _ = x ^ 2 / 100 * x ^ 3 := by ring
  have hEv : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ≤ 1 := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, h1] with x hx hx1
    exact ⟨hx, hx1.le⟩
  have hSq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hR2 : Tendsto (fun x => r x / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hSq.div_const 100)
    filter_upwards [hEv] with x hx
    exact hBound x hx.1 hx.2
  have hR : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have h := hR2.mul hSq
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hEv] with x hx
    field_simp [hx.1.ne']
  have hLim : Tendsto (fun x => -(1 / 6 + r x / x ^ 2) / (1 + x ^ 2 / 6 + r x)) (𝓝[>] 0)
      (𝓝 (-1 / 6)) := by
    have hNum := (tendsto_const_nhds (x := (1 / 6 : ℝ))).add hR2
    have hDen := ((tendsto_const_nhds (x := (1 : ℝ))).add (hSq.div_const 6)).add hR
    convert hNum.neg.div hDen (by norm_num) using 2
    norm_num
  refine hLim.congr' ?_
  filter_upwards [hEv] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx.1).ne'
  simp only [hr]
  rw [show (1 : ℝ) + x ^ 2 / 6 + (Real.sinh x / x - 1 - x ^ 2 / 6) = Real.sinh x / x by ring]
  field_simp
  ring

/-- Ratio of the heat trace in a plane with constant field strength `b` to the free one:
  `s b / sinh(s b)` (`1` when `b = 0`). -/
noncomputable def planeFactor (b s : ℝ) : ℝ := if b = 0 then 1 else s * b / Real.sinh (s * b)

/-- `s b / sinh(s b) = 1 - s² b²/6 + o(s²)`: this is the origin of `(1/12) tr Ω_μν Ω_μν`. -/
theorem planeFactor_tendsto (b : ℝ) :
    Tendsto (fun s => (planeFactor b s - 1) / s ^ 2) (𝓝[>] 0) (𝓝 (-b ^ 2 / 6)) := by
  by_cases hb : b = 0
  · subst hb; simp [planeFactor]
  have hAbs : 0 < |b| := abs_pos.mpr hb
  have hMap : Tendsto (fun s : ℝ => s * |b|) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun s : ℝ => s * |b|))
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hs hAbs
  have h := (tendsto_div_sinh.comp hMap).const_mul (b ^ 2)
  rw [show b ^ 2 * (-1 / 6) = -b ^ 2 / 6 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℝ) ≠ 0 := (show (0:ℝ) < s from hs).ne'
  have hEven : s * b / Real.sinh (s * b) = s * |b| / Real.sinh (s * |b|) := by
    rcases abs_choice b with hab | hab
    · rw [hab]
    · rw [hab, mul_neg, Real.sinh_neg, neg_div_neg_eq]
  have hsh : Real.sinh (s * |b|) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hs hAbs)).ne'
  simp only [Function.comp, planeFactor, hb, ite_false, hEven]
  have hb2 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
  rw [hb2]
  field_simp

/-- Landau heat trace per unit area (natural units): with flux quantization the guiding-centre
  count of PP-10 gives the degeneracy per area, and the levels `(2n + 1) e B` give
  `(N / (LₓL_y)) Σ_n e^{-s(2n+1)eB} = planeFactor (eB) s / (4π s)`. -/
theorem landau_plane_heat_trace {e B Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ)
    (hN : 0 < N) (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) (hField : 0 < e * B)
    (s : ℝ) (hs : 0 < s) :
    ((landauGuidingCentres e B Lx Ly).ncard : ℝ) / (Lx * Ly) * landauLevelSum (e * B) s =
      planeFactor (e * B) s / (4 * Real.pi * s) := by
  rw [landau_degeneracy hLx N hN hFlux, landauLevelSum_eq _ _ hField hs, planeFactor]
  simp only [hField.ne', ↓reduceIte]
  have hsh : 0 < Real.sinh (s * (e * B)) := Real.sinh_pos_iff.mpr (mul_pos hs hField)
  have hDen : (N : ℝ) / (Lx * Ly) = e * B / (2 * Real.pi) := by
    field_simp; linarith [hFlux]
  rw [hDen]
  field_simp
  ring

/-- The Landau levels of QA-37 are the eigenvalues `(2n + 1) e B / ħ` of the covariant
  Laplacian `-D² = 2 m H / ħ²`. -/
theorem landauLevel_covariantLaplacian (m e B : ℝ) (hMass : m ≠ 0) (n : ℕ) :
    2 * m * Coelestis.AdvancedQuantum.landauLevel m e B n / (Constants.ℏ : ℝ) ^ 2 =
      (2 * n + 1) * (e * B / (Constants.ℏ : ℝ)) := by
  have hħ : (Constants.ℏ : ℝ) ≠ 0 := Constants.ℏ_ne_zero
  simp only [Coelestis.AdvancedQuantum.landauLevel, Coelestis.AdvancedQuantum.cyclotronFrequency]
  field_simp

/-- `e^{s e} = 1 + s e + s² e²/2 + o(s²)`: this is the origin of `½ tr E²`. -/
theorem tendsto_exp_second_order (e : ℝ) :
    Tendsto (fun s : ℝ => (Real.exp (s * e) - 1 - s * e) / s ^ 2) (𝓝[>] 0) (𝓝 (e ^ 2 / 2)) := by
  have hEv : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s * |e| ≤ 1 := by
    have hc : Tendsto (fun s : ℝ => s * |e|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ) (f := fun s : ℝ => s * |e|)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s * |e| < 1 := hc (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with s hs hs1
    exact ⟨hs, hs1.le⟩
  have hLin : Tendsto (fun s : ℝ => 2 / 9 * |e| ^ 3 * s) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const.mul continuous_id).tendsto (0 : ℝ)
      (f := fun s : ℝ => 2 / 9 * |e| ^ 3 * s)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hDiff : Tendsto (fun s : ℝ => (Real.exp (s * e) - 1 - s * e) / s ^ 2 - e ^ 2 / 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hLin
    filter_upwards [hEv] with s hs
    have hy : |s * e| ≤ 1 := by rw [abs_mul, abs_of_pos hs.1]; exact hs.2
    have hb := Real.exp_bound hy (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    have hs2 : (0 : ℝ) < s ^ 2 := pow_pos hs.1 2
    have hs0 : s ≠ 0 := hs.1.ne'
    have hEq : (Real.exp (s * e) - 1 - s * e) / s ^ 2 - e ^ 2 / 2 =
        (Real.exp (s * e) - (1 + s * e + (s * e) ^ 2 / 2)) / s ^ 2 := by
      field_simp; ring
    rw [Real.norm_eq_abs, hEq, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
    calc |Real.exp (s * e) - (1 + s * e + (s * e) ^ 2 / 2)|
        ≤ (|s| * |e|) ^ 3 * (2 / 9) := hb
      _ = 2 / 9 * |e| ^ 3 * s * s ^ 2 := by
          rw [abs_of_pos hs.1]; ring
  have h := hDiff.add_const (e ^ 2 / 2)
  rw [zero_add] at h
  exact h.congr (fun s => by ring)

/-- `16π² s²` times the heat-trace density of `Δ = -D² - E` for a constant abelian background:
  component `j` has field strength `b j` in the `0–1` plane (Landau factor), free motion in the
  `2–3` plane, and constant spin coupling `e j`. -/
noncomputable def constantBackgroundHeatTrace {k : ℕ} (b e : Fin k → ℝ) (s : ℝ) : ℝ :=
  ∑ j, planeFactor (b j) s / (4 * Real.pi * s) * (1 / (4 * Real.pi * s)) * Real.exp (s * e j)

/-- The free transverse factor from the Gaussian integral:
  `(∫ dk e^{-s k²})² / (2π)² = 1 / (4π s)`. -/
theorem free_plane_heat_trace (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ, Real.exp (-s * x ^ 2)) ^ 2 / (2 * Real.pi) ^ 2 = 1 / (4 * Real.pi * s) := by
  rw [integral_gaussian, Real.sq_sqrt (div_nonneg Real.pi_pos.le hs.le)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Each summand of `constantBackgroundHeatTrace` is the product of spectral data: the Landau
  heat trace per area in the `0–1` plane (PP-10 degeneracy, levels `(2n+1)b`), the free Gaussian
  factor in the `2–3` plane, and the spin factor `e^{s e}`. -/
theorem heatTrace_component_spectral {e B Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ)
    (hN : 0 < N) (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) (hField : 0 < e * B)
    (eSpin s : ℝ) (hs : 0 < s) :
    planeFactor (e * B) s / (4 * Real.pi * s) * (1 / (4 * Real.pi * s)) * Real.exp (s * eSpin) =
      ((landauGuidingCentres e B Lx Ly).ncard : ℝ) / (Lx * Ly) * landauLevelSum (e * B) s *
        ((∫ x : ℝ, Real.exp (-s * x ^ 2)) ^ 2 / (2 * Real.pi) ^ 2) * Real.exp (s * eSpin) := by
  rw [landau_plane_heat_trace hLx hLy N hN hFlux hField s hs, free_plane_heat_trace s hs]

/-- The `s²` coefficient of `16π² s² K(s)` for the constant background is
  `Σ_j (-b_j²/6 + e_j²/2)`, derived from the spectrum. -/
theorem constantBackground_a2 {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun s => (16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s - k
        - s * ∑ j, e j) / s ^ 2) (𝓝[>] 0) (𝓝 (∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2))) := by
  have hX : ∀ j, Tendsto (fun s : ℝ => Real.exp (s * e j)) (𝓝[>] 0) (𝓝 1) := by
    intro j
    have := ((continuous_id.mul continuous_const).rexp.tendsto (0 : ℝ)
      (f := fun s : ℝ => Real.exp (s * e j))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hTerm : ∀ j, Tendsto (fun s => (Real.exp (s * e j) - 1 - s * e j) / s ^ 2 +
      (planeFactor (b j) s - 1) / s ^ 2 * Real.exp (s * e j)) (𝓝[>] 0)
      (𝓝 (-b j ^ 2 / 6 + e j ^ 2 / 2)) := by
    intro j
    have h := (tendsto_exp_second_order (e j)).add ((planeFactor_tendsto (b j)).mul (hX j))
    rw [mul_one, add_comm (e j ^ 2 / 2)] at h
    exact h
  refine (tendsto_finsetSum Finset.univ fun j _ => hTerm j).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s from hs).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hK : 16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s =
      ∑ j, planeFactor (b j) s * Real.exp (s * e j) := by
    rw [constantBackgroundHeatTrace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [hK, show (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) by simp, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- The curvature of the constant abelian background in the `0–1` plane, `Ω₀₁ = -i b`. -/
noncomputable def planeCurvature {k : ℕ} (b : Fin k → ℝ) (μ ν : Fin 4) :
    Matrix (Fin k) (Fin k) ℂ :=
  if μ = 0 ∧ ν = 1 then diagonal (fun j => -Complex.I * b j)
  else if μ = 1 ∧ ν = 0 then diagonal (fun j => Complex.I * b j) else 0

/-- The Seeley–DeWitt formula `tr((1/12) Ω_μν Ω_μν + ½ E²)` evaluated on the constant
  background gives the same number as the spectral expansion. -/
theorem seeleyDeWittA2_plane {k : ℕ} (b e : Fin k → ℝ) :
    seeleyDeWittA2 (planeCurvature b) (diagonal fun j => (e j : ℂ)) =
      ((∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2) : ℝ) : ℂ) := by
  simp only [seeleyDeWittA2, Fin.sum_univ_four, planeCurvature]
  simp [diagonal_mul_diagonal, trace_diagonal, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((b j : ℂ) ^ 2 / 6) * Complex.I_sq

/-- **The heat-kernel coefficient for constant backgrounds is a theorem**: the `s⁰` coefficient of
  `16π² s² Tr e^{-sΔ}` (after removing the `s⁻²` and `s⁻¹` terms) equals
  `seeleyDeWittA2 Ω E = tr((1/12) Ω_{μν}Ω_{μν} + ½ E²)`. -/
theorem constantBackground_heatKernel_coefficient {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s - k
        - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (seeleyDeWittA2 (planeCurvature b) (diagonal fun j => (e j : ℂ)))) := by
  rw [seeleyDeWittA2_plane]
  exact (Complex.continuous_ofReal.tendsto _).comp (constantBackground_a2 b e)

/-! ## Statistical weights from finite-dimensional Gaussian integrals -/

/-- Bosonic weight: a real Gaussian integral gives `-log Z = ½ log det A - (n/2) log 2π`
  (from RT-13's `gaussian_integral_posDef`). -/
theorem boson_gaussian_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) :
    -Real.log (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) =
      1 / 2 * Real.log A.det - Fintype.card ι / 2 * Real.log (2 * Real.pi) := by
  rw [Coelestis.RateTheory.gaussian_integral_posDef A hA 1 one_pos]
  have hDet : 0 < A.det := hA.det_pos
  have hPow : (0 : ℝ) < (2 * Real.pi * 1) ^ Fintype.card ι := by positivity
  rw [Real.log_sqrt (div_nonneg hPow.le hDet.le), Real.log_div hPow.ne' hDet.ne', Real.log_pow,
    mul_one]
  ring

/-- Grassmann (Berezin) Gaussian: in the exterior algebra the product of the `n` linear forms
  `(Aθ)_i = Σ_j A_ij θ_j` is `det A` times `θ_1 ∧ ⋯ ∧ θ_n`; with the Berezin normalisation
  `∫ θ_1 ⋯ θ_n = 1` this is `∫ Π_i (Aθ)_i = det A`. -/
theorem grassmann_wedge_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.ιMulti ℂ n (fun i => A i) =
      A.det • ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.basisFun ℂ (Fin n) i) := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => ?_
  have h := congrArg (fun g => g (fun i => A i))
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin n))
      (φ.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ n)))
  simp only [LinearMap.compAlternatingMap_apply, smul_apply, smul_eq_mul,
    Pi.basisFun_det] at h
  have hDet : Matrix.detRowAlternating (fun i => A i) = A.det := rfl
  rw [map_sub, map_smul, h, smul_eq_mul, hDet]
  exact sub_eq_zero.mpr (mul_comm _ _)

/-- Dirac weight: `log |det D̸| = ½ log |det D̸²|`, so a Grassmann integral over a Dirac field
  (`det D̸`) contributes `-½ log det D̸²` to `Γ = -log Z`. -/
theorem dirac_determinant_weight {n : ℕ} (Dm : Matrix (Fin n) (Fin n) ℂ) :
    Real.log ‖Dm.det‖ = 1 / 2 * Real.log ‖(Dm * Dm).det‖ := by
  rw [det_mul, norm_mul, ← sq, Real.log_pow]
  push_cast
  ring

end Coelestis.ParticlePhysics
