import Coelestis.ParticlePhysics.AxialAnomalySmearedWard
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# PP-74 · Positive-time exhaustion of the chiral heat density

For an enumerated family of Euclidean modes, assume a polynomial upper bound on the
index in terms of the squared frequency, as supplied by a polynomial counting bound
for a spectrum listed in increasing order of squared frequency. Assume separately
a local polynomial bound for the chirality densities on each compact set.

At each positive heat time, the exponential compensates both polynomial factors.
The pointwise heat sum defines a continuous density and the finite-mode distributions
converge to its regular distribution on every compactly supported smooth test.
This supplies the chiral-density exhaustion used in PP-73.2 for such families.
The spectral estimates for a concrete operator and the limit at zero heat time
are separate analytic requirements.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped BigOperators Distributions Matrix Topology

namespace Coelestis.ParticlePhysics
noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)
local notation "AllPoints" => (⊤ : TopologicalSpace.Opens Point₄)
local notation "AxialTest" => 𝓓(AllPoints, ℝ)

private theorem heat_polynomial_bound {t E : ℝ} (ht : 0 < t) (hE : 0 ≤ E) (q : ℕ) :
    (1 + E) ^ q * Real.exp (-t * E) ≤ ((Nat.factorial q : ℝ) / t ^ q) * Real.exp t := by
  have hFactorial : 0 < (Nat.factorial q : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hPower : (1 + E) ^ q ≤
      (Nat.factorial q : ℝ) / t ^ q * Real.exp (t * (1 + E)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos ht q)).2
    have h := (div_le_iff₀ hFactorial).1
      (Real.pow_div_factorial_le_exp (t * (1 + E)) (show 0 ≤ t * (1 + E) by positivity) q)
    rw [mul_pow] at h
    simpa only [mul_comm] using h
  calc
    (1 + E) ^ q * Real.exp (-t * E) ≤
        ((Nat.factorial q : ℝ) / t ^ q * Real.exp (t * (1 + E))) * Real.exp (-t * E) :=
      mul_le_mul_of_nonneg_right hPower (Real.exp_pos _).le
    _ = ((Nat.factorial q : ℝ) / t ^ q) * Real.exp t := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- A polynomial spectral index bound and local polynomial mode bounds suffice for
positive-time exhaustion of the chiral density against every test function. -/
theorem abj_chiral_heat_density_tendsto {s : Type*} [Fintype s]
    (Γ : Matrix s s ℂ) (ψ : ℕ → Point₄ → s → ℂ) (frequency : ℕ → ℝ)
    (t : ℝ) (ht : 0 < t) (B : ℝ) (hB : 0 < B) (d p : ℕ)
    (hSpectrum : ∀ k : ℕ, (k : ℝ) + 1 ≤ B * (1 + frequency k ^ 2) ^ d)
    (hContinuous : ∀ k j, Continuous (fun x => ψ k x j))
    (hChirality : ∀ K : Set Point₄, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, x ∈ K →
        ‖abjModeChirality Γ (ψ k) x‖ ≤ C * (1 + frequency k ^ 2) ^ p) :
    ∀ φ : AxialTest, Tendsto (fun modes : Finset ℕ =>
      abjWardChiralDensity modes Γ ψ (abjWardHeatWeight frequency t) φ)
        atTop (𝓝 (abjRegularDistribution (fun x => ∑' k,
          abjWardHeatWeight frequency t k * abjModeChirality Γ (ψ k) x) φ)) := by
  let F (k : ℕ) (x : Point₄) :=
    abjWardHeatWeight frequency t k * abjModeChirality Γ (ψ k) x
  let q := p + d * 2
  have hF (k : ℕ) : Continuous (F k) := by
    have hMode : Continuous (abjModeChirality Γ (ψ k)) := by
      unfold abjModeChirality
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact continuous_finsetSum _ fun i _ =>
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp (hContinuous k i)).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (hContinuous k j))
    exact continuous_const.mul hMode
  have hBound (K : Set Point₄) (hK : IsCompact K) :
      ∃ u : ℕ → ℝ, Summable u ∧
        ∀ k x, x ∈ K → ‖F k x‖ ≤ u k := by
    obtain ⟨C, hC, hLocal⟩ := hChirality K hK
    let M : ℝ := C * B ^ 2 * (((Nat.factorial q : ℝ) / t ^ q) * Real.exp t)
    have hSeries : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
    refine ⟨fun k => M * (1 / ((k : ℝ) + 1) ^ 2),
      hSeries.mul_left M, ?_⟩
    intro k x hx
    let E := frequency k ^ 2
    have hE : 0 ≤ E := sq_nonneg _
    change ‖F k x‖ ≤ M * (1 / ((k : ℝ) + 1) ^ 2)
    rw [mul_one_div]
    apply (le_div_iff₀ (show 0 < ((k : ℝ) + 1) ^ 2 by positivity)).2
    have hIndex : ((k : ℝ) + 1) ^ 2 ≤ (B * (1 + E) ^ d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hSpectrum k) _
    have hLocal' : ‖abjModeChirality Γ (ψ k) x‖ ≤ C * (1 + E) ^ p := hLocal k x hx
    calc
      ‖F k x‖ * ((k : ℝ) + 1) ^ 2 =
          Real.exp (-t * E) *
            (‖abjModeChirality Γ (ψ k) x‖ * ((k : ℝ) + 1) ^ 2) := by
        change ‖(Real.exp (-t * E) : ℂ) * abjModeChirality Γ (ψ k) x‖ *
          ((k : ℝ) + 1) ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc]
      _ ≤ Real.exp (-t * E) * ((C * (1 + E) ^ p) * (B * (1 + E) ^ d) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hLocal' hIndex (by positivity) (by positivity)) (Real.exp_pos _).le
      _ = C * B ^ 2 * ((1 + E) ^ q * Real.exp (-t * E)) := by
        rw [show q = p + d * 2 from rfl, pow_add, pow_mul, mul_pow (B : ℝ)]
        ring
      _ ≤ M := mul_le_mul_of_nonneg_left (heat_polynomial_bound ht hE q) (by positivity)
  have hSumContinuous : Continuous (fun x => ∑' k, F k x) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨u, hSum, hLe⟩ := hBound (Metric.closedBall x 1) (isCompact_closedBall x 1)
    exact (continuousOn_tsum (fun k => (hF k).continuousOn) hSum hLe).continuousAt
      (Metric.closedBall_mem_nhds x zero_lt_one)
  intro φ
  obtain ⟨u, hSum, hLe⟩ := hBound (tsupport (⇑φ)) φ.hasCompactSupport
  let g (k : ℕ) (x : Point₄) : ℂ := φ x • F k x
  have hIntegrable (k : ℕ) : Integrable (g k) volume :=
    (φ.continuous.smul (hF k)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hφ : Integrable (fun x => ‖φ x‖) volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm
  have hSmearedBound (k : ℕ) (x : Point₄) : ‖g k x‖ ≤ u k * ‖φ x‖ := by
    by_cases hx : x ∈ tsupport (⇑φ)
    · change ‖φ x • F k x‖ ≤ _
      rw [norm_smul, mul_comm (u k)]
      exact mul_le_mul_of_nonneg_left (hLe k x hx) (norm_nonneg _)
    · simp [g, image_eq_zero_of_notMem_tsupport hx]
  have hIntegrated : Summable (fun k => ∫ x, ‖g k x‖) := by
    refine (hSum.mul_right (∫ x, ‖φ x‖)).of_nonneg_of_le
      (fun k => integral_nonneg fun x => norm_nonneg (g k x)) (fun k => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hIntegrable k).norm (hφ.const_mul (u k)) (hSmearedBound k)
  have hPointwise (x : Point₄) : Summable (fun k => ‖F k x‖) := by
    obtain ⟨u', hSum', hLe'⟩ := hBound {x} isCompact_singleton
    exact hSum'.of_nonneg_of_le (fun k => norm_nonneg _) fun k =>
      hLe' k x (Set.mem_singleton x)
  have hLim : Tendsto (fun modes : Finset ℕ => ∑ k ∈ modes, ∫ x, g k x)
      atTop (𝓝 (∫ x, φ x • (∑' k, F k x))) := by
    have heq (x : Point₄) : (∑' k, g k x) = φ x • (∑' k, F k x) :=
      ((hPointwise x).of_norm).tsum_const_smul (φ x)
    simpa only [HasSum, SummationFilter.unconditional_filter, heq] using
      (hasSum_integral_of_summable_integral_norm hIntegrable hIntegrated)
  have hFinite (modes : Finset ℕ) :
      abjWardChiralDensity modes Γ ψ (abjWardHeatWeight frequency t) φ =
        ∑ k ∈ modes, ∫ x, g k x := by
    have hContinuousSum : Continuous (fun x => ∑ k ∈ modes, F k x) :=
      continuous_finsetSum _ fun k _ => hF k
    change abjRegularDistribution (fun x => ∑ k ∈ modes, F k x) φ = _
    rw [abjRegularDistribution, Distribution.ofFun_apply
      (hContinuousSum.locallyIntegrable.locallyIntegrableOn Set.univ)]
    simp only [Finset.smul_sum, ← integral_finsetSum _ (fun k _ => hIntegrable k), g]
  rw [abjRegularDistribution, Distribution.ofFun_apply
    (hSumContinuous.locallyIntegrable.locallyIntegrableOn Set.univ)]
  simpa only [hFinite] using hLim

end
end Coelestis.ParticlePhysics
