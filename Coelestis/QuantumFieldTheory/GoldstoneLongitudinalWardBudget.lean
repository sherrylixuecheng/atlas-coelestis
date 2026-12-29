import Coelestis.QuantumFieldTheory.GoldstoneMomentumSectorLimit

/-!
# QF-11 · Goldstone excess-energy budget from a longitudinal current

In a momentum sector with radius `r = ‖p‖`, let `q` be the temporal
current overlap and `j` its spatial overlap projected along the momentum.
Continuity gives the modewise Ward relation
`(r + ε) q = r j + R`, with excess energy `ε ≥ 0` and a residual `R`.
The excess charge moment is bounded by the difference between squared
longitudinal and temporal current strengths and the Ward residual.
If the positive part of that difference and the squared residual norm
vanish, the moment estimate supplies a joint subsequential null atom.

The strength condition controls longitudinal current normalizations.
The continuity identity alone allows a purely massive contribution.
Deriving the normalization control and residual estimates in an actual
local relativistic current construction remains open.
Physical context: Goldstone, Salam and Weinberg, Phys. Rev. 127,
965–970 (1962), §III, DOI 10.1103/PhysRev.127.965.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "Momentum" => EuclideanSpace ℝ (Fin 3)

/-- Continuity controls the first excess moment by the longitudinal strength
difference and the current conservation residual. -/
theorem goldstone_excess_moment_le_longitudinal_ward_budget {ι : Type*} [Fintype ι]
    (r : ℝ) (hr : 0 ≤ r) (ε : ι → ℝ≥0) (q j R : ι → ℂ)
    (hWard : ∀ i, (((ε i : ℝ) + r : ℝ) : ℂ) * q i = (r : ℂ) * j i + R i) :
    (∑ i, (ε i : ℝ) * ‖q i‖ ^ 2) ≤
      r / 2 * ((∑ i, ‖j i‖ ^ 2) - ∑ i, ‖q i‖ ^ 2) +
      ∑ i, ‖R i‖ * ‖q i‖ := by
  classical
  calc
    _ ≤ ∑ i, (r / 2 * (‖j i‖ ^ 2 - ‖q i‖ ^ 2) + ‖R i‖ * ‖q i‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hEnergy : 0 ≤ (ε i : ℝ) + r := add_nonneg (ε i).property hr
      have hNorm : ((ε i : ℝ) + r) * ‖q i‖ ≤ r * ‖j i‖ + ‖R i‖ := by
        calc
          _ = ‖(((ε i : ℝ) + r : ℝ) : ℂ) * q i‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hEnergy]
          _ = ‖(r : ℂ) * j i + R i‖ := congrArg norm (hWard i)
          _ ≤ ‖(r : ℂ) * j i‖ + ‖R i‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      have hMul := mul_le_mul_of_nonneg_right hNorm (norm_nonneg (q i))
      have hSquare := mul_nonneg hr (sq_nonneg (‖j i‖ - ‖q i‖))
      nlinarith only [hMul, hSquare]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

set_option maxHeartbeats 500000 in
/-- Under the momentum-sector Ward identity, vanishing squared Ward residual
and vanishing excess longitudinal strength imply a nonzero null atom. -/
theorem goldstone_nonzero_null_atom_of_longitudinal_ward_budget
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p : ℕ → Momentum) (pLimit : Momentum) (hp : Tendsto p atTop (𝓝 pLimit)) (hNonzero : pLimit ≠ 0)
    (ε : ∀ n, ι n → ℝ≥0) (q j R a : ∀ n, ι n → ℂ) {b K M C : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hExcess : ∀ n i, 0 < ε n i)
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (ε n i : ℝ) * ‖a n i‖ ^ 2) ≤ C)
    (hWard : ∀ n i,
      (((ε n i : ℝ) + ‖p n‖ : ℝ) : ℂ) * q n i = (‖p n‖ : ℂ) * j n i + R n i)
    (hStrength : Tendsto (fun n => max 0 ((∑ i, ‖j n i‖ ^ 2) - ∑ i, ‖q n i‖ ^ 2))
      atTop (𝓝 0))
    (hResidual : Tendsto (fun n => ∑ i, ‖R n i‖ ^ 2) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : FiniteMeasure (ℝ × Momentum)), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction (ℝ × Momentum) ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 *
          f ((ε (φ n) i : ℝ) + ‖p (φ n)‖, p (φ n)))
        atTop (𝓝 (∫ z, f z ∂(ν : Measure (ℝ × Momentum))))) ∧
      (ν : Measure (ℝ × Momentum)).real
          {z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} =
        (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} ∧
      b ^ 2 / K ≤ (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} := by
  have hNorm : Tendsto (fun n => ‖p n‖) atTop (𝓝 ‖pLimit‖) :=
    (continuous_norm.tendsto pLimit).comp hp
  have hRadius : Tendsto (fun n => ‖p n‖ / 2) atTop (𝓝 (‖pLimit‖ / 2)) := by
    simpa only [div_eq_mul_inv] using hNorm.mul_const ((2 : ℝ)⁻¹)
  have hUpper : Tendsto
      (fun n => ‖p n‖ / 2 * max 0 ((∑ i, ‖j n i‖ ^ 2) - ∑ i, ‖q n i‖ ^ 2) +
        Real.sqrt (∑ i, ‖R n i‖ ^ 2) * Real.sqrt K) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero, zero_mul, add_zero] using
      (hRadius.mul hStrength).add (hResidual.sqrt.mul_const (Real.sqrt K))
  have hMoment : Tendsto (fun n => ∑ i, (ε n i : ℝ) * ‖q n i‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n =>
      Finset.sum_nonneg fun i _ => mul_nonneg (ε n i).property (sq_nonneg _)) ?_ hUpper
    filter_upwards [hCharge] with n hn
    have hCS :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖R n i‖) (fun i => ‖q n i‖)
    have hResidualBound :
        (∑ i, ‖R n i‖ * ‖q n i‖) ≤ Real.sqrt (∑ i, ‖R n i‖ ^ 2) * Real.sqrt K :=
      hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _))
    exact (goldstone_excess_moment_le_longitudinal_ward_budget ‖p n‖ (norm_nonneg _)
      (ε n) (q n) (j n) (R n) (hWard n)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hResidualBound)
  exact goldstone_nonzero_null_atom_in_momentum_sector p pLimit hp hNonzero ε q a
    hb hK hExcess hPair hCharge hField hFieldMoment hMoment

end Coelestis.QuantumFieldTheory
