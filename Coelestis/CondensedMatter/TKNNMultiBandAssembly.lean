import Coelestis.CondensedMatter.TKNNSingleBandEdgePhases
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CD-12 · TKNN quantization for finitely many individually isolated occupied bands

The pointwise Hamiltonian derivatives are self-adjoint. Each occupied eigenvalue
is distinct from every other eigenvalue at every momentum. On the positively
oriented Brillouin-zone square [0, 2π]², each occupied band is supplied with a C²
frame that agrees with the pointwise eigenbasis and its two momentum derivatives.
Its opposite-edge scalar phases have C¹ real lifts. As in the single-band result,
the functions and their matching hypotheses are stated on the ambient spaces.

Continuity gives integrability of the band curvatures on the square. Linearity
then identifies the total Chern integral with the sum of the single-band integers
from CD-99. The interband Kubo identity gives the conductance in units of e²/h
with h = 2πℏ. Degenerate occupied bands, construction of the supplied gauges, and
derivation of Kubo response from dynamics are outside this version.
-/

set_option autoImplicit false

open MeasureTheory Set BerryGeometry

namespace Coelestis.CondensedMatter

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The occupied Chern integral is an integer and the interband Kubo Hall
conductance is that integer times e²/h when each occupied band is individually
isolated and has a matching smooth square gauge with opposite-edge phases. -/
theorem tknn_kuboHallConductance_integer_of_band_frames (e hbar : ℝ)
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι)
    (hSelf : ∀ k ρ, IsSelfAdjoint ((data k).hamiltonianDerivative ρ))
    (hIsolated : ∀ k, ∀ n ∈ occ, ∀ m, m ≠ n → (data k).energy m ≠ (data k).energy n)
    (φ : ι → ℝ × ℝ → H) (α β : ι → ℝ → ℝ)
    (hSmooth : ∀ n ∈ occ, ContDiff ℝ 2 (φ n))
    (hFrame : ∀ n ∈ occ, ∀ k, (data k).eigenbasis n = φ n k)
    (hDx : ∀ n ∈ occ, ∀ k, (data k).eigenvectorDerivative 0 n = fderiv ℝ (φ n) k (1, 0))
    (hDy : ∀ n ∈ occ, ∀ k, (data k).eigenvectorDerivative 1 n = fderiv ℝ (φ n) k (0, 1))
    (hα : ∀ n ∈ occ, ContDiff ℝ 1 (α n)) (hβ : ∀ n ∈ occ, ContDiff ℝ 1 (β n))
    (hRight : ∀ n ∈ occ, ∀ y : ℝ,
      φ n (2 * Real.pi, y) = Complex.exp ((α n y : ℂ) * Complex.I) • φ n (0, y))
    (hTop : ∀ n ∈ occ, ∀ x : ℝ,
      φ n (x, 2 * Real.pi) = Complex.exp ((β n x : ℂ) * Complex.I) • φ n (x, 0)) :
    ∃ C : ℤ, occupiedChernIntegral data occ = C ∧
      kuboHallConductance e hbar data occ = e ^ 2 / (2 * Real.pi * hbar) * C := by
  let Ω (n : ι) (k : ℝ × ℝ) : ℝ := (data k).berryCurvature 0 1 n
  have hContinuous (n : ι) (hn : n ∈ occ) : Continuous (Ω n) := by
    have hEq : Ω n = tknnFrameCurvature (φ n) := by
      funext k
      simp only [Ω, PointwiseEigenbasisData.berryCurvature, tknnFrameCurvature,
        hDx n hn, hDy n hn]
    rw [hEq]
    have hPartial (v : ℝ × ℝ) : Continuous (fun k => fderiv ℝ (φ n) k v) :=
      (ContinuousLinearMap.apply ℝ H v).continuous.comp
        ((hSmooth n hn).fderiv_right (m := 1) (by norm_num)).continuous
    exact continuous_const.mul (Complex.imCLM.continuous.comp
      ((hPartial (1, 0)).inner (𝕜 := ℂ) (hPartial (0, 1))))
  let τ : ℝ := 2 * Real.pi
  have hτ : 0 ≤ τ := mul_nonneg (by norm_num) Real.pi_pos.le
  have hInner (x : ℝ) (n : ι) (hn : n ∈ occ) :
      IntervalIntegrable (fun y => Ω n (x, y)) volume 0 τ :=
    ((hContinuous n hn).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hOuter (n : ι) (hn : n ∈ occ) :
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..τ, Ω n (x, y)) volume 0 τ := by
    have hProd : Integrable (Ω n)
        ((volume.restrict (Ioc 0 τ)).prod (volume.restrict (Ioc 0 τ))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hContinuous n hn).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
    simp only [intervalIntegral.integral_of_le hτ]
    exact hProd.integral_prod_left
  have hAdd : occupiedChernIntegral data occ = ∑ n ∈ occ, occupiedChernIntegral data {n} := by
    have hInnerSum (x : ℝ) :
        (∫ y in (0 : ℝ)..τ, ∑ n ∈ occ, Ω n (x, y)) =
          ∑ n ∈ occ, ∫ y in (0 : ℝ)..τ, Ω n (x, y) :=
      intervalIntegral.integral_finsetSum (hInner x)
    unfold occupiedChernIntegral
    change (1 / τ) * (∫ x in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..τ, ∑ n ∈ occ, Ω n (x, y)) = _
    simp only [Finset.sum_singleton]
    rw [show (fun x => ∫ y in (0 : ℝ)..τ, ∑ n ∈ occ, Ω n (x, y)) =
        (fun x => ∑ n ∈ occ, ∫ y in (0 : ℝ)..τ, Ω n (x, y)) from funext hInnerSum,
      intervalIntegral.integral_finsetSum hOuter, Finset.mul_sum]
  have hBand (n : ι) : ∃ c : ℤ, n ∈ occ → occupiedChernIntegral data {n} = c := by
    by_cases hn : n ∈ occ
    · obtain ⟨c, hChern, _⟩ := tknn_kuboHallConductance_integer_of_frame e hbar data n hSelf
        (fun k => hIsolated k n hn) (φ n) (α n) (β n) (hSmooth n hn) (hFrame n hn)
        (hDx n hn) (hDy n hn) (hα n hn) (hβ n hn) (hRight n hn) (hTop n hn)
      exact ⟨c, fun _ => hChern⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose c hc using hBand
  have hChern : occupiedChernIntegral data occ = ((∑ n ∈ occ, c n : ℤ) : ℝ) := by
    rw [hAdd, Int.cast_sum]
    exact Finset.sum_congr rfl hc
  refine ⟨∑ n ∈ occ, c n, hChern, ?_⟩
  rw [kuboHallConductance_eq_chernIntegral e hbar data occ hSelf hIsolated, hChern]

end Coelestis.CondensedMatter
