import Coelestis.AMOPhysics.FanoBandBoundary

/-!
# AM-28 · Existence of the driven channel solution and its absorption limit

For a continuous real coupling on a finite band the upper-half-plane
self-energy has nonpositive imaginary part. The Schur denominator is
therefore nonzero. Construct the discrete and continuum amplitudes for
every positive regulator and apply the subtracted boundary formula.
The drive is proportional to the continuum coupling and the spectral
density has a bounded secant slope at the interior observation energy.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

-- Shift the discrete amplitude by the proportional drive. The continuum
-- then depends on this single shifted amplitude at every regulator.
private noncomputable def fanoBandSolution (a b E d t : ℝ) (c : ℝ → ℝ) (z : ℂ) :
    ℂ × (ℝ → ℂ) :=
  let S := ∫ u in a..b, ((c u ^ 2 : ℝ) : ℂ) / (z - (u : ℂ))
  let B := ((d : ℂ) + t * (z - E)) / (z - E - S)
  (B - t, fun u => B * ((c u : ℂ) / (z - (u : ℂ))))

private theorem fanoBandSolution_spec (a b E d t : ℝ) (c : ℝ → ℝ)
    (hab : a ≤ b) (hcont : Continuous c) (z : ℂ) (hz : 0 < z.im) :
    let solution := fanoBandSolution a b E d t c z
    Continuous solution.2 ∧
      (z - E) * solution.1 - (∫ u in a..b, (c u : ℂ) * solution.2 u) = d ∧
      ∀ u : ℝ, (z - (u : ℂ)) * solution.2 u = (c u : ℂ) * (solution.1 + t) := by
  let kernel (u : ℝ) : ℂ := ((c u ^ 2 : ℝ) : ℂ) / (z - (u : ℂ))
  let S := ∫ u in a..b, kernel u
  let B := ((d : ℂ) + t * (z - E)) / (z - E - S)
  let ψ (u : ℝ) := B * ((c u : ℂ) / (z - (u : ℂ)))
  change Continuous ψ ∧ (z - E) * (B - t) - (∫ u in a..b, (c u : ℂ) * ψ u) = d ∧
    ∀ u : ℝ, (z - (u : ℂ)) * ψ u = (c u : ℂ) * (B - t + t)
  have hDifference (u : ℝ) : (z - (u : ℂ)).im = z.im := by simp
  have hn (u : ℝ) : z - (u : ℂ) ≠ 0 := by
    intro hu
    have him := hDifference u
    rw [hu, Complex.zero_im] at him
    exact hz.ne' him.symm
  have hDen : Continuous (fun u : ℝ => z - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  have hKernel : Continuous kernel :=
    (Complex.continuous_ofReal.comp (hcont.pow 2)).div hDen hn
  have hKernelIm (u : ℝ) : (kernel u).im ≤ 0 := by
    change (↑(c u ^ 2) / (z - ↑u) : ℂ).im ≤ 0
    rw [Complex.div_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, hDifference, zero_mul, zero_div, zero_sub]
    exact neg_nonpos.mpr
      (div_nonneg (mul_nonneg (sq_nonneg _) hz.le) (Complex.normSq_nonneg _))
  have hS : S.im ≤ 0 := by
    change Complex.imCLM (∫ u in a..b, kernel u) ≤ 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hKernel.intervalIntegrable a b),
      intervalIntegral.integral_of_le hab]
    exact integral_nonpos hKernelIm
  have hDIm : 0 < (z - E - S).im := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      sub_pos.mpr (hS.trans_lt hz)
  have hD : z - E - S ≠ 0 := by
    intro hzero
    rw [hzero, Complex.zero_im] at hDIm
    exact lt_irrefl _ hDIm
  have hBS : (∫ u in a..b, (c u : ℂ) * ψ u) = B * S := by
    dsimp only [S]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [kernel, ψ]
    rw [Complex.ofReal_pow]
    ring
  refine ⟨continuous_const.mul ((Complex.continuous_ofReal.comp hcont).div hDen hn), ?_, ?_⟩
  · calc
      _ = B * (z - E - S) - t * (z - E) := by rw [hBS]; ring
      _ = d := by
        rw [show B * (z - E - S) = (d : ℂ) + t * (z - E) from div_mul_cancel₀ _ hD,
          add_sub_cancel_right]
  · intro u
    calc
      _ = B * (((c u : ℂ) / (z - (u : ℂ))) * (z - (u : ℂ))) := by dsimp only [ψ]; ring
      _ = _ := by rw [div_mul_cancel₀ _ (hn u), sub_add_cancel, mul_comm]

set_option maxHeartbeats 800000 in
theorem fano_driven_band_exists (a b E d t : ℝ) (c : ℝ → ℝ)
    (hab : a ≤ b) (hcont : Continuous c) (z : ℂ) (hz : 0 < z.im) :
    ∃ (A : ℂ) (ψ : ℝ → ℂ), Continuous ψ ∧
      (z - E) * A - (∫ u in a..b, (c u : ℂ) * ψ u) = d ∧
      ∀ u : ℝ, (z - (u : ℂ)) * ψ u = (c u : ℂ) * (A + t) := by
  let solution := fanoBandSolution a b E d t c z
  exact ⟨solution.1, solution.2, fanoBandSolution_spec a b E d t c hab hcont z hz⟩

theorem fano_driven_band_profile (a b E d t x L : ℝ) (c : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hcont : Continuous c) (hx : c x ≠ 0) (ht : t ≠ 0)
    (hL : 0 ≤ L) (hs : ∀ u ∈ Icc a b, |c u ^ 2 - c x ^ 2| ≤ L * |x - u|) :
    let Δ := fanoBandShift a b x (fun u => c u ^ 2)
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t)) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
        (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  let solution (r : ℝ) := fanoBandSolution a b E d t c ((x : ℂ) + (r : ℂ) * I)
  let A (r : ℝ) := (solution r).1
  let ψ (r u : ℝ) := (solution r).2 u
  have hsolution (r : ℝ) (hr : 0 < r) : Continuous (ψ r) ∧
      ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
      ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t) :=
    fanoBandSolution_spec a b E d t c (ha.trans hb).le hcont _ (by simpa using hr)
  refine ⟨A, ψ, hsolution, ?_⟩
  exact fano_band_optical_profile a b E d t x L c A ψ ha hb hcont hx ht hL hs
    (fun r hr => (hsolution r hr).2.1) (fun r hr => (hsolution r hr).2.2)

end Coelestis.AMOPhysics
