import Coelestis.AdvancedQuantum.MagneticFluxRing
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Int.Interval

/-!
# Spectrum of the magnetic ring in integer Fourier coordinates (QA-11 supplement)

On square-summable coefficients, take the maximal domain on which multiplication
by the dimensionless ring energies remains square summable. At a mode energy a
single Fourier coefficient gives a nonzero eigenvector. Away from the mode
energies the denominators have a positive uniform lower bound: they grow outside
a finite interval of indices, and the remaining nonzero distances have a positive
minimum. Coordinate division gives the bounded inverse. The position-space
Fourier-domain equivalence and planar scattering remain separate.
-/

open scoped ENNReal

namespace Coelestis.AdvancedQuantum

set_option autoImplicit false


/-- Ring Hamiltonian energy indexed by the integer Fourier mode. -/
noncomputable def abRingEnergy (flux : ℝ) (n : ℤ) : ℂ :=
  (((n : ℝ) - flux) ^ 2 : ℝ)

/-- A complex parameter off the mode energies is uniformly separated from all of them. -/
theorem abRingEnergy_uniform_gap (flux : ℝ) (z : ℂ) (hz : ∀ n, z ≠ abRingEnergy flux n) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ n, gap ≤ ‖abRingEnergy flux n - z‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|flux| + ‖z‖ + 2)
  let indices := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hpos (n : ℤ) : 0 < ‖abRingEnergy flux n - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hz n)))
  have finiteGap (s : Finset ℤ) :
      ∃ gap : ℝ, 0 < gap ∧ gap ≤ 1 ∧ ∀ n ∈ s, gap ≤ ‖abRingEnergy flux n - z‖ := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨gap, hgap, hgapOne, hgapS⟩ := ih
      refine ⟨min (‖abRingEnergy flux i - z‖) gap, lt_min (hpos i) hgap,
        (min_le_right _ _).trans hgapOne, fun n hn => ?_⟩
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hgapS n hn)
  obtain ⟨gap, hgap, hgapOne, hgapIndices⟩ := finiteGap indices
  refine ⟨gap, hgap, fun n => ?_⟩
  by_cases hmem : n ∈ indices
  · exact hgapIndices n hmem
  have hout : (N : ℝ) < |(n : ℝ)| := by
    by_contra! hle
    rcases abs_le.mp hle with ⟨hlo, hhi⟩
    apply hmem
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hTriangle := abs_add_le ((n : ℝ) - flux) flux
  rw [sub_add_cancel] at hTriangle
  have hd : ‖z‖ + 2 < |(n : ℝ) - flux| := by linarith
  have hSquare : ‖z‖ + 1 < (((n : ℝ) - flux) ^ 2) := by
    have hL : 1 < |(n : ℝ) - flux| := by linarith [norm_nonneg z]
    have hP := mul_nonneg (sub_nonneg.mpr hL.le) (abs_nonneg ((n : ℝ) - flux))
    rw [sub_mul, one_mul, ← sq, sq_abs] at hP
    linarith
  have hNorm : ‖abRingEnergy flux n‖ = ((n : ℝ) - flux) ^ 2 := by
    rw [abRingEnergy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hReverse := norm_add_le (abRingEnergy flux n - z) z
  rw [sub_add_cancel, hNorm] at hReverse
  linarith

/-- On the maximal square-summable domain, a parameter is outside the
mode spectrum exactly when the inhomogeneous equation has a unique
solution for every square-summable source, with a uniform norm bound. -/
theorem abRingEnergy_resolvent_iff (flux : ℝ) (z : ℂ) :
    z ∉ Set.range (abRingEnergy flux) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : lp (fun _ : ℤ => ℂ) 2,
        ∃! u : lp (fun _ : ℤ => ℂ) 2,
          Memℓp (fun n => abRingEnergy flux n * u n) 2 ∧
          (∀ n, (abRingEnergy flux n - z) * u n = f n) ∧ ‖u‖ ≤ C * ‖f‖ := by
  constructor
  · intro hz
    obtain ⟨gap, hgap, hsep⟩ := abRingEnergy_uniform_gap flux z
      (fun n h => hz ⟨n, h.symm⟩)
    have hne (n : ℤ) : abRingEnergy flux n - z ≠ 0 :=
      norm_pos_iff.mp (hgap.trans_le (hsep n))
    refine ⟨gap⁻¹, inv_pos.mpr hgap, fun f => ?_⟩
    let coord := fun n : ℤ => f n / (abRingEnergy flux n - z)
    have hcoord (n : ℤ) : ‖coord n‖ ≤ ‖(gap⁻¹ • f) n‖ := by
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_pos.mpr hgap).le]
      dsimp [coord]
      rw [norm_div, div_eq_mul_inv, mul_comm (gap⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hgap (hsep n)) (norm_nonneg _)
    let u : lp (fun _ : ℤ => ℂ) 2 := ⟨coord, (lp.memℓp (gap⁻¹ • f)).mono' hcoord⟩
    have hEq (n : ℤ) : (abRingEnergy flux n - z) * u n = f n := by
      change _ * (f n / (abRingEnergy flux n - z)) = _
      field_simp [hne n] <;> ring
    have hDom : Memℓp (fun n => abRingEnergy flux n * u n) 2 := by
      have hMerge : (fun n => abRingEnergy flux n * u n) =
          fun n => (f + z • u) n := by
        funext n
        rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hEq n]
        ring
      rw [hMerge]
      exact lp.memℓp _
    refine ⟨u, ⟨hDom, hEq, ?_⟩, fun v hv => ?_⟩
    · calc
        ‖u‖ ≤ ‖gap⁻¹ • f‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) hcoord
        _ = gap⁻¹ * ‖f‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hgap).le]
    · ext n
      exact mul_left_cancel₀ (hne n) ((hv.2.1 n).trans (hEq n).symm)
  · intro hres hz
    obtain ⟨n, hn⟩ := hz
    obtain ⟨C, _, hC⟩ := hres
    obtain ⟨u, hu, _⟩ := hC (lp.single 2 n (1 : ℂ))
    simpa [hn] using hu.2.1 n
end Coelestis.AdvancedQuantum
