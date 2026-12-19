import Mathlib

/-!
# From real-axis overlap to a uniform projector strip bound (BS-10)

A continuous horizontally periodic diagonal entry whose real part is
strictly positive at every real quasimomentum has a positive minimum
on a fundamental interval. Compactness extends a smaller lower bound
to a closed complex strip, and periodicity extends it across the whole
real direction. This supplies the fixed-column normalization hypothesis
for a periodic analytic projector. Existence of a globally overlapping
column and construction of the projector from a band gap remain separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric

/-- A strictly positive real-axis overlap has a uniform positive bound on a smaller strip. -/
theorem wannier_overlap_uniform_strip (f : ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hContinuous : Continuous f) (hPer : Function.Periodic f (T : ℂ))
    (hPos : ∀ x : ℝ, 0 < (f x).re) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ z : ℂ, |z.im| ≤ a → δ ≤ (f z).re := by
  have hc : Continuous (fun x : ℝ => (f x).re) :=
    continuous_re.comp (hContinuous.comp continuous_ofReal)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) T).Nonempty from ⟨0, le_rfl, hT.le⟩) hc.continuousOn
  let δ : ℝ := (f (x₀ : ℂ)).re / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos (hPos x₀)
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) T
  let U : Set ℂ := {z | δ < (f z).re}
  have hK : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_re.comp hContinuous)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hm : (f (x₀ : ℂ)).re ≤ (f (x : ℂ)).re := hmin hx
    change δ < (f (x : ℂ)).re
    dsimp [δ]
    linarith [hPos x₀]
  obtain ⟨a, ha, hStrip⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨a, δ, ha, hδ, ?_⟩
  intro z hz
  let g (x : ℝ) : ℂ := f ((x : ℂ) + (z.im : ℂ) * I)
  have hgp : Function.Periodic g T := by
    intro x
    simp only [g, Complex.ofReal_add]
    rw [show (x : ℂ) + (T : ℂ) + (z.im : ℂ) * I =
      ((x : ℂ) + (z.im : ℂ) * I) + (T : ℂ) by ring]
    exact hPer _
  obtain ⟨x, hx, hg⟩ := hgp.exists_mem_Ico₀ hT z.re
  have hxK : (x : ℂ) ∈ K := ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩
  let w : ℂ := (x : ℂ) + (z.im : ℂ) * I
  have hw : w ∈ closedBall (x : ℂ) a := by
    rw [mem_closedBall, dist_eq_norm]
    change ‖(x : ℂ) + (z.im : ℂ) * I - (x : ℂ)‖ ≤ a
    rw [show (x : ℂ) + (z.im : ℂ) * I - (x : ℂ) = (z.im : ℂ) * I by ring]
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hz
  have hUw : w ∈ U := hStrip (closedBall_subset_cthickening hxK a hw)
  have hEq : f z = f w := by
    simpa only [g, w, Complex.re_add_im] using hg
  rw [hEq]
  exact (show δ < (f w).re from hUw).le

end Coelestis.SolidElectronic
