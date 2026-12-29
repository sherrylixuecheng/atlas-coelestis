import Mathlib

/-!
# Massless muon decay: angular Jacobian in the Dalitz interior (PP-17)

In the muon rest frame the electron and electron antineutrino energies are
E = mx/2 and B = my/2. After spatial momentum conservation the remaining
neutrino energy is the magnitude of their vector sum, with relative cosine c.
The invariant one-particle factors d³p/((2π)³ 2E) and the four-momentum
constraint (2π)⁴δ⁴ give the angular weight 8π² E B / (8 (2π)⁵ R), using
the overall solid angle 4π and relative azimuth 2π. The energy Jacobian
from (x,y) to (E,B) is (m/2)². We solve the energy constraint and compute
the positive derivative of R and the resulting density at its unique root.

This is a pointwise Jacobian calculation with the stated angular normalization.
It does not construct a distributional phase-space measure, handle collinear
endpoints or derive the weak interaction. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

/-- Energy of the massless recoil for fixed outgoing energies and relative cosine. -/
noncomputable def muonRecoilEnergy (E B c : ℝ) : ℝ :=
  Real.sqrt (E^2 + B^2 + 2 * E * B * c)

/-- The angular density before eliminating the energy constraint, in reduced
energy coordinates. The angular factors are for an unpolarized decay. -/
noncomputable def muonAngularWeight (m E B c : ℝ) : ℝ :=
  (m / 2)^2 * (4 * Real.pi) * (2 * Real.pi) * E * B /
    (8 * (2 * Real.pi)^5 * muonRecoilEnergy E B c)

/-- In the open Dalitz triangle there is a unique physical angular root.
At that root the angular weight divided by the energy derivative is flat. -/
theorem muon_dalitz_angular_jacobian (m x y : ℝ) (hm : 0 < m)
    (hx : 0 < x) (hxUpper : x < 1) (hy : 0 < y) (hyUpper : y < 1)
    (hSum : 1 < x + y) :
    let E := m * x / 2
    let B := m * y / 2
    ∃ c : ℝ, -1 < c ∧ c < 1 ∧ E + B + muonRecoilEnergy E B c = m ∧
      (∀ d : ℝ, E + B + muonRecoilEnergy E B d = m → d = c) ∧
      0 < deriv (muonRecoilEnergy E B) c ∧
      muonAngularWeight m E B c / deriv (muonRecoilEnergy E B) c =
        m^2 / (128 * Real.pi^3) := by
  intro E B
  have hE : 0 < E := by exact div_pos (mul_pos hm hx) (by norm_num)
  have hB : 0 < B := by exact div_pos (mul_pos hm hy) (by norm_num)
  let R := m - E - B
  have hLowE : E - B < R := by
    dsimp [R, E, B]
    nlinarith [mul_pos hm (sub_pos.mpr hxUpper)]
  have hLowB : B - E < R := by
    dsimp [R, E, B]
    nlinarith [mul_pos hm (sub_pos.mpr hyUpper)]
  have hHigh : R < E + B := by
    dsimp [R, E, B]
    nlinarith [mul_pos hm (sub_pos.mpr hSum)]
  have hR : 0 < R := by linarith
  have hDen : 0 < 2 * E * B := by positivity
  let c := (R^2 - E^2 - B^2) / (2 * E * B)
  have hRad : E^2 + B^2 + 2 * E * B * c = R^2 := by
    dsimp [c]
    field_simp
    ring
  have hEnergy : muonRecoilEnergy E B c = R := by
    rw [muonRecoilEnergy, hRad, Real.sqrt_sq hR.le]
  have hDeriv : HasDerivAt (muonRecoilEnergy E B) (E * B / R) c := by
    have h := ((hasDerivAt_id c).const_mul (2 * E * B)).const_add (E^2 + B^2)
    have hPos : E^2 + B^2 + 2 * E * B * c ≠ 0 := by rw [hRad]; positivity
    apply (h.sqrt hPos).congr_deriv
    simp only [id, mul_one, hRad, Real.sqrt_sq hR.le]
    ring_nf
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hDen).2
    nlinarith [mul_pos (sub_pos.mpr hLowE) (sub_pos.mpr hLowB)]
  · apply (div_lt_iff₀ hDen).2
    nlinarith [mul_pos (sub_pos.mpr hHigh) (add_pos hR (add_pos hE hB))]
  · rw [hEnergy]
    dsimp [R]
    ring
  · intro d hd
    have hRoot : muonRecoilEnergy E B d = R := by dsimp [R]; linarith
    have hArg : 0 ≤ E^2 + B^2 + 2 * E * B * d := by
      by_contra! hNeg
      rw [muonRecoilEnergy, Real.sqrt_eq_zero_of_nonpos hNeg.le] at hRoot
      exact hR.ne hRoot
    have hSq := congrArg (fun t : ℝ => t^2) hRoot
    simp only [muonRecoilEnergy, Real.sq_sqrt hArg] at hSq
    apply (mul_left_cancel₀ hDen.ne')
    linarith
  · rw [hDeriv.deriv]
    positivity
  · rw [hDeriv.deriv, muonAngularWeight, hEnergy]
    field_simp [Real.pi_ne_zero]
    ring

end Coelestis.ParticlePhysics
