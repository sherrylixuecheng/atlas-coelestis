import Coelestis.QuantumFieldTheory.DirichletPlateCasimir
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Paired plate polarizations in the separated perfect-conductor model (QF-26 supplement)

The separated longitudinal profiles have Dirichlet and Neumann conditions
for the two polarizations respectively. At any positive normal wave number,
the two allowed amplitudes are independent exactly when the accumulated phase
is an integer multiple of π. At zero wave number only the constant Neumann
profile survives. The scalar relative determinant therefore contributes twice
in this separated model once a separation-independent zero sector is subtracted.
Deriving the scalar separation and relative subtraction from Maxwell dynamics
remains open.
-/

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Longitudinal cosine/sine profile for a positive normal wave number. -/
noncomputable def plateLongitudinalProfile (k c s x : ℝ) : ℝ :=
  c * Real.cos (k * x) + s * Real.sin (k * x)

/-- Dirichlet and Neumann amplitudes at positive wave number with the two end conditions. -/
theorem plate_polarization_boundary_modes (a k dCos dSin nCos nSin : ℝ) (hk : 0 < k) :
    (plateLongitudinalProfile k dCos dSin 0 = 0 ∧
      plateLongitudinalProfile k dCos dSin a = 0 ∧
      deriv (plateLongitudinalProfile k nCos nSin) 0 = 0 ∧
      deriv (plateLongitudinalProfile k nCos nSin) a = 0) ↔
    dCos = 0 ∧ nSin = 0 ∧ ((dSin = 0 ∧ nCos = 0) ∨
      ∃ n : ℤ, (n : ℝ) * Real.pi = k * a) := by
  have hDeriv (c s x : ℝ) : deriv (plateLongitudinalProfile k c s) x =
      c * (-(Real.sin (k * x)) * k) + s * (Real.cos (k * x) * k) := by
    have hcos := ((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul c
    have hsin := ((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul s
    have h := hcos.add hsin
    change HasDerivAt (plateLongitudinalProfile k c s)
      (c * (-Real.sin (k * x) * (k * 1)) + s * (Real.cos (k * x) * (k * 1))) x at h
    simpa only [mul_one] using h.deriv
  simp only [hDeriv, plateLongitudinalProfile, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_one, one_mul, neg_zero, zero_mul, add_zero, zero_add, mul_eq_zero, hk.ne', or_false]
  constructor
  · rintro ⟨hd, hda, hn, hna⟩
    have hdSin : dSin = 0 ∨ Real.sin (k * a) = 0 := by
      simpa [hd, mul_eq_zero] using hda
    have hnCos : nCos = 0 ∨ Real.sin (k * a) = 0 := by
      simpa [hn, mul_eq_zero, hk.ne'] using hna
    rcases hdSin with hds | hphase
    · rcases hnCos with hnc | hphase
      · exact ⟨hd, hn, Or.inl ⟨hds, hnc⟩⟩
      · exact ⟨hd, hn, Or.inr (Real.sin_eq_zero_iff.mp hphase)⟩
    · exact ⟨hd, hn, Or.inr (Real.sin_eq_zero_iff.mp hphase)⟩
  · rintro ⟨rfl, rfl, h⟩
    rcases h with ⟨rfl, rfl⟩ | hphase
    · simp
    · simp [Real.sin_eq_zero_iff.mpr hphase]

/-- For zero normal wave number the affine Dirichlet profile vanishes, while
the affine Neumann profile is constant. -/
theorem plate_polarization_zero_modes (a d₀ d₁ n₁ : ℝ) (ha : 0 < a) :
    (d₀ = 0 ∧ d₀ + d₁ * a = 0 ∧ n₁ = 0) ↔ d₀ = 0 ∧ d₁ = 0 ∧ n₁ = 0 := by
  constructor
  · rintro ⟨rfl, hd, hn⟩
    exact ⟨rfl, (mul_eq_zero.mp (by simpa using hd)).resolve_right ha.ne', hn⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Two matched scalar interaction channels and an (a)-independent
zero-sector subtraction give the ideal two-polarization coefficient. -/
theorem plate_two_polarization_energy (a offset : ℝ) (ha : 0 < a) :
    (dirichletPlateEnergy a + dirichletPlateEnergy a + offset) - offset =
      -Real.pi ^ 2 / (720 * a ^ 3) := by
  rw [dirichlet_plate_energy a ha]
  field_simp [ha.ne']
  <;> ring
end Coelestis.QuantumFieldTheory
