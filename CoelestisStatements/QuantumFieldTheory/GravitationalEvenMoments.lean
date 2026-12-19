import GravBootstrap.Bounds

/-!
# QF-61 · Even-moment log-convexity of a finite gravitational spectral sum

For each mass squared m² ≥ 1, write the even moment kernel as w xⁿ with
w=2/m² and x=1/(2(m²)²). This recovers the imported g₀ and g₂ kernels for
orders zero and one. Weighted Cauchy–Schwarz applied to sqrt(w)xⁿ and
sqrt(w)xⁿ⁺¹ gives log-convexity at every odd index, beyond the individual
low-order Hankel inequalities. The spectrum remains finite and positive.
-/

namespace Coelestis.QuantumFieldTheory

open GravBootstrap

/-- Even moment of the same positive mass spectral sum used for g₀ and g₂. -/
noncomputable def gravEvenMoment {D : ℕ} (S : Spectrum D) (k : ℕ) : ℝ :=
  S.spectralAvg (fun m _ => (2 / m) * (1 / (2 * m ^ 2)) ^ k)

/-- All odd-index even spectral moments obey an adjacent Hankel minor inequality. -/
theorem grav_even_moment_odd_logconvex {D : ℕ} (S : Spectrum D) (k : ℕ) :
    gravEvenMoment S (k + (k + 1)) ^ 2 ≤
      gravEvenMoment S (k + k) * gravEvenMoment S ((k + 1) + (k + 1)) := by
  sorry

/-- The generalized moments agree with the imported coefficients at orders zero and one. -/
theorem grav_even_moment_initial {D : ℕ} (S : Spectrum D) :
    gravEvenMoment S 0 = S.g0 ∧ gravEvenMoment S 1 = S.g2 := by
  sorry

end Coelestis.QuantumFieldTheory
