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
  let f := fun m : ℝ => Real.sqrt (2 / m) * (1 / (2 * m ^ 2)) ^ k
  let g := fun m : ℝ => Real.sqrt (2 / m) * (1 / (2 * m ^ 2)) ^ (k + 1)
  have h := S.spectralAvg_cauchy_schwarz (fun m _ => f m) (fun m _ => g m)
  have hfg : S.spectralAvg (fun m _ => f m * g m) = gravEvenMoment S (k + (k + 1)) := by
    apply S.spectralAvg_congr
    intro m hm J _
    calc
      f m * g m = (Real.sqrt (2 / m)) ^ 2 *
          ((1 / (2 * m ^ 2)) ^ k * (1 / (2 * m ^ 2)) ^ (k + 1)) := by
        dsimp [f, g]
        ring
      _ = _ := by rw [Real.sq_sqrt (by positivity), ← pow_add]
  have hff : S.spectralAvg (fun m _ => f m ^ 2) = gravEvenMoment S (k + k) := by
    apply S.spectralAvg_congr
    intro m hm J _
    unfold f
    rw [mul_pow, Real.sq_sqrt (by positivity), pow_add]
    ring
  have hgg : S.spectralAvg (fun m _ => g m ^ 2) = gravEvenMoment S ((k + 1) + (k + 1)) := by
    apply S.spectralAvg_congr
    intro m hm J _
    unfold g
    rw [mul_pow, Real.sq_sqrt (by positivity), pow_add]
    ring
  rw [hfg, hff, hgg] at h
  exact h

/-- The generalized moments agree with the imported coefficients at orders zero and one. -/
theorem grav_even_moment_initial {D : ℕ} (S : Spectrum D) :
    gravEvenMoment S 0 = S.g0 ∧ gravEvenMoment S 1 = S.g2 := by
  constructor <;> apply S.spectralAvg_congr
  · intro m hm J hJ
    simp [Spectrum.k_g0]
  · intro m hm J hJ
    simp only [Spectrum.k_g2, pow_one]
    have h : m ≠ 0 := by linarith
    field_simp

end Coelestis.QuantumFieldTheory
