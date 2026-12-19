import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# CD-41 · Finite scalar BCS gap equation from stationarity

For finitely many pairing levels with energies ξ measured from the chemical
potential, use the scalar mean-field free energy Δ²/g − (2/β) Σ log(2 cosh(βE/2)),
where E = sqrt(ξ² + Δ²). With attractive coupling g > 0, inverse temperature
β > 0 and Δ ≠ 0, differentiate the finite sum and divide by Δ to obtain the
finite gap equation. The free energy is the model input. The microscopic
mean-field approximation and the limit to the Matsubara equation are separate.
-/

namespace Coelestis.CondensedMatter

/-- Quasiparticle energy for a scalar gap. -/
noncomputable def bcsLevelEnergy (ξ Δ : ℝ) : ℝ :=
  Real.sqrt (ξ ^ 2 + Δ ^ 2)

/-- Finite mean-field free energy, up to a gap-independent additive constant. -/
noncomputable def bcsFiniteFreeEnergy {ι : Type*} [Fintype ι]
    (ξ : ι → ℝ) (g β Δ : ℝ) : ℝ :=
  Δ ^ 2 / g - (2 / β) * ∑ i, Real.log (2 * Real.cosh (β * bcsLevelEnergy (ξ i) Δ / 2))

/-- A nonzero scalar gap is stationary exactly when it solves the finite BCS equation. -/
theorem bcs_finite_gap_iff_stationary {ι : Type*} [Fintype ι] (ξ : ι → ℝ)
    {g β Δ : ℝ} (_hg : 0 < g) (hβ : 0 < β) (hΔ : Δ ≠ 0) :
    HasDerivAt (bcsFiniteFreeEnergy ξ g β) 0 Δ ↔
      2 / g = ∑ i, Real.sinh (β * bcsLevelEnergy (ξ i) Δ / 2) /
        (Real.cosh (β * bcsLevelEnergy (ξ i) Δ / 2) * bcsLevelEnergy (ξ i) Δ) := by
  let W := fun i t => β * bcsLevelEnergy (ξ i) t / 2
  let S := fun i => Real.sinh (W i Δ) / (Real.cosh (W i Δ) * bcsLevelEnergy (ξ i) Δ)
  have hE (i : ι) : 0 < bcsLevelEnergy (ξ i) Δ :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ξ i), sq_pos_of_ne_zero hΔ])
  have hLog (i : ι) :
      HasDerivAt (fun t => Real.log (2 * Real.cosh (W i t))) (β / 2 * Δ * S i) Δ := by
    have hInner := ((hasDerivAt_id Δ).pow 2).const_add (ξ i ^ 2)
    have hRoot := hInner.sqrt (show ξ i ^ 2 + Δ ^ 2 ≠ 0 by
      exact ne_of_gt (by nlinarith [sq_nonneg (ξ i), sq_pos_of_ne_zero hΔ]))
    have hW := (hRoot.const_mul β).div_const 2
    have hCosh : HasDerivAt (fun t => 2 * Real.cosh (W i t))
        (2 * (Real.sinh (W i Δ) *
          (β * ((2 * Δ) / (2 * bcsLevelEnergy (ξ i) Δ)) / 2))) Δ := by
      convert hW.cosh.const_mul 2 using 1
      · rfl
      · norm_num [W, bcsLevelEnergy]
    have hPos : 0 < 2 * Real.cosh (W i Δ) := mul_pos (by norm_num) (Real.cosh_pos _)
    convert hCosh.log hPos.ne' using 1
    dsimp [S]
    field_simp [(Real.cosh_pos (W i Δ)).ne', (hE i).ne']
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hLog i)
  have hDiff : HasDerivAt (bcsFiniteFreeEnergy ξ g β)
      (Δ * (2 / g - ∑ i, S i)) Δ := by
    convert (((hasDerivAt_id Δ).pow 2).div_const g).sub (hSum.const_mul (2 / β)) using 1
    · rfl
    · rw [← Finset.mul_sum]
      norm_num [id_eq]
      field_simp [hβ.ne']
  change HasDerivAt (bcsFiniteFreeEnergy ξ g β) 0 Δ ↔ 2 / g = ∑ i, S i
  constructor
  · intro h
    have hz := hDiff.unique h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hΔ)
  · intro h
    rwa [h, sub_self, mul_zero] at hDiff

end Coelestis.CondensedMatter
