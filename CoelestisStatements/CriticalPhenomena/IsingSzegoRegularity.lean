import CoelestisStatements.CriticalPhenomena.IsingDiagonalSymbol
import CoelestisStatements.CriticalPhenomena.YangMagnetization

/-!
# CP-06 · Strong Szegő regularity of the ordered Ising log symbol

The two opposite logarithmic Fourier coefficients at each nonzero
frequency have equal magnitude. Their weighted squared magnitudes sum
to minus one half of log(1−k²), proving the finite weighted Fourier
energy needed by strong Szegő asymptotics for this symbol. The theorem
does not derive the Toeplitz representation of the spin correlation or
the strong Szegő determinant limit.
-/

set_option autoImplicit false
namespace CoelestisStatements.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Exact weighted Fourier energy over the two nonzero frequency directions. -/
theorem ising_log_symbol_szego_energy {k : ℝ} (hk : |k| < 1) :
    HasSum (fun j : ℕ =>
      (((j + 1 : ℕ) : ℝ)) *
        (‖AddCircle.fourierCoeff (isingDiagonalLogSymbol k) (j + 1 : ℕ)‖ ^ 2 +
          ‖AddCircle.fourierCoeff (isingDiagonalLogSymbol k) (-((j + 1 : ℕ) : ℤ))‖ ^ 2))
      (-(Real.log (1 - k ^ 2) / 2)) := by
  have h := (ising_diagonal_szego_hasSum hk).mul_left (-2 : ℝ)
  convert h using 1
  · funext j
    let n : ℕ := j + 1
    obtain ⟨hp, hm⟩ := (ising_diagonal_log_symbol_fourier hk).2 n (by dsimp [n]; positivity)
    change ((n : ℝ)) *
      (‖AddCircle.fourierCoeff (isingDiagonalLogSymbol k) (n : ℤ)‖ ^ 2 +
        ‖AddCircle.fourierCoeff (isingDiagonalLogSymbol k) (-(n : ℤ))‖ ^ 2) =
      -2 * isingDiagonalSzegoTerm k j
    rw [hp, hm, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hd : ‖(2 : ℂ) * n‖ = 2 * (n : ℝ) := by
      rw [norm_mul]
      simp
    rw [hd]
    unfold isingDiagonalSzegoTerm
    change (n : ℝ) * ((|k| ^ n / (2 * (n : ℝ))) ^ 2 +
      (|k| ^ n / (2 * (n : ℝ))) ^ 2) = -2 * (-(k ^ (2 * n)) / (4 * (n : ℕ)))
    rw [div_pow, ← pow_mul |k| n 2, Nat.mul_comm n 2, pow_mul |k| 2 n, sq_abs, pow_mul k 2 n]
    have hn : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
    field_simp [hn]
    <;> ring
  · ring

end CoelestisStatements.CriticalPhenomena
