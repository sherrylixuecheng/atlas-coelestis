import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareInfrared

/-!
# CP-11 · Two-dimensional infrared divergence with volume taken first

At fixed positive field b, compare each triangular shell with an increment
of log(b + 2(qn)²). This works for arbitrarily fine meshes, including q² ≪ b.
With a fixed ultraviolet cutoff and a volume-uniform infrared budget the
thermodynamic magnetization must vanish as the field goes to zero.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

theorem mw_square_shell (n : ℕ) (hn : 1 ≤ n) (q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    Real.log (b + 2 * (q * (n + 1 : ℕ))^2) - Real.log (b + 2 * (q * n)^2) ≤
      6 * q^2 * ∑ j ∈ Finset.range n,
        (b + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)))⁻¹ := by
  sorry

theorem mw_square_telescoping (N : ℕ) (q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    Real.log (b + 2 * (q * (N + 1 : ℕ))^2) - Real.log (b + 2 * q^2) ≤
      6 * q^2 * merminWagnerSquareModes N q b := by
  sorry

theorem mw_square_fixed_field (N : ℕ) (q b : ℝ) (hq : 0 < q) (hb : 0 < b)
    (hfine : q^2 ≤ b) (hcut : 1 ≤ q * N) :
    -Real.log (3*b) ≤ 6 * q^2 * merminWagnerSquareModes N q b := by
  sorry

/-- Pass to a fixed-field thermodynamic limit without tying field to mesh. -/
theorem mw_square_volume_limit (q m : ℕ → ℝ) (b K M : ℝ) (hb : 0 < b)
    (hm : Tendsto m atTop (𝓝 M))
    (h : ∀ᶠ N in atTop, 0 < q N ∧ (q N)^2 ≤ b ∧ 1 ≤ q N * N ∧
      (m N)^2 * ((q N)^2 * merminWagnerSquareModes N (q N) b) ≤ K) :
    M^2 * (-Real.log (3*b)) ≤ 6*K := by
  sorry

theorem mw_square_zero_field (M : ℝ → ℝ) (K : ℝ)
    (h : ∀ᶠ b in 𝓝[>] (0:ℝ), M b ^ 2 * (-Real.log (3*b)) ≤ 6*K) :
    Tendsto M (𝓝[>] (0:ℝ)) (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
