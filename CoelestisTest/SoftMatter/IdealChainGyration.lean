import Coelestis.SoftMatter.IdealChainGyration
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for PS-36 · Radius of gyration of the ideal chain

1. **The hypotheses can hold together** (the statements are not vacuous): a deterministic chain
   (`μ` a point mass on `Unit`) whose bonds are the orthonormal unit vectors of `ℓ²(ℕ)` has
   `⟨⟪r i, r j⟫⟩ = δ_ij`, so `b = 1`; all five statements apply to it.
2. **Known answers**:
   * a dumbbell (two beads at `0` and `1` on the line) has `R_g² = 1/4`, which is the theorem's
     value `b² N (N + 2)/(6 (N + 1))` at `N = 1`, `b = 1`;
   * three collinear beads `0, 1, 2`: `R_g² = (1 + 0 + 1)/3 = 2/3`, recomputed from the pair form
     `(1 + 4 + 1)/9` through `gyrationRadiusSq_eq_pairSum`;
   * `N = 2` gives `⟨R_g²⟩ = 4 b²/9`.
-/

namespace Coelestis.SoftMatter.Test

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! ### Orthonormal-bond chain in `ℓ²(ℕ)` -/

/-- Bond `i` is the `i`-th unit vector of `ℓ²(ℕ)`. -/
private noncomputable def gyrBond : ℕ → Unit → lp (fun _ : ℕ => ℝ) 2 :=
  fun i _ => lp.single 2 i (1 : ℝ)

private lemma gyrBond_corr (i j : ℕ) :
    ∫ ω, ⟪gyrBond i ω, gyrBond j ω⟫ ∂(Measure.dirac ()) = if i = j then (1 : ℝ) ^ 2 else 0 := by
  rw [integral_dirac]
  simp only [gyrBond, lp.inner_single_left, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma gyrBond_int (i j : ℕ) :
    Integrable (fun ω => ⟪gyrBond i ω, gyrBond j ω⟫) (Measure.dirac ()) :=
  Integrable.of_finite

/-- Test 1a: the exact formula applies to every finite orthonormal chain. -/
example (N : ℕ) :
    ∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => gyrBond i ω)) ∂(Measure.dirac ()) =
      1 ^ 2 * N * (N + 2) / (6 * (N + 1)) :=
  idealChain_meanGyrationSq gyrBond 1 (fun i _ j _ => gyrBond_int i j)
    (fun i _ j _ => gyrBond_corr i j)

/-- Test 1b: internal distances of the orthonormal chain. -/
example : ∫ ω, ‖chainBeadPosition (fun i => gyrBond i ω) 3 -
      chainBeadPosition (fun i => gyrBond i ω) 1‖ ^ 2 ∂(Measure.dirac ()) = 2 := by
  rw [idealChain_meanSq_internal (N := 3) (k := 1) (l := 3) gyrBond 1 (fun i _ j _ => gyrBond_int i j)
    (fun i _ j _ => gyrBond_corr i j) (by norm_num) le_rfl]
  norm_num

/-- Test 1c: the long-chain limits apply to the infinite orthonormal chain. -/
example : Tendsto (fun N : ℕ =>
    (∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => gyrBond i ω))
      ∂(Measure.dirac ())) / (N * 1 ^ 2)) atTop (𝓝 (1 / 6)) :=
  idealChain_gyration_limit gyrBond 1 one_ne_zero gyrBond_int gyrBond_corr

example : Tendsto (fun N : ℕ =>
    (∫ ω, ‖chainBeadPosition (fun i => gyrBond i ω) N‖ ^ 2 ∂(Measure.dirac ())) /
      ∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => gyrBond i ω))
        ∂(Measure.dirac ())) atTop (𝓝 6) :=
  idealChain_endToEnd_div_gyration gyrBond 1 one_ne_zero gyrBond_int gyrBond_corr

/-! ### Known answers -/

/-- Test 2a: the dumbbell `0, 1` has `R_g² = 1/4` directly from the definition. -/
example : gyrationRadiusSq 2 (fun k => (k : ℝ)) = 1 / 4 := by
  norm_num [gyrationRadiusSq, beadCentreOfMass, Finset.sum_range_succ, Real.norm_eq_abs,
    sq_abs, smul_eq_mul]

/-- Test 2b: ... and the exact formula at `N = 1`, `b = 1` gives the same `1/4`. -/
example : (1 : ℝ) ^ 2 * 1 * (1 + 2) / (6 * (1 + 1)) = 1 / 4 := by norm_num

/-- Test 2c: three collinear beads `0, 1, 2`: the pair form gives `(1 + 4 + 1)/9 = 2/3`. -/
example : gyrationRadiusSq 3 (fun k => (k : ℝ)) = 2 / 3 := by
  rw [gyrationRadiusSq_eq_pairSum (n := 3) (by norm_num)]
  norm_num [Finset.sum_range_succ, Real.norm_eq_abs, sq_abs]

/-- Test 2d: two bonds give `⟨R_g²⟩ = 4 b²/9` (here `b = 1`). -/
example : (1 : ℝ) ^ 2 * 2 * (2 + 2) / (6 * (2 + 1)) = 4 / 9 := by norm_num

end Coelestis.SoftMatter.Test
