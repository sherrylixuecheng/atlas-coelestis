import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# NE-36 · Birkhoff averages on a periodic orbit

For any map and any real observable, the averages along a periodic orbit converge to the
average over one period. The proof writes each Birkhoff sum as a whole number of periods
and a remainder of bounded length. This includes the pointwise convergence claim for
finite permutations. The measure-theoretic limit for general measure-preserving maps is
outside this formulation.
-/

namespace Coelestis.Nonequilibrium

open Filter Finset Function
open scoped Topology

set_option autoImplicit false

theorem periodic_birkhoff_average {α : Type*} (f : α → α) (g : α → ℝ)
    (x : α) (p : ℕ) (hp : 0 < p) (hPeriod : f^[p] x = x) :
    Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop
      (𝓝 (birkhoffAverage ℝ f g p x)) := by
  let A := birkhoffAverage ℝ f g p x
  let R := fun (r : ℕ) => birkhoffSum f g r x - (r : ℝ) * A
  have hIter (q : ℕ) : f^[p * q] x = x := by
    rw [iterate_mul]
    exact ((show IsFixedPt (f^[p]) x from hPeriod).iterate q).eq
  have hBlocks (q : ℕ) : birkhoffSum f g (p * q) x = q * birkhoffSum f g p x := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, birkhoffSum_add_right_apply, hIter, ih, Nat.cast_succ]
      ring
  have hPeriodSum : birkhoffSum f g p x = (p : ℝ) * A := by
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [A, birkhoffAverage, hp']
  have hSum (n : ℕ) :
      birkhoffSum f g n x = (n : ℝ) * A + R (n % p) := by
    have hNat := Nat.div_add_mod n p
    calc
      birkhoffSum f g n x =
          birkhoffSum f g (p * (n / p) + n % p) x := by rw [hNat]
      _ = (n : ℝ) * A + R (n % p) := by
        rw [birkhoffSum_add_right_apply, hBlocks, hIter, hPeriodSum]
        have hReal := congrArg (fun k : ℕ => (k : ℝ)) hNat
        push_cast at hReal
        dsimp [R]
        rw [← hReal]
        ring
  have hErr : Tendsto (fun n : ℕ => R (n % p) / (n : ℝ)) atTop (𝓝 0) := by
    let C := ∑ r ∈ range p, |R r|
    apply squeeze_zero_norm (a := fun n : ℕ => C / (n : ℝ)) _
      (tendsto_const_div_atTop_nhds_zero_nat C)
    intro n
    have hAbs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_div, hAbs]
    exact div_le_div_of_nonneg_right
      (single_le_sum (fun r _ => abs_nonneg (R r)) (mem_range.mpr (Nat.mod_lt _ hp)))
      (Nat.cast_nonneg n)
  have hLimit : Tendsto (fun n : ℕ => A + R (n % p) / (n : ℝ)) atTop (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add hErr
  apply hLimit.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [birkhoffAverage, smul_eq_mul, hSum, div_eq_mul_inv]
  field_simp

end Coelestis.Nonequilibrium
