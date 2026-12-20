import Coelestis.CondensedMatter.HaldaneDiracBerryFormula
import Coelestis.CondensedMatter.HaldaneInteriorDiracFlux
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-14 · Valley-disk partition to a finite-grid Chern number

This is the finite partition step in the human two-valley proof.  The Brillouin-zone
sample is split into two Dirac disks and a complementary region.  The complementary
Berry-flux remainder and the quadrature/link errors are explicit hypotheses.  Once
their sum is below the integer-separation threshold, the TKNN integer is forced to
the signed Haldane value.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

/-- A two-valley partition identifies the sampled Berry sum with the two disk
fluxes plus a complementary-region remainder. -/
theorem haldane_partition_grid_chern
    (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) (hin : m ^ 2 < 27 * c ^ 2)
    (hc : c ≠ 0) (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (R : ℝ) (remainder : ℝ)
    (hR : 0 ≤ R)
    (hPartition :
      (∑ k, Ω k * ΔA) =
        2 * Real.pi * ((∫ r in (0 : ℝ)..R, diracConeRadialBerry
            (m + 3 * Real.sqrt 3 * c) r) -
          (∫ r in (0 : ℝ)..R, diracConeRadialBerry
            (m - 3 * Real.sqrt 3 * c) r)) + remainder)
    (hRemainder : |remainder| < Real.pi / 4)
    (hDiskTail :
      |(∫ r in (0 : ℝ)..R, diracConeRadialBerry
            (m + 3 * Real.sqrt 3 * c) r) -
          (m + 3 * Real.sqrt 3 * c) /
            (2 * |m + 3 * Real.sqrt 3 * c|)| < Real.pi / 16)
    (hDiskTail' :
      |(∫ r in (0 : ℝ)..R, diracConeRadialBerry
            (m - 3 * Real.sqrt 3 * c) r) -
          (m - 3 * Real.sqrt 3 * c) /
            (2 * |m - 3 * Real.sqrt 3 * c|)| < Real.pi / 16)
    (hFluxApprox :
      |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi / 4) :
    latticeChernNumber u x y = (if 0 < c then (1 : ℤ) else -1) := by
  have hnon₁ : m + 3 * Real.sqrt 3 * c ≠ 0 := by
    intro h
    apply hgap
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hm : m = -3 * Real.sqrt 3 * c := by linarith
    nlinarith [hs, hm]
  have hnon₂ : m - 3 * Real.sqrt 3 * c ≠ 0 := by
    intro h
    apply hgap
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hm : m = 3 * Real.sqrt 3 * c := by linarith
    nlinarith [hs, hm]
  have hval := haldane_interior_dirac_flux_sign m c hgap hin hc
  let q : ℤ := if 0 < c then 1 else -1
  have hq : (q : ℝ) = if 0 < c then (1 : ℝ) else -1 := by simp [q]
  have hnear : |(∑ k, Ω k * ΔA) - 2 * Real.pi * q| < Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have ht : |((∫ r in (0 : ℝ)..R, diracConeRadialBerry
        (m + 3 * Real.sqrt 3 * c) r) -
      (∫ r in (0 : ℝ)..R, diracConeRadialBerry
        (m - 3 * Real.sqrt 3 * c) r)) -
      ((m + 3 * Real.sqrt 3 * c) / (2 * |m + 3 * Real.sqrt 3 * c|) -
       (m - 3 * Real.sqrt 3 * c) / (2 * |m - 3 * Real.sqrt 3 * c|))| < Real.pi / 8 := by
      rw [abs_lt] at hDiskTail hDiskTail' ⊢
      constructor <;> linarith
    rw [hPartition]
    rw [abs_lt] at hRemainder hFluxApprox ⊢
    have hval' : 2 * Real.pi *
        ((m + 3 * Real.sqrt 3 * c) / (2 * |m + 3 * Real.sqrt 3 * c|) -
         (m - 3 * Real.sqrt 3 * c) / (2 * |m - 3 * Real.sqrt 3 * c|)) =
        2 * Real.pi * (if 0 < c then (1 : ℝ) else -1) := by
      nlinarith [hval]
    rw [hq]
    constructor <;> nlinarith [ht, hval']
  have hchern := latticeChernNumber_eq_of_riemann_sum_close
    u x y hLinkX hLinkY Ω ΔA q (by linarith [hFluxApprox, Real.pi_pos]) hnear
  simpa [q] using hchern

end Coelestis.CondensedMatter

namespace Coelestis.CondensedMatter

/-! A numerically honest parent-level interface.  The total error budget is
kept as one explicit hypothesis, so disk tails and complementary-region errors
must be quantitatively discharged before invoking integer separation. -/
theorem haldane_partition_grid_chern_of_total_error
    {K a n : Type*} [AddCommGroup K] [Fintype K]
    [Fintype a] [Fintype n] [DecidableEq n]
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (q : ℤ)
    (hTotal : |(∑ k, Ω k * ΔA) - 2 * Real.pi * q| < Real.pi)
    (hFluxApprox : |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi) :
    latticeChernNumber u x y = q := by
  apply latticeChernNumber_eq_of_riemann_sum_close u x y hLinkX hLinkY Ω ΔA q
  · have hp : 0 < Real.pi := Real.pi_pos
    rw [abs_lt] at hTotal hFluxApprox ⊢
    constructor <;> linarith
  · exact hTotal

end Coelestis.CondensedMatter
