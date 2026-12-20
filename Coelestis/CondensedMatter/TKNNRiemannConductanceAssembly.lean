import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# CD-12 · Conductance from a certified curvature Riemann sum

The lattice Chern number is already identified by the link flux.  This
assembly makes the physical conductance conclusion explicit when a sampled
Berry-curvature Riemann sum is within π of both the lattice flux and an
integer multiple of 2π.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

variable {a n K : Type*} [Fintype a] [DecidableEq a]
  [Fintype n] [DecidableEq n] [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem gridHallConductance_eq_of_riemann_sum_close
    (e h : ℝ) (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (m : ℤ)
    (hFluxApprox : |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi)
    (hNearInteger : |(∑ k, Ω k * ΔA) - 2 * Real.pi * m| < Real.pi) :
    gridHallConductance e h u x y = e ^ 2 / h * m := by
  have hc := latticeChernNumber_eq_of_riemann_sum_close u x y hLinkX hLinkY Ω ΔA m
    hFluxApprox hNearInteger
  rw [gridHallConductance]
  rw [← latticeChernNumber_re_eq_flux_sum u x y]
  obtain ⟨c, hcint⟩ := latticeChernNumber_integral u x y hLinkX hLinkY
  rw [hcint, Complex.intCast_re, hc]
  norm_num

end Coelestis.CondensedMatter
