import QM.Finite.Topology.LatticeChern
import Mathlib.Tactic

/-!
# CD-54 · Finite-grid TKNN: lattice Hall conductance is (e²/h) times an integer Chern number

Local extension of the imported-partial entry CD-12 (TKNN formula). This is the
**finite-grid (Fukui–Hatsugai–Suzuki) version** of the theorem, not the continuum one.

Setting. The discretized Brillouin zone is any finite additive commutative group `K`
with two steps `x`, `y` (for instance `ZMod N₁ × ZMod N₂` with its coordinate steps).
At each grid point `k` an occupied-band frame `u k : Matrix a n ℂ` is given (columns
spanning the `n` filled bands). The vendored lean_dft module
`QM.Finite.Topology.LatticeChern` defines the link determinants `overlapLink`, the
plaquette products `chernPlaquette` and the Fukui–Hatsugai–Suzuki number
`latticeChernNumber`, and proves its integrality (nonzero links), gauge invariance and
dependence only on the occupied projectors.

Here the lattice Berry flux through a plaquette is the principal argument of its
plaquette product, and the grid Hall conductance is `e²/h` times the total lattice
Berry flux over `2π` — the discretized Brillouin-zone integral `(1/2π)∫ F` of the
TKNN formula. The elementary charge `e` and Planck constant `h` are free real
parameters.

## Main results
* `latticeChernNumber_re_eq_flux_sum`: the real part of the FHS number is the total
  lattice Berry flux over `2π` (no hypotheses).
* `latticeChernNumber_eq_flux_sum`: with nonzero links the FHS number is real and equals
  that flux sum (the log-modulus contributions cancel).
* `latticeBerryFlux_sum_integral`: the total lattice Berry flux is `2π` times an integer.
* `gridHallConductance_quantized`: the grid Hall conductance is `e²/h · C` with the
  integer `C` equal to the lattice Chern number (TKNN quantization on the grid).
* `gridHallConductance_gauge`, `gridHallConductance_eq_of_projector_eq`: the grid Hall
  conductance does not depend on the choice of occupied frames.
* `latticeChernNumber_eq_of_riemann_sum_close`: Chern-number identification — if a
  Riemann sum `∑ Ω(k) ΔA` of a Berry curvature is within `π` of the total lattice flux
  and within `π` of `2π m`, then the lattice Chern number is `m`.

## Not covered
The continuum limit (convergence of plaquette fluxes to the Berry curvature of a smooth
Bloch bundle, and of the grid number to the first Chern number of the bundle); the
identification of the grid Hall conductance with a Kubo formula for a lattice
Hamiltonian; the link to the upstream pointwise identities CD-12.1–CD-12.2, which concern
a continuum massive-Dirac model whose momentum space is not compact; disorder,
interactions and the thermodynamic limit. The sign convention relative to CD-12.2's
`-e²·Ω` Hall density is not reconciled here.
-/

set_option autoImplicit false

open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

/-- Lattice Berry flux through the plaquette at `k`: the principal argument of the
Fukui–Hatsugai–Suzuki plaquette product, a value in `(-π, π]`. -/
noncomputable def latticeBerryFlux (u : K → Matrix a n ℂ) (x y k : K) : ℝ :=
  Complex.arg (chernPlaquette u x y k)

/-- Grid Hall conductance of the filled bands: `e²/h` times the total lattice Berry flux
over `2π`, the discretized Brillouin-zone integral of the TKNN formula. -/
noncomputable def gridHallConductance (e h : ℝ) (u : K → Matrix a n ℂ) (x y : K) : ℝ :=
  e ^ 2 / h * ((∑ k, latticeBerryFlux u x y k) / (2 * Real.pi))

/-- The real part of the FHS number is the total lattice Berry flux over `2π`. -/
theorem latticeChernNumber_re_eq_flux_sum (u : K → Matrix a n ℂ) (x y : K) :
    (latticeChernNumber u x y).re = (∑ k, latticeBerryFlux u x y k) / (2 * Real.pi) := by
  sorry

/-- With nonzero links the FHS number is real and equals the total lattice Berry flux
over `2π`. -/
theorem latticeChernNumber_eq_flux_sum (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0) :
    latticeChernNumber u x y =
      (((∑ k, latticeBerryFlux u x y k) / (2 * Real.pi) : ℝ) : ℂ) := by
  sorry

/-- The total lattice Berry flux over the grid is `2π` times an integer. -/
theorem latticeBerryFlux_sum_integral (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0) :
    ∃ m : ℤ, (∑ k, latticeBerryFlux u x y k) / (2 * Real.pi) = m := by
  sorry

/-- Finite-grid TKNN quantization: the grid Hall conductance is `e²/h` times an integer,
and that integer is the lattice Chern number. -/
theorem gridHallConductance_quantized (e h : ℝ) (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0) :
    ∃ m : ℤ, gridHallConductance e h u x y = e ^ 2 / h * m ∧
      latticeChernNumber u x y = m := by
  sorry

/-- The grid Hall conductance is invariant under sitewise unitary changes of frame. -/
theorem gridHallConductance_gauge (e h : ℝ) (u : K → Matrix a n ℂ)
    (g : K → unitaryGroup n ℂ) (x y : K) :
    gridHallConductance e h (fun k => u k * (g k).val) x y =
      gridHallConductance e h u x y := by
  sorry

/-- Orthonormal frames of the same occupied projectors give the same grid Hall
conductance. -/
theorem gridHallConductance_eq_of_projector_eq (e h : ℝ) (u v : K → Matrix a n ℂ)
    (hOrthoU : ∀ k, (u k)ᴴ * u k = 1) (hOrthoV : ∀ k, (v k)ᴴ * v k = 1)
    (hSameProj : ∀ k, u k * (u k)ᴴ = v k * (v k)ᴴ) (x y : K) :
    gridHallConductance e h u x y = gridHallConductance e h v x y := by
  sorry

/-- Chern-number identification from a Berry-curvature Riemann sum: if
`R = ∑ Ω(k) ΔA` is within `π` of the total lattice flux and within `π` of `2π m`, the
lattice Chern number is `m`. -/
theorem latticeChernNumber_eq_of_riemann_sum_close (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (m : ℤ)
    (hFluxApprox : |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi)
    (hNearInteger : |(∑ k, Ω k * ΔA) - 2 * Real.pi * m| < Real.pi) :
    latticeChernNumber u x y = m := by
  sorry

end Coelestis.CondensedMatter
