import QM.Finite.Topology.LatticeChern
import Mathlib.Tactic

/-!
# CD-53 · Finite-grid TKNN: lattice Hall conductance is (e²/h) times an integer Chern number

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

## Proof sketch
Write `S = ∑ log F_k`, so the FHS number is `S/(2πi)`; its real part is `Im S/(2π)`,
and `Im (log F_k) = arg F_k`. Integrality (vendored) makes the FHS number an integer
`m`, hence real, and its real part is the flux sum. The Hall conductance statements
rewrite the flux sum as that real part and use the vendored gauge and projector
invariance. For the identification, `∑ arg F_k = 2π c` and the two `π`-bounds give
`|2π (c - m)| < 2π`, so the integers agree.

Proof author: Claude Opus 5.5 medium.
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
  have hden : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [latticeChernNumber, hden, div_mul_eq_div_div, Complex.div_I, Complex.neg_re,
    Complex.mul_I_re, neg_neg, Complex.div_ofReal_im, Complex.im_sum]
  simp only [Complex.log_im, latticeBerryFlux]

/-- With nonzero links the FHS number is real and equals the total lattice Berry flux
over `2π`. -/
theorem latticeChernNumber_eq_flux_sum (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0) :
    latticeChernNumber u x y =
      (((∑ k, latticeBerryFlux u x y k) / (2 * Real.pi) : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ := latticeChernNumber_integral u x y hLinkX hLinkY
  have hre := latticeChernNumber_re_eq_flux_sum u x y
  rw [hm, Complex.intCast_re] at hre
  rw [hm, ← hre]
  norm_cast

/-- The total lattice Berry flux over the grid is `2π` times an integer. -/
theorem latticeBerryFlux_sum_integral (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0) :
    ∃ m : ℤ, (∑ k, latticeBerryFlux u x y k) / (2 * Real.pi) = m := by
  obtain ⟨m, hm⟩ := latticeChernNumber_integral u x y hLinkX hLinkY
  refine ⟨m, ?_⟩
  rw [← latticeChernNumber_re_eq_flux_sum u x y, hm, Complex.intCast_re]

/-- Finite-grid TKNN quantization: the grid Hall conductance is `e²/h` times an integer,
and that integer is the lattice Chern number. -/
theorem gridHallConductance_quantized (e h : ℝ) (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0) :
    ∃ m : ℤ, gridHallConductance e h u x y = e ^ 2 / h * m ∧
      latticeChernNumber u x y = m := by
  obtain ⟨m, hm⟩ := latticeChernNumber_integral u x y hLinkX hLinkY
  refine ⟨m, ?_, hm⟩
  unfold gridHallConductance
  rw [← latticeChernNumber_re_eq_flux_sum u x y, hm, Complex.intCast_re]

/-- The grid Hall conductance is invariant under sitewise unitary changes of frame. -/
theorem gridHallConductance_gauge (e h : ℝ) (u : K → Matrix a n ℂ)
    (g : K → unitaryGroup n ℂ) (x y : K) :
    gridHallConductance e h (fun k => u k * (g k).val) x y =
      gridHallConductance e h u x y := by
  unfold gridHallConductance
  rw [← latticeChernNumber_re_eq_flux_sum (fun k => u k * (g k).val) x y,
    ← latticeChernNumber_re_eq_flux_sum u x y, latticeChernNumber_gauge]

/-- Orthonormal frames of the same occupied projectors give the same grid Hall
conductance. -/
theorem gridHallConductance_eq_of_projector_eq (e h : ℝ) (u v : K → Matrix a n ℂ)
    (hOrthoU : ∀ k, (u k)ᴴ * u k = 1) (hOrthoV : ∀ k, (v k)ᴴ * v k = 1)
    (hSameProj : ∀ k, u k * (u k)ᴴ = v k * (v k)ᴴ) (x y : K) :
    gridHallConductance e h u x y = gridHallConductance e h v x y := by
  unfold gridHallConductance
  rw [← latticeChernNumber_re_eq_flux_sum u x y, ← latticeChernNumber_re_eq_flux_sum v x y,
    latticeChernNumber_eq_of_projector_eq u v hOrthoU hOrthoV hSameProj x y]

/-- Chern-number identification from a Berry-curvature Riemann sum: if
`R = ∑ Ω(k) ΔA` is within `π` of the total lattice flux and within `π` of `2π m`, the
lattice Chern number is `m`. -/
theorem latticeChernNumber_eq_of_riemann_sum_close (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0) (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (m : ℤ)
    (hFluxApprox : |(∑ k, Ω k * ΔA) - ∑ k, latticeBerryFlux u x y k| < Real.pi)
    (hNearInteger : |(∑ k, Ω k * ΔA) - 2 * Real.pi * m| < Real.pi) :
    latticeChernNumber u x y = m := by
  obtain ⟨c, hc⟩ := latticeChernNumber_integral u x y hLinkX hLinkY
  have hre := latticeChernNumber_re_eq_flux_sum u x y
  rw [hc, Complex.intCast_re] at hre
  have hpi : 0 < 2 * Real.pi := by positivity
  have hS : (∑ k, latticeBerryFlux u x y k) = 2 * Real.pi * c := by
    rw [hre, mul_div_cancel₀ _ hpi.ne']
  rw [abs_lt] at hFluxApprox hNearInteger
  obtain ⟨hA1, hA2⟩ := hFluxApprox
  obtain ⟨hN1, hN2⟩ := hNearInteger
  have hUpper : 2 * Real.pi * ((c : ℝ) - m) < 2 * Real.pi * 1 := by
    rw [hS] at hA1
    linarith
  have hLower : 2 * Real.pi * (-1) < 2 * Real.pi * ((c : ℝ) - m) := by
    rw [hS] at hA2
    linarith
  have hcm : |((c - m : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    exact ⟨lt_of_mul_lt_mul_left hLower hpi.le, lt_of_mul_lt_mul_left hUpper hpi.le⟩
  have hzero : c - m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hcm)
  rw [hc, sub_eq_zero.mp hzero]

end Coelestis.CondensedMatter
