import QM.Finite.Topology.LatticeChern
import Mathlib.Tactic

/-!
# BS-16 · Finite-grid obstruction to an admissible global frame

Use the vendored Fukui–Hatsugai–Suzuki lattice Chern number. For a
periodic grid of frames with nonzero neighboring overlap determinants,
use the principal log of each link. If the imaginary part of every
oriented log curl is within the logarithm branch, the plaquette log
equals that curl. The oriented curls telescope to zero on the torus.
In particular, bounding the absolute link arguments by π/4 gives
an obstruction to such a gauge for any projectors with nonzero lattice
Chern number. An arbitrary vertex-wise global frame need not satisfy
the branch condition. The refinement limit, continuous Bloch
bundle, and relation to exponential Wannier decay remain open here.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.SolidElectronic

/-- Oriented plaquette sum of principal link logarithms. -/
noncomputable def latticeLinkLogCurl {K a n : Type*} [AddCommGroup K]
    [Fintype a] [Fintype n] [DecidableEq n] (u : K → Matrix a n ℂ)
    (x y k : K) : ℂ :=
  Complex.log (overlapLink u x k) + Complex.log (overlapLink u y (k + x)) -
    (Complex.log (overlapLink u x (k + y)) + Complex.log (overlapLink u y k))

/-- A periodic log curl contributes zero Chern number if no plaquette crosses the branch. -/
theorem lattice_chern_zero_of_log_curl_in_branch {K a n : Type*} [AddCommGroup K]
    [Fintype K] [Fintype a] [Fintype n] [DecidableEq n] (u : K → Matrix a n ℂ)
    (x y : K) (hx : ∀ k, overlapLink u x k ≠ 0)
    (hy : ∀ k, overlapLink u y k ≠ 0)
    (hbranch : ∀ k, -Real.pi < (latticeLinkLogCurl u x y k).im ∧
      (latticeLinkLogCurl u x y k).im ≤ Real.pi) :
    latticeChernNumber u x y = 0 := by
  have hlog (k : K) : Complex.log (chernPlaquette u x y k) = latticeLinkLogCurl u x y k := by
    have hexp : Complex.exp (latticeLinkLogCurl u x y k) = chernPlaquette u x y k := by
      simp only [latticeLinkLogCurl, chernPlaquette, Complex.exp_sub, Complex.exp_add,
        Complex.exp_log (hx _), Complex.exp_log (hy _)]
    rw [← hexp, Complex.log_exp (hbranch k).1 (hbranch k).2]
  have hshift (f : K → ℂ) (e : K) : (∑ k, f (k + e)) = ∑ k, f k :=
    Equiv.sum_comp (Equiv.addRight e) f
  have hsum : (∑ k, latticeLinkLogCurl u x y k) = 0 := by
    simp only [latticeLinkLogCurl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hshift (fun k => Complex.log (overlapLink u y k)) x,
      hshift (fun k => Complex.log (overlapLink u x k)) y]
    abel
  simp only [latticeChernNumber, hlog, hsum, zero_div]

/-- Small link phases give a concrete branch condition for a global discrete frame. -/
theorem lattice_chern_zero_of_small_link_phases {K a n : Type*} [AddCommGroup K]
    [Fintype K] [Fintype a] [Fintype n] [DecidableEq n] (u : K → Matrix a n ℂ)
    (x y : K) (hx : ∀ k, overlapLink u x k ≠ 0)
    (hy : ∀ k, overlapLink u y k ≠ 0)
    (hpx : ∀ k, |(Complex.log (overlapLink u x k)).im| < Real.pi / 4)
    (hpy : ∀ k, |(Complex.log (overlapLink u y k)).im| < Real.pi / 4) :
    latticeChernNumber u x y = 0 := by
  apply lattice_chern_zero_of_log_curl_in_branch u x y hx hy
  intro k
  have h₁ := abs_lt.mp (hpx k)
  have h₂ := abs_lt.mp (hpy (k + x))
  have h₃ := abs_lt.mp (hpx (k + y))
  have h₄ := abs_lt.mp (hpy k)
  simp only [latticeLinkLogCurl, Complex.sub_im, Complex.add_im]
  exact ⟨by linarith [h₁.1, h₂.1, h₃.2, h₄.2], by linarith [h₁.2, h₂.2, h₃.1, h₄.1]⟩

/-- A nonzero projector invariant excludes a frame of the same bundle with
nonzero overlaps and link phases strictly smaller than π/4 in absolute value. -/
theorem lattice_chern_obstructs_small_phase_frame {K a n : Type*} [AddCommGroup K]
    [Fintype K] [Fintype a] [Fintype n] [DecidableEq n]
    (u v : K → Matrix a n ℂ) (x y : K)
    (hu : ∀ k, (u k)ᴴ * u k = 1) (hv : ∀ k, (v k)ᴴ * v k = 1)
    (hP : ∀ k, u k * (u k)ᴴ = v k * (v k)ᴴ)
    (hc : latticeChernNumber u x y ≠ 0)
    (hx : ∀ k, overlapLink v x k ≠ 0) (hy : ∀ k, overlapLink v y k ≠ 0) :
    ¬ ((∀ k, |(Complex.log (overlapLink v x k)).im| < Real.pi / 4) ∧
      (∀ k, |(Complex.log (overlapLink v y k)).im| < Real.pi / 4)) := by
  rintro ⟨hpx, hpy⟩
  apply hc
  rw [latticeChernNumber_eq_of_projector_eq u v hu hv hP x y]
  exact lattice_chern_zero_of_small_link_phases v x y hx hy hpx hpy

end Coelestis.SolidElectronic
