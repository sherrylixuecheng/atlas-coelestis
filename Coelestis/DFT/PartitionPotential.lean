import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# DF-21 · Existence and uniqueness of a partition potential at fixed occupations

The fixed-occupation lattice specialization of Elliott, Burke, Cohen and Wasserman's
fragment constrained search (Phys. Rev. A 82, 024501, equations 7 and 10–11).
Use one real density coordinate per site other than a reference site. Each fragment's
occupation fixes its density at the reference site. A linear functional on the remaining
coordinates represents the site-potential differences relative to that site. Adding a
constant to the full site potential shifts each fragment energy by a constant at fixed
occupation, so these differences specify the potential up to that constant. Each fragment
energy includes its external potential.

Assume a given constrained minimum, that each fragment density is interior to its convex
admissible set in the independent coordinates, and that each fragment energy is differentiable
there and convex on that set. Transferring density between pairs of fragments identifies
their differentials. The negative common differential is the unique site-potential functional
that makes every given density minimize its corrected fragment energy. The assumptions are on
the density functionals themselves. This version does not establish an interior constrained
minimum, smoothness of microscopic ensemble energies, or allow the occupations to vary.
-/

namespace Coelestis.DFT

open scoped BigOperators Topology
open Set

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

private theorem derivativeAlongLine {f : (S → ℝ) → ℝ} {x v : S → ℝ}
    {df : (S → ℝ) →L[ℝ] ℝ} (h : HasFDerivAt f df x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (df v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact h.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem supportingMinimum {f : (S → ℝ) → ℝ} {domain : Set (S → ℝ)}
    {x : S → ℝ} (hconvex : ConvexOn ℝ domain f) (hx : x ∈ domain)
    {df : (S → ℝ) →L[ℝ] ℝ} (h : HasFDerivAt f df x) :
    IsMinOn (fun y => f y + (-df) y) domain x := by
  intro y hy
  let line : ℝ →ᵃ[ℝ] (S → ℝ) := AffineMap.lineMap x y
  have hline : HasDerivAt (f ∘ line) (df (y - x)) 0 := by
    simpa [Function.comp_def, line, AffineMap.lineMap_apply_module', add_comm] using
      (derivativeAlongLine (v := y - x) h)
  have hslope := (hconvex.comp_affineMap line).le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ line ⁻¹' domain by simpa [line] using hx)
    (show (1 : ℝ) ∈ line ⁻¹' domain by simpa [line] using hy) zero_lt_one hline
  simp only [slope_def_field, sub_zero, div_one, Function.comp_apply, line,
    AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, map_sub] at hslope
  change f x + (-df) x ≤ f y + (-df) y
  simp only [neg_apply]
  linarith

/-- The common potential supporting a smooth interior constrained minimum on a finite lattice. -/
theorem existsUnique_partitionPotential
    (energy : A → (S → ℝ) → ℝ) (admissible : A → Set (S → ℝ))
    (density : A → S → ℝ)
    (hconvex : ∀ a, ConvexOn ℝ (admissible a) (energy a))
    (hinterior : ∀ a, density a ∈ interior (admissible a))
    (hdiff : ∀ a, DifferentiableAt ℝ (energy a) (density a))
    (hmin : ∀ trial : A → S → ℝ, (∀ a, trial a ∈ admissible a) →
      (∑ a, trial a) = ∑ a, density a → (∑ a, energy a (density a)) ≤ ∑ a, energy a (trial a)) :
    ∃! potential : (S → ℝ) →L[ℝ] ℝ,
      ∀ a, IsMinOn (fun n => energy a n + potential n) (admissible a) (density a) := by
  classical
  let df (a : A) := fderiv ℝ (energy a) (density a)
  have hstationary (direction : A → S → ℝ) (hzero : ∑ a, direction a = 0) :
      ∑ a, df a (direction a) = 0 := by
    let trial (t : ℝ) (a : A) := density a + t • direction a
    have hnear (a : A) : ∀ᶠ t in 𝓝 (0 : ℝ), trial t a ∈ admissible a := by
      have hcontinuous : ContinuousAt (fun t : ℝ => trial t a) 0 := by
        dsimp [trial]
        fun_prop
      apply hcontinuous.eventually
      simpa [trial] using (mem_interior_iff_mem_nhds.mp (hinterior a))
    have hfeasible : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, trial t a ∈ admissible a :=
      Filter.eventually_all.mpr hnear
    have htotal (t : ℝ) : (∑ a, trial t a) = ∑ a, density a := by
      simp only [trial, Finset.sum_add_distrib, ← Finset.smul_sum, hzero, smul_zero, add_zero]
    have hlocal : IsLocalMin (fun t : ℝ => ∑ a, energy a (trial t a)) 0 :=
      hfeasible.mono fun t ht => by simpa [trial] using hmin (trial t) ht (htotal t)
    have hderiv : HasDerivAt (fun t : ℝ => ∑ a, energy a (trial t a))
        (∑ a, df a (direction a)) 0 :=
      HasDerivAt.fun_sum fun a _ => derivativeAlongLine (hdiff a).hasFDerivAt
    exact hderiv.deriv.symm.trans hlocal.deriv_eq_zero
  let a₀ : A := Classical.choice inferInstance
  have hcommon (a : A) : df a = df a₀ := by
    ext v
    let direction : A → S → ℝ := Pi.single a v - Pi.single a₀ v
    have hzero : ∑ b, direction b = 0 := by
      simp [direction, Pi.sub_apply, Finset.sum_sub_distrib]
    have h := hstationary direction hzero
    simp only [direction, Pi.sub_apply, map_sub, Finset.sum_sub_distrib] at h
    have hone (b : A) : (∑ i, df i ((Pi.single b v : A → S → ℝ) i)) = df b v := by
      simp [Pi.single_apply, apply_ite]
    rw [hone, hone, sub_eq_zero] at h
    exact h
  refine ⟨-df a₀, fun a => ?_, fun potential hminPotential => ?_⟩
  · rw [← hcommon a]
    exact supportingMinimum (hconvex a) (interior_subset (hinterior a))
      (hdiff a).hasFDerivAt
  · have hlocal := (hminPotential a₀).isLocalMin
      (mem_interior_iff_mem_nhds.mp (hinterior a₀))
    have hderiv : HasFDerivAt (fun n => energy a₀ n + potential n)
        (df a₀ + potential) (density a₀) :=
      (hdiff a₀).hasFDerivAt.add potential.hasFDerivAt
    exact eq_neg_of_add_eq_zero_right (hlocal.hasFDerivAt_eq_zero hderiv)

end Coelestis.DFT
