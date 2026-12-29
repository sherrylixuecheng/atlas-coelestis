import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# CD-12 · TKNN: the Kubo Hall conductance is the Chern integral

Version: a finite band Bloch Hamiltonian given, at each reduced crystal
momentum `k ∈ [0,2π]²`, by pointwise eigenbasis data (`PointwiseEigenbasisData`
of LeanCondensedMatter) with derivatives in the two momentum directions
`0, 1`. A finite set `occ` of bands is filled. The Hamiltonian derivatives
are self-adjoint and every occupied band is nondegenerate at every `k`.

The Kubo (TKNN) Hall integrand at `k` is

  `i Σ_{n ∈ occ} Σ_{m ∉ occ} [F⁰_{nm} F¹_{mn} − F¹_{nm} F⁰_{mn}] / (E_n − E_m)²`,

with `F^μ_{nm} = ⟨n|∂_μ H|m⟩`, and the Kubo Hall conductance is
`(e²/ħ)(2π)⁻² ∫_{BZ}` of this integrand. The theorem states that the integrand
equals the sum of the occupied-band Berry curvatures `Ω_n = i(⟨∂₀n|∂₁n⟩ − c.c.)`
at each `k`, so the conductance is `(e²/h)·(1/2π)∫_{BZ} Σ_{n∈occ} Ω_n` with
`h = 2πħ`. The occupied–occupied terms of the Berry sum-over-states formula
cancel in pairs.

Not covered: integrality of the continuum Chern integral (the finite-grid
Fukui–Hatsugai–Suzuki integer is CD-53), degenerate occupied bands, and the
derivation of the Kubo formula from linear response.
Catalogue: CD-12. Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open BerryGeometry

namespace Coelestis.CondensedMatter

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Kubo (TKNN) interband Hall integrand at one crystal momentum, for filled
bands `occ`, momentum directions `0` and `1`. -/
noncomputable def kuboHallIntegrand (data : PointwiseEigenbasisData (Fin 2) ι H)
    (occ : Finset ι) : ℂ :=
  Complex.I * ∑ n ∈ occ, ∑ m ∈ occᶜ,
    (data.hamiltonianDerivativeMatrixElement 0 n m *
        data.hamiltonianDerivativeMatrixElement 1 m n -
      data.hamiltonianDerivativeMatrixElement 1 n m *
        data.hamiltonianDerivativeMatrixElement 0 m n) /
      (((data.energy n - data.energy m : ℝ) : ℂ) ^ 2)

/-- Kubo Hall conductance `(e²/ħ)(2π)⁻² ∫_{[0,2π]²}` of the integrand. -/
noncomputable def kuboHallConductance (e hbar : ℝ)
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι) : ℝ :=
  e ^ 2 / hbar * (1 / (2 * Real.pi) ^ 2) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (kuboHallIntegrand (data (x, y)) occ).re

/-- Chern integral `(1/2π) ∫_{[0,2π]²} Σ_{n ∈ occ} Ω_n` of the filled bands. -/
noncomputable def occupiedChernIntegral
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι) : ℝ :=
  1 / (2 * Real.pi) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      ∑ n ∈ occ, (data (x, y)).berryCurvature 0 1 n

/-- Pointwise TKNN identity: the Kubo interband integrand is the sum of the
occupied-band Berry curvatures. -/
theorem kuboHallIntegrand_eq_sum_berryCurvature
    (data : PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι)
    (hself : ∀ ρ, IsSelfAdjoint (data.hamiltonianDerivative ρ))
    (hnondeg : ∀ n ∈ occ, ∀ m, m ≠ n → data.energy m ≠ data.energy n) :
    kuboHallIntegrand data occ = ((∑ n ∈ occ, data.berryCurvature 0 1 n : ℝ) : ℂ) := by
  let F := data.hamiltonianDerivativeMatrixElement
  let E := data.energy
  have hstar (μ : Fin 2) (a b : ι) : (starRingEnd ℂ) (F μ a b) = F μ b a :=
    data.star_hamiltonianDerivativeMatrixElement μ (hself μ) a b
  let t : ι → ι → ℝ := fun m n =>
    if m = n then 0 else 2 * (F 0 m n * F 1 n m).im / (E n - E m) ^ 2
  have hanti (a b : ι) : t b a = -t a b := by
    by_cases hab : a = b
    · subst hab; simp [t]
    · have hba : b ≠ a := fun h => hab h.symm
      have hc : F 0 a b * F 1 b a = (starRingEnd ℂ) (F 0 b a * F 1 a b) := by
        rw [map_mul, hstar, hstar]
      simp only [t, if_neg hab, if_neg hba]
      rw [hc, Complex.conj_im]
      ring
  have hΩ (n : ι) (hn : n ∈ occ) : data.berryCurvature 0 1 n = ∑ m, t m n :=
    data.berryCurvature_eq_sum_hamiltonianDerivativeMatrixElements 0 1 n hself
      (hnondeg n hn)
  have hzero : (∑ n ∈ occ, ∑ m ∈ occ, t m n) = 0 := by
    have h := Finset.sum_comm (s := occ) (t := occ) (f := fun n m => t m n)
    have h2 : (∑ m ∈ occ, ∑ n ∈ occ, t m n) = -(∑ n ∈ occ, ∑ m ∈ occ, t m n) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _
      exact hanti n m
    linarith
  have hsum : (∑ n ∈ occ, data.berryCurvature 0 1 n) = ∑ n ∈ occ, ∑ m ∈ occᶜ, t m n := by
    calc
      _ = ∑ n ∈ occ, ((∑ m ∈ occ, t m n) + ∑ m ∈ occᶜ, t m n) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hΩ n hn, Finset.sum_add_sum_compl]
      _ = _ := by rw [Finset.sum_add_distrib, hzero, zero_add]
  have hterm (n m : ι) (hn : n ∈ occ) (hm : m ∈ occᶜ) :
      Complex.I * ((F 0 n m * F 1 m n - F 1 n m * F 0 m n) /
        (((E n - E m : ℝ) : ℂ) ^ 2)) = ((t m n : ℝ) : ℂ) := by
    have hmn : m ≠ n := fun h => (Finset.mem_compl.mp hm) (h ▸ hn)
    set z := F 0 n m * F 1 m n with hz
    have hw : F 1 n m * F 0 m n = (starRingEnd ℂ) z := by
      rw [hz, map_mul, hstar, hstar]; ring
    have hzc : F 0 m n * F 1 n m = (starRingEnd ℂ) z := by
      rw [hz, map_mul, hstar, hstar]
    rw [hw, Complex.sub_conj]
    simp only [t, if_neg hmn, hzc, Complex.conj_im]
    push_cast
    calc
      Complex.I * (2 * (z.im : ℂ) * Complex.I / (((E n : ℂ) - E m) ^ 2)) =
          (Complex.I * Complex.I) * (2 * (z.im : ℂ) / (((E n : ℂ) - E m) ^ 2)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  unfold kuboHallIntegrand
  rw [hsum, Finset.mul_sum]
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact hterm n m hn hm

/-- TKNN: the Kubo Hall conductance equals `e²/h` times the Chern integral of
the filled bands, with `h = 2πħ`. -/
theorem kuboHallConductance_eq_chernIntegral (e hbar : ℝ)
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι)
    (hself : ∀ k ρ, IsSelfAdjoint ((data k).hamiltonianDerivative ρ))
    (hnondeg : ∀ k, ∀ n ∈ occ, ∀ m, m ≠ n → (data k).energy m ≠ (data k).energy n) :
    kuboHallConductance e hbar data occ =
      e ^ 2 / (2 * Real.pi * hbar) * occupiedChernIntegral data occ := by
  have hpt (x y : ℝ) : (kuboHallIntegrand (data (x, y)) occ).re =
      ∑ n ∈ occ, (data (x, y)).berryCurvature 0 1 n := by
    rw [kuboHallIntegrand_eq_sum_berryCurvature _ occ (hself _) (hnondeg _), Complex.ofReal_re]
  unfold kuboHallConductance occupiedChernIntegral
  simp only [hpt]
  ring

end Coelestis.CondensedMatter
