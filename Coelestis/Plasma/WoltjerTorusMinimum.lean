import Coelestis.Plasma.WoltjerTorusParseval

/-!
# Fixed-helicity minima among finite real unit-torus Fourier polynomials (PL-94)

The first lattice frequency supports both signed curl eigenmodes. Scaling
the amplitude realizes each signed helicity level and attains the universal
squared-field lower bound for finite transverse Fourier polynomials with
distinct nonzero frequencies and at most one representative per opposite
pair. The unit cube uses the periodic inverse-curl potential. Infinite
Fourier completeness and bounded-domain boundary conditions require
separate analysis.
-/

set_option autoImplicit false
open Matrix

namespace Coelestis.Plasma

/-- At any prescribed signed helicity, a first-frequency transverse field
attains squared-field integral (2π |H|) and is a signed curl eigenfield. -/
theorem woltjer_torus_first_mode_prescribed_helicity (H : ℝ) :
    let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
    let k := fun j => woltjerWaveVector (m j)
    ∃ B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ),
      let F := woltjerSynthesis k B
      let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
      (∀ j, k j ⬝ᵥ (B j).1 = 0 ∧ k j ⬝ᵥ (B j).2 = 0) ∧
      torusIntegral (fun x => A x ⬝ᵥ F x) = H ∧
      torusIntegral (fun x => F x ⬝ᵥ F x) = (2 * Real.pi) * |H| ∧
      ∀ x, woltjerCurl F x = (if H < 0 then -(2 * Real.pi) else 2 * Real.pi) • F x := by
  let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
  let k := fun j => woltjerWaveVector (m j)
  let L := 2 * Real.pi
  let ε : ℝ := if H < 0 then -1 else 1
  let t := Real.sqrt (L * |H|)
  let B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun _ => (![0, t, 0], ![0, 0, -(ε * t)])
  have hL : 0 < L := mul_pos two_pos Real.pi_pos
  have hε : ε ^ 2 = 1 := by by_cases h : H < 0 <;> norm_num [ε, h]
  have hsigned : ε * |H| = H := by
    by_cases h : H < 0
    · simp [ε, h, abs_of_neg h]
    · simp [ε, h, abs_of_nonneg (le_of_not_gt h)]
  have ht : t ^ 2 = L * |H| := Real.sq_sqrt (mul_nonneg hL.le (abs_nonneg H))
  have hk (j : Unit) : k j = ![L, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [k, m, L, woltjerWaveVector]
  have hCos (j : Unit) : k j ⬝ᵥ (B j).1 = 0 := by
    rw [hk j]
    norm_num [B, vec3_dotProduct]
  have hSin (j : Unit) : k j ⬝ᵥ (B j).2 = 0 := by
    rw [hk j]
    norm_num [B, vec3_dotProduct]
  have hInj : Function.Injective m := fun _ _ _ => Subsingleton.elim _ _
  have hOpp (j l : Unit) : m j ≠ -m l := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [m] at h0
  change ∃ C : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ), _
  refine ⟨B, fun j => ⟨hCos j, hSin j⟩, ?_, ?_, ?_⟩
  · rw [woltjer_torus_polynomial_parseval m hInj hOpp _ B]
    change (∑ j, woltjerModeInner (woltjerModePotential (k j) (B j)) (B j)) / 2 = H
    simp only [Fintype.sum_unique, hk, woltjerModePotential, woltjerModeInner,
      smul_dotProduct, neg_dotProduct, smul_eq_mul, B, cross_apply, vec3_dotProduct]
    norm_num
    calc
      _ = ε * t ^ 2 / L := by
        field_simp [hL.ne']
        ring
      _ = H := by
        rw [ht, mul_left_comm ε L, hsigned]
        field_simp [hL.ne']
  · rw [woltjer_torus_polynomial_parseval m hInj hOpp B B]
    simp only [Fintype.sum_unique]
    norm_num [B, woltjerModeInner, vec3_dotProduct]
    linear_combination (t ^ 2 / 2) * hε + ht
  · have hεL : (if H < 0 then -L else L) = ε * L := by
      by_cases h : H < 0 <;> simp [ε, h]
    let D : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun j => (ε * L) • B j
    have hDcos (j : Unit) : k j ⬝ᵥ (D j).1 = 0 := by
      simp [D, dotProduct_smul, hCos]
    have hDsin (j : Unit) : k j ⬝ᵥ (D j).2 = 0 := by
      simp [D, dotProduct_smul, hSin]
    have hkNe (j : Unit) : k j ⬝ᵥ k j ≠ 0 := by
      rw [hk j]
      simpa [vec3_dotProduct] using mul_ne_zero hL.ne' hL.ne'
    have hPot (j : Unit) : woltjerModePotential (k j) (D j) = B j := by
      rw [hk j]
      apply Prod.ext <;> funext i <;> fin_cases i <;>
        norm_num [woltjerModePotential, D, B, cross_apply, vec3_dotProduct, Pi.smul_apply, smul_eq_mul]
      all_goals field_simp [hL.ne'] <;> ring_nf <;> simp [hε]
    intro x
    have hCurl := (woltjer_torus_polynomial_potential m D hkNe hDcos hDsin).2.1 x
    change woltjerCurl (woltjerSynthesis k (fun j => woltjerModePotential (k j) (D j))) x =
      woltjerSynthesis k D x at hCurl
    simp_rw [hPot] at hCurl
    change woltjerCurl (woltjerSynthesis k B) x =
      (if H < 0 then -L else L) • woltjerSynthesis k B x
    rw [hCurl, hεL]
    funext i
    simp [woltjerSynthesis, D, Pi.smul_apply, smul_eq_mul]
    ring

/-- Every admissible finite transverse competitor at helicity H has
squared-field integral at least (2π |H|). -/
theorem woltjer_torus_polynomial_fixed_helicity_minimum {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (ha : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).1 = 0)
    (hb : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).2 = 0)
    (H : ℝ) :
    let k := fun j => woltjerWaveVector (m j)
    let F := woltjerSynthesis k B
    let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
    torusIntegral (fun x => A x ⬝ᵥ F x) = H →
      (2 * Real.pi) * |H| ≤ torusIntegral (fun x => F x ⬝ᵥ F x) := by
  dsimp only
  intro hH
  have hbnd := woltjer_torus_polynomial_helicity_bound m hInj hOpp B ha hb
  dsimp only at hbnd
  rw [hH] at hbnd
  rw [mul_comm]
  exact (le_div_iff₀ (mul_pos two_pos Real.pi_pos)).mp hbnd

end Coelestis.Plasma
