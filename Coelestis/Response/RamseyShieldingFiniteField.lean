import Coelestis.Response.RamseyShielding
import Coelestis.Response.EnergyDerivatives

/-! # RS-13 · Exact finite-field Ramsey shielding

The actual finite electronic ground energy is evaluated in the two fields
of a simple-reference Hamiltonian with signed Hermitian coefficients A,
B, and C for the first, second, and product fields respectively. Its
centered four-energy quotient converges to the existing Ramsey coefficient.
The proof embeds the physical fields into the affine finite-field energy
with field vector (x,y,xy) and uses its verified cubic remainder. This is a
finite-field limit of electronic energies. -/

set_option autoImplicit false

open Matrix Filter Asymptotics
open scoped Topology

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact ground-state energy after the two signed fields and their product
coupling are applied to the electronic Hamiltonian. -/
noncomputable def ramseyGroundEnergy
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (x y : ℝ) : ℝ :=
  QM.Finite.groundEnergy
    (diagonal (fun i => (e i : ℂ)) + (x : ℂ) • A + (y : ℂ) • B + ((x * y : ℝ) : ℂ) • C)

private def ramseyFieldVector (x y : ℝ) : Fin 3 → ℝ := ![x, y, x * y]

private def ramseyDipoleVector (A B C : Matrix ι ι ℂ) : Fin 3 → Matrix ι ι ℂ := ![-A, -B, -C]

private theorem ramseyGroundEnergy_eq_fieldGroundEnergy
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (x y : ℝ) :
    ramseyGroundEnergy e A B C x y =
      fieldGroundEnergy e (ramseyDipoleVector A B C) (ramseyFieldVector x y) := by
  unfold ramseyGroundEnergy fieldGroundEnergy fieldHamiltonian
  congr 1
  ext i j
  simp only [dipoleCoupling, ramseyDipoleVector, ramseyFieldVector, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem ramseyField_tendsto (r s : ℝ) :
    Tendsto (fun t : ℝ => ramseyFieldVector (r * t) (s * t)) (𝓝 0) (𝓝 0) := by
  have hContinuous : Continuous (fun t : ℝ => ramseyFieldVector (r * t) (s * t)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [ramseyFieldVector] <;> fun_prop
  have hZero : ramseyFieldVector (r * 0) (s * 0) = 0 := by
    funext i
    fin_cases i <;> simp [ramseyFieldVector]
  rw [← hZero]
  exact hContinuous.continuousAt

private theorem ramseyField_norm_isBigO (r s : ℝ) (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    (fun t : ℝ => ‖ramseyFieldVector (r * t) (s * t)‖ ^ 3) =O[𝓝 0] fun t => t ^ 3 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
  have hSmall : |t| ≤ 1 := (by
    simpa only [Metric.mem_ball, Real.dist_0_eq_abs] using ht : |t| < 1).le
  have hx : |r * t| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg t) hr
  have hy : |s * t| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg t) hs
  have hxy : |(r * t) * (s * t)| ≤ |t| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg (r * t)) (hy.trans hSmall)).trans hx
  have hNorm : ‖ramseyFieldVector (r * t) (s * t)‖ ≤ |t| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hxy
  simpa only [one_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (ramseyFieldVector (r * t) (s * t)))] using
    pow_le_pow_left₀ (norm_nonneg _) hNorm 3

/-- The mixed electronic coefficient is the limit of the actual central
four-energy shielding quotient. -/
theorem tendsto_ramsey_finiteField
    (e : ι → ℝ) (A B C : Matrix ι ι ℂ) (g : ι)
    (hGround : IsSimpleGround e g) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) :
    let E := ramseyGroundEnergy e A B C
    Tendsto (fun t : ℝ => (E t t - E t (-t) - E (-t) t + E (-t) (-t)) / (4 * t ^ 2))
      (𝓝[≠] 0) (𝓝 (ramseyShielding e A B C g)) := by
  dsimp only
  let μ := ramseyDipoleVector A B C
  let d := permanentDipole μ g
  let α := sosPolarizability e μ g
  let T (F : Fin 3 → ℝ) := e g - d ⬝ᵥ F - (1 / 2) * (F ⬝ᵥ α *ᵥ F)
  let R (F : Fin 3 → ℝ) := fieldGroundEnergy e μ F - T F
  have hHerm (i : Fin 3) : (μ i).IsHermitian := by
    fin_cases i
    · exact hA.neg
    · exact hB.neg
    · exact hC.neg
  have hSym : α 1 0 = α 0 1 :=
    (sosPolarizability_isSymm e μ g hHerm).apply 0 1
  have hR : R =O[𝓝 0] fun F => ‖F‖ ^ 3 :=
    fieldGroundEnergy_isBigO e μ g hHerm hGround
  have hLimit (r s : ℝ) (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
      Tendsto (fun t : ℝ => R (ramseyFieldVector (r * t) (s * t)) / t ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
    have hComp := (hR.comp_tendsto (ramseyField_tendsto r s)).trans (ramseyField_norm_isBigO r s hr hs)
    have hSmall : (fun t : ℝ => R (ramseyFieldVector (r * t) (s * t))) =o[𝓝 0] fun t => t ^ 2 :=
      hComp.trans_isLittleO (isLittleO_pow_pow (by norm_num : 2 < 3))
    exact hSmall.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hCoeff : -(d 2) - α 0 1 = ramseyShielding e A B C g := by
    have hd : d 2 = -(C g g).re := by
      change ((-C) g g).re = _
      simp
    have hα : α 0 1 = 2 * ∑ n ∈ Finset.univ.erase g, (A g n * B n g).re / (e n - e g) := by
      change 2 * (∑ n ∈ Finset.univ.erase g, ((-A) g n * (-B) n g).re / (e n - e g)) = _
      simp
    have hSign :
        (∑ n ∈ Finset.univ.erase g, (A g n * B n g).re / (e n - e g)) =
          -(∑ n ∈ Finset.univ.erase g, (A g n * B n g).re / (e g - e n)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _
      simp only [← neg_sub (e g) (e n), div_neg, neg_div]
    rw [hd, hα, hSign, ramseyShielding]
    ring
  have hStencil (t : ℝ) :
      T (ramseyFieldVector t t) - T (ramseyFieldVector t (-t)) -
        T (ramseyFieldVector (-t) t) + T (ramseyFieldVector (-t) (-t)) =
        4 * t ^ 2 * ramseyShielding e A B C g := by
    rw [← hCoeff]
    simp only [T, ramseyFieldVector, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hSym]
    ring
  have hEnergy (x y : ℝ) : ramseyGroundEnergy e A B C x y =
      R (ramseyFieldVector x y) + T (ramseyFieldVector x y) := by
    rw [ramseyGroundEnergy_eq_fieldGroundEnergy]
    change fieldGroundEnergy e μ (ramseyFieldVector x y) = _
    simp only [R, sub_add_cancel]
  have h11 := hLimit 1 1 (by norm_num) (by norm_num)
  have h1n := hLimit 1 (-1) (by norm_num) (by norm_num)
  have hn1 := hLimit (-1) 1 (by norm_num) (by norm_num)
  have hnn := hLimit (-1) (-1) (by norm_num) (by norm_num)
  have hFinal := (tendsto_const_nhds (x := ramseyShielding e A B C g)).add
    ((((h11.sub h1n).sub hn1).add hnn).div_const 4)
  simp only [sub_zero, add_zero, zero_div] at hFinal
  refine hFinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [one_mul, neg_one_mul]
  have hExact :
      ramseyGroundEnergy e A B C t t - ramseyGroundEnergy e A B C t (-t) -
        ramseyGroundEnergy e A B C (-t) t + ramseyGroundEnergy e A B C (-t) (-t) =
      (R (ramseyFieldVector t t) - R (ramseyFieldVector t (-t)) -
        R (ramseyFieldVector (-t) t) + R (ramseyFieldVector (-t) (-t))) +
        4 * t ^ 2 * ramseyShielding e A B C g := by
    rw [hEnergy t t, hEnergy t (-t), hEnergy (-t) t, hEnergy (-t) (-t)]
    linear_combination hStencil t
  rw [hExact]
  field_simp
  ring

end Coelestis.Response
