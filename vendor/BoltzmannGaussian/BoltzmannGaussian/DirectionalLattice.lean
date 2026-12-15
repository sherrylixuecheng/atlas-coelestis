import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Directional integer-lattice approximation

This file supplies the multidimensional lattice sequence used in the Paper A
torus transport arguments. Coordinates are rounded down at radius `n+1`.
-/

open Filter Topology

noncomputable section

namespace BoltzmannGaussian

/-- Scalar floor approximation after division by `n+1`. -/
theorem floorScaledTendsto (x : ℝ) :
    Tendsto (fun n : ℕ =>
      ((⌊(((n + 1 : ℕ) : ℝ) * x)⌋ : ℤ) : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 x) := by
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlower : Tendsto (fun n : ℕ => x - 1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub hzero
  have hupper : Tendsto (fun _n : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have hN : 0 < (n + 1 : ℝ) := by positivity
    have hf := Int.sub_one_lt_floor (((n + 1 : ℕ) : ℝ) * x)
    have hf' : ((n + 1 : ℝ) * x) - 1 <
        ((⌊(((n + 1 : ℕ) : ℝ) * x)⌋ : ℤ) : ℝ) := by
      exact_mod_cast hf
    apply le_of_lt
    dsimp
    rw [lt_div_iff₀ hN]
    calc
      (x - 1 / (n + 1 : ℝ)) * (n + 1 : ℝ) = (n + 1 : ℝ) * x - 1 := by
        field_simp
      _ < ((⌊(((n + 1 : ℕ) : ℝ) * x)⌋ : ℤ) : ℝ) := hf'
  · intro n
    have hN : 0 < (n + 1 : ℝ) := by positivity
    have hf : ((⌊(((n + 1 : ℕ) : ℝ) * x)⌋ : ℤ) : ℝ) ≤
        (n + 1 : ℝ) * x := by
      simpa using (Int.floor_le (((n + 1 : ℕ) : ℝ) * x))
    dsimp
    rw [div_le_iff₀ hN]
    simpa [mul_comm] using hf

/-- Integer-coordinate lattice vector obtained by flooring `(n+1)e`. -/
def latticeFloorVector {ι : Type*} (e : EuclideanSpace ℝ ι) (n : ℕ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => ((⌊(((n + 1 : ℕ) : ℝ) * e i)⌋ : ℤ) : ℝ))

/-- The associated vector divided by its construction scale. -/
def latticeFloorScaled {ι : Type*} (e : EuclideanSpace ℝ ι) (n : ℕ) :
    EuclideanSpace ℝ ι :=
  ((n + 1 : ℝ)⁻¹) • latticeFloorVector e n

/-- Every coordinate of `latticeFloorVector` is the real cast of an integer. -/
theorem latticeFloorVectorCoordinateInteger
    {ι : Type*} (e : EuclideanSpace ℝ ι) (n : ℕ) (i : ι) :
    ∃ z : ℤ, latticeFloorVector e n i = (z : ℝ) := by
  exact ⟨⌊(((n + 1 : ℕ) : ℝ) * e i)⌋, rfl⟩

/-- Multidimensional scaled lattice vectors converge to the requested direction. -/
theorem latticeFloorScaledTendsto
    {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι) :
    Tendsto (latticeFloorScaled e) atTop (𝓝 e) := by
  have hpi : Tendsto (fun n : ℕ => fun i : ι =>
      ((⌊(((n + 1 : ℕ) : ℝ) * e i)⌋ : ℤ) : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 (fun i => e i)) := by
    rw [tendsto_pi_nhds]
    exact fun i => floorScaledTendsto (e i)
  have hto := (PiLp.continuous_toLp (p := (2 : ENNReal))
    (β := fun _ : ι => ℝ)).tendsto (fun i => e i)
  have h := hto.comp hpi
  have heq :
      (fun n : ℕ => WithLp.toLp 2 (fun i : ι =>
        ((⌊(((n + 1 : ℕ) : ℝ) * e i)⌋ : ℤ) : ℝ) / (n + 1 : ℝ))) =
      latticeFloorScaled e := by
    funext n
    ext i
    simp [latticeFloorScaled, latticeFloorVector, div_eq_mul_inv, mul_comm]
  rw [← heq]
  exact h

/-- Normalization is continuous along any convergent sequence with nonzero
limit. -/
theorem normalizedTendstoOfTendsto
    {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ι → E} {e : E} (hu : Tendsto u l (𝓝 e)) (he : e ≠ 0) :
    Tendsto (fun i => ‖u i‖⁻¹ • u i) l (𝓝 (‖e‖⁻¹ • e)) := by
  exact (hu.norm.inv₀ (norm_ne_zero_iff.mpr he)).smul hu

/-- A nonzero requested direction forces the integer-lattice radii to infinity. -/
theorem latticeFloorNormTendstoAtTop
    {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι) (he : e ≠ 0) :
    Tendsto (fun n => ‖latticeFloorVector e n‖) atTop atTop := by
  have hu := latticeFloorScaledTendsto e
  have hnormu : Tendsto (fun n => ‖latticeFloorScaled e n‖) atTop (𝓝 ‖e‖) := hu.norm
  have hN0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (tendsto_add_atTop_nat 1)
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
    simpa using hN0
  have hprod : Tendsto
      (fun n : ℕ => (n + 1 : ℝ) * ‖latticeFloorScaled e n‖) atTop atTop :=
    hN.atTop_mul_pos (norm_pos_iff.mpr he) hnormu
  apply hprod.congr'
  filter_upwards with n
  have hNp : 0 < (n + 1 : ℝ) := by positivity
  rw [latticeFloorScaled, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hNp)]
  field_simp

/-- The normalized lattice vectors converge to the normalized requested
direction. -/
theorem latticeFloorDirectionTendsto
    {ι : Type*} [Fintype ι] (e : EuclideanSpace ℝ ι) (he : e ≠ 0) :
    Tendsto (fun n => ‖latticeFloorVector e n‖⁻¹ • latticeFloorVector e n)
      atTop (𝓝 (‖e‖⁻¹ • e)) := by
  have hu := latticeFloorScaledTendsto e
  have hnormalized := normalizedTendstoOfTendsto hu he
  apply hnormalized.congr'
  have hnonzero : ∀ᶠ n in atTop, latticeFloorScaled e n ≠ 0 :=
    hu.eventually (compl_singleton_mem_nhds_iff.mpr he)
  filter_upwards [hnonzero] with n hn
  have hNp : 0 < (n + 1 : ℝ) := by positivity
  have hk : latticeFloorVector e n ≠ 0 := by
    intro hk
    apply hn
    simp [latticeFloorScaled, hk]
  rw [latticeFloorScaled, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hNp)]
  ext i
  dsimp
  field_simp

/-- Adding a fixed spatial offset does not change the scaled lattice limit. -/
theorem latticeFloorOffsetScaledTendsto
    {ι : Type*} [Fintype ι]
    (e offset : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • (offset + latticeFloorVector e n))
      atTop (𝓝 e) := by
  have hoffScalar : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hoff : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • offset) atTop (𝓝 0) := by
    simpa using hoffScalar.smul_const offset
  have hsum := hoff.add (latticeFloorScaledTendsto e)
  have heq :
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • offset + latticeFloorScaled e n) =
      (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • (offset + latticeFloorVector e n)) := by
    funext n
    simp [latticeFloorScaled, smul_add]
  rw [← heq]
  simpa using hsum

/-- Adding a fixed offset preserves the asymptotic normalized direction. -/
theorem latticeFloorOffsetDirectionTendsto
    {ι : Type*} [Fintype ι]
    (e offset : EuclideanSpace ℝ ι) (he : e ≠ 0) :
    Tendsto (fun n : ℕ =>
      ‖offset + latticeFloorVector e n‖⁻¹ •
        (offset + latticeFloorVector e n))
      atTop (𝓝 (‖e‖⁻¹ • e)) := by
  have hu := latticeFloorOffsetScaledTendsto e offset
  have hnormalized := normalizedTendstoOfTendsto hu he
  apply hnormalized.congr'
  have hnonzero : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℝ)⁻¹) • (offset + latticeFloorVector e n) ≠ 0 :=
    hu.eventually (compl_singleton_mem_nhds_iff.mpr he)
  filter_upwards [hnonzero] with n hn
  have hNp : 0 < (n + 1 : ℝ) := by positivity
  have hk : offset + latticeFloorVector e n ≠ 0 := by
    intro hk
    apply hn
    simp [hk]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp)]
  ext i
  dsimp
  field_simp

/-- Algebraic backward-transport identity before passing to the torus quotient. -/
theorem transportByLatticeIdentity
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y k : E) {t : ℝ} (ht : t ≠ 0) :
    x - t • (t⁻¹ • (x - y + k)) = y - k := by
  rw [← mul_smul, mul_inv_cancel₀ ht, one_smul]
  abel

end BoltzmannGaussian
