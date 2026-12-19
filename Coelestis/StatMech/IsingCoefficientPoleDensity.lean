import IsingDfinite.MainTheorems
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Perfect

/-!
# SM-35 · Density of the union of formal Ising coefficient poles

Assume the complex sector-sum data of the imported coefficient theorem.
Rational angles give a dense set of circle points of finite order. Removing
the identity leaves a dense set, and every remaining point is a primitive
root of some order k≥2. The imported theorem then makes it a simple pole
of the coefficient indexed by mMin k. This is a statement about the union
of individual coefficient poles. No summed function or physical
form-factor identification is assumed or constructed here.

The abstract sector-sum hypotheses are jointly satisfiable: a synthetic
model uses only the leading expression in each sector and only the z¹ slice.
-/

namespace Coelestis.StatMech

open Set Filter IsingDfinite

private theorem circle_primitive_points_dense :
    Dense {z : Circle | ∃ k : ℕ, 2 ≤ k ∧ IsPrimitiveRoot (z : ℂ) k} := by
  let g := fun x : ℝ => Circle.exp (2 * Real.pi * x)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨a, ha⟩ := Circle.exp_surjective z
    refine ⟨a / (2 * Real.pi), ?_⟩
    dsimp [g]
    rw [show 2 * Real.pi * (a / (2 * Real.pi)) = a by field_simp]
    exact ha
  have hgc : Continuous g := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hd : DenseRange (g ∘ fun q : ℚ => (q : ℝ)) :=
    hg.denseRange.comp Rat.denseRange_cast hgc
  have hCircle : Nontrivial Circle := by
    refine ⟨⟨Circle.exp Real.pi, 1, ?_⟩⟩
    intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
    have hn' : (n : ℝ) = 1 / 2 := by
      apply (mul_right_cancel₀ Real.pi_ne_zero)
      linarith [hn]
    have hnlo : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by rw [hn']; norm_num)
    have hnhi : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by rw [hn']; norm_num)
    omega
  refine (hd.sdiff_singleton (1 : Circle)).mono ?_
  intro z hz
  obtain ⟨⟨q, rfl⟩, hne⟩ := hz
  have hPow : (g (q : ℝ)) ^ q.den = 1 := by
    dsimp [g]
    rw [← Circle.exp_natCast_mul]
    have hArg : (q.den : ℝ) * (2 * Real.pi * (q : ℝ)) = (q.num : ℝ) * (2 * Real.pi) := by
      rw [Rat.cast_def]
      have hDen : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      field_simp [hDen]
    rw [hArg, Circle.exp_int_mul_two_pi]
  let w : ℂ := ↑(g (q : ℝ))
  have hFin : IsOfFinOrder w := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, ?_⟩
    exact congrArg (fun z : Circle => (z : ℂ)) hPow
  have hw : w ≠ 1 := by
    intro he
    apply hne
    exact Subtype.ext he
  exact ⟨orderOf w, by
    have hp := hFin.orderOf_pos
    have h1 : orderOf w ≠ 1 := fun h => hw (orderOf_eq_one_iff.mp h)
    omega, IsPrimitiveRoot.orderOf w⟩

/-- Points at which some individual coefficient has a simple pole are dense in the unit circle. -/
theorem ising_coefficient_simple_poles_dense (D : SectorSumIsingData ℂ) :
    Dense {z : Circle | ∃ m : ℕ, HasPoleOfOrder (D.R m) (z : ℂ) 1} := by
  refine circle_primitive_points_dense.mono ?_
  rintro z ⟨k, hk, hz⟩
  exact ⟨mMin k, (theoremA_all_order_poles D hk hz).2.2.2.1⟩

open Polynomial

private noncomputable def syntheticCoefficients (m : ℕ) : RatFun ℂ :=
  ∑ pq ∈ sectorPairs m, leadingSectorSum ℂ pq.1 pq.2

private theorem syntheticCoefficients_regular (m : ℕ) :
    IsRegularAt (syntheticCoefficients m) 0 := by
  unfold syntheticCoefficients
  apply isRegularAt_sum
  rintro ⟨p, q⟩ hpq
  obtain ⟨hp, hq, _⟩ := mem_sectorPairs.mp hpq
  have hHalf : (p + q) / 2 ≠ 0 := by
    have := (sectorPairs_half_sum_spec hpq).1
    omega
  rw [leadingSectorSum_eq hp hq]
  exact ⟨_, _, by simp [hHalf], rfl⟩

/-- A synthetic sector model using the leading expression in each sector.
The only nonzero slice allowed in the formal series is z¹. -/
private noncomputable def syntheticIsingData : SectorSumIsingData ℂ where
  Φ := fun n => if n = 1 then FPS2.ofRatSeries ⟨syntheticCoefficients⟩
    syntheticCoefficients_regular else 0
  R := syntheticCoefficients
  R_reg_zero := syntheticCoefficients_regular
  Φ_z1_eq := by simp
  S := fun _ p q => leadingSectorSum ℂ p q
  sector_sum := fun _ => rfl
  sector_localized := by
    intro m p q hpq
    obtain ⟨hp, hq, _⟩ := mem_sectorPairs.mp hpq
    refine ⟨C (2 ^ (p + q - 2) : ℂ) * X ^ (mPair p q + (p + q) / 2),
      0, 2 * mPair p q, 1, ?_⟩
    simpa using leadingSectorSum_eq (K := ℂ) hp hq
  sector_leading := fun _ _ _ _ => rfl

/-- SM-35.2: The sector-sum hypotheses have a synthetic complex model. -/
theorem sector_sum_ising_data_nonempty : Nonempty (SectorSumIsingData ℂ) :=
  ⟨syntheticIsingData⟩

end Coelestis.StatMech
