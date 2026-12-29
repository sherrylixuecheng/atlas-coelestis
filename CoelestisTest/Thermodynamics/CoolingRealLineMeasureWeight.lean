import Coelestis.Thermodynamics.CoolingRealLineMeasureWeight
import CoelestisTest.Thermodynamics.CoolingRealLineWeight

set_option autoImplicit false
open Finset Filter MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

/-! Round-15 tests. A displacement measure with one atom and a density, `ν = δ_0 + dt|_{t>0}`,
and the scalar weight `a(0) = 1`, `a(t) = −2e^{−t}` (`t > 0`): `â(ξ) = 1 + 2/(−1 − 2πiξ)`, which
has modulus one (a Cayley transform), so `U = ∫ a(t) 1 ⊗ T_t dν(t)` satisfies every hypothesis
of `mo_meas_floor` with a genuine density part. A pure density fails `hUnit`. -/

/-- Displacement measure: an atom at `0` plus Lebesgue measure on `(0, ∞)`. -/
noncomputable def r15Nu : Measure ℝ := Measure.dirac 0 + volume.restrict (Set.Ioi 0)

instance : SFinite r15Nu := by
  unfold r15Nu
  infer_instance

/-- Scalar weight `a(0) = 1`, `a(t) = −2 e^{−t}` otherwise. -/
noncomputable def r15a (t : ℝ) : ℂ := if t = 0 then 1 else -2 * Complex.exp (-1 * t)

/-- The protocol `A_t = a(t) · 1` on system ⊗ bath. -/
noncomputable def r15A {Y : Type*} [Fintype Y] [DecidableEq Y] (t : ℝ) : Matrix Y Y ℂ :=
  r15a t • (1 : Matrix Y Y ℂ)

theorem r15_a_on (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    r15a t = -2 * Complex.exp (-1 * t) := by
  simp only [r15a, (ne_of_gt ht : t ≠ 0), ↓reduceIte]

theorem r15_a_integrable : Integrable r15a r15Nu := by
  refine Integrable.add_measure (integrable_dirac (by simp)) ?_
  exact IntegrableOn.congr_fun
    ((integrableOn_exp_mul_complex_Ioi (a := -1) (by norm_num) 0).const_mul (-2))
    (fun t ht => (r15_a_on t ht).symm) measurableSet_Ioi

/-- Known answer: `â(ξ) = 1 + 2/(−1 − 2πiξ)`. -/
theorem r15_symbol (ξ : ℝ) :
    moMeasSymbol r15Nu r15a ξ = 1 + 2 / (-1 - 2 * Real.pi * ξ * Complex.I) := by
  have hint : Integrable (fun t => moChi (-(t * ξ)) * r15a t) r15Nu :=
    r15_a_integrable.bdd_mul (c := 1)
      ((by unfold moChi; fun_prop : Continuous fun t : ℝ => moChi (-(t * ξ)))).aestronglyMeasurable
      (Eventually.of_forall fun t => (mo_chi_norm _).le)
  set c : ℂ := -1 - 2 * Real.pi * ξ * Complex.I with hc
  have hcre : c.re < 0 := by simp [hc]
  rw [moMeasSymbol, r15Nu, integral_add_measure hint.left_of_add_measure
    hint.right_of_add_measure, integral_dirac]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => -2 * Complex.exp (c * t))
    (fun t ht => by
      simp only
      rw [r15_a_on t ht, moChi, mul_left_comm, ← Complex.exp_add, hc]
      congr 2
      push_cast
      ring),
    integral_const_mul, integral_exp_mul_complex_Ioi hcre 0]
  simp only [neg_zero, zero_mul, mo_chi_zero, r15a, ↓reduceIte, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul]
  ring

theorem r15_symbol_norm (ξ : ℝ) : ‖moMeasSymbol r15Nu r15a ξ‖ = 1 := by
  rw [r15_symbol]
  set c : ℂ := -1 - 2 * Real.pi * ξ * Complex.I with hc
  have hc0 : c ≠ 0 := fun h => by simpa [hc] using congrArg Complex.re h
  have hsq : Complex.normSq (c + 2) = Complex.normSq c := by
    simp [hc, Complex.normSq_apply]
    norm_num
  have hnorm : ‖c + 2‖ = ‖c‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (c + 2)), ← Real.sqrt_sq (norm_nonneg c),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
  rw [show (1 : ℂ) + 2 / c = (c + 2) / c by field_simp, norm_div, hnorm,
    div_self (norm_ne_zero_iff.2 hc0)]

theorem r15_block {Y : Type*} [Fintype Y] [DecidableEq Y] (ξ : ℝ) :
    moMeasBlock r15Nu (r15A (Y := Y)) ξ = moMeasSymbol r15Nu r15a ξ • (1 : Matrix Y Y ℂ) := by
  ext y x
  rw [moMeasBlock, Matrix.of_apply, Matrix.smul_apply, moMeasSymbol, moMeasSymbol, smul_eq_mul,
    ← integral_mul_const]
  congr 1
  funext t
  rw [r15A, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `hUnit` holds: `u_ξ = â(ξ) · 1` with `|â(ξ)| = 1`. -/
theorem r15_unitary {Y : Type*} [Fintype Y] [DecidableEq Y] (ξ : ℝ) :
    moMeasBlock r15Nu (r15A (Y := Y)) ξ ∈ Matrix.unitaryGroup Y ℂ := by
  rw [r15_block, Matrix.mem_unitaryGroup_iff', star_smul, star_one, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, smul_smul, Complex.star_def, Complex.conj_mul', r15_symbol_norm]
  simp

theorem r15_entry_integrable {Y : Type*} [Fintype Y] [DecidableEq Y] (y x : Y) :
    Integrable (fun t => r15A (Y := Y) t y x) r15Nu := by
  simp only [r15A, Matrix.smul_apply, smul_eq_mul]
  exact r15_a_integrable.mul_const _

/-- Joint witness for `mo_meas_floor` with a genuine density part: the measure protocol `r15A`
on the round-12 qubit system and bath, with the weight in the indicator state of round 14. -/
theorem r15_measure_weight_floor :
    2 * (Real.exp (-1) / (1 + Real.exp (-1))) * (Real.exp (-2) / (1 + Real.exp (-2))) ≤
      moQuantumExcited ({0} : Finset (Fin 2)) (moMeasOutput r15Nu r15A r14Psi
        (moBathGibbs 1 moLadderCoolEps ⊗ₖ moBathGibbs 1 moLadderCoolBath)) := by
  rw [← mo_ladder_cool_floor_value]
  refine mo_meas_floor r15Nu moLadderCoolEps moLadderCoolBath ({0} : Finset (Fin 2))
    (moBathGibbs 1 moLadderCoolEps) r15A r14Psi (β := 1) (J := 1) (w := 1) (X := 2)
    (lamMin := Real.exp (-1) / (1 + Real.exp (-1))) zero_le_one (by positivity)
    mo_ladder_cool_loewner r15_entry_integrable r15_unitary ?_ r14_psi_norm
    (fun s hs => by simp [moLadderCoolEps, Finset.mem_singleton.1 hs])
    (fun s => by unfold moLadderCoolEps; split_ifs <;> norm_num)
  intro y x hyx
  have hne : y ≠ x := fun h => by
    subst h
    norm_num at hyx
  exact Eventually.of_forall fun t => by simp [r15A, Matrix.one_apply_ne hne]

/-- A pure density (`ν = volume`) fails `hUnit` (Riemann–Lebesgue). -/
theorem r15_density_not_unitary :
    ¬ ∀ ξ, moMeasBlock volume (fun t => r15a t • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ξ ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  mo_meas_density_not_unitary _

/-- Exact conservation on a measure without atoms forces `u_ξ = 0`. -/
theorem r15_cons_not_unitary (ξ : ℝ) :
    moMeasBlock volume (fun t => (if t = 0 then r15a t else 0) •
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ξ ∉
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  refine mo_meas_cons_not_unitary volume _ (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    (Eventually.of_forall fun t y x h => ?_) ξ
  by_cases ht : t = 0
  · simp [ht, moJointEnergy]
  · simp [ht] at h

end Coelestis.Thermodynamics
