import GibbsMeasure.Model.PlusPhase
import GibbsMeasure.Specification.Extremal
import GibbsMeasure.Mathlib.Probability.TailTriviality
import Mathlib.Tactic

/-!
# CP-36 · Pure-phase diagonal clustering for the square-lattice Ising plus state

The plus state for ferromagnetic coupling is the greatest Gibbs measure for the
stochastic order. In a proper convex decomposition, each component is dominated
by the plus state. Equality of the mixture on every increasing cylinder event
forces equality of the components, so the plus state is extreme.

Extremality gives tail triviality. The resulting uniform decorrelation of a fixed
event from events depending only on coordinates outside a large finite set applies
to the event that the diagonal spin is plus. Shift invariance gives a common
one-site mean. Writing the spin as twice its plus indicator minus one gives
clustering of the signed two-spin expectation to the square of this mean.
This supplies the clustering step for CP-36. The diagonal Toeplitz determinant
identification and its strong Szegő limit are separate steps.

References: Georgii, *Gibbs Measures and Phase Transitions*, (7.7) and (7.9).
-/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.GibbsMeasure Set
open scoped ENNReal Topology

namespace Coelestis.CriticalPhenomena

/-- The ferromagnetic Ising plus state is an extreme Gibbs measure on a countable,
locally finite graph. -/
theorem ising_plusState_mem_extremePoints {S : Type*} [Countable S]
    (graph : SimpleGraph S) [graph.LocallyFinite] (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    (plusState graph J h β : Measure (S → Bool)) ∈
      (G (isingSpecification graph J h β)).extremePoints ℝ≥0∞ := by
  let ν := plusState graph J h β
  refine mem_extremePoints_iff_left.2 ⟨⟨inferInstance, plusState_mem_GP graph J h β hJ hβ⟩, ?_⟩
  intro μ₁ hμ₁ μ₂ hμ₂ hsegment
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hsegment
  let : IsProbabilityMeasure μ₁ := hμ₁.1
  let : IsProbabilityMeasure μ₂ := hμ₂.1
  have hdom₁ : μ₁.StochasticallyLE ν :=
    stochasticallyLE_plusState graph J h β hJ hβ (μ := ⟨μ₁, hμ₁.1⟩) hμ₁.2
  have hdom₂ : μ₂.StochasticallyLE ν :=
    stochasticallyLE_plusState graph J h β hJ hβ (μ := ⟨μ₂, hμ₂.1⟩) hμ₂.2
  refine hdom₁.eq_of_forall_apply_eq fun i => ?_
  let A : Set (S → Bool) := {σ | σ i = true}
  have hA : MeasurableSet A := Measure.StochasticallyLE.measurableSet_setOf_eq_true i
  have hUp : IsUpperSet A := Measure.StochasticallyLE.isUpperSet_setOf_eq_true i
  apply le_antisymm (hdom₁ hA hUp)
  by_contra! hlt
  have haTop : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (show a ≤ 1 by rw [← hab]; exact le_add_right le_rfl)
  have hbTop : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (show b ≤ 1 by rw [← hab]; exact le_add_left le_rfl)
  have hmass := congrArg (fun (μ : Measure (S → Bool)) => μ A) hmix
  change (a • μ₁ + b • μ₂) A = (ν : Measure (S → Bool)) A at hmass
  simp only [add_apply, _root_.smul_apply, smul_eq_mul] at hmass
  have hreal := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top haTop (measure_ne_top μ₁ A))
    (ENNReal.mul_ne_top hbTop (measure_ne_top μ₂ A)), ENNReal.toReal_mul, ENNReal.toReal_mul]
    at hreal
  have hweights := congrArg ENNReal.toReal hab
  rw [ENNReal.toReal_add haTop hbTop, ENNReal.toReal_one] at hweights
  have hstrict := (ENNReal.toReal_lt_toReal (measure_ne_top μ₁ A) (measure_ne_top (↑ν) A)).2 hlt
  have hweak := ENNReal.toReal_mono (measure_ne_top (↑ν) A) (hdom₂ hA hUp)
  have haPos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' haTop
  have hstrictWeighted := mul_lt_mul_of_pos_left hstrict haPos
  have hweakWeighted := mul_le_mul_of_nonneg_left hweak (ENNReal.toReal_nonneg (a := b))
  have hsum := add_lt_add_of_lt_of_le hstrictWeighted hweakWeighted
  rw [hreal, ← add_mul, hweights, one_mul] at hsum
  exact (lt_irrefl _ hsum)

/-- In the zero-field square-lattice Ising plus state, the expectation of the signed spin
product along the diagonal tends to the square of the signed one-site spin expectation. -/
theorem ising_plusState_diagonal_spin_clustering (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    let μ : Measure ((Fin 2 → ℤ) → Bool) := plusState (latticeGraph 2) J 0 β
    Tendsto (fun n : ℕ =>
      ∫ σ, spin (σ 0) * spin (σ (fun _ : Fin 2 => (n : ℤ))) ∂μ) atTop
      (𝓝 ((∫ σ, spin (σ 0) ∂μ) ^ 2)) := by
  dsimp only
  classical
  let μ : Measure ((Fin 2 → ℤ) → Bool) := plusState (latticeGraph 2) J 0 β
  let diag (n : ℕ) : Fin 2 → ℤ := fun _ => n
  let plus (i : Fin 2 → ℤ) : Set ((Fin 2 → ℤ) → Bool) := {σ | σ i = true}
  have hMeas (i : Fin 2 → ℤ) : MeasurableSet (plus i) := Measure.StochasticallyLE.measurableSet_setOf_eq_true i
  have hTail := tailTrivial_of_mem_extremePoints_G
    (ising_plusState_mem_extremePoints (latticeGraph 2) J 0 β hJ hβ)
  let outside (Λ : Finset (Fin 2 → ℤ)) : MeasurableSpace ((Fin 2 → ℤ) → Bool) :=
    cylinderEvents (X := fun _ => Bool) (Λ : Set (Fin 2 → ℤ))ᶜ
  have hOutside : Antitone outside := fun Λ Γ hΛΓ =>
    cylinderEvents_mono (compl_subset_compl.2 (Finset.coe_subset.2 hΛΓ))
  have hSep := (forall_measure_eq_zero_or_one_iInf_iff_of_directed (μ := μ) hOutside
    (fun _ => cylinderEvents_le_pi)).1 hTail (plus 0) (hMeas 0)
  have hMass (i : Fin 2 → ℤ) : μ.real (plus i) = μ.real (plus 0) := by
    have hpres := measurePreserving_shift_plusState J 0 β hJ hβ (-i)
    have hpre : (shift Bool (-i)).toFun ⁻¹' plus 0 = plus i := by
      ext σ
      simp [plus, shift_toFun_apply]
    simpa only [hpre, measureReal_def] using congrArg ENNReal.toReal
      (hpres.measure_preimage (hMeas 0).nullMeasurableSet)
  have hEvent : Tendsto (fun n => μ.real (plus 0 ∩ plus (diag n))) atTop
      (𝓝 (μ.real (plus 0) * μ.real (plus 0))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨Λ, hΛ⟩ := (hSep (ε / 2) (half_pos hε)).exists
    let bound := Λ.sup fun i => (i 0).natAbs
    filter_upwards [eventually_ge_atTop (bound + 1)] with n hn
    have hnOut : diag n ∈ (Λ : Set (Fin 2 → ℤ))ᶜ := by
      intro hin
      have hbound : (diag n 0).natAbs ≤ bound :=
        Finset.le_sup (f := fun i : Fin 2 → ℤ => (i 0).natAbs) hin
      have hle : n ≤ bound := by simpa [diag] using hbound
      omega
    have hBoolMeas : Measurable[outside Λ] (fun σ => σ (diag n)) :=
      (measurable_pi_apply (diag n)).cylinderEvents_of_dependsOn (fun _ _ hEq => hEq _ hnOut)
    have hFar : MeasurableSet[outside Λ] (plus (diag n)) :=
      hBoolMeas (measurableSet_singleton true)
    have hbound := hΛ (plus (diag n)) hFar
    change |μ.real (plus 0 ∩ plus (diag n)) -
      μ.real (plus 0) * μ.real (plus (diag n))| ≤ ε / 2 at hbound
    rw [hMass (diag n)] at hbound
    rw [Real.dist_eq]
    exact hbound.trans_lt (half_lt_self hε)
  let indicator (A : Set ((Fin 2 → ℤ) → Bool)) : ((Fin 2 → ℤ) → Bool) → ℝ :=
    A.indicator 1
  have hIndInt {A : Set ((Fin 2 → ℤ) → Bool)} (hA : MeasurableSet A) :
      Integrable (indicator A) μ := (integrable_const (1 : ℝ)).indicator hA
  have hInd (i : Fin 2 → ℤ) (σ : (Fin 2 → ℤ) → Bool) :
      spin (σ i) = 2 * indicator (plus i) σ - 1 := by
    cases hσ : σ i <;> norm_num [spin, indicator, plus, hσ]
  have hMean : (∫ σ, spin (σ 0) ∂μ) = 2 * μ.real (plus 0) - 1 := by
    simp_rw [hInd]
    rw [integral_sub ((hIndInt (hMeas 0)).const_mul 2) (integrable_const (1 : ℝ)),
      integral_const_mul]
    simp [indicator, integral_indicator_one (hMeas 0)]
  have hProd (i : Fin 2 → ℤ) : (∫ σ, spin (σ 0) * spin (σ i) ∂μ) =
      4 * μ.real (plus 0 ∩ plus i) - 4 * μ.real (plus 0) + 1 := by
    have hIdentity (σ : (Fin 2 → ℤ) → Bool) :
        spin (σ 0) * spin (σ i) = 4 * indicator (plus 0 ∩ plus i) σ -
          2 * indicator (plus 0) σ - 2 * indicator (plus i) σ + 1 := by
      cases h₀ : σ 0 <;> cases hᵢ : σ i <;>
        norm_num [spin, indicator, plus, Set.indicator, h₀, hᵢ, Function.const]
    simp_rw [hIdentity]
    have hBoth := (hIndInt ((hMeas 0).inter (hMeas i))).const_mul 4
    have hFirst := (hIndInt (hMeas 0)).const_mul 2
    have hSecond := (hIndInt (hMeas i)).const_mul 2
    have hSplit := integral_add ((hBoth.sub hFirst).sub hSecond) (integrable_const (1 : ℝ))
    simp only [Pi.sub_apply] at hSplit
    rw [hSplit]
    have hSub := integral_sub (hBoth.sub hFirst) hSecond
    simp only [Pi.sub_apply] at hSub
    rw [hSub, integral_sub hBoth hFirst]
    simp only [integral_const_mul, indicator, integral_indicator_one ((hMeas 0).inter (hMeas i)),
      integral_indicator_one (hMeas 0), integral_indicator_one (hMeas i), hMass i,
      integral_const, probReal_univ, one_smul]
    ring
  change Tendsto (fun n => ∫ σ, spin (σ 0) * spin (σ (diag n)) ∂μ) atTop
    (𝓝 ((∫ σ, spin (σ 0) ∂μ) ^ 2))
  simp_rw [hMean, hProd]
  have hLimit : 4 * (μ.real (plus 0) * μ.real (plus 0)) -
      4 * μ.real (plus 0) + 1 = (2 * μ.real (plus 0) - 1) ^ 2 := by ring
  rw [← hLimit]
  exact ((hEvent.const_mul 4).sub_const (4 * μ.real (plus 0))).add_const 1

end Coelestis.CriticalPhenomena
