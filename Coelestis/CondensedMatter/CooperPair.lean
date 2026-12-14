import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CD-05 · Cooper instability (proof)

Proofs of the statements in `CoelestisStatements/CondensedMatter/CooperPair.lean`, under the
same names. Catalogue id CD-05. The setting, the assumptions and what is not covered are
described in the statement file.

**Proof sketch.** For `E < 0` the integrand `1/(2ξ − E)` is continuous and positive on
`[0, ħω_D]` with antiderivative `½ log(2ξ − E)`, so the fundamental theorem of calculus gives
`½ log((2ħω_D − E)/(−E))`. The pair equation then reads `log((2ħω_D − E)/(−E)) = 2/(N₀V)`, that is
`(2ħω_D − E)/(−E) = e^{2/(N₀V)}`, which is linear in `1/E` and has the single solution
`E = −2ħω_D/(e^{2/(N₀V)} − 1)`; it is negative because `e^{2/(N₀V)} > 1` for `N₀V > 0`.
Only Mathlib is used (interval integrals, `Real.log`, `Real.exp`).
-/

namespace Coelestis.CondensedMatter

/-- Cooper's pair integral `∫₀^{ħω_D} dξ / (2ξ − E)`: the sum `Σ_k 1/(2ξ_k − E)` over pair states
in the shell `0 ≤ ξ ≤ ħω_D` above the Fermi level, divided by the constant density of states `N₀`.
Here `ωD` stands for the energy `ħω_D` and `E` is the pair energy measured from `2E_F`. -/
noncomputable def cooperIntegral (ωD E : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..ωD, 1 / (2 * ξ - E)

/-- Cooper's bound-pair energy `E = −2ħω_D / (e^{2/(N₀V)} − 1)`, measured from `2E_F`. -/
noncomputable def cooperEnergy (N₀ V ωD : ℝ) : ℝ := -2 * ωD / (Real.exp (2 / (N₀ * V)) - 1)

/-- The pair integral in closed form: for `ħω_D ≥ 0` and a bound-state energy `E < 0`,
`∫₀^{ħω_D} dξ/(2ξ − E) = ½ log((2ħω_D − E)/(−E))`. -/
theorem cooperIntegral_eq {ωD E : ℝ} (hω : 0 ≤ ωD) (hE : E < 0) :
    cooperIntegral ωD E = Real.log ((2 * ωD - E) / (-E)) / 2 := by
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) ωD, 0 < 2 * x - E := by
    intro x hx
    rw [Set.uIcc_of_le hω] at hx
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) ωD,
      HasDerivAt (fun ξ => Real.log (2 * ξ - E) / 2) (1 / (2 * x - E)) x := by
    intro x hx
    have h1 : HasDerivAt (fun ξ => 2 * ξ - E) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const E
    have h2 := (h1.log (hpos x hx).ne').div_const 2
    convert h2 using 1
    field_simp [(hpos x hx).ne']
  have hcont : ContinuousOn (fun ξ : ℝ => 1 / (2 * ξ - E)) (Set.uIcc 0 ωD) := by
    apply ContinuousOn.div continuousOn_const (((continuous_const.mul continuous_id).sub continuous_const).continuousOn)
    intro x hx; exact (hpos x hx).ne'
  unfold cooperIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hE' : 0 < -E := by linarith
  have h2 : 0 < 2 * ωD - E := by linarith
  rw [Real.log_div h2.ne' hE'.ne']
  simp only [mul_zero, zero_sub]
  ring

/-- For `N₀ > 0`, `V > 0`, `ħω_D > 0` Cooper's energy lies below `2E_F`. -/
theorem cooperEnergy_neg {N₀ V ωD : ℝ} (hN : 0 < N₀) (hV : 0 < V) (hω : 0 < ωD) :
    cooperEnergy N₀ V ωD < 0 := by
  unfold cooperEnergy
  have : 1 < Real.exp (2 / (N₀ * V)) := Real.one_lt_exp_iff.mpr (by positivity)
  apply div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Cooper's energy solves the bound-pair equation `N₀ V ∫₀^{ħω_D} dξ/(2ξ − E) = 1`. -/
theorem cooper_bound_pair {N₀ V ωD : ℝ} (hN : 0 < N₀) (hV : 0 < V) (hω : 0 < ωD) :
    N₀ * V * cooperIntegral ωD (cooperEnergy N₀ V ωD) = 1 := by
  rw [cooperIntegral_eq hω.le (cooperEnergy_neg hN hV hω)]
  have hx : 1 < Real.exp (2 / (N₀ * V)) := Real.one_lt_exp_iff.mpr (by positivity)
  have hd : Real.exp (2 / (N₀ * V)) - 1 ≠ 0 := by linarith
  have key : (2 * ωD - cooperEnergy N₀ V ωD) / (-cooperEnergy N₀ V ωD) =
      Real.exp (2 / (N₀ * V)) := by
    unfold cooperEnergy
    field_simp
    ring
  rw [key, Real.log_exp]
  field_simp

/-- Every bound-state solution `E < 0` of the pair equation is Cooper's energy
`−2ħω_D / (e^{2/(N₀V)} − 1)`. -/
theorem cooper_eq_cooperEnergy {N₀ V ωD E : ℝ} (hN : 0 < N₀) (hV : 0 < V) (hω : 0 < ωD)
    (hE : E < 0) (hpair : N₀ * V * cooperIntegral ωD E = 1) :
    E = cooperEnergy N₀ V ωD := by
  rw [cooperIntegral_eq hω.le hE] at hpair
  have hNV : 0 < N₀ * V := mul_pos hN hV
  have hlog : Real.log ((2 * ωD - E) / (-E)) = 2 / (N₀ * V) := by
    field_simp; linarith
  have hE' : 0 < -E := by linarith
  have hr : 0 < (2 * ωD - E) / (-E) := div_pos (by linarith) hE'
  have hexp : Real.exp (2 / (N₀ * V)) = (2 * ωD - E) / (-E) := by
    rw [← hlog, Real.exp_log hr]
  unfold cooperEnergy
  rw [hexp]
  have hE0 : E ≠ 0 := hE.ne
  have : (2 * ωD - E) / -E - 1 = 2 * ωD / (-E) := by
    field_simp; ring
  rw [this]
  field_simp

/-- **Cooper instability.** With constant density of states `N₀ > 0` on the shell
`[0, ħω_D]`, `ħω_D > 0`, an attraction `−V` of any strength `V > 0` gives exactly one bound pair
energy `E < 0` solving `N₀ V ∫₀^{ħω_D} dξ/(2ξ − E) = 1`. -/
theorem cooper_instability {N₀ ωD : ℝ} (hN : 0 < N₀) (hω : 0 < ωD) :
    ∀ V : ℝ, 0 < V → ∃! E : ℝ, E < 0 ∧ N₀ * V * cooperIntegral ωD E = 1 := by
  intro V hV
  exact ⟨cooperEnergy N₀ V ωD, ⟨cooperEnergy_neg hN hV hω, cooper_bound_pair hN hV hω⟩,
    fun E hE => cooper_eq_cooperEnergy hN hV hω hE.1 hE.2⟩

end Coelestis.CondensedMatter
