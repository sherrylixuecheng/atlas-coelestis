import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.LocalExtr
import QM.ManyBody.HomogeneousInteraction

/-!
# QM-05 extension · Virial theorem by dilation (Fock's scaling argument)

**Theory.** Dilate a trial state uniformly, `ψ_γ(x) = γ^{n/2} ψ(γ x)` with `γ > 0` (`n` the
configuration-space dimension), so the norm is unchanged. The kinetic energy scales as
`T(γ) = γ² T`, and the expectation of a potential homogeneous of degree `k`
(`V(γ x) = γ^k V(x)`) scales as `V(γ) = γ^{-k} V`. If the energy profile
`E(γ) = γ² T + γ^{-k} V` is stationary at `γ = 1`, its derivative `2T − kV` vanishes: `2T = kV`
and `E(1) = (1 + k/2) V`. A minimizer over a dilation-closed trial set (for example the exact
ground state, or a variational optimum over a family closed under dilations) gives such a
stationary point.

**Exponent convention.** `k` is the homogeneity degree of the potential, as in the parent QM-05
(`2⟨T⟩ = k⟨V⟩`, Coulomb `k = −1`). The potential expectation therefore carries the factor
`γ^{-k}` (real power `Real.rpow`), so the Coulomb expectation scales as `γ¹`, matching lean_dft's
`FormState.interaction_scale`. If instead one writes `V(γ) = γ^s V`, the result reads
`2T = −sV`; `s = −k`.

**Setting and assumptions.** Real numbers `T`, `V`, `k`, with no sign restrictions; the profile
`dilationEnergy T V k γ = γ ^ 2 * T + γ ^ (-k) * V`. Stationarity is the explicit hypothesis
`HasDerivAt (dilationEnergy T V k) 0 1`; minimality is either `IsLocalMin` at `1` or the
hypothesis that `γ = 1` minimizes the profile over all `γ > 0`. In the scaling-family form,
abstract energies `Tf γ`, `Vf γ` of the dilated states are given, and the two scaling laws
`Tf γ = γ² Tf 1`, `Vf γ = γ^{-k} Vf 1` for `γ > 0` are explicit hypotheses. The formulas in terms
of the energy alone (`T = k/(2+k) E`, `V = 2/(2+k) E`) assume `k ≠ −2`.

**Concrete case.** For lean_dft's normalized fermionic `H¹` states (`FormState`) with a
degree-minus-one pair kernel (`PairKernel`, for example Coulomb), the scaling laws are lean_dft's
`FormState.kinetic_scale` and `FormState.interaction_scale` (DF-08). If the state minimizes
kinetic plus pair interaction among its own dilations, then `2T = −W` and `T + W = W / 2`. The
minimality is a hypothesis: for a purely repulsive kernel with `T > 0` no such state exists, so
the corollary has content for attractive or sign-changing degree-minus-one kernels.

**Results.**
1. `hasDerivAt_dilationEnergy_one`: `E'(1) = 2T − kV`.
2. `virial_of_stationary`, `virial_energy_of_stationary`: stationarity gives `2T = kV` and
   `T + V = (1 + k/2) V`; `virial_kinetic_of_stationary`, `virial_potential_of_stationary`
   give `T` and `V` in terms of `E = T + V` for `k ≠ −2`.
3. `stationary_of_isLocalMin`, `isLocalMin_of_dilation_minimizer`: a minimum over `γ > 0`
   (or a local minimum) at `γ = 1` is a stationary point.
4. `virial_of_dilation_minimizer`, `virial_of_scaling_family`: the minimizer forms.
5. `virial_pair_kernel_of_dilation_minimizer`: the lean_dft degree-minus-one case.

**Not covered.** The honest scope is "stationary under dilation". This file does not prove that
an eigenfunction of the unbounded Schrödinger operator `−Δ/2 + V` is stationary under dilation
(that needs the eigenfunction in the domain of the dilation generator and the differentiability of
`γ ↦ ⟨ψ_γ, H ψ_γ⟩`), the existence of a minimizer, the scaling laws for a general homogeneous
potential beyond lean_dft's pair kernels, external (nuclear) potentials, boundary terms for
confined systems, or the commutator route of the parent QM-05 (`Coelestis/QuantumFoundations/Virial.lean`),
which is not imported. Source to be checked: Fock's 1930 note on the virial theorem.

Catalogue id: QM-29 (extension of QM-05). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

/-- Energy of the dilated state `ψ_γ`: kinetic part `γ² T`, potential of homogeneity degree `k`
contributing `γ^{-k} V` (real power). -/
noncomputable def dilationEnergy (T V k γ : ℝ) : ℝ := γ ^ 2 * T + γ ^ (-k) * V

/-- At `γ = 1` the profile is the undilated energy. -/
theorem dilationEnergy_one (T V k : ℝ) : dilationEnergy T V k 1 = T + V := by
  simp [dilationEnergy]

/-- The dilation derivative at `γ = 1` is `2T − kV`. -/
theorem hasDerivAt_dilationEnergy_one (T V k : ℝ) :
    HasDerivAt (dilationEnergy T V k) (2 * T - k * V) 1 := by
  have hPow : HasDerivAt (fun γ : ℝ => γ ^ 2) 2 1 := by
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  have hRpow : HasDerivAt (fun γ : ℝ => γ ^ (-k)) (-k) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := -k) (Or.inl one_ne_zero)
  have hSum := (hPow.mul_const T).fun_add (hRpow.mul_const V)
  have hFun : dilationEnergy T V k = fun γ : ℝ => γ ^ 2 * T + γ ^ (-k) * V := rfl
  rw [hFun]
  convert hSum using 1
  ring

/-- **Virial theorem from stationarity under dilation.** -/
theorem virial_of_stationary {T V k : ℝ} (hStat : HasDerivAt (dilationEnergy T V k) 0 1) :
    2 * T = k * V := by
  have hUniq := (hasDerivAt_dilationEnergy_one T V k).unique hStat
  linarith

/-- At a dilation-stationary point the energy is `(1 + k/2) V`. -/
theorem virial_energy_of_stationary {T V k : ℝ} (hStat : HasDerivAt (dilationEnergy T V k) 0 1) :
    T + V = (1 + k / 2) * V := by
  have hVir := virial_of_stationary hStat
  have hT : T = k * V / 2 := by linarith
  rw [hT]
  ring

/-- At a dilation-stationary point with `k ≠ −2`, the kinetic energy is `k/(2+k)` of the energy. -/
theorem virial_kinetic_of_stationary {T V k : ℝ} (hk : k ≠ -2)
    (hStat : HasDerivAt (dilationEnergy T V k) 0 1) :
    T = k / (2 + k) * (T + V) := by
  have hVir := virial_of_stationary hStat
  have hDen : (2 + k) ≠ 0 := by
    intro hZero
    exact hk (by linarith)
  rw [div_mul_eq_mul_div, eq_div_iff hDen]
  linear_combination hVir

/-- At a dilation-stationary point with `k ≠ −2`, the potential energy is `2/(2+k)` of the energy. -/
theorem virial_potential_of_stationary {T V k : ℝ} (hk : k ≠ -2)
    (hStat : HasDerivAt (dilationEnergy T V k) 0 1) :
    V = 2 / (2 + k) * (T + V) := by
  have hVir := virial_of_stationary hStat
  have hDen : (2 + k) ≠ 0 := by
    intro hZero
    exact hk (by linarith)
  rw [div_mul_eq_mul_div, eq_div_iff hDen]
  linear_combination -hVir

/-- A local minimum of the dilation profile at `γ = 1` is a stationary point. -/
theorem stationary_of_isLocalMin {T V k : ℝ} (hMin : IsLocalMin (dilationEnergy T V k) 1) :
    HasDerivAt (dilationEnergy T V k) 0 1 := by
  have hDeriv := hasDerivAt_dilationEnergy_one T V k
  have hZero := hMin.hasDerivAt_eq_zero hDeriv
  rw [hZero] at hDeriv
  exact hDeriv

/-- Minimality among all dilations `γ > 0` is a local minimum at `γ = 1`. -/
theorem isLocalMin_of_dilation_minimizer {T V k : ℝ}
    (hMin : ∀ γ : ℝ, 0 < γ → dilationEnergy T V k 1 ≤ dilationEnergy T V k γ) :
    IsLocalMin (dilationEnergy T V k) 1 := by
  have hOn : IsMinOn (dilationEnergy T V k) (Set.Ioi 0) 1 :=
    isMinOn_iff.mpr fun γ hγ => hMin γ hγ
  exact hOn.isLocalMin (Ioi_mem_nhds zero_lt_one)

/-- **Virial theorem by dilation.** If the undilated state minimizes the energy among its
dilations, then `2T = kV` and `T + V = (1 + k/2) V`. -/
theorem virial_of_dilation_minimizer {T V k : ℝ}
    (hMin : ∀ γ : ℝ, 0 < γ → dilationEnergy T V k 1 ≤ dilationEnergy T V k γ) :
    2 * T = k * V ∧ T + V = (1 + k / 2) * V := by
  have hStat := stationary_of_isLocalMin (isLocalMin_of_dilation_minimizer hMin)
  exact ⟨virial_of_stationary hStat, virial_energy_of_stationary hStat⟩

/-- **Scaling-family form.** Energies `Tf γ`, `Vf γ` of the dilated states obeying
`Tf γ = γ² Tf 1` and `Vf γ = γ^{-k} Vf 1` for `γ > 0`, with `γ = 1` minimizing `Tf + Vf` over
`γ > 0`, satisfy `2 Tf 1 = k Vf 1` and `Tf 1 + Vf 1 = (1 + k/2) Vf 1`. -/
theorem virial_of_scaling_family {Tf Vf : ℝ → ℝ} {k : ℝ}
    (hT : ∀ γ : ℝ, 0 < γ → Tf γ = γ ^ 2 * Tf 1)
    (hV : ∀ γ : ℝ, 0 < γ → Vf γ = γ ^ (-k) * Vf 1)
    (hMin : ∀ γ : ℝ, 0 < γ → Tf 1 + Vf 1 ≤ Tf γ + Vf γ) :
    2 * Tf 1 = k * Vf 1 ∧ Tf 1 + Vf 1 = (1 + k / 2) * Vf 1 := by
  refine virial_of_dilation_minimizer fun γ hγ => ?_
  have hLe := hMin γ hγ
  rw [hT γ hγ, hV γ hγ] at hLe
  rw [dilationEnergy_one]
  exact hLe

open QM.ManyBody.CoordinateScaling in
/-- **Degree-minus-one pair interaction (Coulomb type).** A lean_dft `FormState` minimizing
kinetic plus pair interaction among its own dilations satisfies `2T = −W` and `T + W = W/2`. -/
theorem virial_pair_kernel_of_dilation_minimizer {d N : ℕ} (s : FormState d N)
    (w : PairKernel d)
    (hMin : ∀ (γ : ℝ) (hγ : 0 < γ),
      s.kinetic + s.interaction w ≤ (s.scale hγ).kinetic + (s.scale hγ).interaction w) :
    2 * s.kinetic = -s.interaction w ∧ s.kinetic + s.interaction w = s.interaction w / 2 := by
  have hVir := virial_of_dilation_minimizer (T := s.kinetic) (V := s.interaction w) (k := -1)
    fun γ hγ => by
      have hLe := hMin γ hγ
      rw [s.kinetic_scale hγ, s.interaction_scale w hγ] at hLe
      rw [dilationEnergy_one]
      simpa [dilationEnergy] using hLe
  obtain ⟨hTwice, _⟩ := hVir
  constructor <;> linarith

end Coelestis.QuantumFoundations
