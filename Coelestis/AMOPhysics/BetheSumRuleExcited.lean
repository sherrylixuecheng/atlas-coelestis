import Coelestis.AMOPhysics.BetheSumRule

/-!
# AM-17 · Bethe's leading logarithm for any S state from the double-commutator sum rule

**Theory.** Bethe's nonrelativistic Lamb-shift estimate (AM-17) writes the level shift of a state
`n` as `(2α/3π) ∑_m w_m log(K/|E_m − E_n|)` with weights `w_m = (E_m − E_n)|p_mn|²/(M c)²`, the
sum running over all states `m`, including lower ones (for 2s, the 1s channel has a negative
gap and a negative weight). The weights sum, by the double-commutator sum rule and the Coulomb
contact term, to `4 α² Z⁴ Ry / n³`, and the logarithms combine into `log(K/⟨E⟩)` with the
Bethe effective excitation energy `⟨E⟩ = exp(∑ w log|ΔE| / ∑ w)`.

`BetheSumRule.lean` derived this for a ground state only, from the positive-gap part of the sum
rule and with a positive total weight assumed (`hWeight`). This module removes both
restrictions:

* `bethe_leading_log_signed`: the log-combination for finitely many nonzero (signed) gaps and a
  nonzero total weight, with `|gap|` inside the logarithm.
* `bethe_weight_sum_of_contact_signed`: for any state `n` (no ground-state hypothesis), the
  signed weights over all channels with `E_m ≠ E_n` sum to `4 α² Z⁴ Ry / n³`.
* `bethe_leading_log_of_contact`: Bethe's leading-log formula for any state `n`; the total
  weight is now positive by the sum rule, given `Z ≠ 0`, so `hWeight` is no longer assumed.
* `bethe_s_state_leading_log_of_contact_of_ne_zero`: the ground-state theorem of
  `BetheSumRule.lean` with `hWeight` replaced by `Z ≠ 0`.

**Setting.** A finite (truncated) eigenbasis `ι` with energies `E`, `H = diag(E)`, and a
Hermitian momentum component `P`, as in `BetheSumRule.lean`.

**Assumptions kept.** The Coulomb contact value `hContact` (`½⟨n|[P,[H,P]]|n⟩ = 2πZαħ³cρ₀`) and
the S-state density at the origin `hDensity` (`ρ₀ = Z³/(π n³ a₀³)`), with `a₀ = ħ/(Mcα)` and
`Ry = α²Mc²/2`; a positive photon-energy cutoff. The identity `[p,[H,p]] = ħ²∇²V` cannot hold
for finite matrices, so the contact value stays a physical input.

**Not covered.** The continuum part of the hydrogen spectrum, the value of `|ψ_n(0)|²` from the
Coulomb eigenfunctions, the numerical Bethe logarithm, and relativistic corrections.

**Proof sketch.** Channels with `E_m = E_n` contribute zero to `∑_m (E_m − E_n)|P_mn|²`, so the
sum over `E_m ≠ E_n` equals the full double-commutator sum `Re[P,[H,P]]_nn / 2`. Then
`log(K/|g|) = log K − log|g|` and the weighted logs collapse as in AM-17.1.

Catalogue id: AM-17 (proposed AM-17.10–AM-17.13). Statement and proof written by Claude Opus 5.5
medium.
-/

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- **Signed Bethe log-combination.** For finitely many nonzero gaps (of either sign) and
weights with nonzero total equal to `4 α² Z⁴ Ry / n³`, the leading logarithms
`log(K/|gap|)` combine into `log(K/⟨E⟩)` with `⟨E⟩` the weighted geometric mean of `|gap|`. -/
theorem bethe_leading_log_signed {ι : Type*} [Fintype ι]
    (gap weight : ι → ℝ) (cutoff alpha Z rydberg n : ℝ)
    (hGap : ∀ i, gap i ≠ 0) (hCutoff : 0 < cutoff)
    (hWeight : ∑ i, weight i ≠ 0)
    (hSum : ∑ i, weight i = 4 * alpha ^ 2 * Z ^ 4 * rydberg / n ^ 3) :
    let effectiveGap := Real.exp ((∑ i, weight i * Real.log |gap i|) / (∑ i, weight i))
    2 * alpha / (3 * Real.pi) * (∑ i, weight i * Real.log (cutoff / |gap i|)) =
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / n ^ 3 *
        Real.log (cutoff / effectiveGap) := by
  dsimp only
  have hCollapse :
      (∑ i, weight i * Real.log (cutoff / |gap i|)) =
        (∑ i, weight i) * (Real.log cutoff -
          (∑ i, weight i * Real.log |gap i|) / (∑ i, weight i)) := by
    simp_rw [Real.log_div hCutoff.ne' (abs_ne_zero.mpr (hGap _)), mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mul_div_cancel₀ _ hWeight]
  rw [Real.log_div hCutoff.ne' (Real.exp_ne_zero _), Real.log_exp, hCollapse, hSum]
  ring

/-- **Signed Bethe weights of any state.** Without a ground-state hypothesis, the weights
`(E_m − E_n)|P_mn|²/(M c)²` over all channels with `E_m ≠ E_n` (lower channels contribute
negatively) sum to `4 α² Z⁴ Ry / n³`, given the contact and density inputs. -/
theorem bethe_weight_sum_of_contact_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι)
    (mass c ħ alpha Z rydberg nq rho0 a0 : ℝ)
    (hMass : 0 < mass) (hc : 0 < c) (hPlanck : 0 < ħ) (hAlpha : 0 < alpha) (hn : 0 < nq)
    (hContact : (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 =
      2 * Real.pi * Z * alpha * ħ ^ 3 * c * rho0)
    (hDensity : rho0 = Z ^ 3 / (Real.pi * nq ^ 3 * a0 ^ 3))
    (hBohr : a0 = ħ / (mass * c * alpha))
    (hRydberg : rydberg = alpha ^ 2 * mass * c ^ 2 / 2) :
    ∑ m : {m : ι // E m ≠ E n}, (E m - E n) * Complex.normSq (P m n) / (mass * c) ^ 2 =
      4 * alpha ^ 2 * Z ^ 4 * rydberg / nq ^ 3 := by
  have hAll : ∑ m : {m : ι // E m ≠ E n}, (E m - E n) * Complex.normSq (P m n) =
      ∑ m, (E m - E n) * Complex.normSq (P m n) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun m => E m ≠ E n) (fun m => by simp)
      (fun m => (E m - E n) * Complex.normSq (P m n))]
    refine Finset.sum_filter_of_ne fun m _ hNe => ?_
    intro hEq
    exact hNe (by rw [hEq, sub_self, zero_mul])
  rw [← Finset.sum_div, hAll, double_commutator_sum_rule_re E P hHerm n, hContact, hDensity,
    hBohr, hRydberg]
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hMass' := hMass.ne'
  have hc' := hc.ne'
  have hPlanck' := hPlanck.ne'
  have hAlpha' := hAlpha.ne'
  have hn' := hn.ne'
  field_simp
  ring

/-- **Bethe's leading logarithm for any state, from the sum rule.** For any state `n` of the
finite model, with all channels `E_m ≠ E_n`, signed weights `(E_m − E_n)|P_mn|²/(M c)²` and
`|E_m − E_n|` inside the logarithm, the contact and density inputs give the AM-17.1 formula. The
total weight is positive by the sum rule, so it is not assumed; `Z ≠ 0` suffices. -/
theorem bethe_leading_log_of_contact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι)
    (mass c ħ cutoff alpha Z rydberg nq rho0 a0 : ℝ)
    (hMass : 0 < mass) (hc : 0 < c) (hPlanck : 0 < ħ) (hAlpha : 0 < alpha) (hn : 0 < nq)
    (hCutoff : 0 < cutoff) (hZ : Z ≠ 0)
    (hContact : (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 =
      2 * Real.pi * Z * alpha * ħ ^ 3 * c * rho0)
    (hDensity : rho0 = Z ^ 3 / (Real.pi * nq ^ 3 * a0 ^ 3))
    (hBohr : a0 = ħ / (mass * c * alpha))
    (hRydberg : rydberg = alpha ^ 2 * mass * c ^ 2 / 2) :
    let gap := fun m : {m : ι // E m ≠ E n} => E m - E n
    let weight := fun m : {m : ι // E m ≠ E n} =>
      (E m - E n) * Complex.normSq (P m n) / (mass * c) ^ 2
    let effectiveGap := Real.exp ((∑ m, weight m * Real.log |gap m|) / (∑ m, weight m))
    2 * alpha / (3 * Real.pi) * (∑ m, weight m * Real.log (cutoff / |gap m|)) =
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / nq ^ 3 *
        Real.log (cutoff / effectiveGap) := by
  intro gap weight
  have hSum := bethe_weight_sum_of_contact_signed E P hHerm n mass c ħ alpha Z rydberg nq rho0
    a0 hMass hc hPlanck hAlpha hn hContact hDensity hBohr hRydberg
  have hRyd : 0 < rydberg := by rw [hRydberg]; positivity
  have hZ4 : 0 < Z ^ 4 := Even.pow_pos (by decide) hZ
  have hPos : 0 < 4 * alpha ^ 2 * Z ^ 4 * rydberg / nq ^ 3 := by positivity
  exact bethe_leading_log_signed gap weight cutoff alpha Z rydberg nq
    (fun m => sub_ne_zero.mpr m.2) hCutoff (hSum ▸ hPos.ne') hSum

/-- **AM-17.1 for a ground state with the total weight derived.** The ground-state theorem of
`BetheSumRule.lean` with its positivity hypothesis on the total Bethe weight replaced by
`Z ≠ 0`. -/
theorem bethe_s_state_leading_log_of_contact_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (P : Matrix ι ι ℂ) (hHerm : P.IsHermitian) (n : ι) (hGround : ∀ m, E n ≤ E m)
    (mass c ħ cutoff alpha Z rydberg nq rho0 a0 : ℝ)
    (hMass : 0 < mass) (hc : 0 < c) (hPlanck : 0 < ħ) (hAlpha : 0 < alpha) (hn : 0 < nq)
    (hCutoff : 0 < cutoff) (hZ : Z ≠ 0)
    (hContact : (matrixCommutator P (matrixCommutator (energyMatrix E) P) n n).re / 2 =
      2 * Real.pi * Z * alpha * ħ ^ 3 * c * rho0)
    (hDensity : rho0 = Z ^ 3 / (Real.pi * nq ^ 3 * a0 ^ 3))
    (hBohr : a0 = ħ / (mass * c * alpha))
    (hRydberg : rydberg = alpha ^ 2 * mass * c ^ 2 / 2) :
    let gap := fun m : {m : ι // E n < E m} => E m - E n
    let weight := fun m : {m : ι // E n < E m} =>
      (E m - E n) * Complex.normSq (P m n) / (mass * c) ^ 2
    let effectiveGap := Real.exp ((∑ m, weight m * Real.log (gap m)) / (∑ m, weight m))
    2 * alpha / (3 * Real.pi) * (∑ m, weight m * Real.log (cutoff / gap m)) =
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / nq ^ 3 *
        Real.log (cutoff / effectiveGap) := by
  have hSum := bethe_weight_sum_of_contact E P hHerm n hGround mass c ħ alpha Z rydberg nq rho0
    a0 hMass hc hPlanck hAlpha hn hContact hDensity hBohr hRydberg
  have hRyd : 0 < rydberg := by rw [hRydberg]; positivity
  have hZ4 : 0 < Z ^ 4 := Even.pow_pos (by decide) hZ
  have hPos : 0 < 4 * alpha ^ 2 * Z ^ 4 * rydberg / nq ^ 3 := by positivity
  exact bethe_s_state_leading_log_of_contact E P hHerm n hGround mass c ħ cutoff alpha Z rydberg
    nq rho0 a0 hMass hc hPlanck hAlpha hn hCutoff (hSum ▸ hPos) hContact hDensity hBohr hRydberg

end Coelestis.AMOPhysics
