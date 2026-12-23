import Coelestis.SolidState.GruneisenRelation

/-!
# Tests for the finite-mode Grüneisen relation

* Known answers: a power-law mode `ω(V) = a V^(−γ)` has mode Grüneisen parameter exactly `γ`
  (`modeGruneisen_powerLaw`); with a single such mode the weighted parameter is `Γ = γ` at every
  positive temperature (`gruneisen_powerLaw_mode`), so `(∂P/∂T)_V = γ C_V / V`
  (`thermalPressure_powerLaw_mode`).
* Non-vacuity of the branch theorem: one volume-independent mode, `F₀(V) = V²/2 − V`, external
  pressure `p = 0` and the constant branch `V(T) = 1` satisfy every hypothesis of
  `gruneisen_relation`, including `K_T > 0` (`gruneisen_relation_witness`). This witness is
  degenerate on the thermal side (Γ = 0, no expansion); it shows the hypotheses are consistent,
  not a realistic solid. The numerical value 3.746577 of gap audit E §3.5(d) is not checked here.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.SolidState.Test

open Coelestis.SolidState
open Stoodfast.Physics.StatMech.Oscillator (einsteinFn einsteinFn_pos)

/-- A power-law mode `ω(V) = a V^(−γ)` has mode Grüneisen parameter `γ`. -/
private theorem modeGruneisen_powerLaw {a γ V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    modeGruneisen (fun (_ : Fin 1) (V' : ℝ) => a * V' ^ (-γ)) V 0 = γ := by
  have hd : deriv (fun V' : ℝ => a * V' ^ (-γ)) V = a * (-γ * V ^ (-γ - 1)) :=
    ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hV.ne')).const_mul a).deriv
  have hpow : 0 < V ^ (-γ) := Real.rpow_pos_of_pos hV _
  have hA : a * V ^ (-γ) ≠ 0 := (mul_pos ha hpow).ne'
  show -V * deriv (fun V' : ℝ => a * V' ^ (-γ)) V / (a * V ^ (-γ)) = γ
  rw [hd, Real.rpow_sub_one hV.ne', div_eq_iff hA]
  rw [show -V * (a * (-γ * (V ^ (-γ) / V))) = γ * (a * V ^ (-γ)) * (V / V) by ring,
    div_self hV.ne', mul_one]

/-- With a single power-law mode, the weighted Grüneisen parameter is `Γ = γ`. -/
private theorem gruneisen_powerLaw_mode {ħ k a γ T V : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (ha : 0 < a)
    (hT : 0 < T) (hV : 0 < V) :
    qhGruneisen ħ k (fun (_ : Fin 1) (V' : ℝ) => a * V' ^ (-γ)) T V = γ := by
  have hc : 0 < modeHeatCapacity ħ k (fun (_ : Fin 1) (V' : ℝ) => a * V' ^ (-γ)) T V 0 := by
    have hx : 0 < ħ * (a * V ^ (-γ)) / (k * T) := by
      have hpow : 0 < V ^ (-γ) := Real.rpow_pos_of_pos hV _
      positivity
    show 0 < k * einsteinFn (ħ * (a * V ^ (-γ)) / (k * T))
    exact mul_pos hk (einsteinFn_pos hx)
  unfold qhGruneisen qhHeatCapacity
  rw [Fin.sum_univ_one, Fin.sum_univ_one, modeGruneisen_powerLaw ha hV]
  exact mul_div_cancel_right₀ γ hc.ne'

/-- Known answer for the thermal-pressure coefficient of a single power-law mode:
`(∂P/∂T)_V = γ C_V / V`. -/
private theorem thermalPressure_powerLaw_mode {ħ k a γ T V : ℝ} (hħ : 0 < ħ) (hk : 0 < k)
    (ha : 0 < a) (hT : 0 < T) (hV : 0 < V) :
    HasDerivAt
      (fun T' => qhPressure ħ k (fun _ => 0) (fun (_ : Fin 1) (V' : ℝ) => a * V' ^ (-γ)) T' V)
      (γ * qhHeatCapacity ħ k (fun (_ : Fin 1) (V' : ℝ) => a * V' ^ (-γ)) T V / V) T := by
  have h := thermalPressure_eq_gruneisen_mul_heatCapacity (F₀ := fun _ => 0)
    (ω := fun (_ : Fin 1) (V' : ℝ) => a * V' ^ (-γ)) hħ hk hT hV
    (fun _ => mul_pos ha (Real.rpow_pos_of_pos hV _))
    (fun _ => ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hV.ne')).const_mul a).differentiableAt)
    (differentiableAt_const _)
  rwa [gruneisen_powerLaw_mode hħ hk ha hT hV] at h

/-- `F₀(V) = V²/2 − V` has derivative `V − 1`. -/
private lemma hasDerivAt_quadStatic (x : ℝ) :
    HasDerivAt (fun V : ℝ => V * V / 2 - V) (x - 1) x :=
  ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub (hasDerivAt_id' x)).congr_deriv
    (by ring)

/-- With one volume-independent mode, `F(T, ·)` is `F₀` plus a constant. -/
private lemma hasDerivAt_witnessFreeEnergy (T x : ℝ) :
    HasDerivAt (qhFreeEnergy 1 1 (fun V : ℝ => V * V / 2 - V) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) T)
      (x - 1) x :=
  (hasDerivAt_quadStatic x).add_const
    (∑ _i : Fin 1, ((1 : ℝ) * 1 / 2 + 1 * T * Real.log (1 - Real.exp (-(1 * 1) / (1 * T)))))

private lemma deriv_witnessFreeEnergy (T : ℝ) :
    deriv (qhFreeEnergy 1 1 (fun V : ℝ => V * V / 2 - V) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) T) =
      fun x => x - 1 :=
  funext fun x => (hasDerivAt_witnessFreeEnergy T x).deriv

/-- Non-vacuity witness: all hypotheses of `gruneisen_relation` hold together. -/
private theorem gruneisen_relation_witness :
    volumetricExpansion (fun _ : ℝ => (1 : ℝ)) 1 =
      qhGruneisen 1 1 (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) 1 1 *
          qhHeatCapacity 1 1 (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) 1 1 /
        (1 * qhBulkModulus 1 1 (fun V : ℝ => V * V / 2 - V)
          (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) 1 1) := by
  have hF₀deriv : deriv (fun V : ℝ => V * V / 2 - V) = fun x => x - 1 :=
    funext fun x => (hasDerivAt_quadStatic x).deriv
  have hStable : 0 < qhBulkModulus 1 1 (fun V : ℝ => V * V / 2 - V)
      (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) 1 1 := by
    rw [qhBulkModulus, deriv_witnessFreeEnergy, ((hasDerivAt_id' (1 : ℝ)).sub_const 1).deriv]
    norm_num
  exact gruneisen_relation (p := 0) (U := Set.Ioi 0)
    (F₀ := fun V : ℝ => V * V / 2 - V) (ω := fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ))
    (Vb := fun _ : ℝ => (1 : ℝ)) one_pos one_pos one_pos one_pos isOpen_Ioi
    (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.2 one_pos)
    (fun _ _ _ => one_pos) (fun _ _ _ => differentiableAt_const _)
    (fun V _ => (hasDerivAt_quadStatic V).differentiableAt)
    (fun _ => by
      show DifferentiableAt ℝ (deriv fun _ : ℝ => (1 : ℝ)) 1
      rw [deriv_const']
      exact differentiableAt_const _)
    (by
      show DifferentiableAt ℝ (deriv fun V : ℝ => V * V / 2 - V) 1
      rw [hF₀deriv]
      exact ((hasDerivAt_id' (1 : ℝ)).sub_const 1).differentiableAt)
    (differentiableAt_const _)
    (Filter.Eventually.of_forall fun T => by
      show qhPressure 1 1 (fun V : ℝ => V * V / 2 - V) (fun (_ : Fin 1) (_ : ℝ) => (1 : ℝ)) T 1 = 0
      rw [qhPressure, deriv_witnessFreeEnergy]
      norm_num)
    hStable

end Coelestis.SolidState.Test
