import Coelestis.ExcitedStates.LandauZenerExact
import Coelestis.QuantumFieldTheory.SchwingerDiracMode
import Coelestis.QuantumFieldTheory.SchwingerPositiveEnergyWeight
import Coelestis.QuantumFieldTheory.SchwingerTransverseGrid

/-!
# QF-130 · Constant-field spinor scattering occupation

In natural units, on a two-component Dirac block with real transverse mass M,
the Hamiltonian has entries `[[p(t), M], [M, −p(t)]]` with `p(t) = k + bt` and `b > 0`.
Incoming negative energy means that the positive-band weight tends to zero
as time tends to negative infinity. Centering the crossing gives the Landau–Zener system.
Its exact scattering result yields the outgoing positive-band weight
`exp(−π M²/b)` for every normalized incoming solution. Such solutions
exist for every longitudinal momentum and transverse mass. The modeled
independent-mode grid then gives the vacuum-decay series when its occupation
is taken from this scattering limit. The many-body persistence product and
spin multiplicity are those of the existing grid model. The result concerns
the squared modulus, without phase or renormalized effective-action matching.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Constant-field two-component Dirac equations with uncentered kinetic momentum. -/
def IsSchwingerDiracMode (b k M : ℝ) (u v : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt u (-Complex.I * ((↑(k + b * t) : ℂ) * u t + M * v t)) t ∧
    HasDerivAt v (-Complex.I * ((M : ℂ) * u t - ↑(k + b * t) * v t)) t

open Coelestis.ExcitedStates

private theorem schwinger_mode_center (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v) :
    IsLandauZenerSolution 1 (2 * b) M (fun t => u (t - k / b)) (fun t => v (t - k / b)) := by
  intro t
  obtain ⟨hu, hv⟩ := schwinger_centered_spinor_system b k M hb u v
    (fun t => (hMode t).1) (fun t => (hMode t).2) t
  constructor
  · refine hu.congr_deriv ?_
    push_cast
    ring
  · refine hv.congr_deriv ?_
    push_cast
    ring

private theorem schwinger_mode_norm (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1) (t : ℝ) :
    Complex.normSq (u t) + Complex.normSq (v t) = 1 := by
  have h := landauZener_norm_conserved (schwinger_mode_center b k M hb u v hMode)
    (k / b) (t + k / b)
  simpa only [add_sub_cancel_right, sub_self, Complex.sq_norm, hNorm] using h

private theorem schwinger_weight_swap (p M : ℝ) (u v : ℂ) :
    schwingerPositiveEnergyWeight (-p) M v u = schwingerPositiveEnergyWeight p M u v := by
  unfold schwingerPositiveEnergyWeight
  dsimp only
  simp only [neg_sq, neg_div, sub_neg_eq_add, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]
  ring

private theorem schwinger_incoming_weight_iff (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)) atBot (𝓝 0) ↔
      Tendsto v atBot (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => -(k + b * t)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp
      (tendsto_atBot_add_const_left _ k (tendsto_id.const_mul_atBot hb))
  have hDiff :
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) -
        Complex.normSq (v t)) atBot (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hp :
      Tendsto (fun t => 2 * |M| / -(k + b * t)) atBot (𝓝 0))
    filter_upwards [hp.eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, ← schwinger_weight_swap]
    exact schwinger_positive_energy_weight_error (-(k + b * t)) M ht (v t) (u t)
      (by rw [add_comm, hNorm])
  constructor
  · intro hIncoming
    have hSq := hIncoming.sub hDiff
    simp only [sub_zero, sub_sub_cancel] at hSq
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, ← Complex.norm_def]
      using (Real.continuous_sqrt.tendsto 0).comp hSq
  · intro hLower
    have hSq := (Complex.continuous_normSq.tendsto 0).comp hLower
    simpa only [Function.comp_def, Complex.normSq_zero, zero_add, sub_add_cancel]
      using hDiff.add hSq

/-- A normalized incoming negative-energy Dirac mode has the Schwinger outgoing
positive-energy occupation. -/
theorem schwinger_dirac_scattering_occupation (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIncoming : Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atBot (𝓝 0)) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atTop (𝓝 (Real.exp (-Real.pi * M ^ 2 / b))) := by
  have hUnit := schwinger_mode_norm b k M hb u v hMode hNorm
  have hLower := (schwinger_incoming_weight_iff b k M hb u v hUnit).mp hIncoming
  have hS : 0 < 2 * b := by positivity
  have hShiftL : Tendsto (fun t : ℝ => t - k / b) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atBot_add_const_right atBot (-(k / b)) tendsto_id
  have hCut := (landauZener_survival_exact one_pos hS.ne'
    (schwinger_mode_center b k M hb u v hMode)
    (by simpa only [Complex.sq_norm] using hUnit (0 - k / b))
    (hLower.comp hShiftL)).2
  have hShiftR : Tendsto (fun t : ℝ => t + k / b) atTop atTop :=
    tendsto_atTop_add_const_right atTop (k / b) tendsto_id
  have hExponent : -(2 * Real.pi * M ^ 2 / (1 * |2 * b|)) = -Real.pi * M ^ 2 / b := by
    rw [abs_of_pos hS]
    field_simp [hb.ne']
  apply schwinger_positive_energy_weight_tendsto b k M hb u v hUnit
  simpa only [Function.comp_def, add_sub_cancel_right, Complex.sq_norm, hExponent]
    using hCut.comp hShiftR

/-- For every longitudinal momentum and transverse mass there is a normalized
Dirac mode with the incoming negative-energy boundary condition. -/
theorem schwinger_dirac_exists_incoming (b k M : ℝ) (hb : 0 < b) :
    ∃ u v : ℝ → ℂ, IsSchwingerDiracMode b k M u v ∧
      Complex.normSq (u 0) + Complex.normSq (v 0) = 1 ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
        atBot (𝓝 0) := by
  have hS : 0 < 2 * b := by positivity
  obtain ⟨u, v, hSol, hNorm, hIn⟩ :=
    landauZener_exists_scattering (hbar := 1) (alpha := 2 * b) (V := M) one_ne_zero hS.ne'
  have hUnit (t : ℝ) : Complex.normSq (u t) + Complex.normSq (v t) = 1 := by
    simpa only [Complex.sq_norm] using (landauZener_norm_conserved hSol 0 t).trans hNorm
  let u' (t : ℝ) := u (t + k / b)
  let v' (t : ℝ) := v (t + k / b)
  have hMode : IsSchwingerDiracMode b k M u' v' := by
    intro t
    have hShift : HasDerivAt (fun s : ℝ => s + k / b) 1 t :=
      (hasDerivAt_id t).add_const (k / b)
    have hMomentum : (↑(2 * b) : ℂ) * (↑(t + k / b) : ℂ) / 2 = ↑(k + b * t) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      congr 1
      field_simp [hb.ne']
      ring
    obtain ⟨hu, hv⟩ := hSol (t + k / b)
    simpa only [Function.comp_def, one_smul, Complex.ofReal_one, div_one, hMomentum]
      using And.intro (hu.scomp t hShift) (hv.scomp t hShift)
  refine ⟨u', v', hMode, hUnit _, (schwinger_incoming_weight_iff b k M hb u' v'
    (fun t => hUnit (t + k / b))).mpr ?_⟩
  exact hIn.comp (tendsto_atBot_add_const_right atBot (k / b) tendsto_id)

/-- In the independent-mode grid, any occupation obtained as the outgoing
positive-energy weight of an incoming Dirac mode yields the vacuum-decay series. -/
theorem schwinger_scattering_grid_vacuum_decay (b m L : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hL : 0 < L) (occupation : ℝ → ℝ → ℝ)
    (hScattering : ∀ px py : ℝ, ∃ (k : ℝ) (u v : ℝ → ℂ),
      IsSchwingerDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) u v ∧
      Complex.normSq (u 0) + Complex.normSq (v 0) = 1 ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t)
        (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) (u t) (v t)) atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t)
        (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) (u t) (v t)) atTop (𝓝 (occupation px py))) :
    Tendsto (fun n : ℕ => (2 / (L * (2 * Real.pi) ^ 2)) *
      (∫ p : ℝ × ℝ,
        -Real.log ((1 - occupation (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)) ^
          (schwingerLongitudinalBins b L ((n : ℝ) + 1)).card) / ((n : ℝ) + 1)))
      atTop (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  have hOccupation (px py : ℝ) : occupation px py = schwingerModeOccupation b m px py := by
    obtain ⟨k, u, v, hMode, hNorm, hIn, hOut⟩ := hScattering px py
    have hExact := schwinger_dirac_scattering_occupation b k
      (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) hb u v hMode hNorm hIn
    rw [Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + px ^ 2 + py ^ 2)] at hExact
    exact tendsto_nhds_unique hOut hExact
  simpa only [hOccupation] using schwinger_grid_vacuum_decay b m L hb hm hL

end Coelestis.QuantumFieldTheory
