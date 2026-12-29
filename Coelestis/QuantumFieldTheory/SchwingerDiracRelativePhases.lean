import Coelestis.QuantumFieldTheory.SchwingerFockCARAssembly

/-!
# Relative Dirac scattering phases and the finite Schwinger Fock gate (QF-25)

In a longitudinal field with sweep rate b > 0, reflect the time coordinate
of a normalized incoming two-component spinor about its kinetic-momentum
crossing. The reflected spinor with its lower component negated gives the
outgoing positive-energy state. Its conjugate orthogonal partner gives the
outgoing negative-energy state. These exact solutions fix a relative phase
convention. Conservation of two Wronskians gives the complex connection
coefficients from the components at the crossing, and the existing
Landau–Zener connection gives the positive-energy coefficient's modulus.

For a finite family of independent channels, these complex coefficients
determine the pair gate and its complex empty-state amplitude. Cohen and
McGady, arXiv:0807.1117, Sections II–III, supply the physical
vacuum-overlap and constant-field scattering setting. The reflection-fixed
coordinates are local to this proof. No comparison with an independently
phase-normalized adiabatic basis, continuum implementability or
renormalized effective action is claimed.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Reflection in the time of zero kinetic momentum. -/
noncomputable def schwingerDiracReflectTime (b k t : ℝ) : ℝ := -(2 * (k / b)) - t

/-- Amplitude of the outgoing negative-energy state in the reflected frame. -/
noncomputable def schwingerDiracRelativeAlpha (b k : ℝ) (u v : ℝ → ℂ) : ℂ :=
  2 * u (-k / b) * v (-k / b)

/-- Amplitude of the outgoing positive-energy state in the reflected frame. -/
noncomputable def schwingerDiracRelativeBeta (b k : ℝ) (u v : ℝ → ℂ) : ℂ :=
  ((Complex.normSq (u (-k / b)) - Complex.normSq (v (-k / b)) : ℝ) : ℂ)

open Coelestis.ExcitedStates

private theorem schwinger_phase_center (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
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

private theorem schwinger_phase_reflect (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v) :
    IsSchwingerDiracMode b k M (fun t => u (schwingerDiracReflectTime b k t))
      (fun t => -v (schwingerDiracReflectTime b k t)) := by
  intro t
  let r := schwingerDiracReflectTime b k
  have hr : HasDerivAt r (-1) t := by
    exact (hasDerivAt_id' t).const_sub (-(2 * (k / b)))
  have hmom : k + b * r t = -(k + b * t) := by
    dsimp [r, schwingerDiracReflectTime]
    field_simp [hb.ne']
    ring
  obtain ⟨hu, hv⟩ := hMode (r t)
  have hr' : ((k + b * r t : ℝ) : ℂ) = -((k + b * t : ℝ) : ℂ) := by
    exact_mod_cast hmom
  refine ⟨(hu.scomp t hr).congr_deriv ?_, (hv.scomp t hr).neg.congr_deriv ?_⟩
  · simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, hr']
    ring
  · simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, hr']
    ring

private theorem schwinger_phase_partner (b k M : ℝ) (x y : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M x y) :
    IsSchwingerDiracMode b k M (fun t => -star (y t)) (fun t => star (x t)) := by
  intro t
  obtain ⟨hx, hy⟩ := hMode t
  refine ⟨hy.star.neg.congr_deriv ?_, hx.star.congr_deriv ?_⟩
  · simp only [Complex.star_def, map_neg, map_add, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  · simp only [Complex.star_def, map_neg, map_add, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring

private theorem schwinger_phase_wronskian (b k M : ℝ) (u v x y : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v) (hOther : IsSchwingerDiracMode b k M x y)
    (s t : ℝ) : u t * y t - v t * x t = u s * y s - v s * x s := by
  have hDeriv (w : ℝ) : HasDerivAt (fun z => u z * y z - v z * x z) 0 w := by
    obtain ⟨hu, hv⟩ := hMode w
    obtain ⟨hx, hy⟩ := hOther w
    exact ((hu.mul hy).sub (hv.mul hx)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun w => (hDeriv w).differentiableAt)
    (fun w => (hDeriv w).deriv) t s

/-- The reflected exact solutions form an outgoing frame for the incoming
spinor, with constant complex coefficients fixed by its crossing values. -/
theorem schwinger_dirac_relative_scattering_amplitudes (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u (-k / b)) + Complex.normSq (v (-k / b)) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) :
    let r := schwingerDiracReflectTime b k
    let α := schwingerDiracRelativeAlpha b k u v
    let β := schwingerDiracRelativeBeta b k u v
    IsSchwingerDiracMode b k M (fun t => u (r t)) (fun t => -v (r t)) ∧
    IsSchwingerDiracMode b k M (fun t => star (v (r t))) (fun t => star (u (r t))) ∧
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u (r t)) (-v (r t)))
      atTop (𝓝 1) ∧
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M
      (star (v (r t))) (star (u (r t)))) atTop (𝓝 0) ∧
    (∀ t, u t = α * star (v (r t)) + β * u (r t) ∧
      v t = α * star (u (r t)) - β * v (r t)) ∧
    Complex.normSq α + Complex.normSq β = 1 ∧
    Complex.normSq β = Real.exp (-Real.pi * M ^ 2 / b) := by
  dsimp only
  let r := schwingerDiracReflectTime b k
  let s := -k / b
  let α := schwingerDiracRelativeAlpha b k u v
  let β := schwingerDiracRelativeBeta b k u v
  have hrs : r s = s := by
    simp only [r, s, schwingerDiracReflectTime, neg_div]
    ring
  have hCentered := schwinger_phase_center b k M hb u v hMode
  have hCenteredNorm :
      ‖u (0 - k / b)‖ ^ 2 + ‖v (0 - k / b)‖ ^ 2 = 1 := by
    simpa only [zero_sub, neg_div, Complex.sq_norm] using hNorm
  have hNormAll (t : ℝ) : Complex.normSq (u t) + Complex.normSq (v t) = 1 := by
    have h := landauZener_norm_conserved hCentered 0 (t + k / b)
    rw [hCenteredNorm] at h
    simpa only [add_sub_cancel_right, Complex.sq_norm] using h
  have hNormC (t : ℝ) : u t * star (u t) + v t * star (v t) = 1 := by
    rw [show u t * star (u t) = (Complex.normSq (u t) : ℂ) from Complex.mul_conj _,
      show v t * star (v t) = (Complex.normSq (v t) : ℂ) from Complex.mul_conj _]
    exact_mod_cast hNormAll t
  have hRef := schwinger_phase_reflect b k M hb u v hMode
  have hPartner :
      IsSchwingerDiracMode b k M (fun t => star (v (r t))) (fun t => star (u (r t))) := by
    simpa only [star_neg, neg_neg] using
      schwinger_phase_partner b k M (fun t => u (r t)) (fun t => -v (r t)) hRef
  have hRLimit : Tendsto r atTop atBot := by
    change Tendsto (fun t : ℝ => -(2 * (k / b)) - t) atTop atBot
    simpa only [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop (-(2 * (k / b))) tendsto_neg_atTop_atBot
  have hvZero : Tendsto (fun t => Complex.normSq (v (r t))) atTop (𝓝 0) := by
    simpa only [Complex.normSq_zero, Function.comp_def] using
      (Complex.continuous_normSq.tendsto 0).comp (hIncoming.comp hRLimit)
  have huOne : Tendsto (fun t => Complex.normSq (u (r t))) atTop (𝓝 1) := by
    have h := hvZero.const_sub 1
    rw [sub_zero] at h
    exact h.congr fun t => by linarith [hNormAll (r t)]
  have hPositive := schwinger_positive_energy_weight_tendsto b k M hb
    (fun t => u (r t)) (fun t => -v (r t))
      (fun t => by simpa only [Complex.normSq_neg] using hNormAll (r t)) 1 huOne
  have hNegative := schwinger_positive_energy_weight_tendsto b k M hb
    (fun t => star (v (r t))) (fun t => star (u (r t)))
      (fun t => by simpa only [Complex.star_def, Complex.normSq_conj, add_comm]
        using hNormAll (r t)) 0
    (by simpa only [Complex.star_def, Complex.normSq_conj] using hvZero)
  have hA (t : ℝ) : α = u t * v (r t) + v t * u (r t) := by
    have h := schwinger_phase_wronskian b k M u v (fun w => u (r w))
      (fun w => -v (r w)) hMode hRef s t
    rw [hrs] at h
    change 2 * u s * v s = _
    linear_combination h
  have hB (t : ℝ) : β = u t * star (u (r t)) - v t * star (v (r t)) := by
    have h := schwinger_phase_wronskian b k M u v (fun w => star (v (r w)))
      (fun w => star (u (r w))) hMode hPartner s t
    rw [hrs, show u s * star (u s) = (Complex.normSq (u s) : ℂ) from Complex.mul_conj _,
      show v s * star (v s) = (Complex.normSq (v s) : ℂ) from Complex.mul_conj _,
      ← Complex.ofReal_sub] at h
    exact h.symm
  have hExpand (t : ℝ) : u t = α * star (v (r t)) + β * u (r t) ∧
      v t = α * star (u (r t)) - β * v (r t) := by
    constructor
    · calc
        u t = u t * (u (r t) * star (u (r t)) + v (r t) * star (v (r t))) := by
          rw [hNormC, mul_one]
        _ = α * star (v (r t)) + β * u (r t) := by
          rw [hA t, hB t]
          ring
    · calc
        v t = v t * (u (r t) * star (u (r t)) + v (r t) * star (v (r t))) := by
          rw [hNormC, mul_one]
        _ = α * star (u (r t)) - β * v (r t) := by
          rw [hA t, hB t]
          ring
  have hBetaNorm : Complex.normSq β = (Complex.normSq (u s) - Complex.normSq (v s)) ^ 2 := by
    simp only [β, schwingerDiracRelativeBeta, s, Complex.normSq_ofReal, pow_two]
  have hAB : Complex.normSq α + Complex.normSq β = 1 := by
    rw [hBetaNorm]
    change Complex.normSq (2 * u s * v s) +
      (Complex.normSq (u s) - Complex.normSq (v s)) ^ 2 = 1
    simp only [map_mul, Complex.normSq_ofNat]
    calc
      (2 : ℝ) * 2 * Complex.normSq (u s) * Complex.normSq (v s) +
          (Complex.normSq (u s) - Complex.normSq (v s)) ^ 2 =
          (Complex.normSq (u s) + Complex.normSq (v s)) ^ 2 := by ring
      _ = 1 := by rw [show Complex.normSq (u s) + Complex.normSq (v s) = 1 from hNorm, one_pow]
  have hShift : Tendsto (fun t : ℝ => t - k / b) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atBot_add_const_right atBot (-(k / b)) tendsto_id
  have hInCentered := hIncoming.comp hShift
  have hβLimit := landauZener_connection hCentered hCenteredNorm hInCentered
  have hExact := (landauZener_survival_exact one_pos
    (show (2 * b : ℝ) ≠ 0 by positivity) hCentered hCenteredNorm hInCentered).2
  have hExp : -(2 * Real.pi * M ^ 2 / (1 * |2 * b|)) = -Real.pi * M ^ 2 / b := by
    rw [abs_of_pos (show 0 < 2 * b by positivity)]
    field_simp [hb.ne']
  rw [hExp] at hExact
  have hβExact : Complex.normSq β = Real.exp (-Real.pi * M ^ 2 / b) := by
    rw [hBetaNorm]
    simpa only [zero_sub, neg_div, s, Complex.sq_norm] using
      tendsto_nhds_unique hβLimit hExact
  exact ⟨hRef, hPartner, hPositive, hNegative, hExpand, hAB, hβExact⟩

/-- The finite Fock gate uses the complex coefficients of the Dirac
scattering frame. Its full vacuum matrix element is their coherent product. -/
theorem schwinger_dirac_scattering_fock_amplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℝ) (hb : 0 < b) (k M : ι → ℝ) (u v : ι → ℝ → ℂ)
    (hMode : ∀ i, IsSchwingerDiracMode b (k i) (M i) (u i) (v i))
    (hNorm : ∀ i, Complex.normSq (u i (-k i / b)) + Complex.normSq (v i (-k i / b)) = 1)
    (hIncoming : ∀ i, Tendsto (v i) atBot (𝓝 0)) :
    let α := fun i => schwingerDiracRelativeAlpha b (k i) (u i) (v i)
    let β := fun i => schwingerDiracRelativeBeta b (k i) (u i) (v i)
    schwingerFockGate α β ∈ Matrix.unitaryGroup (ι → Fin 4) ℂ ∧
    (∀ i, let G := schwingerPairGate (α i) (β i)
      G * schwingerPairAnn 0 * Gᴴ =
        α i • schwingerPairAnn 0 - β i • (schwingerPairAnn 1)ᴴ ∧
      G * schwingerPairAnn 1 * Gᴴ =
        α i • schwingerPairAnn 1 + β i • (schwingerPairAnn 0)ᴴ) ∧
    schwingerFockGate α β (fun _ => 0) (fun _ => 0) =
      ∏ i, (2 * u i (-k i / b) * v i (-k i / b)) ∧
    schwingerFockPersistence α β = ∏ i, (1 - Real.exp (-Real.pi * M i ^ 2 / b)) := by
  dsimp only
  let α := fun i => schwingerDiracRelativeAlpha b (k i) (u i) (v i)
  let β := fun i => schwingerDiracRelativeBeta b (k i) (u i) (v i)
  have hAB (i : ι) : Complex.normSq (α i) + Complex.normSq (β i) = 1 ∧
      Complex.normSq (β i) = Real.exp (-Real.pi * M i ^ 2 / b) :=
    (schwinger_dirac_relative_scattering_amplitudes b (k i) (M i) hb
      (u i) (v i) (hMode i) (hNorm i) (hIncoming i)).2.2.2.2.2
  refine ⟨schwinger_fock_gate_unitary α β (fun i => (hAB i).1),
    fun i => schwinger_pair_gate_car_conjugation (α i) (β i), rfl, ?_⟩
  rw [schwinger_fock_persistence_eq_prod α β (fun i => (hAB i).1)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun x : ℝ => 1 - x) (hAB i).2

end Coelestis.QuantumFieldTheory
