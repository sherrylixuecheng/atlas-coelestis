import Coelestis.ContinuumMechanics.RayleighBenardContinuousLayerAssembly
import Coelestis.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly

/-!
# FL-20 · Continuous layer equations in mixed Fourier variables

The actual Cartesian L² trajectory has mixed Fourier representatives that
solve the divergence, momentum, temperature, and pressure equations. The
signed vertical frequencies use the normalized reflected sine/cosine phases.
Vertical index zero has horizontal heat evolution and zero pressure gauge.
The representatives also give uniqueness for the Fourier solution class.
Equivalence to the weak equations tested in physical space is separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory AddCircle
open scoped BigOperators ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- One Cartesian Fourier trajectory, in the order of three velocities,
temperature and pressure. Wavenumbers are angular. -/
def RayleighLayerModeAt (x y z Pr Ra t : ℝ) (F : ℝ → Fin 5 → ℂ) : Prop :=
  let a := x ^ 2 + y ^ 2 + z ^ 2
  let U := fun τ => F τ 0
  let V := fun τ => F τ 1
  let W := fun τ => F τ 2
  let T := fun τ => F τ 3
  let P := F t 4
  (x : ℂ) * U t + (y : ℂ) * V t + (z : ℂ) * W t = 0 ∧
  HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * U t) t ∧
  HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * V t) t ∧
  HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * W t +
    ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
  HasDerivAt T (W t - (a : ℂ) * T t) t ∧
  (-(a : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t

variable [Fact (0 < (2 : ℝ))]

/-- Complex L² on the horizontal plane and the normalized doubled layer. -/
noncomputable abbrev RayleighContinuousLayer :=
  Lp (α := RayleighHorizontalFrequency) (Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))) 2

/-- The mixed Plancherel coefficient of a layer field. -/
noncomputable def rayleighLayerCoefficient (v : RayleighContinuousLayer)
    (η : RayleighHorizontalFrequency) (j : ℤ) : ℂ :=
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  (AddCircle.fourierBasis (T := (2 : ℝ))).repr
    ((Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical) v η) j

/-- An L² layer trajectory represented by the Cartesian Fourier equations.
There is a common full-measure set of horizontal frequencies for the
positive-time modal equations and continuity at the initial time. -/
def RayleighContinuousFourierEvolution (Pr Ra : ℝ)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ) : Prop :=
  Continuous v ∧
    (∀ t : ℝ≥0, ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ j i,
      rayleighLayerCoefficient (v t i) η j = F η j (t : ℝ) i) ∧
    ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
      let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
      ∀ j : ℤ,
        (∀ i : Fin 4, ContinuousOn (fun t => F η j t i.castSucc) (Set.Ici 0)) ∧
        ∀ t > 0, RayleighLayerModeAt (ξ 0) (ξ 1) ((j : ℝ) * Real.pi) Pr Ra t (F η j)

/-- Initial data on the reflected layer satisfy the free-plate Fourier parity
and the solenoidal constraint. -/
def RayleighCompatibleLayerData (v₀ : Fin 4 → RayleighContinuousLayer) : Prop :=
  ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
    let c (i : Fin 4) := rayleighLayerCoefficient (v₀ i) η
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    ∀ j : ℤ,
      (∀ i : Fin 4, c i (-j) = if i = 2 ∨ i = 3 then -c i j else c i j) ∧
      (ξ 0 : ℂ) * c 0 j + (ξ 1 : ℂ) * c 1 j + (((j : ℝ) * Real.pi : ℝ) : ℂ) * c 2 j = 0


private noncomputable def layerSignedMode (Pr Ra : ℝ) (η : RayleighHorizontalFrequency)
    (n : ℕ) (neg : Bool) (f : RayleighContinuousFibre) (t : ℝ) (i : Fin 5) : ℂ :=
  let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let phase := if i = 2 ∨ i = 3 then (if neg then Complex.I else -Complex.I) * ρ else ρ
  phase * ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η,n) i j *
    rayleighPositiveUnpack
      (rayleighContinuousMultiplier Pr Ra t ((2 * Real.pi) • η, n) f) j

private theorem layer_signed_equation (Pr Ra t : ℝ) (η : RayleighHorizontalFrequency)
    (hη : η ≠ 0) (n : ℕ) (neg : Bool) (f : RayleighContinuousFibre) :
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    let z := if neg then -(((n : ℝ) + 1) * Real.pi) else ((n : ℝ) + 1) * Real.pi
    RayleighLayerModeAt (ξ 0) (ξ 1) z Pr Ra t (fun τ i => layerSignedMode Pr Ra η n neg f τ i) := by
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
  let q : RayleighContinuousFrequency := (ξ,n)
  let x := ξ 0
  let y := ξ 1
  let β := ((n : ℝ) + 1) * Real.pi
  let z := if neg then -β else β
  let a := rayleighContinuousA q
  let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let α := (if neg then Complex.I else -Complex.I) * ρ
  let b := Complex.I * ρ
  let G (τ : ℝ) := rayleighContinuousMultiplier Pr Ra τ q f
  let K (τ : ℝ) : RayleighContinuousFibre := (α • (G τ).1, b * (G τ).2)
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  let Ψ (τ : ℝ) : Fin 5 → ℂ :=
    ![(l.1 : ℂ) * (K τ).1 0 + (r.1 : ℂ) * (K τ).2,
      (l.2.1 : ℂ) * (K τ).1 0 + (r.2.1 : ℂ) * (K τ).2,
      (l.2.2 : ℂ) * (K τ).1 0, (K τ).1 1,
      ((-(Pr * Ra * z / a : ℝ) : ℂ) * Complex.I) * (K τ).1 1]
  have hz : z ^ 2 = β ^ 2 := by cases neg <;> simp [z]
  have hξ : ξ ≠ 0 := smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hη
  have hPhase (τ : ℝ) : rayleighContinuousMultiplier Pr Ra τ q (α • f.1, b * f.2) = K τ := by
    dsimp [K, G, rayleighContinuousMultiplier]
    rw [Matrix.mulVec_smul]
    congr 1
    ring
  have hK : RayleighContinuousCartesianModeAt Pr Ra t q z K := by
    rw [show K = _ from funext (fun τ => (hPhase τ).symm)]
    exact rayleigh_continuous_momentum_mode Pr Ra t q z hz hξ (α • f.1, b * f.2)
  have ha : rayleighContinuousA q = x ^ 2 + y ^ 2 + z ^ 2 := by
    change ‖ξ‖ ^ 2 + β ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hz]
  have hEq (τ : ℝ) (i : Fin 5) : layerSignedMode Pr Ra η n neg f τ i = Ψ τ i := by
    cases neg <;> fin_cases i <;>
      simp [layerSignedMode, Ψ, K, G, α, b, l, r, z, β, a, q, x, y, ρ, ξ,
        rayleighContinuousPlateSymbols, rayleighPositiveUnpack, Fin.sum_univ_three,
        rayleighLongitudinalPolarization, neg_mul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  change RayleighLayerModeAt x y z Pr Ra t (fun τ i => layerSignedMode Pr Ra η n neg f τ i)
  rw [show (fun τ i => layerSignedMode Pr Ra η n neg f τ i) = Ψ from funext (fun τ => funext (hEq τ))]
  unfold RayleighContinuousCartesianModeAt at hK
  unfold RayleighLayerModeAt
  rw [← ha]
  exact hK

private noncomputable def layerZeroMode (Pr : ℝ) (v₀ : Fin 4 → RayleighContinuousLayer)
    (η : RayleighHorizontalFrequency) (t : ℝ) (i : Fin 5) : ℂ :=
  if h : i.val < 2 then
    rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) t η
      (rayleighLayerCoefficient (v₀ ⟨i.val, h.trans (by decide)⟩) η 0)
  else 0

private theorem layer_zero_equation (Pr Ra t : ℝ) (v₀ : Fin 4 → RayleighContinuousLayer)
    (η : RayleighHorizontalFrequency)
    (hDiv : let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
      (ξ 0 : ℂ) * rayleighLayerCoefficient (v₀ 0) η 0 +
        (ξ 1 : ℂ) * rayleighLayerCoefficient (v₀ 1) η 0 = 0) :
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    RayleighLayerModeAt (ξ 0) (ξ 1) 0 Pr Ra t (layerZeroMode Pr v₀ η) := by
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
  let d := Pr * (‖ξ‖ ^ 2)
  let e (τ : ℝ) : ℂ := Real.exp (-d * τ)
  have hsq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hd : Pr * (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 = d := by
    dsimp [d, ξ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  have hE : HasDerivAt e ((-d : ℝ) * e t) t := by
    have h := ((hasDerivAt_id t).const_mul (-d)).exp
    have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
    have h'' : HasDerivAt e ((Real.exp (-d * t) * (-d) : ℝ) : ℂ) t := by
      simpa only [id_eq, mul_one, Complex.ofRealCLM_apply, Function.comp_def, e] using h'
    refine h''.congr_deriv ?_
    rw [Complex.ofReal_mul]
    change e t * ((-d : ℝ) : ℂ) = ((-d : ℝ) : ℂ) * e t
    exact mul_comm _ _
  let U₀ := rayleighLayerCoefficient (v₀ 0) η 0
  let V₀ := rayleighLayerCoefficient (v₀ 1) η 0
  have hF (τ : ℝ) : layerZeroMode Pr v₀ η τ = ![e τ * U₀, e τ * V₀, 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [layerZeroMode, rayleighContinuousTransverseZero, e, hd, U₀, V₀]
  change RayleighLayerModeAt (ξ 0) (ξ 1) 0 Pr Ra t (layerZeroMode Pr v₀ η)
  rw [show layerZeroMode Pr v₀ η = _ from funext hF]
  unfold RayleighLayerModeAt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (ξ 0 : ℂ) * U₀ + (ξ 1 : ℂ) * V₀ = 0 at hDiv
    linear_combination e t * hDiv
  · convert hE.mul_const U₀ using 1 <;> simp [d, hsq, mul_assoc]
  · convert hE.mul_const V₀ using 1 <;> simp [d, hsq, mul_assoc]
  · simpa using (hasDerivAt_const t (0 : ℂ))
  · simpa using (hasDerivAt_const t (0 : ℂ))
  · simp

set_option maxHeartbeats 1100000 in
/-- The same physical L² trajectory has both the explicit mixed Fourier
coefficients of the Cartesian layer construction and the Fourier evolution
witness. In particular the kinetic initial coefficients can be used to
prove regularity and trace facts for this trajectory. -/
theorem rayleigh_continuous_fourier_layer_exists_with_coefficients (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (v₀ : Fin 4 → RayleighContinuousLayer) (hComp : RayleighCompatibleLayerData v₀) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ (u₀ : Fin 3 → H) (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
      (F : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ),
      RayleighContinuousFourierEvolution Pr Ra v F ∧
      (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧ ∀ t : ℝ≥0,
        ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ i : Fin 5,
          let c := rayleighLayerCoefficient (v t i) η
          let mode (n : ℕ) := rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
              (rayleighPositivePack (fun k => Fourier (u₀ k) η n)))
          let a (n : ℕ) := ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η, n) i j * mode n j
          (c 0 = if h : i.val < 2 then
            rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) η
              (rayleighLayerCoefficient (v₀ ⟨i.val, h.trans (by decide)⟩) η 0)
              else 0) ∧
          ∀ n : ℕ,
            c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a n ∧
            c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a n := by
  obtain ⟨u₀, v, hv, hv₀, hCoeff⟩ := rayleigh_continuous_cartesian_layer_initial_value Pr Ra hPr v₀ hComp
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let f (η : RayleighHorizontalFrequency) (n : ℕ) := rayleighPositivePack (fun k => Fourier (u₀ k) η n)
  let F (η : RayleighHorizontalFrequency) : ℤ → ℝ → Fin 5 → ℂ
    | .ofNat 0 => layerZeroMode Pr v₀ η
    | .ofNat (n + 1) => fun t i => layerSignedMode Pr Ra η n false (f η n) t i
    | .negSucc n => fun t i => layerSignedMode Pr Ra η n true (f η n) t i
  refine ⟨u₀, v, F, ⟨hv, ?_, ?_⟩, hv₀, hCoeff⟩
  · intro t
    filter_upwards [hCoeff t] with η hη
    intro j i
    obtain ⟨hz, hs⟩ := hη i
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact hz
      | succ n =>
        have hj : (Int.ofNat (n + 1)) = (n : ℤ) + 1 := Int.natCast_succ n
        change rayleighLayerCoefficient (v t i) η (Int.ofNat (n + 1)) =
          layerSignedMode Pr Ra η n false (f η n) (t : ℝ) i
        rw [hj]
        exact (hs n).1
    | negSucc n =>
      have hj : Int.negSucc n = -((n : ℤ) + 1) := by omega
      change rayleighLayerCoefficient (v t i) η (Int.negSucc n) =
        layerSignedMode Pr Ra η n true (f η n) (t : ℝ) i
      rw [hj]
      exact (hs n).2
  · have hAxis : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), η ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hAxis, hComp] with η hη hc
    dsimp only
    intro j
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    have hMode (t : ℝ) : RayleighLayerModeAt (ξ 0) (ξ 1) ((j : ℝ) * Real.pi) Pr Ra t (F η j) := by
      cases j with
      | ofNat n =>
        cases n with
        | zero =>
          have h0 := (hc 0).2
          have hd : (ξ 0 : ℂ) * rayleighLayerCoefficient (v₀ 0) η 0 +
              (ξ 1 : ℂ) * rayleighLayerCoefficient (v₀ 1) η 0 = 0 := by
            change (ξ 0 : ℂ) * rayleighLayerCoefficient (v₀ 0) η 0 +
              (ξ 1 : ℂ) * rayleighLayerCoefficient (v₀ 1) η 0 +
              ((((0 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * rayleighLayerCoefficient (v₀ 2) η 0 = 0 at h0
            simpa only [Int.cast_zero, zero_mul, Complex.ofReal_zero, add_zero] using h0
          change RayleighLayerModeAt (ξ 0) (ξ 1) (((0 : ℤ) : ℝ) * Real.pi) Pr Ra t (layerZeroMode Pr v₀ η)
          simpa only [Int.cast_zero, zero_mul] using layer_zero_equation Pr Ra t v₀ η hd
        | succ n =>
          have hj : (((Int.ofNat (n + 1) : ℤ) : ℝ) * Real.pi) = ((n : ℝ) + 1) * Real.pi := by
            change ((((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi) = _
            rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
          rw [hj]
          exact layer_signed_equation Pr Ra t η hη n false (f η n)
      | negSucc n =>
        have hj : (((Int.negSucc n : ℤ) : ℝ) * Real.pi) = -(((n : ℝ) + 1) * Real.pi) := by
          rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul]
        rw [hj]
        exact layer_signed_equation Pr Ra t η hη n true (f η n)
    refine ⟨?_, fun t _ => hMode t⟩
    intro i
    apply Continuous.continuousOn
    apply continuous_iff_continuousAt.2
    intro t
    have hm := (hMode t).2
    fin_cases i
    · exact hm.1.continuousAt
    · exact hm.2.1.continuousAt
    · exact hm.2.2.1.continuousAt
    · exact hm.2.2.2.1.continuousAt

/-- The actual L² layer trajectory for compatible data has representatives
solving the Cartesian Fourier equations at every vertical index, including
zero. The exceptional set is in horizontal Lebesgue frequency. -/
theorem rayleigh_continuous_fourier_layer_exists (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (v₀ : Fin 4 → RayleighContinuousLayer) (hComp : RayleighCompatibleLayerData v₀) :
    ∃ v F, RayleighContinuousFourierEvolution Pr Ra v F ∧ ∀ i : Fin 4, v 0 i.castSucc = v₀ i := by
  obtain ⟨_, v, F, hF, hInit, _⟩ :=
    rayleigh_continuous_fourier_layer_exists_with_coefficients Pr Ra hPr v₀ hComp
  exact ⟨v, F, hF, hInit⟩

private theorem layer_mode_unique (x y z Pr Ra : ℝ) (F G : ℝ → Fin 5 → ℂ)
    (hInit : ∀ i : Fin 4, F 0 i.castSucc = G 0 i.castSucc)
    (hF : ∀ i : Fin 4, ContinuousOn (fun t => F t i.castSucc) (Set.Ici 0))
    (hG : ∀ i : Fin 4, ContinuousOn (fun t => G t i.castSucc) (Set.Ici 0))
    (hEF : ∀ t > 0, RayleighLayerModeAt x y z Pr Ra t F)
    (hEG : ∀ t > 0, RayleighLayerModeAt x y z Pr Ra t G) :
    ∀ t ≥ 0, ∀ i : Fin 4, F t i.castSucc = G t i.castSucc := by
  let q := x ^ 2 + y ^ 2 + z ^ 2
  have hGauge (S : ℝ → Fin 5 → ℂ) (hE : ∀ t > 0, RayleighLayerModeAt x y z Pr Ra t S)
      (t : ℝ) (ht : 0 < t) :
      let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * S t 3
      HasDerivAt (fun τ => S τ 0) (-(Complex.I * (x : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * S t 0) t ∧
      HasDerivAt (fun τ => S τ 1) (-(Complex.I * (y : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * S t 1) t ∧
      HasDerivAt (fun τ => S τ 2) (-(Complex.I * (z : ℂ)) * Q - ((Pr * q : ℝ) : ℂ) * S t 2 +
        ((Pr * Ra : ℝ) : ℂ) * S t 3) t ∧
      HasDerivAt (fun τ => S τ 3) (S t 2 - (q : ℂ) * S t 3) t := by
    let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * S t 3
    obtain ⟨_, hU, hV, hW, hT, hP⟩ := hE t ht
    obtain ⟨hx, hy, hz⟩ := rayleigh_benard_spatial_pressure_gradient x y z Pr Ra (S t 3) (S t 4) hP
    have hEq (k : ℝ) (hk : (k : ℂ) * S t 4 = (k : ℂ) * Q) :
        -(Complex.I * (k : ℂ)) * S t 4 = -(Complex.I * (k : ℂ)) * Q := by
      calc
        _ = -Complex.I * ((k : ℂ) * S t 4) := by ring
        _ = -Complex.I * ((k : ℂ) * Q) := congrArg (-Complex.I * ·) hk
        _ = _ := by ring
    dsimp only
    rw [← hEq x hx, ← hEq y hy, ← hEq z hz]
    exact ⟨hU, hV, hW, hT⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rayleigh_benard_spatial_momentum_unique_positive_time x y z Pr Ra
    (fun τ => F τ 0) (fun τ => F τ 1) (fun τ => F τ 2) (fun τ => F τ 3)
    (fun τ => G τ 0) (fun τ => G τ 1) (fun τ => G τ 2) (fun τ => G τ 3)
    ⟨hInit 0, hInit 1, hInit 2, hInit 3⟩ ⟨hF 0, hF 1, hF 2, hF 3⟩
    ⟨hG 0, hG 1, hG 2, hG 3⟩ (hGauge F hEF) (hGauge G hEG)
  intro t ht i
  fin_cases i
  · exact h₀ ht
  · exact h₁ ht
  · exact h₂ ht
  · exact h₃ ht

private theorem layer_coefficient_injective (u v : RayleighContinuousLayer)
    (hUV : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ j,
      rayleighLayerCoefficient u η j = rayleighLayerCoefficient v η j) : u = v := by
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  apply (Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical).injective
  apply Lp.ext
  filter_upwards [hUV] with η hη
  apply (AddCircle.fourierBasis (T := (2 : ℝ))).repr.injective
  apply Subtype.ext
  funext j
  exact hη j


set_option maxHeartbeats 700000 in
/-- Velocity and temperature are unique on nonnegative time in the Fourier
solution class. Pressure is unique at positive times, since the horizontal
zero covector has Lebesgue measure zero. -/
theorem rayleigh_continuous_fourier_layer_unique (Pr Ra : ℝ)
    (v w : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (F G : RayleighHorizontalFrequency → ℤ → ℝ → Fin 5 → ℂ)
    (hF : RayleighContinuousFourierEvolution Pr Ra v F)
    (hG : RayleighContinuousFourierEvolution Pr Ra w G)
    (hInit : ∀ i : Fin 4, v 0 i.castSucc = w 0 i.castSucc) :
    (∀ (t : ℝ≥0) (i : Fin 4), v t i.castSucc = w t i.castSucc) ∧
      (∀ t : ℝ≥0, 0 < t → v t 4 = w t 4) := by
  obtain ⟨_, hFV, hFe⟩ := hF
  obtain ⟨_, hGW, hGe⟩ := hG
  have hAxis : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), η ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hSame : ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ j : ℤ,
      (∀ t ≥ 0, ∀ i : Fin 4, F η j t i.castSucc = G η j t i.castSucc) ∧
      ∀ t > 0, F η j t 4 = G η j t 4 := by
    filter_upwards [hFV 0, hGW 0, hFe, hGe, hAxis] with η hv₀ hw₀ hf hg hη
    intro j
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    let z := (j : ℝ) * Real.pi
    let a := ξ 0 ^ 2 + ξ 1 ^ 2 + z ^ 2
    have h₀ (i : Fin 4) : F η j 0 i.castSucc = G η j 0 i.castSucc := by
      have h := congrArg (fun u => rayleighLayerCoefficient u η j) (hInit i)
      exact (hv₀ j i.castSucc).symm.trans (h.trans (hw₀ j i.castSucc))
    have h4 := layer_mode_unique (ξ 0) (ξ 1) z Pr Ra (F η j) (G η j)
      h₀ (hf j).1 (hg j).1 (hf j).2 (hg j).2
    refine ⟨h4, fun t ht => ?_⟩
    have hξ : ξ ≠ 0 := smul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hη
    have ha : 0 < a := by
      have he : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change 0 < ξ 0 ^ 2 + ξ 1 ^ 2 + z ^ 2
      rw [← he]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hξ)) (sq_nonneg _)
    have hP : -(a : ℂ) * F η j t 4 = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * F η j t 3 :=
      ((hf j).2 t ht).2.2.2.2.2
    have hQ : -(a : ℂ) * G η j t 4 = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * G η j t 3 :=
      ((hg j).2 t ht).2.2.2.2.2
    have hT : F η j t 3 = G η j t 3 := h4 t ht.le 3
    exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha.ne'))
      (hP.trans (by rw [hT, ← hQ]))
  refine ⟨?_, ?_⟩
  · intro t i
    apply layer_coefficient_injective
    filter_upwards [hFV t, hGW t, hSame] with η hv hw hη
    intro j
    exact (hv j i.castSucc).trans (((hη j).1 (t : ℝ) t.coe_nonneg i).trans (hw j i.castSucc).symm)
  · intro t ht
    apply layer_coefficient_injective
    filter_upwards [hFV t, hGW t, hSame] with η hv hw hη
    intro j
    exact (hv j 4).trans (((hη j).2 (t : ℝ) (by exact_mod_cast ht)).trans (hw j 4).symm)

end Coelestis.ContinuumMechanics
