import Coelestis.Response.Rosenfeld
import QM.Finite.Kubo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # RS-14 · Switched microscopic response and the Rosenfeld trace

In a finite energy eigenbasis use the pure stationary reference level and
Hermitian Cartesian electric and magnetic dipoles. For each finite time window,
actual driven Schrödinger propagators exist for the two real quadratures of
the switched magnetic field. The sum of the coupling derivatives of the
electric observables is their complex Kubo trace. Taking the observation
window to infinity at fixed positive switch rate gives the damped two-pole
trace. Only after that limit is the switch rate sent to zero from above, off
both transition poles. The result gives the existing normalized Rosenfeld
weight. Macroscopic propagation and physical unit prefactors lie outside
this finite model. -/

set_option autoImplicit false

open Matrix Filter MeasureTheory
open scoped Topology

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal density of the stationary reference level. -/
def rosenfeldReferenceDensity (g : ι) : Matrix ι ι ℂ :=
  diagonal fun i => if i = g then 1 else 0

/-- The real and imaginary parts give the two real drive envelopes at a
positive time lag. -/
noncomputable def rosenfeldSwitch (η ω u : ℝ) : ℂ :=
  Complex.exp (Complex.mk (-η) ω * u)

/-- The finite-history complex Kubo trace for coupling to the negative
magnetic dipoles. -/
noncomputable def rosenfeldSwitchedTrace (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ)
    (g : ι) (η ω T : ℝ) : ℂ :=
  ∑ a, ∫ s in (0 : ℝ)..T, rosenfeldSwitch η ω (T - s) *
    QM.Finite.retardedSusceptibility (diagonal fun i => (e i : ℂ))
      (rosenfeldReferenceDensity g) (μ a) (-m a) (T - s)

/-- The two-sided spectral trace at positive switch rate. -/
noncomputable def rosenfeldDampedTrace (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ)
    (g : ι) (η ω : ℝ) : ℂ :=
  ∑ n ∈ Finset.univ.erase g,
    ((∑ a, μ a g n * m a n g) / Complex.mk (e n - e g - ω) (-η) +
     (∑ a, μ a n g * m a g n) / Complex.mk (e n - e g + ω) η)

private noncomputable def pureTransitionKernel (e : ι → ℝ)
    (A B : Matrix ι ι ℂ) (g : ι) (u : ℝ) : ℂ :=
  Complex.I * ∑ n ∈ Finset.univ.erase g,
    (A g n * B n g * Complex.exp (Complex.mk 0 (e g - e n) * u) -
      A n g * B g n * Complex.exp (Complex.mk 0 (e n - e g) * u))

private theorem expect_reference (g : ι) (X : Matrix ι ι ℂ) :
    QM.Finite.expect (rosenfeldReferenceDensity g) X = X g g := by
  unfold QM.Finite.expect rosenfeldReferenceDensity Matrix.trace
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq ι] in
private theorem exp_function_apply (v : ι → ℂ) (i : ι) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  have h := NormedSpace.map_exp (Pi.evalRingHom (fun _ : ι => ℂ) i) (continuous_apply i) v
  simpa only [Pi.evalRingHom_apply, ← Complex.exp_eq_exp_ℂ] using h

private theorem heis_basis_entry (e : ι → ℝ) (A : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    QM.Finite.heisC (diagonal fun n => (e n : ℂ)) (t : ℂ) A i j =
      Complex.exp (Complex.mk 0 (e i - e j) * t) * A i j := by
  unfold QM.Finite.heisC
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.exp_diagonal]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, exp_function_apply, Pi.smul_apply,
    smul_eq_mul]
  calc
    _ = (Complex.exp ((Complex.I * t) * e i) *
        Complex.exp (-(Complex.I * t) * e j)) * A i j := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      apply Complex.ext <;>
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

private theorem pure_kubo_kernel (e : ι → ℝ) (A B : Matrix ι ι ℂ)
    (g : ι) (u : ℝ) (hu : 0 < u) :
    QM.Finite.retardedSusceptibility (diagonal fun i => (e i : ℂ))
      (rosenfeldReferenceDensity g) A (-B) u = pureTransitionKernel e A B g u := by
  rw [QM.Finite.retardedSusceptibility, ite_eq_left hu, Ring.lie_def, expect_reference,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  let w (n : ι) :=
    A g n * B n g * Complex.exp (Complex.mk 0 (e g - e n) * u) -
      A n g * B g n * Complex.exp (Complex.mk 0 (e n - e g) * u)
  have hTerm :
      (∑ n, (QM.Finite.heisC (diagonal fun i => (e i : ℂ)) (u : ℂ) A g n * (-B) n g -
        (-B) g n * QM.Finite.heisC (diagonal fun i => (e i : ℂ)) (u : ℂ) A n g)) = -∑ n, w n := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [heis_basis_entry, heis_basis_entry, Matrix.neg_apply, Matrix.neg_apply]
    dsimp only [w]
    ring
  rw [hTerm, neg_mul_neg, ← Finset.sum_erase_add _ w (Finset.mem_univ g)]
  have hw : w g = 0 := by
    simp [w]
  rw [hw, add_zero]
  rfl

private theorem pureTransitionKernel_continuous (e : ι → ℝ) (A B : Matrix ι ι ℂ) (g : ι) :
    Continuous (pureTransitionKernel e A B g) := by
  unfold pureTransitionKernel
  fun_prop

/-- The two actual real magnetic drives yield the finite complex trace as
a derivative of the sum of electric observables. -/
theorem rosenfeld_exists_switched_propagators
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hm : ∀ a, (m a).IsHermitian) (η ω T : ℝ) (hT : 0 ≤ T) :
    let H := diagonal fun i => (e i : ℂ)
    let ρ := rosenfeldReferenceDensity g
    let fc s := (rosenfeldSwitch η ω (T - s)).re
    let fs s := (rosenfeldSwitch η ω (T - s)).im
    ∃ Uc Us : Fin 3 → ℝ → ℝ → Matrix ι ι ℂ,
      (∀ a k, QM.Finite.IsDrivenPropagator H (-m a) fc k T (Uc a k) ∧
        QM.Finite.IsDrivenPropagator H (-m a) fs k T (Us a k)) ∧
      HasDerivAt (fun k => ∑ a,
        (QM.Finite.expect ρ (star (Uc a k T) * μ a * Uc a k T) +
          Complex.I * QM.Finite.expect ρ (star (Us a k T) * μ a * Us a k T)))
        (rosenfeldSwitchedTrace e μ m g η ω T) 0 := by
  classical
  let : Nonempty ι := ⟨g⟩
  dsimp only
  let H := diagonal fun i => (e i : ℂ)
  let ρ := rosenfeldReferenceDensity g
  let fc (s : ℝ) := (rosenfeldSwitch η ω (T - s)).re
  let fs (s : ℝ) := (rosenfeldSwitch η ω (T - s)).im
  have hH : H.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun i => by
    simp [isSelfAdjoint_iff]
  have hρ : Commute ρ H := by
    show ρ * H = H * ρ
    simp only [ρ, H, rosenfeldReferenceDensity, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hfc : Continuous fc := by
    dsimp only [fc, rosenfeldSwitch]
    fun_prop
  have hfs : Continuous fs := by
    dsimp only [fs, rosenfeldSwitch]
    fun_prop
  have hc (a : Fin 3) (k : ℝ) : ∃ U, QM.Finite.IsDrivenPropagator H (-m a) fc k T U :=
    QM.Finite.exists_drivenPropagator H (-m a) hT hfc.continuousOn k
  have hs (a : Fin 3) (k : ℝ) : ∃ U, QM.Finite.IsDrivenPropagator H (-m a) fs k T U :=
    QM.Finite.exists_drivenPropagator H (-m a) hT hfs.continuousOn k
  choose Uc hUc using hc
  choose Us hUs using hs
  refine ⟨Uc, Us, fun a k => ⟨hUc a k, hUs a k⟩, ?_⟩
  let K (a : Fin 3) (u : ℝ) := QM.Finite.retardedSusceptibility H ρ (μ a) (-m a) u
  have hInt (a : Fin 3) (f : ℝ → ℂ) (hf : Continuous f) :
      IntervalIntegrable (fun s => f s * K a (T - s)) volume 0 T := by
    have hContinuous : Continuous (fun s => f s * pureTransitionKernel e (μ a) (m a) g (T - s)) :=
      hf.mul ((pureTransitionKernel_continuous e (μ a) (m a) g).comp
        (continuous_const.sub continuous_id))
    refine (hContinuous.intervalIntegrable 0 T).congr_uIoo ?_
    intro s hs
    rw [Set.uIoo_of_le hT] at hs
    dsimp only
    rw [show K a (T - s) = _ from pure_kubo_kernel e (μ a) (m a) g _ (sub_pos.mpr hs.2)]
  have hDeriv := HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
    (QM.Finite.hasDerivAt_kubo_stationary hH (hm a).neg hρ (μ a)
      ⟨hT, le_rfl⟩ hfc.continuousOn (hUc a)).add
    ((QM.Finite.hasDerivAt_kubo_stationary hH (hm a).neg hρ (μ a)
      ⟨hT, le_rfl⟩ hfs.continuousOn (hUs a)).const_mul Complex.I)
  refine hDeriv.congr_deriv ?_
  change (∑ a, ((∫ s in (0 : ℝ)..T, (fc s : ℂ) * K a (T - s)) +
      Complex.I * (∫ s in (0 : ℝ)..T, (fs s : ℂ) * K a (T - s)))) =
    rosenfeldSwitchedTrace e μ m g η ω T
  unfold rosenfeldSwitchedTrace
  apply Finset.sum_congr rfl
  intro a _
  have hcInt : IntervalIntegrable (fun s => (fc s : ℂ) * K a (T - s)) volume 0 T :=
    hInt a (fun s => (fc s : ℂ)) (Complex.continuous_ofReal.comp hfc)
  have hsInt : IntervalIntegrable (fun s => (fs s : ℂ) * K a (T - s)) volume 0 T :=
    hInt a (fun s => (fs s : ℂ)) (Complex.continuous_ofReal.comp hfs)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hcInt (hsInt.const_mul Complex.I)]
  apply intervalIntegral.integral_congr
  intro s _
  change (fc s : ℂ) * K a (T - s) + Complex.I * ((fs s : ℂ) * K a (T - s)) =
    rosenfeldSwitch η ω (T - s) * K a (T - s)
  rw [show rosenfeldSwitch η ω (T - s) =
    (fc s : ℂ) + (fs s : ℂ) * Complex.I from (Complex.re_add_im _).symm]
  ring


private theorem switch_mul_kernel (e : ι → ℝ) (A B : Matrix ι ι ℂ)
    (g : ι) (η ω u : ℝ) :
    rosenfeldSwitch η ω u * pureTransitionKernel e A B g u =
      ∑ n ∈ Finset.univ.erase g,
        (Complex.I * (A g n * B n g) * Complex.exp (Complex.mk (-η) (ω + (e g - e n)) * u) -
          Complex.I * (A n g * B g n) * Complex.exp (Complex.mk (-η) (ω + (e n - e g)) * u)) := by
  unfold pureTransitionKernel rosenfeldSwitch
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hExp (δ : ℝ) :
      Complex.exp (Complex.mk (-η) (ω + δ) * u) =
        Complex.exp (Complex.mk (-η) ω * u) * Complex.exp (Complex.mk 0 δ * u) := by
    rw [← Complex.exp_add, ← add_mul]
    congr 2
    apply Complex.ext <;> simp
  rw [hExp, hExp]
  ring

private theorem damped_exponential_integral_tendsto (c z : ℂ) (hz : z.re < 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, c * Complex.exp (z * t))
      atTop (𝓝 (-(c / z))) := by
  have h := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_exp_mul_complex_Ioi hz 0) tendsto_id
  rw [integral_exp_mul_complex_Ioi hz 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  have hm := h.const_mul c
  simpa only [intervalIntegral.integral_const_mul, id_eq, neg_div, mul_neg, mul_one_div] using hm

private theorem switched_mode_integral_tendsto
    (q r : ℂ) (Δ η ω : ℝ) (hη : 0 < η) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
      Complex.I * q * Complex.exp (Complex.mk (-η) (ω + (-Δ)) * t) -
        Complex.I * r * Complex.exp (Complex.mk (-η) (ω + Δ) * t)) atTop
      (𝓝 (q / Complex.mk (Δ - ω) (-η) + r / Complex.mk (Δ + ω) η)) := by
  let z₁ := Complex.mk (-η) (ω + (-Δ))
  let z₂ := Complex.mk (-η) (ω + Δ)
  let d₁ := Complex.mk (Δ - ω) (-η)
  let d₂ := Complex.mk (Δ + ω) η
  have hz₁ : z₁ = -Complex.I * d₁ := by
    apply Complex.ext <;> simp [z₁, d₁, Complex.mul_re, Complex.mul_im] <;> ring
  have hz₂ : z₂ = Complex.I * d₂ := by
    apply Complex.ext <;> simp [z₂, d₂, Complex.mul_re, Complex.mul_im] <;> ring
  have hd₁ : d₁ ≠ 0 := by
    intro h
    exact hη.ne' (by simpa [d₁] using congrArg Complex.im h)
  have hd₂ : d₂ ≠ 0 := by
    intro h
    exact hη.ne' (by simpa [d₂] using congrArg Complex.im h)
  have hVal₁ : -(Complex.I * q / z₁) = q / d₁ := by
    rw [hz₁]
    field_simp
  have hVal₂ : -(Complex.I * r / z₂) = -(r / d₂) := by
    rw [hz₂]
    field_simp
  have h₁ := damped_exponential_integral_tendsto (Complex.I * q) z₁ (neg_lt_zero.mpr hη)
  have h₂ := damped_exponential_integral_tendsto (Complex.I * r) z₂ (neg_lt_zero.mpr hη)
  rw [hVal₁] at h₁
  rw [hVal₂] at h₂
  change Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
    Complex.I * q * Complex.exp (z₁ * t) - Complex.I * r * Complex.exp (z₂ * t)) atTop
      (𝓝 (q / d₁ + r / d₂))
  rw [← sub_neg_eq_add]
  refine (h₁.sub h₂).congr ?_
  intro T
  have hc₁ : Continuous (fun t : ℝ => Complex.I * q * Complex.exp (z₁ * t)) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ => Complex.I * r * Complex.exp (z₂ * t)) := by fun_prop
  exact (intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 T) (hc₂.intervalIntegrable 0 T)).symm

/-- First take the observation-time limit with strictly positive switching. -/
theorem rosenfeld_switchedTrace_tendsto_atTop
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η ω : ℝ) (hη : 0 < η) :
    Tendsto (rosenfeldSwitchedTrace e μ m g η ω) atTop
      (𝓝 (rosenfeldDampedTrace e μ m g η ω)) := by
  let F (a : Fin 3) (n : ι) (u : ℝ) :=
    Complex.I * (μ a g n * m a n g) *
        Complex.exp (Complex.mk (-η) (ω + (-(e n - e g))) * u) -
      Complex.I * (μ a n g * m a g n) *
        Complex.exp (Complex.mk (-η) (ω + (e n - e g)) * u)
  let G (a : Fin 3) (n : ι) :=
    (μ a g n * m a n g) / Complex.mk (e n - e g - ω) (-η) +
      (μ a n g * m a g n) / Complex.mk (e n - e g + ω) η
  have hModes := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ =>
    tendsto_finsetSum (Finset.univ.erase g) fun n _ =>
      (switched_mode_integral_tendsto (μ a g n * m a n g) (μ a n g * m a g n)
        (e n - e g) η ω hη :
        Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, F a n u) atTop (𝓝 (G a n)))
  have hValue : (∑ a, ∑ n ∈ Finset.univ.erase g, G a n) =
      rosenfeldDampedTrace e μ m g η ω := by
    unfold rosenfeldDampedTrace
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    simp only [G, Finset.sum_add_distrib, Finset.sum_div]
  rw [hValue] at hModes
  refine hModes.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  unfold rosenfeldSwitchedTrace
  apply Finset.sum_congr rfl
  intro a _
  have hIntegrable (n : ι) : IntervalIntegrable (F a n) volume 0 T := by
    apply Continuous.intervalIntegrable
    dsimp only [F]
    fun_prop
  rw [← intervalIntegral.integral_finsetSum (fun n _ => hIntegrable n)]
  let k (u : ℝ) := rosenfeldSwitch η ω u *
    QM.Finite.retardedSusceptibility (diagonal fun i => (e i : ℂ))
      (rosenfeldReferenceDensity g) (μ a) (-m a) u
  change (∫ u in (0 : ℝ)..T, ∑ n ∈ Finset.univ.erase g, F a n u) =
    ∫ s in (0 : ℝ)..T, k (T - s)
  rw [intervalIntegral.integral_comp_sub_left k T, sub_self, sub_zero]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with u hu
  rw [Set.uIoc_of_le hT] at hu
  dsimp only [k, F]
  rw [pure_kubo_kernel e (μ a) (m a) g u hu.1, switch_mul_kernel]
  simp only [neg_sub]


private theorem damped_pair_tendsto_zero (q r : ℂ) (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun η : ℝ => q / Complex.mk x (-η) + r / Complex.mk y η) (𝓝[>] 0)
      (𝓝 (q / (x : ℂ) + r / (y : ℂ))) := by
  let f₁ (η : ℝ) := Complex.mk x (-η)
  let f₂ (η : ℝ) := Complex.mk y η
  have hf₁ : Continuous f₁ := by simp only [f₁, Complex.mk_eq_add_mul_I]; fun_prop
  have hf₂ : Continuous f₂ := by simp only [f₂, Complex.mk_eq_add_mul_I]; fun_prop
  have hf₁0 : f₁ 0 ≠ 0 := fun h => hx (congrArg Complex.re h)
  have hf₂0 : f₂ 0 ≠ 0 := fun h => hy (congrArg Complex.re h)
  have hq : ContinuousAt (fun _ : ℝ => q) 0 := continuousAt_const
  have hr : ContinuousAt (fun _ : ℝ => r) 0 := continuousAt_const
  have h₁ : ContinuousAt (fun η => q / f₁ η) 0 :=
    hq.div hf₁.continuousAt hf₁0
  have h₂ : ContinuousAt (fun η => r / f₂ η) 0 :=
    hr.div hf₂.continuousAt hf₂0
  have hf₁AtZero : f₁ 0 = (x : ℂ) := by simp [f₁, Complex.ofReal]
  have hf₂AtZero : f₂ 0 = (y : ℂ) := rfl
  rw [← hf₁AtZero, ← hf₂AtZero]
  change Tendsto (fun η => q / f₁ η + r / f₂ η) (𝓝[>] 0) (𝓝 (q / f₁ 0 + r / f₂ 0))
  exact (h₁.add h₂).continuousWithinAt

/-- The right-hand switch-off limit, after the observation-time limit,
gives the undamped trace and the normalized Rosenfeld coefficient. -/
theorem rosenfeld_dampedTrace_tendsto_zero
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian)
    (hoff : ∀ n ≠ g, (e n - e g - ω) ≠ 0 ∧ (e n - e g + ω) ≠ 0) :
    Tendsto (fun η => rosenfeldDampedTrace e μ m g η ω) (𝓝[>] 0)
      (𝓝 (mixedDipoleResponseTrace e μ m g ω)) ∧
    Tendsto (fun η => (ω / 2) * (rosenfeldDampedTrace e μ m g η ω).im) (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.univ.erase g,
        ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2))) := by
  have hMode (n : ι) (hn : n ∈ Finset.univ.erase g) :
      Tendsto (fun η =>
        (∑ a, μ a g n * m a n g) / Complex.mk (e n - e g - ω) (-η) +
        (∑ a, μ a n g * m a g n) / Complex.mk (e n - e g + ω) η) (𝓝[>] 0)
        (𝓝 ((∑ a, μ a g n * m a n g) / ((e n - e g - ω : ℝ) : ℂ) +
          (∑ a, μ a n g * m a g n) / ((e n - e g + ω : ℝ) : ℂ))) := by
    obtain ⟨hd₁, hd₂⟩ := hoff n (Finset.ne_of_mem_erase hn)
    exact damped_pair_tendsto_zero _ _ _ _ hd₁ hd₂
  have hTrace : Tendsto (fun η => rosenfeldDampedTrace e μ m g η ω) (𝓝[>] 0)
      (𝓝 (mixedDipoleResponseTrace e μ m g ω)) :=
    tendsto_finsetSum _ hMode
  refine ⟨hTrace, ?_⟩
  have hGap (n : ι) (hn : n ≠ g) : (e n - e g) ^ 2 ≠ ω ^ 2 := by
    intro hEq
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp hEq
    · exact (hoff n hn).1 (sub_eq_zero.mpr h)
    · exact (hoff n hn).2 (by linarith)
  rw [← rosenfeld_rotation_eq_sum e μ m g ω hμ hm hGap]
  exact (Complex.continuous_im.continuousAt.tendsto.comp hTrace).const_mul (ω / 2)

end Coelestis.Response
