import Coelestis.QuantumFieldTheory.SchwingerDiracTensorEvolution

/-!
# Endpoint leakage and switched Schwinger vacuum-rate comparison (QF-25)

For a homogeneous field acting over a finite time interval, evolution
inside the interval is the constant-sweep propagator. At switch-on the
negative-energy state is prepared, and at switch-off its negative-energy
component is measured. In the two scattering frames, the normalized
prepared and analyzed states can each be rephased so that the first
coordinate is real and nonnegative. The second coordinates record the
endpoint leakage into the orthogonal component.

The exact finite-time matrix transfer gives the vacuum amplitude in
these endpoint coordinates. A bound in the two leakage norms controls
the change in the persistence probability. For a growing family of
finite regulators, a uniform positive floor on asymptotic survival,
a pointwise small leakage bound, and a vanishing weighted aggregate
leakage transfer convergence of the reference rate to the switched
rate. These estimates on the endpoint coordinates, including their
uniformity in the longitudinal and transverse momentum labels, remain
inputs. Physical switching and periodic box mode counting follow the
setting of Cohen and McGady, arXiv:0807.1117, Secs. II–III.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Real nonnegative first coordinate of a normalized endpoint state with
second coordinate z, after choosing the endpoint phase. -/
noncomputable def schwingerEndpointFirst (z : ℂ) : ℝ :=
  Real.sqrt (1 - Complex.normSq z)

/-- Vacuum amplitude for endpoint coordinates a, c as the second
components, using the reflection-frame scattering coefficients α and β. -/
noncomputable def schwingerEndpointAmplitude (α β a c : ℂ) : ℂ :=
  (schwingerEndpointFirst c : ℂ) * (α * (schwingerEndpointFirst a : ℂ) - star β * a) +
    star c * (β * (schwingerEndpointFirst a : ℂ) + star α * a)

private theorem schwinger_endpoint_first_bounds (z : ℂ) (hz : ‖z‖ ≤ 1) :
    0 ≤ schwingerEndpointFirst z ∧ schwingerEndpointFirst z ≤ 1 ∧
      1 - schwingerEndpointFirst z ≤ ‖z‖ := by
  let r := schwingerEndpointFirst z
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  have hnonneg : 0 ≤ 1 - Complex.normSq z := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  have hs : r ^ 2 = 1 - ‖z‖ ^ 2 := by
    rw [show r = Real.sqrt (1 - Complex.normSq z) from rfl,
      Real.sq_sqrt hnonneg, Complex.sq_norm]
  have h1 : r ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  refine ⟨h0, h1, ?_⟩
  have hr := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hg := mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)
  nlinarith

private theorem schwinger_abs_log_sub_le (δ x y : ℝ) (hδ : 0 < δ)
    (hx : δ ≤ x) (hy : δ ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have key (x y : ℝ) (hx : δ ≤ x) (hy : δ ≤ y) (hxy : y ≤ x) :
      Real.log x - Real.log y ≤ (x - y) / δ := by
    have hx0 := hδ.trans_le hx
    have hy0 := hδ.trans_le hy
    calc
      _ = Real.log (x / y) := (Real.log_div hx0.ne' hy0.ne').symm
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      _ = (x - y) / y := by rw [sub_div, div_self hy0.ne']
      _ ≤ (x - y) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hδ hy
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (hδ.trans_le hy))
        (Set.mem_Ioi.mpr (hδ.trans_le hx)) h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key x y hx hy h
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr
      (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (hδ.trans_le hx))
        (Set.mem_Ioi.mpr (hδ.trans_le hy)) h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key y x hy hx h

/-- The endpoint vacuum matrix element of the finite-time propagator
equals the endpoint amplitude in scattering coordinates. -/
theorem schwinger_switched_pair_amplitude (b k M s t : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u (-k / b)) + Complex.normSq (v (-k / b)) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) (a c : ℂ) :
    let A := schwingerPairGate (schwingerEndpointFirst a) a
    let C := schwingerPairGate (schwingerEndpointFirst c) c
    (Cᴴ * schwingerDiracFramedPairTransfer b k u v s t * A) 0 0 =
      schwingerEndpointAmplitude (schwingerDiracRelativeAlpha b k u v)
        (schwingerDiracRelativeBeta b k u v) a c := by
  dsimp only
  rw [schwinger_dirac_reflected_fock_transition b k M hb u v hMode hNorm hIncoming s t]
  simp [schwingerEndpointAmplitude, schwingerPairGate, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.conjTranspose_apply,
    Complex.star_def] <;> ring

/-- The endpoint leakage norms bound the absolute error in the no-pair
probability, allowing arbitrary complex phases for the second coordinates. -/
theorem schwinger_endpoint_probability_error (α β a c : ℂ)
    (hS : Complex.normSq α + Complex.normSq β = 1)
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |Complex.normSq (schwingerEndpointAmplitude α β a c) - Complex.normSq α| ≤
      24 * (‖a‖ + ‖c‖) := by
  let x := schwingerEndpointFirst a
  let y := schwingerEndpointFirst c
  let z := schwingerEndpointAmplitude α β a c
  obtain ⟨hx0, hx1, hxerr⟩ := schwinger_endpoint_first_bounds a ha
  obtain ⟨hy0, hy1, hyerr⟩ := schwinger_endpoint_first_bounds c hc
  have hS' : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by simpa only [Complex.sq_norm] using hS
  have hα : ‖α‖ ≤ 1 := by nlinarith [norm_nonneg α, sq_nonneg ‖β‖]
  have hβ : ‖β‖ ≤ 1 := by nlinarith [norm_nonneg β, sq_nonneg ‖α‖]
  have hda : ‖(((y * x - 1 : ℝ) : ℂ) * α)‖ ≤ ‖a‖ + ‖c‖ := by
    have hxy : y * x ≤ 1 := (mul_le_of_le_one_right hy0 hx1).trans hy1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hxy)]
    calc
      _ ≤ -(y * x - 1) := mul_le_of_le_one_right (by linarith) hα
      _ ≤ ‖a‖ + ‖c‖ := by
        have h := mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hx1)
        nlinarith
  have hterm₁ : ‖(y : ℂ) * star β * a‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hy0, Complex.star_def, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right hy0 hβ).trans hy1)
  have hterm₂ : ‖star c * β * (x : ℂ)‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx0, Complex.star_def, Complex.norm_conj]
    exact (mul_le_of_le_one_right (by positivity) hx1).trans
      (mul_le_of_le_one_right (norm_nonneg _) hβ)
  have hterm₃ : ‖star c * star α * a‖ ≤ ‖c‖ := by
    simp only [norm_mul, Complex.star_def, Complex.norm_conj]
    exact (mul_le_of_le_one_right (by positivity) ha).trans
      (mul_le_of_le_one_right (norm_nonneg _) hα)
  have hExpand : z - α =
      (((y * x - 1 : ℝ) : ℂ) * α - (y : ℂ) * star β * a) +
        (star c * β * (x : ℂ) + star c * star α * a) := by
    simp only [z, schwingerEndpointAmplitude, x, y]
    push_cast
    ring
  have hd : ‖z - α‖ ≤ 3 * (‖a‖ + ‖c‖) := by
    rw [hExpand]
    calc
      _ ≤ (‖(((y * x - 1 : ℝ) : ℂ) * α)‖ + ‖(y : ℂ) * star β * a‖) +
          (‖star c * β * (x : ℂ)‖ + ‖star c * star α * a‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
      _ ≤ _ := by linarith [norm_nonneg a, norm_nonneg c]
  have hz : ‖z‖ + ‖α‖ ≤ 8 := by linarith [norm_sub_norm_le z α]
  change |Complex.normSq z - Complex.normSq α| ≤ _
  rw [← Complex.sq_norm, ← Complex.sq_norm, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖α‖)]
  calc
    _ ≤ 8 * (3 * (‖a‖ + ‖c‖)) := by
      exact mul_le_mul hz ((abs_norm_sub_norm_le _ _).trans hd)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Transfer of the reference vacuum-decay limit along a sequence of
finite regulators under pointwise survival and aggregate endpoint bounds. -/
theorem schwinger_switched_logRate_tendsto {ι : Type*}
    (bins : ℕ → Finset ι) (weight : ℕ → ι → ℝ)
    (α β a c : ℕ → ι → ℂ) (δ rate : ℝ) (hδ : 0 < δ)
    (hWeight : ∀ n i, i ∈ bins n → 0 ≤ weight n i)
    (hS : ∀ n i, i ∈ bins n → Complex.normSq (α n i) + Complex.normSq (β n i) = 1)
    (ha : ∀ n i, i ∈ bins n → ‖a n i‖ ≤ 1)
    (hc : ∀ n i, i ∈ bins n → ‖c n i‖ ≤ 1)
    (hFloor : ∀ n i, i ∈ bins n → 2 * δ ≤ Complex.normSq (α n i))
    (hPointwise : ∀ n i, i ∈ bins n → 24 * (‖a n i‖ + ‖c n i‖) ≤ δ)
    (hBudget : Tendsto (fun n => ∑ i ∈ bins n, weight n i * (‖a n i‖ + ‖c n i‖))
      atTop (𝓝 0))
    (hReference : Tendsto (fun n => ∑ i ∈ bins n, weight n i * (-Real.log (Complex.normSq (α n i))))
      atTop (𝓝 rate)) :
    Tendsto (fun n => ∑ i ∈ bins n, weight n i *
      (-Real.log (Complex.normSq (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i)))))
      atTop (𝓝 rate) := by
  let refRate (n : ℕ) := ∑ i ∈ bins n, weight n i * (-Real.log (Complex.normSq (α n i)))
  let physRate (n : ℕ) := ∑ i ∈ bins n, weight n i *
    (-Real.log (Complex.normSq (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i))))
  let budget (n : ℕ) := ∑ i ∈ bins n, weight n i * (‖a n i‖ + ‖c n i‖)
  have hLog (n : ℕ) (i : ι) (hi : i ∈ bins n) :
      |Real.log (Complex.normSq (α n i)) -
        Real.log (Complex.normSq (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i)))| ≤
        (24 / δ) * (‖a n i‖ + ‖c n i‖) := by
    let x := Complex.normSq (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i))
    let y := Complex.normSq (α n i)
    have hError : |x - y| ≤ 24 * (‖a n i‖ + ‖c n i‖) :=
      schwinger_endpoint_probability_error _ _ _ _ (hS n i hi) (ha n i hi) (hc n i hi)
    have hx : δ ≤ x := by
      have hBound := (abs_le.mp (hError.trans (hPointwise n i hi))).1
      have hy : 2 * δ ≤ y := hFloor n i hi
      linarith
    have hy : δ ≤ y := by have := hFloor n i hi; change 2 * δ ≤ y at this; linarith
    change |Real.log y - Real.log x| ≤ _
    rw [abs_sub_comm (Real.log y)]
    calc
      _ ≤ |x - y| / δ := schwinger_abs_log_sub_le δ x y hδ hx hy
      _ ≤ (24 * (‖a n i‖ + ‖c n i‖)) / δ := div_le_div_of_nonneg_right hError hδ.le
      _ = _ := by ring
  have hDiff (n : ℕ) : |physRate n - refRate n| ≤ (24 / δ) * budget n := by
    dsimp only [physRate, refRate, budget]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hWeight n i hi)]
    rw [show -Real.log (Complex.normSq
        (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i))) -
        -Real.log (Complex.normSq (α n i)) = Real.log (Complex.normSq (α n i)) -
          Real.log (Complex.normSq
            (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i))) by ring]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hLog n i hi) (hWeight n i hi)
  have hDiffLim : Tendsto (fun n => physRate n - refRate n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hDiff n)
    simpa only [mul_zero] using hBudget.const_mul (24 / δ)
  have hRef : Tendsto refRate atTop (𝓝 rate) := hReference
  change Tendsto physRate atTop (𝓝 rate)
  simpa only [sub_add_cancel, zero_add] using hDiffLim.add hRef

end Coelestis.QuantumFieldTheory
