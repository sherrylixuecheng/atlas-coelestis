import Coelestis.AMOPhysics.FanoElasticBackground
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# AM-28 · A flat continuum produces the elastic Fano pole

A flat finite band with positive coupling density g gives the projected
discrete-level self-energy g ∫ (z−u)⁻¹ du. Evaluate the integral in the
upper half-plane and take its interior boundary value. The principal shift
is g log((x−a)/(b−x)) and the half-width is πg. Feed the resulting discrete
resolvent into the on-shell elastic single-channel scattering formula.
The normalized elastic background then gives the Fano line shape in the
energy-dependent detuning. General densities and inelastic optical
vertices are outside this flat-band result.
-/

set_option autoImplicit false
open Complex Filter Set
open scoped ComplexConjugate Topology
namespace Coelestis.AMOPhysics

/-- Constant coupling spectral density on the finite band [a,b]. -/
noncomputable def fanoFlatSelfEnergy (a b g : ℝ) (z : ℂ) : ℂ :=
  ∫ u in a..b, (g : ℂ) / (z - (u : ℂ))

/-- The interior real shift of the flat-band self-energy. -/
noncomputable def fanoFlatShift (a b g x : ℝ) : ℝ :=
  g * (Real.log (x - a) - Real.log (b - x))

/-- Exact continuum resolvent integral in the upper half-plane. -/
theorem fano_flat_self_energy_eval (a b g : ℝ) (z : ℂ) (hz : 0 < z.im) :
    fanoFlatSelfEnergy a b g z =
      (g : ℂ) * (Complex.log (z - (a : ℂ)) - Complex.log (z - (b : ℂ))) := by
  have hSlit (u : ℝ) : z - (u : ℂ) ∈ Complex.slitPlane :=
    Or.inr (by simpa using hz.ne')
  have hNZ (u : ℝ) : z - (u : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact hz.ne' hi
  let F (u : ℝ) := -(g : ℂ) * Complex.log (z - (u : ℂ))
  have hF (u : ℝ) : HasDerivAt F ((g : ℂ) / (z - (u : ℂ))) u := by
    have hC := (Complex.hasDerivAt_log (hSlit u)).comp (u : ℂ)
      ((hasDerivAt_id (u : ℂ)).const_sub z)
    apply (hC.const_mul (-(g : ℂ))).comp_ofReal.congr_deriv
    rw [div_eq_mul_inv]
    ring
  have hf : Continuous (fun u : ℝ => (g : ℂ) / (z - (u : ℂ))) :=
    continuous_const.div (by fun_prop) hNZ
  rw [fanoFlatSelfEnergy, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hF u) (hf.intervalIntegrable a b)]
  dsimp [F]
  ring

/-- Eliminating the continuously indexed flat-band channel equations gives
the projected discrete resolvent with its self-energy integral. -/
theorem fano_flat_channel_elimination
    (a b E₀ : ℝ) (c z A : ℂ) (ψ : ℝ → ℂ) (hz : 0 < z.im)
    (hDiscrete : (z - (E₀ : ℂ)) * A - (∫ u in a..b, conj c * ψ u) = 1)
    (hChannel : ∀ u : ℝ, (z - (u : ℂ)) * ψ u = c * A) :
    A = (z - (E₀ : ℂ) - fanoFlatSelfEnergy a b (Complex.normSq c) z)⁻¹ := by
  have hDen (u : ℝ) : z - (u : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact hz.ne' hi
  have hψ (u : ℝ) : ψ u = (c * A) / (z - (u : ℂ)) :=
    (eq_div_iff (hDen u)).mpr (by rw [mul_comm, hChannel])
  have hEq (u : ℝ) : conj c * ψ u =
      ((Complex.normSq c : ℂ) / (z - (u : ℂ))) * A := by
    rw [hψ, ← Complex.mul_conj]
    simp only [div_eq_mul_inv]
    ring
  have hIntegral : (∫ u in a..b, conj c * ψ u) =
      fanoFlatSelfEnergy a b (Complex.normSq c) z * A := by
    simp_rw [hEq]
    rw [intervalIntegral.integral_mul_const] <;> rfl
  rw [hIntegral, ← sub_mul] at hDiscrete
  have hnz : z - (E₀ : ℂ) - fanoFlatSelfEnergy a b (Complex.normSq c) z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hDiscrete
    exact zero_ne_one hDiscrete
  rw [← one_div]
  exact (eq_div_iff hnz).mpr (by rw [mul_comm, hDiscrete])

/-- The imaginary part is the continuum decay half-width, and the real part
is the cutoff-band principal shift. -/
theorem fano_flat_self_energy_boundary (a b g x : ℝ) (ha : a < x) (hb : x < b) :
    Tendsto (fun ε : ℝ => fanoFlatSelfEnergy a b g ((x : ℂ) + (ε : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((fanoFlatShift a b g x : ℂ) - (Real.pi * g : ℝ) * I)) := by
  have hPath (u : ℝ) : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I - (u : ℂ))
      (𝓝[>] 0) (𝓝 ((x : ℂ) - (u : ℂ))) := by
    have hc : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I - (u : ℂ)) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hPos : (x : ℂ) - (a : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using sub_pos.mpr ha)
  have hLa := (Complex.hasDerivAt_log hPos).continuousAt.tendsto.comp (hPath a)
  have hPathB : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I - (b : ℂ))
      (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] ((x : ℂ) - (b : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hPath b, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    change 0 ≤ ((x : ℂ) + (ε : ℂ) * I - (b : ℂ)).im
    simpa using hε.le
  have hLb := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (x : ℂ) - (b : ℂ)) (by simpa using sub_neg.mpr hb) (by simp)).comp hPathB
  have h := (hLa.sub hLb).const_mul (g : ℂ)
  have hVal : (g : ℂ) * (Complex.log ((x : ℂ) - (a : ℂ)) -
      ((Real.log ‖(x : ℂ) - (b : ℂ)‖ : ℂ) + (Real.pi : ℂ) * I)) =
      (fanoFlatShift a b g x : ℂ) - (Real.pi * g : ℝ) * I := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_log (sub_nonneg.mpr ha.le),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hb), neg_sub]
    simp only [fanoFlatShift, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [hVal] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (fano_flat_self_energy_eval a b g _ (by simpa using hε)).symm

/-- The actual continuum discrete resolvent yields the elastic Fano profile
when inserted into the on-shell single-channel scattering formula. -/
theorem fano_flat_continuum_profile (a b g x E₀ : ℝ) (ha : a < x) (hb : x < b)
    (hg : 0 < g) (B : ℂ) (hB : Complex.normSq B = 1) (hB₀ : B ≠ 1) :
    let Γ := Real.pi * g
    let ε₀ := (x - E₀ - fanoFlatShift a b g x) / Γ
    Tendsto (fun ε : ℝ =>
      let z := (x : ℂ) + (ε : ℂ) * I
      let R := (z - (E₀ : ℂ) - fanoFlatSelfEnergy a b g z)⁻¹
      Complex.normSq ((B * (1 - 2 * I * (Γ : ℂ) * R) - 1) / (B - 1)))
      (𝓝[>] 0) (𝓝 (((fanoElasticResidue B).re + ε₀) ^ 2 / (1 + ε₀ ^ 2))) := by
  let Γ := Real.pi * g
  let ε₀ := (x - E₀ - fanoFlatShift a b g x) / Γ
  let D : ℂ := (↑(x - E₀ - fanoFlatShift a b g x) : ℂ) + (Γ : ℂ) * I
  have hΓ : 0 < Γ := mul_pos Real.pi_pos hg
  have hD : D ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simpa [D, hΓ.ne'] using hIm
  have hZ : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * I) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hDen := (hZ.sub (tendsto_const_nhds (x := (E₀ : ℂ)))).sub
    (fano_flat_self_energy_boundary a b g x ha hb)
  have hDenVal : (x : ℂ) - (E₀ : ℂ) -
      ((fanoFlatShift a b g x : ℂ) - (Real.pi * g : ℝ) * I) = D := by
    dsimp [D, Γ]
    push_cast
    ring
  rw [hDenVal] at hDen
  let F (R : ℂ) := Complex.normSq ((B * (1 - 2 * I * (Γ : ℂ) * R) - 1) / (B - 1))
  have hF : Continuous F := by
    have hn : B - 1 ≠ 0 := sub_ne_zero.mpr hB₀
    dsimp [F]
    fun_prop
  have hLimit := (hF.tendsto D⁻¹).comp (hDen.inv₀ hD)
  have hPhase : 1 - 2 * I * (Γ : ℂ) * D⁻¹ =
      ((ε₀ : ℂ) - I) / ((ε₀ : ℂ) + I) := by
    have hε : (ε₀ : ℂ) + I ≠ 0 := fun h => by
      have hi := congrArg Complex.im h
      simp at hi
    have he : D = (Γ : ℂ) * ((ε₀ : ℂ) + I) := by
      dsimp [D, ε₀]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hΓ.ne']
      <;> ring
    rw [he]
    field_simp [hε, Complex.ofReal_ne_zero.mpr hΓ.ne']
    <;> ring
  have hVal : F D⁻¹ = ((fanoElasticResidue B).re + ε₀) ^ 2 / (1 + ε₀ ^ 2) := by
    dsimp [F]
    rw [hPhase, fano_elastic_background_profile B ε₀ hB hB₀]
  rw [hVal] at hLimit
  exact hLimit

end Coelestis.AMOPhysics
