import Coelestis.QuantumFieldTheory.WeinbergWittenForwardParent

/-!
# QF-22 · From regular Ward packets to the Weinberg–Witten bound

The Ward commutator fixes the integrated diagonal kernel of a regular
packet through its actual generator expectation. Normalized squared
momentum wave functions yield probability measures on the physical
momentum chart. Concentration and convergence of the generator expectations
identify the forward operator component and give the spacelike rank bound.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace FourierTransform ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

private theorem cutoff_expectation_of_ward_commutator
    {X H I : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure X) (l : Filter I) [l.IsCountablyGenerated]
    (vacuum : H) (create : H →L[ℂ] H) (J : X → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)) ν)
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum) ∂ν) =
      Gen (create vacuum) - create (Gen vacuum))
    (w : I → X → ℂ)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (w i) ν)
    (hBound : ∀ᶠ i in l, ∀ᵐ x ∂ν, ‖w i x‖ ≤ 1)
    (hPoint : ∀ᵐ x ∂ν, Tendsto (fun i => w i x) l (𝓝 1))
    (hIntegrable : ∀ᶠ i in l, Integrable (fun x => w i x • J x (create vacuum)) ν ∧
      Integrable (fun x => w i x • J x vacuum) ν)
    (hVacuumCutoff : Tendsto (fun i => ∫ x, w i x • J x vacuum ∂ν) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J x (create vacuum) ∂ν⟫_ℂ) l (𝓝 ⟪create vacuum, Gen (create vacuum)⟫_ℂ) := by
  let ψ := create vacuum
  let d (x : X) := J x ψ - create (J x vacuum)
  let C (i : I) := ∫ x, w i x • d x ∂ν
  let V (i : I) := ∫ x, w i x • J x vacuum ∂ν
  let Q (i : I) := ∫ x, w i x • J x ψ ∂ν
  have hInt : Integrable d ν := hComm
  have hC : Tendsto C l (𝓝 (∫ x, d x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖d x‖)
      ?_ ?_ hInt.norm ?_
    · filter_upwards [hMeas] with i hi
      exact hi.smul hInt.aestronglyMeasurable
    · filter_upwards [hBound] with i hi
      filter_upwards [hi] with x hx
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · filter_upwards [hPoint] with x hx
      simpa only [one_smul] using hx.smul_const (d x)
  have hWard' : (∫ x, d x ∂ν) = Gen ψ := by
    simpa only [ψ, d, hVacuum, map_zero, sub_zero] using hWard
  rw [hWard'] at hC
  have hEq : (fun i => C i + create (V i)) =ᶠ[l] Q := by
    filter_upwards [hIntegrable] with i hi
    have hψ : Integrable (fun x => w i x • J x ψ) ν := hi.1
    have hΩ : Integrable (fun x => w i x • J x vacuum) ν := hi.2
    have hCreate : Integrable (fun x => create (w i x • J x vacuum)) ν := create.integrable_comp hΩ
    have hDiff : C i = Q i - create (V i) := calc
      C i = ∫ x, (w i x • J x ψ) - create (w i x • J x vacuum) ∂ν := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [d, smul_sub, map_smul]
      _ = (∫ x, w i x • J x ψ ∂ν) - ∫ x, create (w i x • J x vacuum) ∂ν :=
        integral_sub hψ hCreate
      _ = Q i - create (V i) := by rw [create.integral_comp_comm hΩ]
    rw [hDiff, sub_add_cancel]
  have hVC : Tendsto (fun i => create (V i)) l (𝓝 0) := by
    simpa only [map_zero, V, Function.comp_def] using
      (create.continuous.tendsto 0).comp hVacuumCutoff
  have hQ : Tendsto Q l (𝓝 (Gen ψ)) := by
    simpa only [add_zero] using (hC.add hVC).congr' hEq
  have hInner : Continuous (fun x => ⟪ψ, x⟫_ℂ) := continuous_const.inner continuous_id
  exact (hInner.tendsto (Gen ψ)).comp hQ

/-- The Ward commutator of a spatially covariant current with a regular
kernel at the origin identifies the integrated packet diagonal with the
actual generator expectation. The packet need only lie in the domain of
the generator on the regular state space. -/
theorem weinberg_witten_gaussian_diagonal_expectation_of_ward
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (vacuum : H) (create : H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)))
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum)) =
      Gen (create vacuum) - create (Gen vacuum))
    (hInt : ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hVacuumCutoff : Tendsto (fun R : ℝ => ∫ x,
      Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V,
      weinbergWittenRegularPacketKernel K (wave u) p' p)
    (hK : Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (wave (create vacuum)) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (wave (create vacuum)) (w + p) p) 0) :
    (∫ p : V, weinbergWittenRegularPacketKernel K (wave (create vacuum)) p p) = ⟪create vacuum, Gen (create vacuum)⟫_ℂ := by
  let ψ := create vacuum
  let w (R : ℝ) (x : V) := Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2)
  let Kψ := weinbergWittenRegularPacketKernel K (wave ψ)
  let K' (z p : V) := Kψ (z + p) p
  have hCurrent := weinberg_witten_current_translation_of_origin_kernel T hU J hCov wave hWave K hOrigin ψ
  have hMeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (w R) (volume : Measure V) := by
    apply Eventually.of_forall
    intro R
    have h : Continuous (w R) := by dsimp only [w]; fun_prop
    exact h.aestronglyMeasurable
  have hBound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂(volume : Measure V), ‖w R x‖ ≤ 1 := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    refine ae_of_all _ fun x => ?_
    dsimp [w]
    rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hR.le)) (sq_nonneg _)
  have hPoint : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun R : ℝ => w R x) atTop (𝓝 1) := by
    refine ae_of_all _ fun x => ?_
    have h : Tendsto (fun R : ℝ => (R : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
    have hMul : Tendsto (fun R : ℝ => -(R : ℂ)⁻¹ * (‖x‖ : ℂ) ^ 2) atTop (𝓝 0) := by
      simpa only [neg_zero, zero_mul] using h.neg.mul_const ((‖x‖ : ℂ) ^ 2)
    simpa only [w, Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.tendsto 0).comp hMul
  have hPosition := cutoff_expectation_of_ward_commutator
    (volume : Measure V) atTop vacuum create J Gen hVacuum hComm hWard
    w hMeas hBound hPoint hInt hVacuumCutoff
  have hCompare : (fun R => ⟪ψ, ∫ x, w R x • J x ψ⟫_ℂ) =ᶠ[atTop]
      weinbergWittenGaussianCharge K' := by
    filter_upwards [hInt] with R hR
    have hi : Integrable (fun x => w R x • J x ψ) := hR.1
    have hInner : ⟪ψ, ∫ x, w R x • J x ψ⟫_ℂ =
        ∫ x, ⟪ψ, w R x • J x ψ⟫_ℂ :=
      ((innerSL ℂ ψ).integral_comp_comm hi).symm
    rw [hInner, weinbergWittenGaussianCharge]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change ⟪ψ, w R x • J x ψ⟫_ℂ = w R x * 𝓕 (fun z : V => ∫ p : V, K' z p) x
    rw [inner_smul_right, hCurrent x]
    exact congrArg (w R x * ·) (weinberg_witten_translation_kernel_fourier Kψ hK x)
  have hMomentum := weinberg_witten_gaussian_charge_tendsto_diagonal K' hK hContinuous
  have hEqual := tendsto_nhds_unique hMomentum (hPosition.congr' hCompare)
  simpa [K'] using hEqual

/-- Push a packet's spatial momentum probability measure to the
four-momentum chart. -/
noncomputable def weinbergWittenPacketLaw
    {V Q : Type*} [MeasurableSpace V] [MeasurableSpace Q]
    (ν : Measure V) (mom : V → Q) (f : V → ℂ) : Measure Q :=
  (ν.withDensity fun p => ENNReal.ofReal (‖f p‖ ^ 2)).map mom

/-- The normalized squared wave function yields the packet law. Its
expectation of the diagonal component is the weighted kernel diagonal,
and concentration on its momentum chart transfers to the packet law. -/
theorem weinberg_witten_packet_law_diagonal
    {V Q : Type*} [MeasurableSpace V] [MeasurableSpace Q]
    (ν : Measure V) (mom : V → Q) (hMom : Measurable mom)
    (f : V → ℂ) (hWave : Measurable f)
    (hNormInt : Integrable (fun p => ‖f p‖ ^ 2) ν)
    (hNorm : (∫ p, ‖f p‖ ^ 2 ∂ν) = 1)
    (K : V → V → ℂ) (D : Q → ℂ) (hD : Measurable D)
    (hMatch : ∀ p, K p p = D (mom p))
    (hInt : Integrable (fun p => weinbergWittenRegularPacketKernel K f p p) ν) :
    let μ := weinbergWittenPacketLaw ν mom f
    IsProbabilityMeasure μ ∧ Integrable D μ ∧
      (∫ x, D x ∂μ) = (∫ p, weinbergWittenRegularPacketKernel K f p p ∂ν) ∧
      ∀ s : Set Q, MeasurableSet s →
        (∀ᵐ p ∂ν, f p ≠ 0 → mom p ∈ s) → ∀ᵐ x ∂μ, x ∈ s := by
  let weight (p : V) := ENNReal.ofReal (‖f p‖ ^ 2)
  let η := ν.withDensity weight
  have hMeas : Measurable weight := (hWave.norm.pow_const _).ennreal_ofReal
  have hFinite : ∀ᵐ p ∂ν, weight p < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hWeight (p : V) : (weight p).toReal • D (mom p) =
      weinbergWittenRegularPacketKernel K f p p := by
    rw [show (weight p).toReal = ‖f p‖ ^ 2 from ENNReal.toReal_ofReal (sq_nonneg _), ← hMatch,
      Complex.real_smul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold weinbergWittenRegularPacketKernel
    ring
  have hWeighted : Integrable (fun p => (weight p).toReal • D (mom p)) ν :=
    hInt.congr (ae_of_all _ fun p => (hWeight p).symm)
  have hEta : Integrable (D ∘ mom) η :=
    (integrable_withDensity_iff_integrable_smul' hMeas hFinite).2 hWeighted
  change IsProbabilityMeasure (η.map mom) ∧ Integrable D (η.map mom) ∧
    (∫ x, D x ∂η.map mom) = (∫ p, weinbergWittenRegularPacketKernel K f p p ∂ν) ∧
    ∀ s : Set Q, MeasurableSet s → (∀ᵐ p ∂ν, f p ≠ 0 → mom p ∈ s) →
      ∀ᵐ x ∂η.map mom, x ∈ s
  refine ⟨⟨?_⟩, (integrable_map_measure hD.aestronglyMeasurable hMom.aemeasurable).2 hEta, ?_, ?_⟩
  · rw [Measure.map_apply hMom MeasurableSet.univ, Set.preimage_univ]
    change (ν.withDensity weight) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ p, ENNReal.ofReal (‖f p‖ ^ 2) ∂ν = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hNormInt (ae_of_all _ fun p => sq_nonneg ‖f p‖), hNorm,
      ENNReal.ofReal_one]
  · calc
      _ = ∫ p, D (mom p) ∂η := integral_map hMom.aemeasurable hD.aestronglyMeasurable
      _ = ∫ p, (weight p).toReal • D (mom p) ∂ν :=
        integral_withDensity_eq_integral_toReal_smul hMeas hFinite _
      _ = _ := integral_congr_ae (ae_of_all _ hWeight)
  · intro s hs hSupport
    rw [ae_map_iff (p := fun x => x ∈ s) hMom.aemeasurable hs]
    apply (ae_withDensity_iff hMeas).2
    filter_upwards [hSupport] with p hp hw
    exact hp (fun hf => hw (by simp [weight, hf]))

private theorem tendsto_ward_packet_expectations
    (μ : ℕ → Measure P) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (p₀ : P) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hLocal : ∀ n, ∀ᵐ p ∂μ n, dist p p₀ < ρ n)
    (D : P → ℂ) (hD : ContinuousAt D p₀) (hInt : ∀ n, Integrable D (μ n)) :
    Tendsto (fun n => ∫ p, D p ∂μ n) atTop (𝓝 (D p₀)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hHalf : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, hLocalD⟩ := Metric.continuousAt_iff.1 hD (ε / 2) hHalf
  filter_upwards [(tendsto_order.1 hρ).2 δ hδ] with n hn
  letI := hμ n
  have hBound : ∀ᵐ p ∂μ n, ‖D p - D p₀‖ ≤ ε / 2 := by
    filter_upwards [hLocal n] with p hp
    exact le_of_lt (by simpa only [dist_eq_norm] using hLocalD (hp.trans hn))
  have h := norm_integral_le_of_norm_le_const hBound
  rw [integral_sub (hInt n) (integrable_const _), integral_const, probReal_univ, one_smul] at h
  rw [dist_eq_norm]
  exact h.trans_lt (by linarith)

/-- Regular localized Ward packets identify the forward component and
imply the Weinberg–Witten rank bound. The generator expectations may vary
from packet to packet and need only converge to a nonzero value. -/
theorem weinberg_witten_rank_bound_of_localized_ward_packets
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type*} [Group G] {r : ℕ}
    (m : ℤ) (U : G →* (H →ₗ[ℂ] H)) (hUnitary : ∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ))
    (hF : ∀ θ, F * R θ = R (-θ) * F) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (state : P → H)
    (hState : ∀ g p, ∃ c : ℂ, c ≠ 0 ∧ U g (state p) = c • state (Λ g *ᵥ p))
    (hHelicity : ∀ E : ℝ, 0 < E → ∀ θ,
      U (R θ) (state (weinbergWittenAxialMomentum E)) =
        axialRotationPhase m (θ / 2) • state (weinbergWittenAxialMomentum E))
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (hOp : ∀ g (v : Fin r → P) x, O v (U g x) = U g (O (fun j => Λ (g⁻¹) *ᵥ v j) x))
    (a : Fin r → Fin 4)
    (hCont : ContinuousAt (weinbergWittenForwardComponent state O a)
      (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1))
    (hDMeas : Measurable (fun p => weinbergWittenForwardComponent state O a (p, p)))
    (vacuum : H) (create : ℕ → H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (hVacuum : Gen vacuum = 0)
    (hComm : ∀ n, Integrable (fun x => J x (create n vacuum) - create n (J x vacuum)))
    (hWard : ∀ n, (∫ x, J x (create n vacuum) - create n (J x vacuum)) =
      Gen (create n vacuum) - create n (Gen vacuum))
    (hInt : ∀ n, ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create n vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hVacuumCutoff : Tendsto (fun R : ℝ => ∫ x,
      Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V,
      weinbergWittenRegularPacketKernel K (wave u) p' p)
    (hK : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (wave (create n vacuum)) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (wave (create n vacuum)) (w + p) p) 0)
    (mom : V → P) (hMom : Measurable mom)
    (hMatch : ∀ p, K p p = weinbergWittenForwardComponent state O a (mom p, mom p))
    (hStateNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (wave (create n vacuum)))
    (hWaveInt : ∀ n, Integrable (fun p => ‖wave (create n vacuum) p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖wave (create n vacuum) p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (wave (create n vacuum)) p p))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), wave (create n vacuum) p ≠ 0 →
      dist (mom p) (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (q : ℂ) (hq : q ≠ 0)
    (hExpectation : Tendsto (fun n => ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ) atTop (𝓝 q)) :
    (let p₀ := weinbergWittenTransverseMomentum 0 1
     weinbergWittenForwardComponent state O a (p₀, p₀) = q) ∧
    (∃ E v : ℕ → ℝ, (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => weinbergWittenForwardComponent state O a
        (weinbergWittenTransverseMomentum (E n) (v n), weinbergWittenTransverseMomentum (-E n) (v n)))
        atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  let p₀ := weinbergWittenTransverseMomentum 0 1
  let D (p : P) := weinbergWittenForwardComponent state O a (p, p)
  let μ (n : ℕ) := weinbergWittenPacketLaw volume mom (wave (create n vacuum))
  have hRead (n : ℕ) : (∫ p, weinbergWittenRegularPacketKernel K (wave (create n vacuum)) p p) =
      ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ :=
    weinberg_witten_gaussian_diagonal_expectation_of_ward vacuum (create n) J Gen hVacuum
      (hComm n) (hWard n) (hInt n) hVacuumCutoff T hU hCov wave hWave K hOrigin (hK n) (hContinuous n)
  have hLaw (n : ℕ) := weinberg_witten_packet_law_diagonal volume mom hMom
    (wave (create n vacuum)) (hWaveMeas n) (hWaveInt n)
    (by rw [hParseval n, hStateNorm n, one_pow]) K D hDMeas hMatch (hDiagInt n)
  have hPacketEq (n : ℕ) : (∫ p, D p ∂μ n) = ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ :=
    (hLaw n).2.2.1.trans (hRead n)
  have hLocal (n : ℕ) : ∀ᵐ p ∂μ n, dist p p₀ < ρ n :=
    (hLaw n).2.2.2 (Metric.ball p₀ (ρ n)) Metric.isOpen_ball.measurableSet (hSupport n)
  have hDiag : ContinuousAt D p₀ :=
    hCont.comp' (f := fun x : P => (x, x)) (continuous_id.prodMk continuous_id).continuousAt
  have hAverage : Tendsto (fun n => ∫ p, D p ∂μ n) atTop (𝓝 (D p₀)) :=
    tendsto_ward_packet_expectations μ (fun n => (hLaw n).1) p₀ ρ hρ hLocal D hDiag
      (fun n => (hLaw n).2.1)
  have hForward : D p₀ = q :=
    tendsto_nhds_unique hAverage (by simpa only [hPacketEq] using hExpectation)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDirac (n : ℕ) : ∀ᵐ p ∂Measure.dirac p₀, dist p p₀ < δ n := by
    rw [ae_dirac_iff (p := fun p => dist p p₀ < δ n) Metric.isOpen_ball.measurableSet, dist_self]
    dsimp [δ]
    positivity
  -- Once the actual packets have identified the forward value, use the
  -- exact-center instance of the existing kinematic rank theorem.
  let scalarGen : H →ₗ[ℂ] H := q • LinearMap.id
  refine ⟨hForward, weinberg_witten_spacelike_packet_rank_bound m U hUnitary Λ R F hR hRInv
    hF hFlip hBoost state hState hHelicity O hOp a (fun _ => Measure.dirac p₀)
    (fun _ => inferInstance) δ hδ hDirac hCont (fun _ => integrable_dirac (by simp))
    scalarGen (create 0 vacuum) q (hStateNorm 0) (by simp [scalarGen]) hq ?_⟩
  intro n
  change (∫ p, D p ∂Measure.dirac p₀) = q
  rw [integral_dirac, hForward]

end Coelestis.QuantumFieldTheory
