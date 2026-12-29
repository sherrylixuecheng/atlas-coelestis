import Coelestis.QuantumFieldTheory.WeinbergWittenInternalChargeParent

/-!
# QF-22 · Ward packets with an orbit kernel and a weak vacuum cutoff

The regular Fourier kernel is needed on the translated orbit of a tested
packet. The vacuum cutoff contributes through the single matrix element
selected by that packet's creation operator. These two local conditions
suffice for the Gaussian Ward comparison and forward rank bound.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate FourierTransform

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

open private tendsto_ward_packet_expectations from Coelestis.QuantumFieldTheory.WeinbergWittenWardPacketParent

/-- A vacuum cutoff remainder need only vanish in the matrix element
selected by the packet creation operator. -/
theorem weinberg_witten_cutoff_expectation_of_weak_vacuum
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
    (hWeak : Tendsto (fun i => ⟪create vacuum, create (∫ x, w i x • J x vacuum ∂ν)⟫_ℂ) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J x (create vacuum) ∂ν⟫_ℂ) l
      (𝓝 ⟪create vacuum, Gen (create vacuum)⟫_ℂ) := by
  let ψ := create vacuum
  let d (x : X) := J x ψ - create (J x vacuum)
  let read := innerSL ℂ ψ
  let D (x : X) := read (d x)
  let B (i : I) := ∫ x, w i x • J x vacuum ∂ν
  let C (i : I) := ∫ x, w i x * D x ∂ν
  let Q (i : I) := ∫ x, w i x • J x ψ ∂ν
  have hD : Integrable D ν := read.integrable_comp hComm
  have hC : Tendsto C l (𝓝 (∫ x, D x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖D x‖) ?_ ?_ hD.norm ?_
    · filter_upwards [hMeas] with i hi
      exact hi.mul hD.aestronglyMeasurable
    · filter_upwards [hBound] with i hi
      filter_upwards [hi] with x hx
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · filter_upwards [hPoint] with x hx
      simpa only [one_mul] using hx.mul_const (D x)
  have hValue : (∫ x, D x ∂ν) = read (Gen ψ) := by
    change (∫ x, read (d x) ∂ν) = read (Gen ψ)
    rw [read.integral_comp_comm (show Integrable d ν from hComm)]
    have h : (∫ x, d x ∂ν) = Gen ψ := by
      simpa only [d, ψ, hVacuum, map_zero, sub_zero] using hWard
    rw [h]
  have hReadout : (fun i => C i + read (create (B i))) =ᶠ[l] fun i => read (Q i) := by
    filter_upwards [hIntegrable] with i hi
    have hψ : Integrable (fun x => w i x • J x ψ) ν := hi.1
    have hB : Integrable (fun x => w i x • J x vacuum) ν := hi.2
    have hCreate : Integrable (fun x => create (w i x • J x vacuum)) ν := create.integrable_comp hB
    have hDiff : C i = read (Q i - create (B i)) := calc
      C i = ∫ x, read ((w i x • J x ψ) - create (w i x • J x vacuum)) ∂ν := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        change w i x * read (d x) = read ((w i x • J x ψ) - create (w i x • J x vacuum))
        calc
          _ = read (w i x • d x) := (read.map_smul (w i x) (d x)).symm
          _ = _ := by simp only [d, smul_sub, map_smul]
      _ = read (∫ x, (w i x • J x ψ) - create (w i x • J x vacuum) ∂ν) :=
        read.integral_comp_comm (hψ.sub hCreate)
      _ = _ := by rw [integral_sub hψ hCreate, create.integral_comp_comm hB]
    rw [hDiff, map_sub, sub_add_cancel]
  have hWeak' : Tendsto (fun i => read (create (B i))) l (𝓝 0) := hWeak
  rw [hValue] at hC
  change Tendsto (fun i => read (Q i)) l (𝓝 (read (Gen ψ)))
  simpa only [add_zero] using (hC.add hWeak').congr' hReadout

/-- The two-momentum formula for one packet follows from its translation
orbit. The representative on that orbit may be specified almost
everywhere separately for each translation. -/
theorem weinberg_witten_current_translation_on_packet_orbit
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (J : V → H →ₗ[ℂ] H) (ψ : H)
    (hCov : ∀ x, T (Multiplicative.ofAdd x) (J x ψ) = J 0 (T (Multiplicative.ofAdd x) ψ))
    (f : V → ℂ) (translated : V → V → ℂ)
    (hWave : ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f p)
    (K : V → V → ℂ)
    (hOrigin : ∀ x, ⟪T (Multiplicative.ofAdd x) ψ, J 0 (T (Multiplicative.ofAdd x) ψ)⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated x) p' p)
    (x : V) :
    ⟪ψ, J x ψ⟫_ℂ = ∫ p : V, ∫ p' : V,
      Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) *
        weinbergWittenRegularPacketKernel K f p' p := by
  let phase (p : V) := wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p
  have hTransfer (p p' : V) : conj (phase p') * phase p =
      Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) := by
    unfold phase wignerTranslationPhase
    rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  calc
    _ = ⟪T (Multiplicative.ofAdd x) ψ, T (Multiplicative.ofAdd x) (J x ψ)⟫_ℂ :=
      (hU _ _ _).symm
    _ = ⟪T (Multiplicative.ofAdd x) ψ, J 0 (T (Multiplicative.ofAdd x) ψ)⟫_ℂ := by rw [hCov]
    _ = ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated x) p' p := hOrigin x
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hWave x] with p hp
      apply integral_congr_ae
      filter_upwards [hWave x] with p' hp'
      change conj (translated x p') * K p' p * translated x p =
        Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) *
          (conj (f p') * K p' p * f p)
      rw [hp, hp', map_mul, ← hTransfer p p']
      change (conj (phase p') * conj (f p')) * K p' p * (phase p * f p) =
        (conj (phase p') * phase p) * (conj (f p') * K p' p * f p)
      ring

/-- The integrated diagonal of a regular packet equals its generator
expectation when the origin kernel is known along the packet's
translation orbit and only the selected vacuum matrix element vanishes. -/
theorem weinberg_witten_gaussian_diagonal_expectation_of_weak_ward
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
    (hWeakVacuum : Tendsto (fun R : ℝ => ⟪create vacuum,
      create (∫ x, Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum)⟫_ℂ) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x, T (Multiplicative.ofAdd x) (J x (create vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create vacuum)))
    (f : V → ℂ) (translated : V → V → ℂ)
    (hWave : ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f p)
    (K : V → V → ℂ)
    (hOrigin : ∀ x, ⟪T (Multiplicative.ofAdd x) (create vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create vacuum))⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated x) p' p)
    (hK : Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      f (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K f (w + p) p) 0) :
    (∫ p : V, weinbergWittenRegularPacketKernel K f p p) = ⟪create vacuum, Gen (create vacuum)⟫_ℂ := by
  let ψ := create vacuum
  let w (R : ℝ) (x : V) := Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2)
  let Kψ := weinbergWittenRegularPacketKernel K f
  let K' (z p : V) := Kψ (z + p) p
  have hCurrent := weinberg_witten_current_translation_on_packet_orbit T hU J ψ hCov f translated hWave K hOrigin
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
  have hPosition := weinberg_witten_cutoff_expectation_of_weak_vacuum
    (volume : Measure V) atTop vacuum create J Gen hVacuum hComm hWard
    w hMeas hBound hPoint hInt hWeakVacuum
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

/-- Localized regular packets with orbit kernels and weak vacuum cutoff
remainders identify the forward component. Convergence of the generator
expectations to a nonzero limit gives the spacelike rank bound. -/
theorem weinberg_witten_rank_bound_of_weak_ward_packets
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
    (hWeakVacuum : ∀ n, Tendsto (fun R : ℝ => ⟪create n vacuum,
      create n (∫ x, Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum)⟫_ℂ) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ n x, T (Multiplicative.ofAdd x) (J x (create n vacuum)) =
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum)))
    (f : ℕ → V → ℂ) (translated : ℕ → V → V → ℂ)
    (hWave : ∀ n, ∀ x : V, ∀ᵐ p ∂(volume : Measure V), translated n x p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * f n p)
    (K : V → V → ℂ)
    (hOrigin : ∀ n x, ⟪T (Multiplicative.ofAdd x) (create n vacuum),
      J 0 (T (Multiplicative.ofAdd x) (create n vacuum))⟫_ℂ =
      ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (translated n x) p' p)
    (hK : ∀ n, Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (f n) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ∀ n, ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (f n) (w + p) p) 0)
    (mom : V → P) (hMom : Measurable mom)
    (hMatch : ∀ p, K p p = weinbergWittenForwardComponent state O a (mom p, mom p))
    (hStateNorm : ∀ n, ‖create n vacuum‖ = 1)
    (hWaveMeas : ∀ n, Measurable (f n))
    (hWaveInt : ∀ n, Integrable (fun p => ‖f n p‖ ^ 2))
    (hParseval : ∀ n, (∫ p, ‖f n p‖ ^ 2) = ‖create n vacuum‖ ^ 2)
    (hDiagInt : ∀ n, Integrable (fun p => weinbergWittenRegularPacketKernel K (f n) p p))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂(volume : Measure V), f n p ≠ 0 →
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
  let μ (n : ℕ) := weinbergWittenPacketLaw volume mom (f n)
  have hRead (n : ℕ) : (∫ p, weinbergWittenRegularPacketKernel K (f n) p p) =
      ⟪create n vacuum, Gen (create n vacuum)⟫_ℂ :=
    weinberg_witten_gaussian_diagonal_expectation_of_weak_ward vacuum (create n) J Gen hVacuum
      (hComm n) (hWard n) (hInt n) (hWeakVacuum n) T hU (hCov n) (f n) (translated n) (hWave n) K (hOrigin n)
      (hK n) (hContinuous n)
  have hLaw (n : ℕ) := weinberg_witten_packet_law_diagonal volume mom hMom
    (f n) (hWaveMeas n) (hWaveInt n)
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
