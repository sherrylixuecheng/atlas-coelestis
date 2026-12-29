import Coelestis.NuclearPhysics.BetheBlochOverlap
import Coelestis.NuclearPhysics.BetheBlochTransverseCutoff
import Coelestis.NuclearPhysics.BetheBlochTransverseError

/-!
# NP-20 · Bethe–Bloch estimate for the finite-coordinate/free-electron hybrid

Use units with `c = 1`. Split the loss at a common spatial recoil `Q_c`. The exact
finite-coordinate longitudinal density and the exact straight-bond transverse current
are integrated up to `Q_c`, using the leading Born couplings. The hard integral is in
the same spatial recoil variable, with the exact free-electron kinetic energy and
Jacobian. Its equivalent lower kinetic threshold is
`τ = √(m²+2mQ_c)−m`. The reciprocal endpoint in the transverse integral is
`Qmin/Q_c`. The conventional soft suppression is included as the below-threshold
continuation of the free-electron spin-zero-projectile kernel after subtracting its
Rutherford part.

The error budget includes the finite-momentum longitudinal and transverse estimates,
the omitted tail of the extended transverse integral, the finite-mass hard numerator
correction, and a recoil-coordinate correction. The statewise canonical conditions
for the same Hamiltonian and coordinate matrices derive the Cartesian TRK sums,
so the isotropic strengths are normalized by the electron count. Momentum and polarization axes are paired in the transverse law; both
marginals are normalized Euclidean surface measure.

This is a quantitative estimate for the specified hybrid. Use of the stationary free
electron above the cutoff and of the leading Born couplings is a model input. A
microscopic bound-to-free impulse limit, material-dependent applicability of the
cutoff, spin terms beyond the chosen kernel, and continuum oscillator channels are
outside the result.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Metric
open scoped BigOperators Interval RealInnerProductSpace

/-- Statewise canonical data for the actual coordinate Hamiltonian in its energy basis.
For each Cartesian direction, the remaining Hamiltonian terms commute with that
direction's electron positions. The commutators are imposed only on the ground
state and its position images. -/
def BetheCartesianCanonicalData {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (g : ι) (m ħ : ℝ) : Prop :=
  ∀ d : Fin 3,
    let X := fun k => betheCoordinatePosition basis (fun a => x k a d)
    ∃ (mom : κ → Matrix ι ι ℂ) (U : Matrix ι ι ℂ),
      (∀ k, (mom k).IsHermitian) ∧
      (∀ k, U * X k = X k * U) ∧
      (betheCoordinateTransition basis H =
        ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (mom k * mom k) + U) ∧
      (∀ k j i, ⁅X k, mom j⁆ i g =
        (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g) ∧
      (∀ k j l i, (⁅X k, mom j⁆ * X l) i g =
        (if k = j then Complex.I * ħ else 0) * X l i g)

/-- In the supplied orthonormal energy basis, the same coordinate Hamiltonian
gives the Cartesian oscillator sums by the statewise TRK theorem. -/
theorem bethe_hybrid_cartesian_strength_sum {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (g : ι) (m ħ : ℝ) (d : Fin 3)
    (hm : m ≠ 0) (hPlanck : ħ ≠ 0) (hBasis : basisᴴ * basis = 1)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hCanonical : BetheCartesianCanonicalData basis H x g m ħ) :
    (∑ n : {n : ι // n ≠ g}, Coelestis.Spectroscopy.oscillatorStrength m ħ e
      (∑ k, betheCoordinatePosition basis (fun a => x k a d)) g n) = (Fintype.card κ : ℝ) := by
  let X := fun k => betheCoordinatePosition basis (fun a => x k a d)
  obtain ⟨mom, U, hMom, hU, hHam, hCCR, hCCRx⟩ := hCanonical d
  have hX (k : κ) : (X k).IsHermitian := by
    unfold Matrix.IsHermitian
    apply Matrix.ext
    intro n l
    simp only [X, Matrix.conjTranspose_apply, betheCoordinatePosition, star_sum, star_mul,
      star_star]
    apply Finset.sum_congr rfl
    intro a _
    have hReal : star ((x k a d : ℝ) : ℂ) = (x k a d : ℂ) := by
      simpa only [Complex.star_def] using Complex.conj_ofReal (x k a d)
    rw [hReal]
    ring
  have hDiagonal : betheCoordinateTransition basis H = diagonal (fun j => (e j : ℂ)) := by
    unfold betheCoordinateTransition
    rw [Matrix.mul_assoc, hEigen, ← Matrix.mul_assoc, hBasis, Matrix.one_mul]
  have hDecomp : diagonal (fun j => (e j : ℂ)) =
      ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (mom k * mom k) + U + 0 := by
    rw [← hDiagonal, hHam, add_zero]
  have h := Coelestis.Spectroscopy.trk_sum_rule_many_electron m ħ hm hPlanck e X mom U 0
    hX hMom hU (fun _ => by simp) hDecomp g hCCR hCCRx
  rw [← Finset.sum_subtype (Finset.univ.erase g) (fun n => by simp)
    (fun n => Coelestis.Spectroscopy.oscillatorStrength m ħ e (∑ k, X k) g n)]
  exact h

/-- The exact spatial hard integral and its kinetic version have the same value,
including the recoil Jacobian and the finite two-body endpoint. -/
theorem bethe_hybrid_hard_change_of_recoil (prefactor M m E τ : ℝ)
    (hm : 0 < m) (hτ : 0 < τ) (hRange : τ ≤ betheFreeRecoilMax M m E) :
    let W := betheFreeRecoilMax M m E
    (∫ Q in (τ + τ ^ 2 / (2 * m))..(W + W ^ 2 / (2 * m)),
      betheSpatialHardMomentDensity prefactor M m E Q) =
      (∫ T in τ..W, T * betheExactHardTransfer prefactor M m E T) := by
  intro W
  let f := fun T : ℝ => T + T ^ 2 / (2 * m)
  let g := betheSpatialHardMomentDensity prefactor M m E
  have hT (T : ℝ) (hT : T ∈ Set.uIcc τ W) : 0 < T := by
    rw [Set.uIcc_of_le hRange] at hT
    exact hτ.trans_le hT.1
  have hInverse (T : ℝ) (hT₀ : 0 ≤ T) : Real.sqrt (m ^ 2 + 2 * m * f T) - m = T := by
    have hSquare : m ^ 2 + 2 * m * f T = (m + T) ^ 2 := by
      unfold f
      field_simp [hm.ne'] <;> ring
    rw [hSquare, Real.sqrt_sq (add_nonneg hm.le hT₀)]
    ring
  have hUpper (T : ℝ) (hT' : T ∈ Set.uIcc τ W) : f T ≤ f W := by
    have hT₀ := (hT T hT').le
    rw [Set.uIcc_of_le hRange] at hT'
    unfold f
    exact add_le_add hT'.2 (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hT₀ hT'.2 2) (by positivity))
  have hG : ContinuousOn g (f '' Set.uIcc τ W) := by
    let inverse := fun Q : ℝ => Real.sqrt (m ^ 2 + 2 * m * Q) - m
    have hInv : Continuous inverse := by unfold inverse; fun_prop
    have hInvPos (Q : ℝ) (hQ : Q ∈ f '' Set.uIcc τ W) : 0 < inverse Q := by
      obtain ⟨T, hT', rfl⟩ := hQ
      unfold inverse
      rw [hInverse T (hT T hT').le]
      exact hT T hT'
    refine ContinuousOn.congr (f := fun Q =>
      inverse Q * betheExactHardTransfer prefactor M m E (inverse Q) / (1 + inverse Q / m)) ?_ ?_
    · have hNum : Continuous (fun Q => prefactor / 2 *
          (1 - (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2) * inverse Q)) :=
        continuous_const.mul (continuous_const.sub (continuous_const.mul hInv))
      have hDen : Continuous (fun Q => 1 + inverse Q / m) :=
        continuous_const.add (hInv.div_const m)
      exact (hInv.continuousOn.mul (hNum.continuousOn.div (hInv.pow 2).continuousOn
        (fun Q hQ => pow_ne_zero 2 (hInvPos Q hQ).ne'))).div hDen.continuousOn
        (fun Q hQ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hInvPos Q hQ).le hm.le)))
    · rintro _ ⟨T, hT', rfl⟩
      unfold g betheSpatialHardMomentDensity
      exact if_pos (hUpper T hT')
  have hDeriv (T : ℝ) (_ : T ∈ Set.uIcc τ W) : HasDerivAt f (1 + T / m) T := by
    have h := (hasDerivAt_id T).add ((hasDerivAt_pow 2 T).div_const (2 * m))
    have hf : (id + fun u : ℝ => u ^ 2 / (2 * m)) = f := by
      funext u
      rfl
    have hValue : 1 + ((2 : ℕ) : ℝ) * T ^ ((2 : ℕ) - 1) / (2 * m) = 1 + T / m := by
      norm_num <;> field_simp [hm.ne'] <;> ring
    rw [hf, hValue] at h
    exact h
  have hContDeriv : ContinuousOn (fun T : ℝ => 1 + T / m) (Set.uIcc τ W) := by fun_prop
  have hSub := intervalIntegral.integral_comp_mul_deriv' hDeriv hContDeriv hG
  change (∫ Q in f τ..f W, g Q) = _
  rw [← hSub]
  apply intervalIntegral.integral_congr
  intro T hT'
  have hPos := hT T hT'
  have hDen : (1 + T / m) ≠ 0 := by positivity
  change g (f T) * (1 + T / m) = _
  unfold g betheSpatialHardMomentDensity
  rw [if_pos (hUpper T hT'), hInverse T hPos.le, div_mul_cancel₀ _ hDen]

private theorem bethe_hybrid_exact_hard_correction (P M m E β τ : ℝ)
    (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hτ : 0 < τ)
    (hRange : τ ≤ betheFreeRecoilMax M m E)
    (hβ : β ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2) :
    let W := betheFreeRecoilMax M m E
    (∫ T in (0 : ℝ)..τ, T * (betheExactHardTransfer P M m E T - P / 2 / T ^ 2)) +
      (∫ T in τ..W, T * betheExactHardTransfer P M m E T) =
      (betheSoftSpinCorrection P β W τ +
        (∫ T in τ..W, T * betheHardTransfer P β W T)) + P / 2 * (m * W / (2 * E ^ 2)) := by
  intro W
  let s := (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)
  have hE := hM.trans hEnergy
  have hW := hτ.trans_le hRange
  have hDelta : 0 < E ^ 2 - M ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hEnergy) (add_pos hE hM)]
  have hDen : 0 < M ^ 2 + m ^ 2 + 2 * m * E := by positivity
  have hSlope : s = β ^ 2 / W - m / (2 * E ^ 2) := by
    unfold s W betheFreeRecoilMax
    rw [hβ]
    field_simp [hm.ne', hE.ne', hDelta.ne', hDen.ne'] <;> ring
  have hSuppress : (∫ T in (0 : ℝ)..τ,
      T * (betheExactHardTransfer P M m E T - P / 2 / T ^ 2)) = -(P / 2) * s * τ := by
    calc
      _ = ∫ _ : ℝ in (0 : ℝ)..τ, -(P / 2) * s := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall fun T hT => by
          rw [Set.uIoc_of_le hτ.le] at hT
          unfold betheExactHardTransfer s
          field_simp [hT.1.ne', hm.ne', hE.ne'] <;> ring
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hHard := bethe_exact_hard_moment_sub P M m E β τ hM hm hEnergy hτ hRange hβ
  dsimp only at hHard
  change (∫ T in τ..W, T * betheExactHardTransfer P M m E T) -
    (∫ T in τ..W, T * betheHardTransfer P β W T) = _ at hHard
  rw [hSuppress, hSlope, betheSoftSpinCorrection, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  linear_combination hHard

private theorem bethe_hybrid_longitudinal_cutoff_shift {ι : Type*} [Fintype ι]
    (P recoil a b : ℝ) (weight energy : ι → ℝ) (hEnergy : ∀ n, 0 < energy n)
    (hRecoil : 0 < recoil) (ha : 0 < a) (hb : 0 < b) (hWeights : ∑ n, weight n = 1) :
    betheLongitudinalSoft P recoil b weight energy =
      betheLongitudinalSoft P recoil a weight energy + P / 2 * Real.log (b / a) := by
  rw [bethe_longitudinal_soft_eq P recoil b weight energy hEnergy hRecoil hb,
    bethe_longitudinal_soft_eq P recoil a weight energy hEnergy hRecoil ha]
  have hLog (n : ι) : Real.log (recoil * b / energy n ^ 2) =
      Real.log (recoil * a / energy n ^ 2) + Real.log (b / a) := by
    rw [← Real.log_mul (div_pos (mul_pos hRecoil ha) (pow_pos (hEnergy n) 2)).ne'
      (div_pos hb ha).ne']
    congr 1
    field_simp [ha.ne', (hEnergy n).ne'] <;> ring
  simp_rw [hLog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hWeights, one_mul]
  ring

private theorem bethe_hybrid_longitudinal_mean {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (g : ι)
    (P m β ħ Qc : ℝ) (hm : 0 < m) (hβ : 0 < β) (hPlanck : 0 < ħ) (hQc : 0 < Qc)
    (hGround : ∀ n, n ≠ g → e g < e n)
    (hRange : ∀ n : {n : ι // n ≠ g}, (e n - e g) ^ 2 / (2 * m * β ^ 2) ≤ Qc) :
    let gap := fun n : {n : ι // n ≠ g} => e n - e g
    let min := fun n => gap n ^ 2 / (2 * m * β ^ 2)
    let D := fun u : BetheDirection => ∑ k, betheCoordinatePosition basis
      (fun a => betheProjectedPosition u (x k a))
    let weight := fun n : {n : ι // n ≠ g} =>
      (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength m ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    betheSphereMean (fun u => betheBornSoftLoss P Qc gap min
      (fun n Q => betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q)) =
      betheLongitudinalSoft P (2 * m * β ^ 2) Qc weight gap := by
  intro gap min D weight
  let w := fun (u : BetheDirection) (n : {n : ι // n ≠ g}) =>
    Coelestis.Spectroscopy.oscillatorStrength m ħ e (D u) g n / (Fintype.card κ : ℝ)
  let L := fun n => ∫ Q in min n..Qc, 1 / Q
  have hEnergy (n : {n : ι // n ≠ g}) : 0 < gap n := sub_pos.mpr (hGround n n.2)
  have hRadial : 0 < 2 * m * β ^ 2 := by positivity
  have hMin (n : {n : ι // n ≠ g}) :
      IsLeast {Q : ℝ | ∃ q : ℝ, ⟪q, β⟫ = gap n ∧ Q = ‖q‖ ^ 2 / (2 * m)} (min n) := by
    simpa only [min, Real.norm_eq_abs, sq_abs] using
      bethe_min_recoil_isLeast β m (gap n) hβ.ne' hm
  have hDipole (u : BetheDirection) (n : {n : ι // n ≠ g}) (Q : ℝ)
      (hQ : Q ∈ Set.uIcc (min n) Qc) :
      betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q = w u n * Q / gap n := by
    rw [Set.uIcc_of_le (hRange n)] at hQ
    exact bethe_dipole_form_sq_eq_oscillator_strength m ħ (Fintype.card κ) e (D u) g n Q
      hm.le hPlanck.ne' Fintype.card_ne_zero
      ((div_nonneg (sq_nonneg _) hRadial.le).trans hQ.1) (hGround n n.2).ne'
  have hPoint (u : BetheDirection) :
      betheBornSoftLoss P Qc gap min (fun n Q => betheDipoleFormSq m ħ (Fintype.card κ)
        (D u n g) Q) = P / 2 * ∑ n, w u n * L n := by
    simpa only [betheLongitudinalSoft, L, min, Real.norm_eq_abs, sq_abs] using
      bethe_born_soft_loss_eq_longitudinal (w u) gap min
        (fun n Q => betheDipoleFormSq m ħ (Fintype.card κ) (D u n g) Q)
        β P m Qc hEnergy hβ.ne' hm hQc hMin (hDipole u)
  let ω := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  letI : CompactSpace BetheDirection :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hCont (n : {n : ι // n ≠ g}) : Continuous (fun u => w u n) := by
    have hD : Continuous (fun u => D u n g) := by
      simp only [D, Matrix.sum_apply, betheCoordinatePosition]
      apply continuous_finsetSum _
      intro k _
      apply continuous_finsetSum _
      intro a _
      apply continuous_const.mul
      apply Complex.continuous_ofReal.comp
      unfold betheProjectedPosition
      exact continuous_subtypeVal.inner continuous_const
    unfold w Coelestis.Spectroscopy.oscillatorStrength
    exact ((Complex.continuous_normSq.comp hD).const_mul _).div_const _
  have hInt (n : {n : ι // n ≠ g}) : Integrable (fun u => w u n * L n) ω :=
    ((hCont n).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMean (n : {n : ι // n ≠ g}) : betheSphereMean (fun u => w u n) = weight n := by
    unfold w
    have hDiv : betheSphereMean (fun u => Coelestis.Spectroscopy.oscillatorStrength m ħ e (D u) g n /
        (Fintype.card κ : ℝ)) =
        betheSphereMean (fun u => Coelestis.Spectroscopy.oscillatorStrength m ħ e (D u) g n) /
          (Fintype.card κ : ℝ) := by
      simp only [betheSphereMean, integral_div]
      ring
    rw [hDiv]
    unfold D weight
    rw [bethe_orientation_averaged_oscillator_strength]
  simp_rw [hPoint]
  unfold betheSphereMean
  change (∫ u, P / 2 * ∑ n, w u n * L n ∂ω) / (4 * Real.pi) =
    P / 2 * ∑ n, weight n * L n
  rw [integral_const_mul, mul_div_assoc, integral_finsetSum Finset.univ (fun n _ => hInt n), Finset.sum_div]
  apply congrArg (fun r : ℝ => P / 2 * r)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [integral_mul_const]
  have hn := hMean n
  unfold betheSphereMean at hn
  change (∫ u, w u n ∂ω) / (4 * Real.pi) = _ at hn
  rw [← hn]
  ring

/-- The hybrid microscopic soft response and exact free hard recoil are within an
explicit five-term error budget of the uncorrected Bethe–Bloch mass stopping power. -/
theorem bethe_bloch_hybrid_error_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq σ] [Nonempty κ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (g : ι) (K z A M m E β ħ R Qc ρ : ℝ)
    (μ : Measure (BetheDirection × BetheDirection)) [IsProbabilityMeasure μ]
    (hMomentum : μ.map Prod.fst =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hFrame : ∀ᵐ p ∂μ, ⟪p.1.val, p.2.val⟫ = 0)
    (hK : 0 ≤ K) (hA : 0 < A) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E)
    (hβ : 0 < β ∧ β < 1) (hOnShell : β ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2)
    (hPlanck : 0 < ħ) (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) (hQc : 0 < Qc)
    (hHardRange : Qc ≤ betheFreeRecoilMax M m E + betheFreeRecoilMax M m E ^ 2 / (2 * m))
    (hRho : ρ ≤ 1)
    (hEndpoint : ∀ n, n ≠ g → (e n - e g) ^ 2 / (2 * m * β ^ 2) / Qc ≤ ρ)
    (hGround : ∀ n, n ≠ g → e g < e n)
    (hBasis : basisᴴ * basis = 1)
    (hH : H.IsHermitian) (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hCanonical : BetheCartesianCanonicalData basis H x g m ħ) :
    let gap := fun n : {n : ι // n ≠ g} => e n - e g
    let qMin := fun n => gap n ^ 2 / (2 * m * β ^ 2)
    let weight := fun n : {n : ι // n ≠ g} =>
      (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength m ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    let P := betheMassPrefactor K z (Fintype.card κ : ℝ) A β
    let W := betheFreeRecoilMax M m E
    let τ := Real.sqrt (m ^ 2 + 2 * m * Qc) - m
    let longitudinal := betheSphereMean (fun u => betheBornSoftLoss P Qc gap qMin
      (fun n Q => Complex.normSq
        (betheCoordinateDensity basis (fun k a => betheProjectedPosition u (x k a)) n g
          (Real.sqrt (2 * m * Q) / ħ)) / (Fintype.card κ : ℝ)))
    let transverse := ∑ n, ∫ Q in qMin n..Qc, betheTransverseBornFactor P m β 1 (gap n) Q *
      ∫ p, betheFrameCurrentSq basis H x n g ħ p (Real.sqrt (2 * m * Q) / ħ) ∂μ
    let suppression := ∫ T in (0 : ℝ)..τ,
      T * (betheExactHardTransfer P M m E T - P / 2 / T ^ 2)
    let hard := ∫ Q in Qc..(W + W ^ 2 / (2 * m)), betheSpatialHardMomentDensity P M m E Q
    let standard := P *
      (Real.log (2 * m * β ^ 2 * (1 / (1 - β ^ 2)) * W / betheMeanExcitation weight gap ^ 2) / 2 -
        β ^ 2)
    let longErr := ∑ n, gap n *
      (P * (Real.sqrt (2 * m) / ħ) ^ 3 *
        betheRadialTransitionMoment basis x n g 1 * betheRadialTransitionMoment basis x n g 2 /
        (Fintype.card κ : ℝ) * (2 * (Real.sqrt Qc - Real.sqrt (qMin n))))
    let transErr := ∑ n : {n : ι // n ≠ g}, let B := betheBondTransitionSize basis H x n g ħ
      (P / 2 * gap n * β ^ 2 *
        (2 * R * B ^ 2 * (Real.sqrt (2 * m) / ħ) / (Fintype.card κ : ℝ)) /
        (1 - β ^ 2) ^ 2) * (2 * ((Real.sqrt (qMin n))⁻¹ - (Real.sqrt Qc)⁻¹))
    let tailErr := P / 2 * ((β ^ 2) ^ 2 * ρ / (1 - β ^ 2 * ρ))
    |longitudinal + transverse + suppression + hard - standard| ≤
      longErr + transErr + tailErr + P / 2 * (τ / (2 * m)) + P / 2 * (m * W / (2 * E ^ 2)) := by
  intro gap qMin weight P W τ longitudinal transverse suppression hard standard longErr transErr tailErr
  let b := β ^ 2
  let gammaSq := 1 / (1 - b)
  let recoil := 2 * m * β ^ 2
  let longRef := betheLongitudinalSoft P recoil Qc weight gap
  let kernel := betheTransverseDipoleKernel b
  let tExact := fun n => ∫ Q in qMin n..Qc, betheTransverseBornFactor P m β 1 (gap n) Q *
    ∫ p, betheFrameCurrentSq basis H x n g ħ p (Real.sqrt (2 * m * Q) / ħ) ∂μ
  let tDip := fun n => P / 2 * weight n * (∫ t in qMin n / Qc..1, kernel t)
  let transRef := P / 2 * (Real.log gammaSq - b)
  let tail := P / 2 * ∑ n, weight n * (∫ t in (0 : ℝ)..qMin n / Qc, kernel t)
  let recoilShift := P / 2 * Real.log (Qc / τ)
  let hardShift := P / 2 * (m * W / (2 * E ^ 2))
  have hE := hM.trans hEnergy
  have hβpos : 0 < β := hβ.1
  have hb₀ : 0 ≤ b := sq_nonneg _
  have hb : b < 1 := by
    unfold b
    nlinarith [mul_pos (sub_pos.mpr hβ.2) (by linarith [hβ.1] : 0 < 1 + β)]
  have hGamma : 0 < gammaSq := one_div_pos.mpr (sub_pos.mpr hb)
  have hRecoil : 0 < recoil := by unfold recoil; positivity
  have hP : 0 ≤ P := by unfold P betheMassPrefactor; positivity
  have hW : 0 < W := by
    have hDelta : 0 < E ^ 2 - M ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hEnergy) (add_pos hE hM)]
    unfold W betheFreeRecoilMax
    positivity
  have hτ : 0 < τ := by
    unfold τ
    apply sub_pos.mpr ((Real.lt_sqrt hm.le).mpr _)
    linarith [show 0 < 2 * m * Qc by positivity]
  have hMap : Qc = τ + τ ^ 2 / (2 * m) := by
    have hs : Real.sqrt (m ^ 2 + 2 * m * Qc) ^ 2 = m ^ 2 + 2 * m * Qc :=
      Real.sq_sqrt (by positivity)
    symm
    calc
      _ = (Real.sqrt (m ^ 2 + 2 * m * Qc) ^ 2 - m ^ 2) / (2 * m) := by
        unfold τ
        field_simp [hm.ne'] <;> ring
      _ = _ := by rw [hs]; field_simp [hm.ne'] <;> ring
  have hτW : τ ≤ W := by
    by_contra! h
    have hSquare : W ^ 2 / (2 * m) ≤ τ ^ 2 / (2 * m) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hW.le h.le 2) (by positivity)
    rw [hMap] at hHardRange
    exact (add_lt_add_of_lt_of_le h hSquare).not_ge hHardRange
  have hGap (n : {n : ι // n ≠ g}) : 0 < gap n := sub_pos.mpr (hGround n n.2)
  have hMin (n : {n : ι // n ≠ g}) : 0 < qMin n := div_pos (pow_pos (hGap n) 2) hRecoil
  have hRange (n : {n : ι // n ≠ g}) : qMin n ≤ Qc := by
    exact (div_le_one hQc).mp ((hEndpoint n n.2).trans hRho)
  have hOrth (n : {n : ι // n ≠ g}) : ∑ a, star (basis a n) * basis a g = 0 := by
    have h := congrArg (fun B : Matrix ι ι ℂ => B n g) hBasis
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg n.2] using h
  have hCartesian (d : Fin 3) := bethe_hybrid_cartesian_strength_sum basis H x e g m ħ d
    hm.ne' hPlanck.ne' hBasis hEigen hCanonical
  have hWeights : ∑ n, weight n = 1 := by
    have h := bethe_orientation_averaged_weights_sum basis x e g m ħ hCartesian
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro n _
    have hn := bethe_orientation_averaged_oscillator_strength basis x e g n m ħ
    exact congrArg (fun r : ℝ => r / (Fintype.card κ : ℝ)) hn.symm
  have hWeightNonneg (n : {n : ι // n ≠ g}) : 0 ≤ weight n := by
    unfold weight Coelestis.Spectroscopy.oscillatorStrength
    refine div_nonneg (div_nonneg (Finset.sum_nonneg (fun j _ => ?_)) (by norm_num)) (by positivity)
    exact mul_nonneg (mul_nonneg (by positivity) (hGap n).le) (Complex.normSq_nonneg _)
  have hLerr : |longitudinal - longRef| ≤ longErr := by
    have h := bethe_orientation_averaged_soft_loss_bound basis x g gap qMin P m ħ Qc
      hOrth (fun n => (hGap n).le) hMin hRange hm hPlanck hP
    dsimp only at h
    change |longitudinal - _| ≤ longErr at h
    rw [bethe_hybrid_longitudinal_mean basis x e g P m β ħ Qc hm hβ.1 hPlanck hQc hGround hRange] at h
    exact h
  have hTerr : |transverse - ∑ n, tDip n| ≤ transErr := by
    change |(∑ n, tExact n) - ∑ n, tDip n| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
    simpa only [tExact, tDip, kernel, gap, qMin, b, weight, div_one, one_pow] using
      bethe_frame_transverse_loss_sub_dipole_bound basis H x e n g P m β 1 ħ R Qc μ hPolarization
        hm hβ.1 hβ.2 hPlanck (hGround n n.2) (hRange n) hH hEigen hP hR hRadius
  have hKernel : (∫ t in (0 : ℝ)..1, kernel t) = Real.log gammaSq - b := by
    have h := bethe_transverse_dipole_integral_eq b 0 hb₀ hb le_rfl zero_le_one
    simp only [mul_zero, sub_zero, Real.log_one, add_zero, div_one] at h
    change _ = Real.log (1 / (1 - b)) - 1 + (1 - b) at h
    unfold kernel gammaSq
    linarith only [h]
  have hTail (n : {n : ι // n ≠ g}) :=
    bethe_transverse_dipole_tail b (qMin n / Qc) ρ hb₀ hb
      (div_nonneg (hMin n).le hQc.le) (hEndpoint n n.2) hRho
  have hTref : (∑ n, tDip n) + tail = transRef := by
    have hSum : (∑ n, weight n * (∫ t in qMin n / Qc..1, kernel t)) +
        (∑ n, weight n * (∫ t in (0 : ℝ)..qMin n / Qc, kernel t)) =
          ∫ t in (0 : ℝ)..1, kernel t := by
      calc
        _ = ∑ n, weight n * (∫ t in (0 : ℝ)..1, kernel t) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [← mul_add, add_comm, (hTail n).1]
        _ = _ := by rw [← Finset.sum_mul, hWeights, one_mul]
    unfold tDip tail transRef
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← mul_add, hSum, hKernel]
  have hTailNonneg : 0 ≤ tail := by
    unfold tail
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ =>
      mul_nonneg (hWeightNonneg n) (hTail n).2.1))
  have hTailBound : tail ≤ tailErr := by
    unfold tail tailErr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ n, weight n * (b ^ 2 * ρ / (1 - b * ρ)) :=
        Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hTail n).2.2 (hWeightNonneg n))
      _ = _ := by rw [← Finset.sum_mul, hWeights, one_mul]
  have hTransTotal : |transverse - transRef| ≤ transErr + tailErr := by
    rw [← hTref, show transverse - ((∑ n, tDip n) + tail) =
      (transverse - ∑ n, tDip n) + (-tail) by ring]
    exact (abs_add_le _ _).trans (add_le_add hTerr (by
      rw [abs_neg, abs_of_nonneg hTailNonneg]
      exact hTailBound))
  have hHardChange : hard = ∫ T in τ..W, T * betheExactHardTransfer P M m E T := by
    unfold hard
    rw [hMap, bethe_hybrid_hard_change_of_recoil P M m E τ hm hτ hτW]
  have hHard := bethe_hybrid_exact_hard_correction P M m E β τ hM hm hEnergy hτ hτW hOnShell
  dsimp only at hHard
  change suppression + (∫ T in τ..W, T * betheExactHardTransfer P M m E T) =
    (betheSoftSpinCorrection P β W τ + (∫ T in τ..W, T * betheHardTransfer P β W T)) +
      hardShift at hHard
  rw [← hHardChange] at hHard
  have hLong := bethe_hybrid_longitudinal_cutoff_shift P recoil τ Qc weight gap
    hGap hRecoil hτ hQc hWeights
  change longRef = betheLongitudinalSoft P recoil τ weight gap + recoilShift at hLong
  have hStandard := bethe_bloch_mass_stopping_of_oscillators weight gap K z
    (Fintype.card κ : ℝ) A β recoil gammaSq W τ hWeights hGap hRecoil hGamma hτ hτW
  change (betheLongitudinalSoft P recoil τ weight gap + transRef +
    betheSoftSpinCorrection P β W τ) +
      (∫ T in τ..W, T * betheHardTransfer P β W T) = standard at hStandard
  have hRef : longRef + transRef + suppression + hard = standard + recoilShift + hardShift := by
    linear_combination hLong + hHard + hStandard
  have hRatio : Qc / τ = 1 + τ / (2 * m) := by
    rw [hMap]
    field_simp [hτ.ne', hm.ne'] <;> ring
  have hRatioGe : 1 ≤ Qc / τ := by rw [hRatio]; linarith [show 0 ≤ τ / (2 * m) by positivity]
  have hRecoilShift : |recoilShift| ≤ P / 2 * (τ / (2 * m)) := by
    have hLogNonneg := Real.log_nonneg hRatioGe
    unfold recoilShift
    rw [abs_of_nonneg (mul_nonneg (by positivity) hLogNonneg)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hLog := Real.log_le_sub_one_of_pos (div_pos hQc hτ)
    rw [hRatio] at hLog ⊢
    linarith
  have hHardShift : |hardShift| = P / 2 * (m * W / (2 * E ^ 2)) := by
    unfold hardShift
    rw [abs_of_nonneg (by positivity)]
  have hResidual : longitudinal + transverse + suppression + hard - standard =
      (longitudinal - longRef) + (transverse - transRef) + recoilShift + hardShift := by
    linear_combination hRef
  rw [hResidual]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hLerr hTransTotal)) hRecoilShift))
    hHardShift.le) |>.trans_eq (by ring)

end Coelestis.NuclearPhysics
