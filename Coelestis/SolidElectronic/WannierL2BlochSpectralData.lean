import CoelestisShared.WannierL2BlochOperators
import Coelestis.SolidElectronic.WannierBravaisFourierKinetic
import Coelestis.SolidElectronic.WannierFermiGapContours

/-!
# BS-15 · Common Fourier graph for L² Bloch potentials

The chart coordinate is the Fourier coefficient multiplied by the fixed
weight `1 + ∑ nⱼ²`. Consequently the physical inclusion and the
square-integrable potential term do not depend on momentum. The free
quadratic symbol supplies the entire dependence on complex momentum.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, Eq. (1) and the discussion of analytic
Bloch Hamiltonians for square-integrable potentials. Catalogue parent
BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory UnitAddTorus Filter Set
open scoped Classical Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance l2BlochCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance l2BlochCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance l2BlochCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The inclusion divides each chart coordinate by the fixed kinetic weight. -/
theorem wannier_l2_bloch_inclusion_repr {d : ℕ} (hd : d ≤ 3)
    (f : WannierL2BlochDomain d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (wannierL2BlochInclusion hd f) n =
      ((wannierKineticWeight n)⁻¹ : ℝ) * f n :=
  wannier_kinetic_fourier_synthesis_repr _ _ f n

/-- The physical inclusion of the common graph domain is injective. -/
theorem wannier_l2_bloch_inclusion_injective {d : ℕ} (hd : d ≤ 3) :
    Function.Injective (wannierL2BlochInclusion hd) := by
  intro f g h
  apply lp.ext
  funext n
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero (wannier_l2_bloch_weight_pos n).ne'))
  rw [← wannier_l2_bloch_inclusion_repr hd, ← wannier_l2_bloch_inclusion_repr hd, h]

private lemma l2_bloch_weighted_multiplier_repr {d : ℕ} (a : (Fin d → ℤ) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ n, |a n| ≤ C * wannierKineticWeight n)
    (f : WannierL2BlochDomain d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (l2BlochWeightedMultiplier a C hC h f) n =
      (a n : ℂ) * (((wannierKineticWeight n)⁻¹ : ℝ) * f n) := by
  unfold l2BlochWeightedMultiplier
  rw [ContinuousLinearMap.comp_apply]
  change wannierL2TorusFourier d
    ((wannierL2TorusFourier d).symm (wannierFourierDiagonal _ _ _ _ f)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, wannier_fourier_diagonal_apply, Complex.ofReal_div,
    Complex.ofReal_inv, div_eq_mul_inv, mul_assoc]

/-- Complex Bloch kinetic symbol in reciprocal coordinates `F`. -/
noncomputable def wannierL2BlochSymbol {d : ℕ} (F : (Fin d → ℤ) → (Fin d → ℝ))
    (z : Fin d → ℂ) (n : Fin d → ℤ) : ℂ := ∑ j, ((F n j : ℂ) + z j)^2

/-- Real shifted quadratic kinetic symbol on the position-torus cell. -/
noncomputable def wannierL2BlochRealEnergy {d : ℕ} (F : (Fin d → ℤ) → (Fin d → ℝ))
    (k : Fin d → ℝ) (n : Fin d → ℤ) : ℝ := ∑ j, (F n j + k j)^2

private lemma l2_bloch_real_symbol {d : ℕ} (F : (Fin d → ℤ) → (Fin d → ℝ))
    (k : Fin d → ℝ) (n : Fin d → ℤ) :
    (wannierL2BlochRealEnergy F k n : ℂ) = wannierL2BlochSymbol F (fun j => (k j : ℂ)) n := by
  simp only [wannierL2BlochRealEnergy, wannierL2BlochSymbol, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.ofReal_pow]

/-- The Bloch Hamiltonian family is entire in the operator norm of the
fixed Fourier chart. -/
theorem wannier_l2_bloch_hamiltonian_analytic {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d) (z : Fin d → ℂ) :
    AnalyticAt ℂ (wannierL2BlochHamiltonian hd F C hC hF V) z := by
  unfold wannierL2BlochHamiltonian
  apply analyticAt_const.add
  apply Finset.analyticAt_fun_sum
  intro j _
  have hj : AnalyticAt ℂ (fun w : Fin d → ℂ => w j) z :=
    (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt z
  exact ((analyticAt_const.mul hj).smul analyticAt_const).add ((hj.pow 2).smul analyticAt_const)

/-- The kinetic part of the fixed-graph Hamiltonian is the reciprocal
quadratic multiplier on the physical Fourier coefficients. -/
theorem wannier_l2_bloch_kinetic_repr {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d) (z : Fin d → ℂ) (f : WannierL2BlochDomain d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (wannierL2BlochHamiltonian hd F C hC hF V z f -
      wannierL2PotentialMul V (wannierL2BlochSection hd f)) n = wannierL2BlochSymbol F z n *
      wannierL2TorusFourier d (wannierL2BlochInclusion hd f) n := by
  unfold wannierL2BlochHamiltonian
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  rw [add_right_comm, add_sub_cancel_right]
  simp only [map_add, map_sum, map_smul, lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, l2_bloch_weighted_multiplier_repr,
    wannier_l2_bloch_inclusion_repr, wannierL2BlochSymbol, Complex.ofReal_sum, Complex.ofReal_pow,
    Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The graph potential term is exactly multiplication by the physical
L² potential on the included wavefunction. -/
theorem wannier_l2_bloch_potential_ae {d : ℕ} (hd : d ≤ 3)
    (V : WannierL2BlochCell d) (f : WannierL2BlochDomain d) :
    wannierL2PotentialMul V (wannierL2BlochSection hd f) =ᵐ[volume]
      fun x => V x * wannierL2BlochInclusion hd f x := by
  filter_upwards [wannier_l2_potential_mul_apply V (wannierL2BlochSection hd f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin d)))
      (wannierL2BlochSection hd f)] with x h₁ h₂
  change wannierL2BlochInclusion hd f x = wannierL2BlochSection hd f x at h₂
  rw [h₁, h₂]


private theorem l2_bloch_weighted_chart_equiv {d : ℕ} (a b : (Fin d → ℤ) → ℝ)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (Ca Cb : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hab : ∀ n, a n ≤ Ca * b n) (hba : ∀ n, b n ≤ Cb * a n) :
    ∃ S : WannierL2BlochDomain d ≃L[ℂ] WannierL2BlochDomain d,
      ∀ f n, S f n = ((a n / b n : ℝ) : ℂ) * f n := by
  let A := wannierFourierDiagonal (fun n => ((a n / b n : ℝ) : ℂ)) Ca hCa (by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (ha n) (hb n)), div_le_iff₀ (hb n)]
    exact hab n)
  let B := wannierFourierDiagonal (fun n => ((b n / a n : ℝ) : ℂ)) Cb hCb (by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hb n) (ha n)), div_le_iff₀ (ha n)]
    exact hba n)
  have hEvalA (f : WannierL2BlochDomain d) (n : Fin d → ℤ) : A f n = ((a n / b n : ℝ) : ℂ) * f n :=
    wannier_fourier_diagonal_apply _ _ _ _ f n
  have hEvalB (f : WannierL2BlochDomain d) (n : Fin d → ℤ) : B f n = ((b n / a n : ℝ) : ℂ) * f n :=
    wannier_fourier_diagonal_apply _ _ _ _ f n
  have hAB (n : Fin d → ℤ) : ((a n / b n : ℝ) : ℂ) * ((b n / a n : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have he : a n / b n * (b n / a n) = 1 := by field_simp [(ha n).ne', (hb n).ne']
    rw [he, Complex.ofReal_one]
  let S : WannierL2BlochDomain d ≃L[ℂ] WannierL2BlochDomain d :=
    { toFun := A
      invFun := B
      map_add' := map_add A
      map_smul' := map_smul A
      left_inv := by
        intro f
        apply lp.ext
        funext n
        rw [hEvalB, hEvalA, ← mul_assoc, mul_comm ((b n / a n : ℝ) : ℂ), hAB, one_mul]
      right_inv := by
        intro f
        apply lp.ext
        funext n
        rw [hEvalA, hEvalB, ← mul_assoc, hAB, one_mul]
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  exact ⟨S, hEvalA⟩

/-- For a positive mass, the shifted inverse coordinate and the fixed
second-order chart have the same Banach domain. -/
theorem wannier_l2_bloch_shifted_chart {d : ℕ}
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (k : Fin d → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (m : ℝ) (hm : 1 ≤ m) :
    ∃ S : WannierL2BlochDomain d ≃L[ℂ] WannierL2BlochDomain d,
      ∀ f n, S f n = (((m + wannierL2BlochRealEnergy F k n) / wannierKineticWeight n : ℝ) : ℂ) * f n := by
  let a n := m + wannierL2BlochRealEnergy F k n
  let K := ∑ j, (k j)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha n : 0 < a n := by
    have h₀ : 0 ≤ wannierL2BlochRealEnergy F k n := by unfold wannierL2BlochRealEnergy; positivity
    dsimp [a]
    linarith
  refine l2_bloch_weighted_chart_equiv a wannierKineticWeight ha wannier_l2_bloch_weight_pos
    (m + 2 * C + 2 * K) κ⁻¹ (by positivity) (by positivity) ?_ ?_
  · intro n
    have he : wannierL2BlochRealEnergy F k n ≤ 2 * (∑ j, (F n j)^2) + 2 * K := by
      unfold wannierL2BlochRealEnergy
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (F n j - k j)]
    have hW : 1 ≤ wannierKineticWeight n :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (n j : ℝ))
    have hh := mul_le_mul_of_nonneg_right hW (by linarith : 0 ≤ m + 2 * K)
    dsimp [a]
    nlinarith [hF n]
  · intro n
    rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
    exact (hGrowth n).trans (add_le_add_left hm _)

/-- Pointwise real spectral data on the common graph domain. The proof
transports the compact shifted reference inverse and its complete
eigenbasis by an explicit weighted Fourier equivalence. -/
theorem wannier_l2_bloch_real_spectral_data {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (k : Fin d → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))
    ∃ (m : ℝ) (B : E →L[ℂ] D), 1 ≤ m ∧
      B ∘L ((-(m : ℂ)) • J - H) = 1 ∧ ((-(m : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ),
        (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  intro E D J H
  let ω := wannierL2BlochRealEnergy F k
  have hω n : 0 ≤ ω n := by unfold ω wannierL2BlochRealEnergy; positivity
  obtain ⟨m, J', H', B', hm, _, hJ', hH', hL', hR', hCompact', ι, b', u', eig, hLift', hEig'⟩ :=
    wannier_l2_potential_compact_graph_eigenbasis hd ω hω κ hκ hGrowth V hV
  obtain ⟨S, hS⟩ := wannier_l2_bloch_shifted_chart F C hC hF k κ hκ hGrowth m hm
  let β := wannierL2TorusFourier d
  have hPos (n : Fin d → ℤ) : 0 < m + ω n := by linarith [hω n]
  have hJ (f : D) : J f = J' (S f) := by
    apply β.injective
    apply lp.ext
    funext n
    change β (wannierL2BlochInclusion hd f) n = β (J' (S f)) n
    rw [wannier_l2_bloch_inclusion_repr, hJ', hS, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos n).ne'), one_mul]
  have hKinetic (f : D) : H f - wannierL2PotentialMul V (wannierL2BlochSection hd f) =
      β.symm (S f) - (m : ℂ) • J f := by
    apply β.injective
    apply lp.ext
    funext n
    change β (wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ)) f -
      wannierL2PotentialMul V (wannierL2BlochSection hd f)) n = _
    rw [wannier_l2_bloch_kinetic_repr, ← l2_bloch_real_symbol]
    simp only [map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hS, J, β, wannier_l2_bloch_inclusion_repr,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    push_cast
    ring
  have hH (f : D) : H f = H' (S f) := by
    apply Lp.ext
    let v := wannierL2PotentialMul V (wannierL2BlochSection hd f)
    have he := sub_eq_iff_eq_add.mp (hKinetic f)
    change H f = β.symm (S f) - (m : ℂ) • J f + v at he
    filter_upwards [hH' (S f), wannier_l2_bloch_potential_ae hd V f,
      Lp.coeFn_add (β.symm (S f) - (m : ℂ) • J f) v,
      Lp.coeFn_sub (β.symm (S f)) ((m : ℂ) • J f), Lp.coeFn_smul (m : ℂ) (J f)] with x h₁ h₂ h₃ h₄ h₅
    change v x = V x * J f x at h₂
    change H f x = H' (S f) x
    rw [h₁, ← hJ f, he, h₃]
    change (β.symm (S f) - (m : ℂ) • J f) x + v x = _
    change (β.symm (S f) - (m : ℂ) • J f) x = β.symm (S f) x - ((m : ℂ) • J f) x at h₄
    change ((m : ℂ) • J f) x = (m : ℂ) * J f x at h₅
    rw [h₄, h₅, h₂] <;> rfl
  obtain ⟨⟨B, hL, hR, hCompact⟩, b, u, hLift, hEig⟩ :=
    wannier_graph_spectral_data_transport J H J' H' S (LinearIsometryEquiv.refl ℂ E)
      hJ hH (-(m : ℂ)) B' hL' hR' hCompact' b' u' eig hLift' hEig'
  exact ⟨m, B, hm, hL, hR, hCompact, ι, b, u, eig, hLift, hEig⟩


/-- Reality of the L² potential gives symmetry of each real graph fiber. -/
theorem wannier_l2_bloch_real_symmetric {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x)
    (k : Fin d → ℝ) (f g : WannierL2BlochDomain d) :
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))
    inner ℂ (H f) (J g) = inner ℂ (J f) (H g) := by
  intro J H
  let W := wannierL2PotentialMul V ∘L wannierL2BlochSection hd
  let T := H - W
  let β := wannierL2TorusFourier d
  have hT (u : WannierL2BlochDomain d) (n : Fin d → ℤ) :
      β (T u) n = (wannierL2BlochRealEnergy F k n : ℂ) * β (J u) n := by
    rw [l2_bloch_real_symbol]
    exact wannier_l2_bloch_kinetic_repr hd F C hC hF V _ u n
  have hFree : inner ℂ (T f) (J g) = inner ℂ (J f) (T g) := by
    rw [← β.inner_map_map, ← β.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [hT, hT, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hPot : inner ℂ (W f) (J g) = inner ℂ (J f) (W g) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wannier_l2_bloch_potential_ae hd V f, wannier_l2_bloch_potential_ae hd V g, hV]
      with x hf hg hv
    change W f x = V x * J f x at hf
    change W g x = V x * J g x at hg
    rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have hv' : (starRingEnd ℂ) (V x) = V x := hv
    rw [hv']
    ring
  have hSum (u : WannierL2BlochDomain d) : H u = T u + W u := by
    change H u = H u - W u + W u
    abel
  rw [hSum f, hSum g, inner_add_left, inner_add_right, hFree, hPot]

/-- A uniform coercive lower estimate on a region of real momenta yields
one negative half-line in the resolvent sets of all graph fibers there. -/
theorem wannier_l2_bloch_uniform_negative_reference {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (K : Set (Fin d → ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ k ∈ K, ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (V : WannierL2BlochCell d) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ k ∈ K, ∀ m ≥ M,
        WannierGraphInvertible ((-(m : ℂ)) • wannierL2BlochInclusion hd -
          wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))) := by
  let σ (n : Fin d → ℤ) := (κ/2) * wannierKineticWeight n
  have hσ n : 0 ≤ σ n := mul_nonneg (half_pos hκ).le (wannier_l2_bloch_weight_pos n).le
  have hσGrowth n : (κ/2) * wannierKineticWeight n ≤ 1 + σ n := by dsimp [σ]; linarith
  have hLim := wannier_kinetic_resolvent_square_tendsto_zero hd σ hσ (κ/2) (half_pos hκ) hσGrowth
  have hLim' : Tendsto (fun m : ℝ => ‖V‖ * Real.sqrt (∑' n, (m + σ n)⁻¹^2)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hLim).const_mul ‖V‖
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and
    (hLim'.eventually (gt_mem_nhds zero_lt_one)))
  have hM₀ := (hM M le_rfl).1
  refine ⟨2*M, by linarith, fun k hk m hm => ?_⟩
  have hmHalf : M ≤ m/2 := by linarith
  have hm₀ : 1 ≤ m := by linarith
  let ω := wannierL2BlochRealEnergy F k
  have hω n : 0 ≤ ω n := by unfold ω wannierL2BlochRealEnergy; positivity
  have hPos n : 0 < m + ω n := by linarith [hω n]
  let a (n : Fin d → ℤ) : ℂ := ((m+ω n)⁻¹ : ℝ)
  have ha : Summable (fun n => ‖a n‖^2) := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      wannier_kinetic_resolvent_square_summable hd ω hω κ hκ (hGrowth k hk) m hm₀
  have hbd : (∑' n, ‖a n‖^2) ≤ ∑' n, (m/2 + σ n)⁻¹^2 := by
    apply ha.tsum_le_tsum _ (wannier_kinetic_resolvent_square_summable hd σ hσ _ (half_pos hκ)
      hσGrowth _ (hM _ hmHalf).1)
    intro n
    have he : m/2 + σ n ≤ m + ω n := by
      unfold σ
      linarith [hω n, hGrowth k hk n]
    have h₀ : 0 < m/2 + σ n := by linarith [hσ n]
    simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (sq_le_sq₀ (inv_nonneg.mpr (hPos n).le) (inv_nonneg.mpr h₀.le)).mpr
      ((inv_le_inv₀ (hPos n) h₀).mpr he)
  obtain ⟨S, hS⟩ := wannier_l2_bloch_shifted_chart F C hC hF k κ hκ (hGrowth k hk) m hm₀
  let β := wannierL2TorusFourier d
  let A : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] WannierL2BlochCell d := ContinuousMap.toLp 2 volume ℂ
  let T := wannierKineticFourierSynthesis a ha
  let J := wannierL2BlochInclusion hd
  let H := wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))
  let W := wannierL2PotentialMul V
  let Z := (W ∘L T) ∘L β.toContinuousLinearEquiv.toContinuousLinearMap
  have hβ : ‖β.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (β.norm_map x).le
  have hZ : ‖Z‖ < 1 :=
    calc
      _ ≤ ‖W ∘L T‖ * ‖β.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖W ∘L T‖ * 1 := mul_le_mul_of_nonneg_left hβ (norm_nonneg _)
      _ ≤ ‖V‖ * Real.sqrt (∑' n, ‖a n‖^2) := by
        rw [mul_one]
        exact wannier_l2_potential_fourier_norm_bound V a ha
      _ ≤ ‖V‖ * Real.sqrt (∑' n, (m/2 + σ n)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbd) (norm_nonneg _)
      _ < 1 := (hM _ hmHalf).2
  have hSection (f : WannierL2BlochDomain d) : T (S f) = wannierL2BlochSection hd f := by
    apply ContinuousMap.toLp_injective (p := 2) (μ := volume) (𝕜 := ℂ)
    apply β.injective
    apply lp.ext
    funext n
    change wannierL2TorusFourier d (A (T (S f))) n =
      wannierL2TorusFourier d (wannierL2BlochInclusion hd f) n
    rw [wannier_kinetic_fourier_synthesis_repr, hS, wannier_l2_bloch_inclusion_repr]
    simp only [a, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos n).ne'), one_mul]
  have hKinetic (f : WannierL2BlochDomain d) : H f - W (wannierL2BlochSection hd f) =
      β.symm (S f) - (m : ℂ) • J f := by
    apply β.injective
    apply lp.ext
    funext n
    change β (wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ)) f -
      wannierL2PotentialMul V (wannierL2BlochSection hd f)) n = _
    rw [wannier_l2_bloch_kinetic_repr, ← l2_bloch_real_symbol]
    simp only [map_sub, map_smul, β.apply_symm_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hS, J, β, wannier_l2_bloch_inclusion_repr, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    push_cast
    ring
  let G := -(1 + Z)
  let P := S.trans β.symm.toContinuousLinearEquiv
  have hZneg : ‖-Z‖ < 1 := by rwa [norm_neg]
  have hZu := (Units.oneSub (-Z) hZneg).isUnit
  rw [Units.val_oneSub, sub_neg_eq_add] at hZu
  have hG : IsUnit G := hZu.neg
  let B := P.symm.toContinuousLinearMap ∘L Ring.inverse G
  have he : (-(m : ℂ)) • J - H = G ∘L P.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro f
    have h₁ := sub_eq_iff_eq_add.mp (hKinetic f)
    have h₂ : Z (P f) = W (wannierL2BlochSection hd f) := by
      change W (T (β (β.symm (S f)))) = _
      rw [β.apply_symm_apply, hSection]
    change (-(m : ℂ)) • J f - H f = -(P f + Z (P f))
    rw [h₁, h₂, neg_smul]
    change -((m : ℂ) • J f) - (P f - (m : ℂ) • J f + W (wannierL2BlochSection hd f)) = _
    abel
  refine ⟨B, ?_, ?_⟩
  · rw [he]
    apply ContinuousLinearMap.ext
    intro f
    change P.symm (Ring.inverse G (G (P f))) = f
    rw [show Ring.inverse G (G (P f)) = P f from
      DFunLike.congr_fun (Ring.inverse_mul_cancel G hG) (P f), P.symm_apply_apply]
  · rw [he]
    apply ContinuousLinearMap.ext
    intro f
    change G (P (P.symm (Ring.inverse G f))) = f
    rw [P.apply_symm_apply]
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel G hG) f

/-- Every real eigenvalue on a uniformly coercive momentum region is
bounded below by the common negative-resolvent threshold. -/
theorem wannier_l2_bloch_uniform_eigenvalue_lower_bound {d : ℕ} (hd : d ≤ 3)
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n, (∑ j, (F n j)^2) ≤ C * wannierKineticWeight n)
    (K : Set (Fin d → ℝ)) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ k ∈ K, ∀ n, κ * wannierKineticWeight n ≤ 1 + wannierL2BlochRealEnergy F k n)
    (V : WannierL2BlochCell d) :
    ∃ L : ℝ, ∀ k ∈ K, ∀ (f : WannierL2BlochDomain d) (e : ℝ),
      wannierL2BlochInclusion hd f ≠ 0 →
      wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ)) f =
        (e : ℂ) • wannierL2BlochInclusion hd f → L < e := by
  obtain ⟨M, _, hM⟩ := wannier_l2_bloch_uniform_negative_reference hd F C hC hF K κ hκ hGrowth V
  refine ⟨-M, fun k hk f e hf he => ?_⟩
  by_contra! h
  obtain ⟨B, hL, _⟩ := hM k hk (-e) (by linarith)
  have hz : ((-((-e : ℝ) : ℂ)) • wannierL2BlochInclusion hd -
    wannierL2BlochHamiltonian hd F C hC hF V (fun j => (k j : ℂ))) f = 0 := by
    simp [he]
  have hZero := DFunLike.congr_fun hL f
  rw [ContinuousLinearMap.comp_apply, hz, map_zero, ContinuousLinearMap.one_apply] at hZero
  exact hf (by rw [← hZero, map_zero])


/-- Reciprocal translation in the physical cell Hilbert space, defined
by reindexing the normalized Fourier basis. -/
noncomputable def wannierL2BlochReciprocal {d : ℕ} (g : Fin d → ℤ) :
    WannierL2BlochCell d ≃ₗᵢ[ℂ] WannierL2BlochCell d :=
  ((mFourierBasis (d := Fin d)).reindex (Equiv.addRight g).symm).repr.trans
    (wannierL2TorusFourier d).symm

/-- A reciprocal translation shifts the Fourier label. -/
theorem wannier_l2_bloch_reciprocal_repr {d : ℕ} (g : Fin d → ℤ)
    (u : WannierL2BlochCell d) (n : Fin d → ℤ) :
    wannierL2TorusFourier d (wannierL2BlochReciprocal g u) n =
      wannierL2TorusFourier d u (n + g) := by
  unfold wannierL2BlochReciprocal
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    HilbertBasis.repr_apply_apply, HilbertBasis.reindex_apply, HilbertBasis.repr_apply_apply]
  rfl

/-- In position space the reciprocal shift is multiplication by the
negative reciprocal Fourier character. -/
theorem wannier_l2_bloch_reciprocal_ae {d : ℕ} (g : Fin d → ℤ) (u : WannierL2BlochCell d) :
    wannierL2BlochReciprocal g u =ᵐ[volume] fun x => mFourier (-g) x * u x := by
  have hLp : MemLp (fun x => mFourier (-g) x * u x) 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    (Lp.memLp u).of_le_mul ((mFourier (-g)).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by
          simpa only [mFourier_norm] using (mFourier (-g)).norm_coe_le_norm x) (norm_nonneg _))
  let v := hLp.toLp (fun x => mFourier (-g) x * u x)
  have he : wannierL2BlochReciprocal g u = v := by
    apply (wannierL2TorusFourier d).injective
    apply lp.ext
    funext n
    rw [wannier_l2_bloch_reciprocal_repr, wannierL2TorusFourier, mFourierBasis_repr, mFourierBasis_repr]
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with x hx
    change v x = _ at hx
    rw [hx]
    change mFourier (-(n+g)) x * u x = mFourier (-n) x * (mFourier (-g) x * u x)
    rw [neg_add, mFourier_add, mul_assoc]
  rw [he]
  exact hLp.coeFn_toLp

/-- The same bounded domain reindex intertwines the physical inclusion and
all complex Bloch Hamiltonians under a reciprocal translation. The L²
potential is handled by almost-everywhere multiplication. -/
theorem wannier_l2_bloch_bravais_covariance {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d) (g : Fin d → ℤ) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V
    ∃ S : WannierL2BlochDomain d ≃L[ℂ] WannierL2BlochDomain d,
      (∀ f, J (S f) = wannierL2BlochReciprocal g (J f)) ∧
      ∀ z f, H (z + fun j => ((wannierBravaisReciprocal B g j : ℝ) : ℂ)) (S f) =
        wannierL2BlochReciprocal g (H z f) := by
  intro C hC J H
  obtain ⟨S, hS⟩ := wannier_weighted_fourier_reindex g
  let T := wannierL2BlochReciprocal g
  let β := wannierL2TorusFourier d
  let W := wannierL2PotentialMul V ∘L wannierL2BlochSection hd
  have hJ (f : WannierL2BlochDomain d) : J (S f) = T (J f) := by
    apply β.injective
    apply lp.ext
    funext n
    change β (wannierL2BlochInclusion hd (S f)) n =
      β (wannierL2BlochReciprocal g (wannierL2BlochInclusion hd f)) n
    rw [wannier_l2_bloch_reciprocal_repr, wannier_l2_bloch_inclusion_repr, wannier_l2_bloch_inclusion_repr, hS]
    push_cast
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (wannier_l2_bloch_weight_pos n).ne'), one_mul]
  have hW (f : WannierL2BlochDomain d) : W (S f) = T (W f) := by
    apply Lp.ext
    have he := wannier_l2_bloch_reciprocal_ae g (J f)
    rw [← hJ] at he
    filter_upwards [wannier_l2_bloch_potential_ae hd V (S f), wannier_l2_bloch_potential_ae hd V f,
      wannier_l2_bloch_reciprocal_ae g (W f), he] with x h₁ h₂ h₃ h₄
    change W (S f) x = V x * J (S f) x at h₁
    change W f x = V x * J f x at h₂
    change W (S f) x = T (W f) x
    rw [h₁, h₃, h₂, h₄]
    ring
  refine ⟨S, hJ, ?_⟩
  intro z f
  let z' := z + fun j => ((wannierBravaisReciprocal B g j : ℝ) : ℂ)
  have hKin : H z' (S f) - W (S f) = T (H z f - W f) := by
    apply β.injective
    apply lp.ext
    funext n
    have he (y : Fin d → ℂ) (v : WannierL2BlochDomain d) (i : Fin d → ℤ) :
        β (H y v - W v) i = wannierL2BlochSymbol (wannierBravaisReciprocal B) y i * β (J v) i :=
      wannier_l2_bloch_kinetic_repr hd (wannierBravaisReciprocal B) C hC
        (wannier_bravais_reciprocal_upper B) V y v i
    rw [he, wannier_l2_bloch_reciprocal_repr, he, hJ, wannier_l2_bloch_reciprocal_repr]
    congr 1
    exact wannier_bravais_symbol_reciprocal B z n g
  rw [map_sub, ← hW] at hKin
  exact sub_left_injective hKin


private lemma l2_bloch_momentum_reduce {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) :
    ∃ (k₀ : Fin d → ℝ) (g : Fin d → ℤ), k = k₀ + wannierBravaisReciprocal B g ∧
      (∑ j, (k₀ j)^2) ≤ (d : ℝ) * ‖B.toContinuousLinearMap‖^2 := by
  let x := B.symm k
  let g : Fin d → ℤ := fun j => ⌊x j⌋
  let y : Fin d → ℝ := x - fun j => (g j : ℝ)
  have hY : ‖y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    have hL : (g j : ℝ) ≤ x j := Int.floor_le _
    have hR : x j < (g j : ℝ) + 1 := Int.lt_floor_add_one _
    change ‖x j - (g j : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hL)]
    linarith
  refine ⟨B y, g, ?_, ?_⟩
  · unfold wannierBravaisReciprocal
    rw [← map_add, show y + (fun j => (g j : ℝ)) = x from sub_add_cancel _ _, B.apply_symm_apply]
  · have hNorm := B.toContinuousLinearMap.le_opNorm y
    have hOut : ‖B y‖ ≤ ‖B.toContinuousLinearMap‖ := by
      exact hNorm.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hY (norm_nonneg _))
    calc
      _ ≤ ∑ _ : Fin d, ‖B.toContinuousLinearMap‖^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (B y j), ← Real.norm_eq_abs]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((norm_le_pi_norm (B y) j).trans hOut)
      _ = _ := by simp

/-- Reciprocal covariance extends the common negative reference half-line
from a bounded momentum cell to every real momentum. -/
theorem wannier_l2_bloch_bravais_global_reference {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (k : Fin d → ℝ) (m : ℝ), M ≤ m →
      WannierGraphInvertible ((-(m : ℂ)) • J - H (fun j => (k j : ℂ))) := by
  intro C hC J H
  obtain ⟨c, hc, hLower⟩ := wannier_bravais_reciprocal_coercive B
  obtain ⟨κ, hκ, hGrowth⟩ := wannier_shifted_quadratic_symbol_growth
    (wannierBravaisReciprocal B) c C hc hC hLower
  let K := {k : Fin d → ℝ | (∑ j, (k j)^2) ≤ C}
  obtain ⟨M, hM, hRef⟩ := wannier_l2_bloch_uniform_negative_reference hd
    (wannierBravaisReciprocal B) C hC (wannier_bravais_reciprocal_upper B) K κ hκ hGrowth V
  refine ⟨M, hM, fun k m hm => ?_⟩
  obtain ⟨k₀, g, hk, hK⟩ := l2_bloch_momentum_reduce B k
  obtain ⟨A₀, hL, hR⟩ := hRef k₀ hK m hm
  obtain ⟨S, hJ, hH⟩ := wannier_l2_bloch_bravais_covariance hd B V g
  let T := wannierL2BlochReciprocal g
  let A := (-(m : ℂ)) • J - H (fun j => (k j : ℂ))
  let G := (-(m : ℂ)) • J - H (fun j => (k₀ j : ℂ))
  have hk' : (fun j => (k j : ℂ)) = (fun j => (k₀ j : ℂ)) +
      (fun j => (wannierBravaisReciprocal B g j : ℂ)) := by
    rw [hk]
    funext j
    simp only [Pi.add_apply, Complex.ofReal_add]
  have hCov (f : WannierL2BlochDomain d) : A (S f) = T (G f) := by
    change (-(m : ℂ)) • J (S f) - H (fun j => (k j : ℂ)) (S f) =
      T ((-(m : ℂ)) • J f - H (fun j => (k₀ j : ℂ)) f)
    rw [hk', hJ, hH, map_sub, map_smul]
  let P := S.toContinuousLinearMap ∘L A₀ ∘L T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨P, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    have he := hCov (S.symm f)
    rw [S.apply_symm_apply] at he
    change S (A₀ (T.symm (A f))) = f
    rw [he, T.symm_apply_apply, show A₀ (G (S.symm f)) = S.symm f from DFunLike.congr_fun hL (S.symm f),
      S.apply_symm_apply]
  · apply ContinuousLinearMap.ext
    intro f
    change A (S (A₀ (T.symm f))) = f
    rw [hCov, show G (A₀ (T.symm f)) = T.symm f from DFunLike.congr_fun hR (T.symm f), T.apply_symm_apply]

/-- A real square-integrable potential on a Bravais cell supplies the
common graph-domain spectral inputs of the isolated ordinal-gap theorem.
A single real negative reference and a single spectral lower bound work
for every real momentum. -/
theorem wannier_l2_bloch_bravais_ordinal_spectral_data {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC (wannier_bravais_reciprocal_upper B) V
    let A (k : Fin d → ℝ) := H (fun j => (k j : ℂ))
    ∃ m : ℝ, 1 ≤ m ∧ Function.Injective J ∧ (∀ z, AnalyticAt ℂ H z) ∧
      (∀ k f g, inner ℂ (A k f) (J g) = inner ℂ (J f) (A k g)) ∧
      ∀ k : Fin d → ℝ,
        ∃ (R : E →L[ℂ] D) (b : HilbertBasis ℕ ℂ E) (u : ℕ → D) (eig : ℕ → ℝ),
          R ∘L ((-(m : ℂ)) • J - A k) = 1 ∧ ((-(m : ℂ)) • J - A k) ∘L R = 1 ∧
          IsCompactOperator (J ∘L R) ∧
          (∀ i, J (u i) = b i) ∧ (∀ i, A k (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
  intro C hC E D J H A
  obtain ⟨m, hm, hGlobal⟩ := wannier_l2_bloch_bravais_global_reference hd B V
  have hInj := wannier_l2_bloch_inclusion_injective hd
  have hSym k := wannier_l2_bloch_real_symmetric hd (wannierBravaisReciprocal B) C hC
    (wannier_bravais_reciprocal_upper B) V hV k
  refine ⟨m, hm, hInj, wannier_l2_bloch_hamiltonian_analytic hd (wannierBravaisReciprocal B) C hC
    (wannier_bravais_reciprocal_upper B) V, hSym, ?_⟩
  intro k
  obtain ⟨κ, hκ, hGrowth⟩ := wannier_bravais_energy_growth B k
  obtain ⟨m₀, R₀, _, hL₀, _, hCompact₀, _⟩ := wannier_l2_bloch_real_spectral_data hd
    (wannierBravaisReciprocal B) C hC (wannier_bravais_reciprocal_upper B) k κ hκ hGrowth V hV
  have hJcompact : IsCompactOperator J := by
    let Q := (-(m₀ : ℂ)) • J - A k
    have h := hCompact₀.comp_clm Q
    change IsCompactOperator ((J ∘L R₀) ∘L Q) at h
    have hLeft : R₀ ∘L Q = 1 := hL₀
    rw [ContinuousLinearMap.comp_assoc, hLeft, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at h
    exact h
  obtain ⟨R, hL, hR⟩ := hGlobal k m le_rfl
  have hCompact := hJcompact.comp_clm R
  obtain ⟨ι, b, u, eig, hLift, hEig⟩ := wannier_compact_graph_resolvent_real_eigenbasis J (A k)
    hInj (hSym k) (-m) R (by simpa only [Complex.ofReal_neg] using hL)
    (by simpa only [Complex.ofReal_neg] using hR) hCompact
  have hBelow (i : ι) : -m ≤ eig i := by
    by_contra! hi
    obtain ⟨R', hL', _⟩ := hGlobal k (-eig i) (by linarith)
    have hz : ((-((-eig i : ℝ) : ℂ)) • J - A k) (u i) = 0 := by simp [hEig, hLift]
    have he := DFunLike.congr_fun hL' (u i)
    rw [ContinuousLinearMap.comp_apply, hz, map_zero, ContinuousLinearMap.one_apply] at he
    exact b.orthonormal.ne_zero i (by rw [← hLift, ← he, map_zero])
  letI : Infinite (Fin d → ℤ) := Infinite.of_surjective (fun n : Fin d → ℤ => n ⟨0,hd₀⟩)
    (fun i => ⟨fun _ => i, rfl⟩)
  obtain ⟨b', u', eig', hLift', hEig', hBelow', _⟩ := wannier_graph_eigenbasis_reindex_nat J (A k)
    (-(m : ℂ)) R hL hCompact (mFourierBasis (d := Fin d)) b u eig hLift hEig (-m) hBelow
  exact ⟨R, b', u', eig', hL, hR, hCompact, hLift', hEig', hBelow'⟩


/-- Angular Brillouin coordinates have period `2π` in each coordinate.
The linear map below sends them into physical momentum coordinates. -/
noncomputable def wannierBravaisAngularMomentum {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (fun i => ((B (Pi.single j 1) i / (2 * Real.pi) : ℝ) : ℂ))

private noncomputable def l2BlochCubeRepresentative (d : ℕ) (t : UnitAddTorus (Fin d)) :
    Fin d → unitInterval :=
  let y := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t
  fun j => ⟨y.val j, ⟨(y.property j).1.le, by simpa using (y.property j).2⟩⟩

private theorem l2_bloch_cube_representative_measurable (d : ℕ) :
    Measurable (l2BlochCubeRepresentative d) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.subtype_mk
  exact (measurable_pi_apply j).comp (measurable_subtypeVal.comp
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable)

private theorem l2_bloch_cube_torus_equiv (d : ℕ) :
    let μ := Measure.map (l2BlochCubeRepresentative d) (volume : Measure (UnitAddTorus (Fin d)))
    ∃ T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] WannierL2BlochCell d,
      ∀ u : Lp ℂ 2 μ, T u =ᵐ[volume] fun t => u (l2BlochCubeRepresentative d t) := by
  intro μ
  let f := l2BlochCubeRepresentative d
  let q (x : Fin d → unitInterval) : UnitAddTorus (Fin d) := fun j => (x j : ℝ)
  have hf : MeasurePreserving f (volume : Measure (UnitAddTorus (Fin d))) μ := by
    exact ⟨l2_bloch_cube_representative_measurable d, rfl⟩
  have hqf (t : UnitAddTorus (Fin d)) : q (f t) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
  have hq : MeasurePreserving q μ (volume : Measure (UnitAddTorus (Fin d))) := by
    have h : Measurable q := Measurable.of_eval (fun j : Fin d =>
      AddCircle.measurable_mk'.comp (measurable_subtypeVal.comp (measurable_pi_apply j)))
    refine ⟨h, ?_⟩
    rw [← hf.map_eq, Measure.map_map h hf.measurable, show q ∘ f = id from funext hqf, Measure.map_id]
  let A : Lp ℂ 2 μ →ₗᵢ[ℂ] WannierL2BlochCell d := Lp.compMeasurePreservingₗᵢ ℂ f hf
  have hSurj : Function.Surjective A := by
    intro u
    refine ⟨Lp.compMeasurePreserving q hq u, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving q hq u) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hq)] with x h₁ h₂
    change Lp.compMeasurePreserving q hq u (f x) = u (q (f x)) at h₂
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving q hq u) x =
      Lp.compMeasurePreserving q hq u (f x) at h₁
    exact h₁.trans (h₂.trans (congrArg (fun t => u t) (hqf x)))
  exact ⟨LinearIsometryEquiv.ofSurjective A hSurj, fun u => Lp.coeFn_compMeasurePreserving u hf⟩

private noncomputable def l2BlochCubePhaseCoordinate {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) : C(Fin d → unitInterval, ℝ) :=
  ⟨fun x => ∑ i, (2 * Real.pi * B.symm (Pi.single j 1) i) * (x i : ℝ), by fun_prop⟩

private lemma l2_bloch_cube_coordinate_pairing {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (g : Fin d → ℤ) (x : Fin d → unitInterval) :
    (∑ j, wannierBravaisReciprocal B g j * l2BlochCubePhaseCoordinate B j x) =
      ∑ i, (g i : ℝ) * (2 * Real.pi * (x i : ℝ)) := by
  let y := wannierBravaisReciprocal B g
  have hSum : (∑ j : Fin d, y j • Pi.single j (1 : ℝ)) = y := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  have hCoeff (i : Fin d) : ∑ j, y j * B.symm (Pi.single j (1 : ℝ)) i = (g i : ℝ) := by
    have he := congrFun (congrArg B.symm hSum) i
    rw [map_sum, Finset.sum_apply] at he
    simpa [map_smul, Pi.smul_apply, smul_eq_mul, y, wannierBravaisReciprocal, B.symm_apply_apply] using he
  change (∑ j, y j * (∑ i, (2 * Real.pi * B.symm (Pi.single j 1) i) * (x i : ℝ))) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hCoeff i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The analytic Bloch phase on the actual position torus. The definition
uses bounded representatives of cell positions; the real-axis phase is
unitary and trivializes all reciprocal lattice shifts. -/
theorem wannier_l2_bloch_bravais_analytic_phase_with_ae {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ U : (Fin d → ℂ) → WannierL2BlochCell d →L[ℂ] WannierL2BlochCell d,
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ k : Fin d → ℝ, let z := fun j => (k j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      (∀ (k : Fin d → ℝ) (u : WannierL2BlochCell d),
        U (fun j => (k j : ℂ)) u =ᵐ[volume] fun t =>
          Complex.exp (Complex.I * ∑ j, ((2 * Real.pi * B.symm k j : ℝ) : ℂ) *
            (((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      ∀ (z : Fin d → ℂ) (g : Fin d → ℤ),
        U (z + fun j => (wannierBravaisReciprocal B g j : ℂ)) *
          (wannierL2BlochReciprocal g).toContinuousLinearEquiv.toContinuousLinearMap = U z := by
  let μ := Measure.map (l2BlochCubeRepresentative d) (volume : Measure (UnitAddTorus (Fin d)))
  let q := l2BlochCubePhaseCoordinate B
  obtain ⟨T, hT⟩ := l2_bloch_cube_torus_equiv d
  let G : (Fin d → ℂ) →L[ℂ] C(Fin d → unitInterval, ℂ) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight
      ⟨fun x => Complex.I * (q j x : ℂ), continuous_const.mul (Complex.continuous_ofReal.comp (q j).continuous)⟩
  have hG (z : Fin d → ℂ) (x : Fin d → unitInterval) :
      G z x = ∑ j, z j * (Complex.I * (q j x : ℂ)) := by
    simp only [G, ContinuousLinearMap.sum_apply, ContinuousMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
  let U₀ (z : Fin d → ℂ) := wannierCellMultiplier μ (NormedSpace.exp (G z))
  let U (z : Fin d → ℂ) := T.toContinuousLinearEquiv.conjContinuousAlgEquiv (U₀ z)
  have hU (z : Fin d → ℂ) : AnalyticAt ℂ U z :=
    T.toContinuousLinearEquiv.conjContinuousAlgEquiv.toContinuousLinearEquiv.analyticAt _ |>.comp
      ((wannierCellMultiplier μ).analyticAt _ |>.comp ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
        (G.analyticAt z)))
  have hU₀ae (z : Fin d → ℂ) (u : Lp ℂ 2 μ) : U₀ z u =ᵐ[μ]
      fun x => Complex.exp (G z x) * u x := by
    let a := NormedSpace.exp (G z)
    have hMem : MemLp (fun x => a x * u x) 2 μ :=
      (Lp.memLp u).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))
    have h : U₀ z u =ᵐ[μ] fun x => NormedSpace.exp (G z) x * u x := hMem.coeFn_toLp
    filter_upwards [h] with x hx
    rw [hx]
    have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ (X := Fin d → unitInterval) x)
      ((ContinuousMap.evalCLM ℂ x : C(Fin d → unitInterval, ℂ) →L[ℂ] ℂ).continuous) (G z)
    change NormedSpace.exp (G z) x = NormedSpace.exp (G z x) at he
    rw [he, ← Complex.exp_eq_exp_ℂ]
  have hRep : MeasurePreserving (l2BlochCubeRepresentative d) (volume : Measure (UnitAddTorus (Fin d))) μ := by
    exact ⟨l2_bloch_cube_representative_measurable d, rfl⟩
  let r := l2BlochCubeRepresentative d
  have hUae (z : Fin d → ℂ) (u : WannierL2BlochCell d) :
      U z u =ᵐ[volume] fun x => Complex.exp (G z (r x)) * u x := by
    let v := T.symm u
    filter_upwards [hT (U₀ z v), hT v, hRep.quasiMeasurePreserving.ae_eq_comp (hU₀ae z v)]
      with x h₁ h₂ h₃
    change T (U₀ z v) x = _
    change T v x = v (r x) at h₂
    change U₀ z v (r x) = Complex.exp (G z (r x)) * v (r x) at h₃
    rw [h₁, h₃, ← h₂, show T v = u from T.apply_symm_apply u]
  have hProd (z : Fin d → ℂ) : U z * U (-z) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hUae z (U (-z) u), hUae (-z) u] with x h₁ h₂
    change U z (U (-z) u) x = u x
    rw [h₁, h₂, ← mul_assoc, ← Complex.exp_add, map_neg, ContinuousMap.neg_apply, add_neg_cancel,
      Complex.exp_zero, one_mul]
  have hUnit (z : Fin d → ℂ) : IsUnit (U z) :=
    ⟨⟨U z, U (-z), hProd z, by simpa only [neg_neg] using hProd (-z)⟩, rfl⟩
  refine ⟨U, hU, hUnit, ?_, ?_, ?_⟩
  · intro k z
    have hInv : Ring.inverse (U z) = U (-z) := by
      calc
        _ = Ring.inverse (U z) * (U z * U (-z)) := by rw [hProd, mul_one]
        _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (hUnit z), one_mul]
    rw [hInv]
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hUae z v, hUae (-z) u] with x h₁ h₂
    have hZ : star (G z (r x)) = G (-z) (r x) := by
      simp only [hG, z, Pi.neg_apply, star_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [Complex.star_def, map_mul, mul_neg]
    have hZ' : (starRingEnd ℂ) (G (-z) (r x)) = G z (r x) := by
      change star (G (-z) (r x)) = G z (r x)
      rw [← hZ, star_star]
    rw [h₁, h₂, RCLike.inner_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj, hZ']
    ring
  · intro k u
    have hExpand : (∑ j : Fin d, k j • Pi.single j (1 : ℝ)) = k := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj.symm]
      · simp
    have hCoeff (i : Fin d) : (∑ j, k j * B.symm (Pi.single j 1) i) = B.symm k i := by
      have he := congrFun (congrArg B.symm hExpand) i
      rw [map_sum, Finset.sum_apply] at he
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using he
    have hPair (x : Fin d → unitInterval) :
        (∑ j, k j * q j x) = ∑ i, (2 * Real.pi * B.symm k i) * (x i : ℝ) := by
      change (∑ j, k j * (∑ i, (2 * Real.pi * B.symm (Pi.single j 1) i) * (x i : ℝ))) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hCoeff i, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    filter_upwards [hUae (fun j => (k j : ℂ)) u] with t ht
    rw [ht, hG]
    apply congrArg (fun a : ℂ => Complex.exp a * u t)
    calc
      _ = Complex.I * (∑ j, k j * q j (r t) : ℝ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [hPair, Complex.ofReal_sum]
        simp only [Complex.ofReal_mul]
        rfl
  · intro z g
    let δ : Fin d → ℂ := fun j => (wannierBravaisReciprocal B g j : ℂ)
    let R := wannierL2BlochReciprocal g
    have hChar (t : UnitAddTorus (Fin d)) : Complex.exp (G δ (r t)) = mFourier g t := by
      have ht : (fun j => ((r t j : ℝ) : UnitAddCircle)) = t :=
        (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
      have hFourier : mFourier g (fun j => ((r t j : ℝ) : UnitAddCircle)) =
          Complex.exp (∑ j, (g j : ℂ) * Complex.I * ((2 * Real.pi : ℝ) * r t j : ℝ)) := by
        rw [Complex.exp_sum]
        change (∏ j, AddCircle.fourier (g j) ((r t j : ℝ) : UnitAddCircle)) = _
        apply Finset.prod_congr rfl
        intro j _
        rw [AddCircle.fourier_coe_apply]
        congr 1
        push_cast
        ring
      rw [ht] at hFourier
      rw [hFourier, hG]
      congr 1
      have hPair := congrArg (fun a : ℝ => (a : ℂ)) (l2_bloch_cube_coordinate_pairing B g (r t))
      push_cast at hPair
      calc
        _ = Complex.I * ∑ j, (wannierBravaisReciprocal B g j : ℂ) * (q j (r t) : ℂ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [δ]
          ring
        _ = _ := by
          rw [show (∑ j, (wannierBravaisReciprocal B g j : ℂ) * (q j (r t) : ℂ)) = _ from hPair,
            Finset.mul_sum]
          push_cast
          apply Finset.sum_congr rfl
          intro j _
          ring
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hUae (z + δ) (R u), wannier_l2_bloch_reciprocal_ae g u, hUae z u] with x h₁ h₂ h₃
    change U (z + δ) (R u) x = U z u x
    rw [h₁, h₂, h₃, map_add, ContinuousMap.add_apply, Complex.exp_add, hChar]
    rw [mul_assoc, ← mul_assoc (mFourier g x), ← mFourier_add, add_neg_cancel, mFourier_zero,
      ContinuousMap.one_apply, one_mul]


/-- Analytic Bloch phase with reciprocal covariance. -/
theorem wannier_l2_bloch_bravais_analytic_phase {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ U : (Fin d → ℂ) → WannierL2BlochCell d →L[ℂ] WannierL2BlochCell d,
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ k : Fin d → ℝ, let z := fun j => (k j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      ∀ (z : Fin d → ℂ) (g : Fin d → ℤ),
        U (z + fun j => (wannierBravaisReciprocal B g j : ℂ)) *
          (wannierL2BlochReciprocal g).toContinuousLinearEquiv.toContinuousLinearMap = U z := by
  obtain ⟨U, hU, hUnit, hUnitary, _, hTriv⟩ := wannier_l2_bloch_bravais_analytic_phase_with_ae B
  exact ⟨U, hU, hUnit, hUnitary, hTriv⟩

private lemma l2_bloch_angular_momentum_apply {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (z : Fin d → ℂ) (i : Fin d) :
    wannierBravaisAngularMomentum B z i =
      ∑ j, z j * ((B (Pi.single j 1) i / (2 * Real.pi) : ℝ) : ℂ) := by
  simp only [wannierBravaisAngularMomentum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private noncomputable def l2BlochAngularReal {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j, x j * (B (Pi.single j 1) i / (2 * Real.pi))

private lemma l2_bloch_angular_real {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (x : Fin d → ℝ) :
    wannierBravaisAngularMomentum B (fun j => (x j : ℂ)) = fun i => (l2BlochAngularReal B x i : ℂ) := by
  funext i
  simp only [l2_bloch_angular_momentum_apply, l2BlochAngularReal, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma l2_bloch_angular_shift {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (z : Fin d → ℂ) (j : Fin d) :
    wannierBravaisAngularMomentum B (Function.update z j (z j + 2 * Real.pi)) =
      wannierBravaisAngularMomentum B z + fun i => (wannierBravaisReciprocal B (Pi.single j 1) i : ℂ) := by
  have hUp : Function.update z j (z j + 2 * Real.pi) = z + Pi.single j (2 * Real.pi : ℂ) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  rw [hUp, map_add]
  congr 1
  funext i
  rw [l2_bloch_angular_momentum_apply, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, wannierBravaisReciprocal]
    have he : (fun k : Fin d => (((Pi.single j (1 : ℤ) : Fin d → ℤ) k : ℤ) : ℝ)) =
        (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
      funext k
      by_cases h : k = j
      · subst k; simp
      · simp [Pi.single_eq_of_ne h]
    rw [he, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_div_assoc, mul_div_cancel_left₀]
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- Simultaneous analytic, reciprocal, and real spectral data in angular
Brillouin coordinates, ready for the ordinal-gap contour constructions. -/
theorem wannier_l2_bloch_angular_spectral_data_with_phase {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H (z : Fin d → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin d → ℝ) := H (fun j => (x j : ℂ))
    ∃ (m : ℝ) (U : (Fin d → ℂ) → E →L[ℂ] E) (S : Fin d → D ≃L[ℂ] D) (T : Fin d → E ≃L[ℂ] E),
      1 ≤ m ∧ Function.Injective J ∧ (∀ z, AnalyticAt ℂ H z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ x : Fin d → ℝ, let z := fun j => (x j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      (∀ j f, J (S j f) = T j (J f)) ∧
      (∀ z j f, H (Function.update z j (z j + 2 * Real.pi)) (S j f) = T j (H z f)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x f g, inner ℂ (A x f) (J g) = inner ℂ (J f) (A x g)) ∧
      (∀ (x : Fin d → ℝ) (u : E), U (fun j => (x j : ℂ)) u =ᵐ[volume] fun t =>
        Complex.exp (Complex.I * ∑ j, (x j : ℂ) *
          (((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      ∀ x : Fin d → ℝ,
        ∃ (R : E →L[ℂ] D) (b : HilbertBasis ℕ ℂ E) (u : ℕ → D) (eig : ℕ → ℝ),
          R ∘L ((-(m : ℂ)) • J - A x) = 1 ∧ ((-(m : ℂ)) • J - A x) ∘L R = 1 ∧
          IsCompactOperator (J ∘L R) ∧
          (∀ i, J (u i) = b i) ∧ (∀ i, A x (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
  intro C hC E D J H A
  obtain ⟨m, hm, hInj, hAnal, hSym, hSpec⟩ := wannier_l2_bloch_bravais_ordinal_spectral_data hd₀ hd B V hV
  obtain ⟨U, hU, hUnit, hUnitary, hPhase, hTriv⟩ := wannier_l2_bloch_bravais_analytic_phase_with_ae B
  choose S hInc hCov using fun j : Fin d => wannier_l2_bloch_bravais_covariance hd B V (Pi.single j 1)
  let T (j : Fin d) := (wannierL2BlochReciprocal (Pi.single j 1)).toContinuousLinearEquiv
  refine ⟨m, U ∘ wannierBravaisAngularMomentum B, S, T, hm, hInj, ?_, ?_, ?_, ?_, hInc, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (hAnal _).comp ((wannierBravaisAngularMomentum B).analyticAt z)
  · intro z
    exact (hU _).comp ((wannierBravaisAngularMomentum B).analyticAt z)
  · intro z
    exact hUnit _
  · intro x
    dsimp only [Function.comp_apply]
    rw [l2_bloch_angular_real]
    exact hUnitary (l2BlochAngularReal B x)
  · intro z j f
    dsimp only [H]
    rw [l2_bloch_angular_shift]
    exact hCov j _ f
  · intro z j
    dsimp only [Function.comp_apply, T]
    rw [l2_bloch_angular_shift]
    exact hTriv _ _
  · intro x f g
    dsimp only [A, H]
    rw [l2_bloch_angular_real]
    exact hSym (l2BlochAngularReal B x) f g
  · intro x u
    dsimp only [Function.comp_apply]
    rw [l2_bloch_angular_real]
    let a := 2 * Real.pi
    have ha : a ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hCarry : l2BlochAngularReal B x = B (fun j => x j / a) := by
      have hExpand : (∑ j : Fin d, (x j / a) • Pi.single j (1 : ℝ)) = fun j => x j / a := by
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj.symm]
        · simp
      rw [← hExpand, map_sum]
      funext i
      rw [Finset.sum_apply]
      change (∑ j, x j * (B (Pi.single j 1) i / a)) = _
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hCoeff (j : Fin d) : 2 * Real.pi * B.symm (l2BlochAngularReal B x) j = x j := by
      rw [hCarry, B.symm_apply_apply]
      change a * (x j / a) = x j
      field_simp [ha] <;> ring
    simpa only [hCoeff] using hPhase (l2BlochAngularReal B x) u
  · intro x
    dsimp only [A, H]
    rw [l2_bloch_angular_real]
    exact hSpec (l2BlochAngularReal B x)

/-- Angular spectral data with reciprocal covariance. -/
theorem wannier_l2_bloch_angular_spectral_data {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let E := WannierL2BlochCell d
    let D := WannierL2BlochDomain d
    let J := wannierL2BlochInclusion hd
    let H (z : Fin d → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin d → ℝ) := H (fun j => (x j : ℂ))
    ∃ (m : ℝ) (U : (Fin d → ℂ) → E →L[ℂ] E) (S : Fin d → D ≃L[ℂ] D) (T : Fin d → E ≃L[ℂ] E),
      1 ≤ m ∧ Function.Injective J ∧ (∀ z, AnalyticAt ℂ H z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ x : Fin d → ℝ, let z := fun j => (x j : ℂ); star (U z) = Ring.inverse (U z)) ∧
      (∀ j f, J (S j f) = T j (J f)) ∧
      (∀ z j f, H (Function.update z j (z j + 2 * Real.pi)) (S j f) = T j (H z f)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x f g, inner ℂ (A x f) (J g) = inner ℂ (J f) (A x g)) ∧
      ∀ x : Fin d → ℝ,
        ∃ (R : E →L[ℂ] D) (b : HilbertBasis ℕ ℂ E) (u : ℕ → D) (eig : ℕ → ℝ),
          R ∘L ((-(m : ℂ)) • J - A x) = 1 ∧ ((-(m : ℂ)) • J - A x) ∘L R = 1 ∧
          IsCompactOperator (J ∘L R) ∧
          (∀ i, J (u i) = b i) ∧ (∀ i, A x (u i) = (eig i : ℂ) • b i) ∧ ∀ i, -m ≤ eig i := by
  intro C hC E D J H A
  obtain ⟨m, U, S, T, hm, hInj, hH, hU, hUnit, hUnitary, hInc, hCov, hTriv, hSym, _, hSpec⟩ :=
    wannier_l2_bloch_angular_spectral_data_with_phase hd₀ hd B V hV
  exact ⟨m, U, S, T, hm, hInj, hH, hU, hUnit, hUnitary, hInc, hCov, hTriv, hSym, hSpec⟩

end Coelestis.SolidElectronic
