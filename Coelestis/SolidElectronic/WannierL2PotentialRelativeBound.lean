import CoelestisShared.WannierL2BlochOperators
import CoelestisShared.WannierKineticBounds
import Coelestis.SolidElectronic.WannierPeriodicFiberSpectrum
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# BS-15 · Relative bounds for square-integrable periodic potentials

A coercive quadratic Fourier symbol in at most three dimensions has a
square-summable inverse at every strictly negative reference energy.
The inverse norm from the cell Hilbert space to bounded functions tends
to zero when the reference energy tends to minus infinity.

Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, discuss square-integrable periodic
potentials and cite Reed and Simon, Methods of Modern Mathematical Physics
IV (1978), reference 26. This module uses the Fourier Cauchy–Schwarz bound
for that perturbation. Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter MeasureTheory UnitAddTorus
open scoped Classical Topology ENNReal

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance l2PotentialCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance l2PotentialCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance l2PotentialCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The squared Hilbert-to-sup norm bound for the negative-energy free
resolvent. It is finite at all shifts at least one. -/
theorem wannier_kinetic_resolvent_square_summable {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (m : ℝ) (hm : 1 ≤ m) : Summable (fun n => (m + ω n)⁻¹ ^ 2) := by
  apply ((wannier_kinetic_weight_inverse_square_summable hd).mul_left (κ⁻¹ ^ 2)).of_nonneg_of_le
    (fun n => sq_nonneg _)
  intro n
  have hWeight : 0 < wannierKineticWeight n := by unfold wannierKineticWeight; positivity
  have hk : 0 < κ * wannierKineticWeight n := mul_pos hκ hWeight
  have he : κ * wannierKineticWeight n ≤ m + ω n := (hGrowth n).trans (add_le_add_left hm _)
  rw [← mul_pow, ← mul_inv]
  have hPos := hk.trans_le he
  exact (sq_le_sq₀ (inv_nonneg.mpr hPos.le) (inv_nonneg.mpr hk.le)).mpr
    ((inv_le_inv₀ hPos hk).mpr he)

/-- The squared norm bound tends to zero at large shifts. Dominated
convergence separates the finitely many low modes from the summable tail. -/
theorem wannier_kinetic_resolvent_square_tendsto_zero {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n) :
    Tendsto (fun m : ℝ => ∑' n, (m + ω n)⁻¹ ^ 2) atTop (𝓝 0) := by
  have hb := wannier_kinetic_resolvent_square_summable hd ω hω κ hκ hGrowth 1 le_rfl
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (m : ℝ) (n : Fin d → ℤ) => (m + ω n)⁻¹ ^ 2)
    (g := fun _ : Fin d → ℤ => (0 : ℝ)) hb
    (fun n => by
      have hLim := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (ω n) tendsto_id)
      simpa using hLim.pow 2)
    ((eventually_ge_atTop (1 : ℝ)).mono fun m hm n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h₁ : 0 < 1 + ω n := by linarith [hω n]
      have h₂ : 0 < m + ω n := by linarith [hω n]
      exact (sq_le_sq₀ (inv_nonneg.mpr h₂.le) (inv_nonneg.mpr h₁.le)).mpr
        ((inv_le_inv₀ h₂ h₁).mpr (add_le_add_left hm _)))
  simpa using h


/-- The Fourier synthesis has the expected reciprocal multiplier in
position-torus L², by the Hilbert basis expansion. -/
theorem wannier_kinetic_fourier_synthesis_repr {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (ha : Summable (fun n => ‖a n‖^2))
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ) :
    wannierL2TorusFourier d
      (ContinuousMap.toLp 2 volume ℂ (wannierKineticFourierSynthesis a ha f)) n = a n * f n := by
  let R := (wannierL2TorusFourier d).toContinuousLinearEquiv.toContinuousLinearMap
  let A : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ContinuousMap.toLp 2 volume ℂ
  let ev := lp.evalCLM ℂ (fun _ : Fin d → ℤ => ℂ) 2 n
  have he := (wannier_kinetic_modes_summable a ha f).hasSum.mapL (ev.comp (R.comp A))
  have hTerm (k : Fin d → ℤ) : ev (R (A ((a k * f k) • mFourier k))) =
      if k = n then a n * f n else 0 := by
    rw [map_smul, map_smul]
    change ev ((a k * f k) • wannierL2TorusFourier d (mFourierLp 2 k)) = _
    rw [wannierL2TorusFourier, ← coe_mFourierBasis, HilbertBasis.repr_self]
    change (a k * f k) * (lp.single 2 k (1 : ℂ) : lp (fun _ : Fin d → ℤ => ℂ) 2) n = _
    by_cases h : k = n
    · subst k
      simp [lp.coeFn_single]
    · simp [h, lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm h)]
  have hSum : HasSum (fun k : Fin d → ℤ => if k = n then a n * f n else 0) (a n * f n) := by
    simpa [eq_comm] using (hasSum_ite_eq n (a n * f n))
  have hLimit : HasSum (fun k : Fin d → ℤ => if k = n then a n * f n else 0)
      (ev (R (A (∑' k : Fin d → ℤ, (a k * f k) • mFourier k)))) := by
    simpa only [ContinuousLinearMap.comp_apply, hTerm] using he
  exact hLimit.unique hSum

/-- The cell potential operator is pointwise multiplication almost everywhere. -/
theorem wannier_l2_potential_mul_apply {d : ℕ}
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (f : C(UnitAddTorus (Fin d), ℂ)) :
    wannierL2PotentialMul V f =ᵐ[volume] fun x => V x * f x := by
  exact (wannier_l2_potential_mul_memLp V f).coeFn_toLp

/-- The norm of the potential composed with a square-summable Fourier
multiplier is at most the product of the potential norm and the multiplier
sequence's ℓ² norm. -/
theorem wannier_l2_potential_fourier_norm_bound {d : ℕ}
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (a : (Fin d → ℤ) → ℂ) (ha : Summable (fun n => ‖a n‖^2)) :
    ‖wannierL2PotentialMul V ∘L wannierKineticFourierSynthesis a ha‖ ≤
      ‖V‖ * Real.sqrt (∑' n, ‖a n‖^2) := by
  have hV : ‖wannierL2PotentialMul V‖ ≤ ‖V‖ := by
    unfold wannierL2PotentialMul
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hK : ‖wannierKineticFourierSynthesis a ha‖ ≤ Real.sqrt (∑' n, ‖a n‖^2) := by
    unfold wannierKineticFourierSynthesis
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hV hK (norm_nonneg _) (norm_nonneg _))

/-- On the Fourier graph of the free kinetic operator in at most three
dimensions, a square-integrable periodic potential has relative bound zero.
Every positive bound on the kinetic term can be used with a finite constant
on the wavefunction norm. -/
theorem wannier_l2_potential_infinitesimal_relative_bound {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      (∀ n : Fin d → ℤ, wannierL2TorusFourier d v n = (ω n : ℂ) * wannierL2TorusFourier d u n) →
      ∃ w : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))),
        (w =ᵐ[volume] fun x => V x * u x) ∧ ‖w‖ ≤ ε * ‖v‖ + C * ‖u‖ := by
  have hLim := wannier_kinetic_resolvent_square_tendsto_zero hd ω hω κ hκ hGrowth
  have hSmall : ∀ᶠ m : ℝ in atTop,
      ‖V‖ * Real.sqrt (∑' n, (m + ω n)⁻¹ ^ 2) < ε := by
    have he := (Real.continuous_sqrt.continuousAt.tendsto.comp hLim).const_mul ‖V‖
    have h : Tendsto (fun m : ℝ => ‖V‖ * Real.sqrt (∑' n, (m + ω n)⁻¹ ^ 2)) atTop (𝓝 0) := by
      simpa using he
    exact h.eventually (gt_mem_nhds hε)
  obtain ⟨m, hm, hSmallm⟩ := ((eventually_ge_atTop (1 : ℝ)).and hSmall).exists
  let a (n : Fin d → ℤ) : ℂ := ((m + ω n)⁻¹ : ℝ)
  have ha : Summable (fun n => ‖a n‖^2) := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      wannier_kinetic_resolvent_square_summable hd ω hω κ hκ hGrowth m hm
  have hSmall' : ‖V‖ * Real.sqrt (∑' n, ‖a n‖^2) ≤ ε := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hSmallm.le
  refine ⟨ε * m, by positivity, ?_⟩
  intro u v huv
  let B := wannierL2TorusFourier d
  let f := B ((m : ℂ) • u + v)
  let S := wannierKineticFourierSynthesis a ha
  let w := wannierL2PotentialMul V (S f)
  have hS : ContinuousMap.toLp 2 volume ℂ (S f) = u := by
    apply B.injective
    apply lp.ext
    funext n
    rw [wannier_kinetic_fourier_synthesis_repr]
    have hAlg : f n = ((m + ω n : ℝ) : ℂ) * B u n := by
      change B ((m : ℂ) • u + v) n = _
      rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        huv, Complex.ofReal_add, add_mul]
    rw [hAlg]
    have hNZ : ((m + ω n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show m + ω n ≠ 0 by linarith [hω n])
    change (((m + ω n)⁻¹ : ℝ) : ℂ) * (((m + ω n : ℝ) : ℂ) * B u n) = _
    rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hNZ, one_mul]
  refine ⟨w, ?_, ?_⟩
  · have hSae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin d))) (S f)
    rw [hS] at hSae
    filter_upwards [wannier_l2_potential_mul_apply V (S f), hSae] with x h₁ h₂
    exact h₁.trans (by rw [h₂])
  · have hF : ‖f‖ ≤ m * ‖u‖ + ‖v‖ := by
      rw [show ‖f‖ = ‖(m : ℂ) • u + v‖ from B.norm_map _]
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ m)] using
        norm_add_le ((m : ℂ) • u) v
    calc
      ‖w‖ ≤ ‖wannierL2PotentialMul V ∘L S‖ * ‖f‖ :=
        (wannierL2PotentialMul V ∘L S).le_opNorm f
      _ ≤ ε * (m * ‖u‖ + ‖v‖) := mul_le_mul
        ((wannier_l2_potential_fourier_norm_bound V a ha).trans hSmall') hF (norm_nonneg _) hε.le
      _ = _ := by ring

/-- A sufficiently negative free reference energy makes the L² potential
correction Neumann-invertible on the fixed cell Hilbert space. -/
theorem wannier_l2_potential_neumann_reference {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ∃ (m : ℝ) (hm : 1 ≤ m) (S : lp (fun _ : Fin d → ℤ => ℂ) 2 →L[ℂ] C(UnitAddTorus (Fin d), ℂ)),
      (∀ (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ),
        wannierL2TorusFourier d (ContinuousMap.toLp 2 volume ℂ (S f)) n =
        (((m + ω n)⁻¹ : ℝ) : ℂ) * f n) ∧
      let K := (wannierL2PotentialMul V ∘L S) ∘L
        (wannierL2TorusFourier d).toContinuousLinearEquiv.toContinuousLinearMap
      ‖K‖ < 1 ∧ IsUnit (1 + K) := by
  have hLim := wannier_kinetic_resolvent_square_tendsto_zero hd ω hω κ hκ hGrowth
  have hSmall : ∀ᶠ m : ℝ in atTop, ‖V‖ * Real.sqrt (∑' n, (m + ω n)⁻¹ ^ 2) < 1 := by
    have he := (Real.continuous_sqrt.continuousAt.tendsto.comp hLim).const_mul ‖V‖
    have h : Tendsto (fun m : ℝ => ‖V‖ * Real.sqrt (∑' n, (m + ω n)⁻¹ ^ 2)) atTop (𝓝 0) := by
      simpa using he
    exact h.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨m, hm, hSmallm⟩ := ((eventually_ge_atTop (1 : ℝ)).and hSmall).exists
  let a (n : Fin d → ℤ) : ℂ := ((m + ω n)⁻¹ : ℝ)
  have ha : Summable (fun n => ‖a n‖^2) := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      wannier_kinetic_resolvent_square_summable hd ω hω κ hκ hGrowth m hm
  let S := wannierKineticFourierSynthesis a ha
  let B := (wannierL2TorusFourier d).toContinuousLinearEquiv.toContinuousLinearMap
  have hB : ‖B‖ ≤ 1 := by
    apply B.opNorm_le_bound zero_le_one
    intro f
    rw [one_mul]
    exact ((wannierL2TorusFourier d).norm_map f).le
  let K := (wannierL2PotentialMul V ∘L S) ∘L B
  have hK : ‖K‖ < 1 := by
    have h := (ContinuousLinearMap.opNorm_comp_le (wannierL2PotentialMul V ∘L S) B).trans
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    exact (h.trans (by simpa [S] using wannier_l2_potential_fourier_norm_bound V a ha)).trans_lt
      (by simpa only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hSmallm)
  refine ⟨m, hm, S, wannier_kinetic_fourier_synthesis_repr a ha, hK, ?_⟩
  have hKneg : ‖-K‖ < 1 := by rwa [norm_neg]
  have hUnit := (Units.oneSub (-K) hKneg).isUnit
  rw [Units.val_oneSub, sub_neg_eq_add] at hUnit
  exact hUnit


/-- A positive definite reciprocal quadratic symbol retains quadratic growth
under every real Bloch shift. The lower coefficient is uniform on each set
of shifts with bounded squared momentum. -/
theorem wannier_shifted_quadratic_symbol_growth {d : ℕ}
    (F : (Fin d → ℤ) → (Fin d → ℝ)) (c K : ℝ) (hCoercive : 0 < c) (hK : 0 ≤ K)
    (hF : ∀ n, c * (∑ j, (n j : ℝ)^2) ≤ ∑ j, (F n j)^2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (k : Fin d → ℝ), (∑ j, (k j)^2) ≤ K →
      ∀ n, κ * wannierKineticWeight n ≤ 1 + ∑ j, (F n j + k j)^2 := by
  let D := c + 2 + 2*K
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨c / D, div_pos hCoercive hD, ?_⟩
  intro k hk n
  let W := ∑ j, (F n j + k j)^2
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS : (∑ j, (F n j)^2) ≤ 2*W + 2*K := by
    calc
      _ ≤ ∑ j, (2 * (F n j + k j)^2 + 2 * (k j)^2) := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [sq_nonneg (F n j + 2 * k j)]
      _ = 2 * W + 2 * (∑ j, (k j)^2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, W]
      _ ≤ _ := by linarith
  have hContra := (hF n).trans hS
  change (c / D) * wannierKineticWeight n ≤ 1 + W
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hD).mpr
  unfold wannierKineticWeight
  dsimp [D]
  nlinarith [mul_nonneg hCoercive.le hW, mul_nonneg hK hW]

/-- The standard Cartesian Bloch fiber has the quadratic coercivity used
in the L²-potential relative bound, in every finite dimension. -/
theorem wannier_cartesian_bloch_symbol_growth {d : ℕ} (k : Fin d → ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : Fin d → ℤ,
      κ * wannierKineticWeight n ≤ 1 + ∑ j, (2 * Real.pi * (n j : ℝ) + k j)^2 := by
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨κ, hκ, h⟩ := wannier_shifted_quadratic_symbol_growth
    (fun n j => 2 * Real.pi * (n j : ℝ)) ((2*Real.pi)^2) (∑ j, (k j)^2)
    (sq_pos_of_pos hπ) (Finset.sum_nonneg fun j _ => sq_nonneg _) (fun n : Fin d → ℤ => by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_pow (2 * Real.pi) (n j : ℝ) 2])
  exact ⟨κ, hκ, h k le_rfl⟩


/-- The negative-reference Fourier graph for a real L² cell potential has
compact resolvent and a complete real-energy orthonormal eigenbasis. The
first equation identifies the domain chart in the actual Fourier basis;
the second realizes the Hamiltonian on that chart by multiplication by V
and the free kinetic equation. -/
theorem wannier_l2_potential_compact_graph_eigenbasis {d : ℕ} (hd : d ≤ 3)
    (ω : (Fin d → ℤ) → ℝ) (hω : ∀ n, 0 ≤ ω n) (κ : ℝ) (hκ : 0 < κ)
    (hGrowth : ∀ n, κ * wannierKineticWeight n ≤ 1 + ω n)
    (V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), star (V x) = V x) :
    let E := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))
    let D := lp (fun _ : Fin d → ℤ => ℂ) 2
    ∃ (m : ℝ) (J H : D →L[ℂ] E) (B : E →L[ℂ] D),
      1 ≤ m ∧ Function.Injective J ∧
      (∀ (f : D) (n : Fin d → ℤ), wannierL2TorusFourier d (J f) n = (((m + ω n)⁻¹ : ℝ) : ℂ) * f n) ∧
      (∀ f : D, H f =ᵐ[volume] fun x => (wannierL2TorusFourier d).symm f x -
        (m : ℂ) * J f x + V x * J f x) ∧
      B ∘L ((-(m : ℂ)) • J - H) = 1 ∧ ((-(m : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ),
        (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  intro E D
  obtain ⟨m, hm, S, hEval, hSmall, hUnit⟩ := wannier_l2_potential_neumann_reference hd ω hω κ hκ hGrowth V
  let β := wannierL2TorusFourier d
  let A : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] E := ContinuousMap.toLp 2 volume ℂ
  let J := A ∘L S
  let T := β.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let W := wannierL2PotentialMul V ∘L S
  let H := T - (m : ℂ) • J + W
  let K := W ∘L β.toContinuousLinearEquiv.toContinuousLinearMap
  let G := -(1 + K)
  let B := β.toContinuousLinearEquiv.toContinuousLinearMap ∘L Ring.inverse G
  have hGUnit : IsUnit G := (show IsUnit (1 + K) from hUnit).neg
  have hJ (f : D) (n : Fin d → ℤ) : β (J f) n = (((m + ω n)⁻¹ : ℝ) : ℂ) * f n := hEval f n
  have hPos (n : Fin d → ℤ) : 0 < m + ω n := by linarith [hω n]
  have hInj : Function.Injective J := by
    intro f g he
    apply lp.ext
    funext n
    have hNZ : (((m + ω n)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (hPos n)).ne'
    apply mul_left_cancel₀ hNZ
    rw [← hJ, ← hJ, he]
  have hCompact : IsCompactOperator J := by
    let a (n : Fin d → ℤ) : ℂ := ((m + ω n)⁻¹ : ℝ)
    have hA (n : Fin d → ℤ) : ‖a n‖ ≤ 1 := by
      change ‖(((m + ω n)⁻¹ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hPos n))]
      exact (inv_le_one₀ (hPos n)).mpr (by linarith [hω n])
    let Dg := wannierFourierDiagonal a 1 zero_le_one hA
    have hTail (ε : ℝ) (hε : 0 < ε) : Set.Finite {n | ε ≤ ‖a n‖} := by
      have ha : Summable (fun n => ‖a n‖^2) := by
        simpa only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          wannier_kinetic_resolvent_square_summable hd ω hω κ hκ hGrowth m hm
      have he := ha.tendsto_cofinite_zero.eventually (gt_mem_nhds (sq_pos_of_pos hε))
      apply (Filter.mem_cofinite.mp he).subset
      intro n hn
      change ¬ ‖a n‖ ^ 2 < ε ^ 2
      exact not_lt_of_ge ((sq_le_sq₀ hε.le (norm_nonneg _)).mpr hn)
    have hD := wannier_fourier_diagonal_compact a 1 zero_le_one hA hTail
    have hEq : J = T ∘L Dg := by
      apply ContinuousLinearMap.ext
      intro f
      apply β.injective
      apply lp.ext
      funext n
      rw [hJ]
      change a n * f n = β (β.symm (Dg f)) n
      rw [β.apply_symm_apply, wannier_fourier_diagonal_apply]
    rw [hEq]
    exact hD.clm_comp T
  have hFree (f g : D) : inner ℂ (T f) (J g) = inner ℂ (J f) (T g) := by
    rw [← β.inner_map_map, ← β.inner_map_map]
    change inner ℂ (β (β.symm f)) (β (J g)) = inner ℂ (β (J f)) (β (β.symm g))
    rw [β.apply_symm_apply, β.apply_symm_apply, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [hJ, hJ, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hW (f : D) : W f =ᵐ[volume] fun x => V x * J f x := by
    filter_upwards [wannier_l2_potential_mul_apply V (S f),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin d))) (S f)] with x h₁ h₂
    change W f x = V x * S f x at h₁
    change J f x = S f x at h₂
    rw [h₁, h₂]
  have hSymV (f g : D) : inner ℂ (W f) (J g) = inner ℂ (J f) (W g) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW f, hW g, hV] with x hf hg hv
    rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have hv' : (starRingEnd ℂ) (V x) = V x := hv
    rw [hv']
    ring
  have hSym (f g : D) : inner ℂ (H f) (J g) = inner ℂ (J f) (H g) := by
    change inner ℂ (T f - (m : ℂ) • J f + W f) (J g) =
      inner ℂ (J f) (T g - (m : ℂ) • J g + W g)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hFree, hSymV]
  have hGap : (-(m : ℂ)) • J - H = G ∘L T := by
    apply ContinuousLinearMap.ext
    intro f
    have he : K (T f) = W f := by
      change W (β (β.symm f)) = W f
      rw [β.apply_symm_apply]
    change (-(m : ℂ)) • J f - (T f - (m : ℂ) • J f + W f) = -(T f + K (T f))
    rw [he, neg_smul]
    abel
  have hL : B ∘L ((-(m : ℂ)) • J - H) = 1 := by
    rw [hGap]
    apply ContinuousLinearMap.ext
    intro f
    have he : Ring.inverse G (G (T f)) = T f := DFunLike.congr_fun (Ring.inverse_mul_cancel G hGUnit) (T f)
    change β (Ring.inverse G (G (T f))) = f
    rw [he]
    exact β.apply_symm_apply f
  have hR : ((-(m : ℂ)) • J - H) ∘L B = 1 := by
    rw [hGap]
    apply ContinuousLinearMap.ext
    intro f
    change G (β.symm (β (Ring.inverse G f))) = f
    rw [β.symm_apply_apply]
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel G hGUnit) f
  have hCompactB := hCompact.comp_clm B
  refine ⟨m, J, H, B, hm, hInj, hEval, ?_, hL, hR, hCompactB,
    wannier_compact_graph_resolvent_real_eigenbasis J H hInj hSym (-m) B
      (by simpa only [Complex.ofReal_neg] using hL)
      (by simpa only [Complex.ofReal_neg] using hR) hCompactB⟩
  intro f
  filter_upwards [Lp.coeFn_add (T f - (m : ℂ) • J f) (W f), Lp.coeFn_sub (T f) ((m : ℂ) • J f),
    Lp.coeFn_smul (m : ℂ) (J f), hW f] with x h₁ h₂ h₃ h₄
  change ((T f - (m : ℂ) • J f) + W f) x = _
  rw [h₁]
  change (T f - (m : ℂ) • J f) x + W f x = _
  change (T f - (m : ℂ) • J f) x = T f x - ((m : ℂ) • J f) x at h₂
  change ((m : ℂ) • J f) x = (m : ℂ) * J f x at h₃
  rw [h₂, h₃, h₄] <;> rfl

end Coelestis.SolidElectronic
