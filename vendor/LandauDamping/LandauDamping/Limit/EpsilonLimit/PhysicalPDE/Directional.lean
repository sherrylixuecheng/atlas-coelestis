import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeDeriv
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Modulation

/-!
# R8 Stage 4 — reading the joint derivative off as a reconstruction

Stage 2 produced the joint Fréchet derivative of `F` as an *integral of continuous linear maps*
(`Limit.reconstructionProdFDeriv`, `Limit.profileReconstructionFDeriv`).  To compare it with the
coefficient equation, each directional derivative has to be recognized as the double inversion of a
*symbol-multiplied* coefficient field.  That is what this module does, and it is pure bookkeeping:
`ContinuousLinearMap.integral_apply` moves the evaluation inside the velocity integral,
`ContinuousLinearMap.map_tsum` moves it inside the lattice series, and what is left is an equality
of integrands.

## The symbol

    dirSymbol w u k η = i·( k·w + ⟪η, u⟫ )

is the symbol of the directional derivative `w·∇_z + u·∇_v` — the position slot pulls down `ik`
from `e_k(z)` and the velocity slot pulls down `iη` from `e^{i⟪η,v⟫}`, both in the repo's
`2π`-free convention (`ClassicalReconstruction/Synthesis.lean`).  Two specializations carry the
whole of Stage 4:

* `u = e_j`, `w = −t·e_j` gives `i(η − t k)_j = Nonlinear.dtSymbol t k η j`, the symbol of
  `𝒟_t = ∇_v − t∇_z` — so `dirMul` at that direction **is** `Limit.dtMul`
  (`dirMul_eq_dtMul`).  This is the exact point where the free-transport chain rule and the
  coefficient equation meet.
* `w = 0` gives `iη_j`, the symbol of `∇_v`, which is `Limit.gradVCoeff` at `α = 0`
  (`dirMul_eq_gradVCoeff`).

## Why no integral is ever split

The two readoffs are taken at the directions `(1, 0, 0)` and `(0, w, u)` separately, never at a
general `(τ, w, u)`; at each of those the *other* summand of the differentiated integrand vanishes
identically, so both statements are an `integral_congr_ae` and neither needs additivity of the
Bochner integral (which would have cost two more integrability hypotheses).  The general direction
is then recovered from linearity of the derivative itself (`reconstructionProdFDeriv_apply`).

## Interval and regime

Every `d`; a single time `t` at which both the coefficient family and the equation's right-hand
side lie in one Gevrey class `(C, λ, s)` — exactly what `JointRegularity/RhsLimit.lean` supplies on
the horizon `[0, T]`.  No `s ≤ 1` and no sign condition on `t`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The directional symbol -/

/-- **The symbol of the directional derivative `w·∇_z + u·∇_v`** on the coefficient carrier:
`i(k·w + ⟪η,u⟫)`.  Regime: every `d`, `w`, `u`, `k`, `η`. -/
def dirSymbol (w : X d) (uv : EuclideanSpace ℝ (Fin d)) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.I * (((mixedIntRealDot k w + ⟪eta, uv⟫ : ℝ)) : ℂ)

/-- The coefficient field multiplied by the directional symbol. -/
def dirMul (w : X d) (uv : EuclideanSpace ℝ (Fin d)) (a : MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k eta => dirSymbol w uv k eta * a k eta

theorem dirMul_apply (w : X d) (uv : EuclideanSpace ℝ (Fin d)) (a : MixedCoeffField d d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    dirMul w uv a k eta = dirSymbol w uv k eta * a k eta := rfl

/-- The velocity pairing against a coordinate direction. -/
theorem inner_euclideanSingle (eta : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (⟪eta, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))⟫ : ℝ) = eta j := by
  have hreal : ∀ p q : ℝ, (inner ℝ p q : ℝ) = q * p := fun _ _ => rfl
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · rw [hreal]; simp
  · intro i _ hij; rw [hreal]; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The lattice pairing against a scaled coordinate direction. -/
theorem mixedIntRealDot_euclideanSingle (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    mixedIntRealDot k (-t • euclideanToX (EuclideanSpace.single j (1 : ℝ)))
      = -(t * (k j : ℝ)) := by
  rw [mixedIntRealDot_def, Finset.sum_eq_single j]
  · simp [euclideanToX]
    ring
  · intro i _ hij
    simp [euclideanToX, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **The streaming direction.**  At `u = e_j` and `w = −t·e_j` the directional symbol is
`i(η − t k)_j`, so `dirMul` is the landed streaming multiplier `Limit.dtMul`.

This identity is the hinge of Stage 4: `(0, −t e_j, e_j)` is the image of the *physical* velocity
direction `(0, 0, e_j)` under the derivative of the free-transport change of variables
`(t, x, v) ↦ (t, x − t v, v)`, so `∂_{v_j}` in physical variables becomes `𝒟_t` in profile
variables — which is precisely the multiplier the profile equation contracts the field against. -/
theorem dirMul_eq_dtMul (t : ℝ) (a : MixedCoeffField d d) (j : Fin d) :
    dirMul (-t • euclideanToX (EuclideanSpace.single j (1 : ℝ)))
        (EuclideanSpace.single j (1 : ℝ)) a
      = dtMul t a j := by
  funext k eta
  rw [dirMul_apply, dtMul_apply, Nonlinear.dtSymbol_apply, dirSymbol,
    mixedIntRealDot_euclideanSingle, inner_euclideanSingle]
  congr 2
  have hsub : ((eta - t • latticeToEuclidean k) j : ℝ) = eta j - t * (k j : ℝ) := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, latticeToEuclidean_apply]
  rw [hsub]
  ring

/-- **The velocity direction.**  At `w = 0` the directional symbol is `iη_j`, so `dirMul` is the
`α = 0` slice of the landed equilibrium gradient `Limit.gradVCoeff` — whose second summand carries
the factor `α_j` and therefore dies at `α = 0`. -/
theorem dirMul_eq_gradVCoeff (f0 : (Fin d → ℕ) → MixedCoeffField d d) (j : Fin d) :
    dirMul (0 : X d) (EuclideanSpace.single j (1 : ℝ)) (f0 0) = gradVCoeff f0 0 j := by
  funext k eta
  rw [dirMul_apply, gradVCoeff_apply, dirSymbol, inner_euclideanSingle]
  have hdot : mixedIntRealDot k (0 : X d) = 0 := by
    rw [mixedIntRealDot_def]; simp
  rw [hdot]
  have hzero : ((0 : Fin d → ℕ) j : ℂ) = 0 := by norm_num
  rw [hzero]
  push_cast
  ring

/-! ## The differentiated lattice series, applied -/

/-- The position character's derivative, evaluated: `D e_k(z)·w = i(k·w)·e_k(z)`. -/
theorem fourierModeFDeriv_apply (k : LatticeVec d) (z w : X d) :
    fourierModeFDeriv k z w = Complex.I * ((mixedIntRealDot k w : ℝ) : ℂ) * fourierMode k z := by
  simp only [fourierModeFDeriv, ContinuousLinearMap.smul_apply, smul_eq_mul, realDotCLMC_apply,
    fourierMode_def]
  ring

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- The differentiated lattice series converges as a family of continuous linear maps. -/
theorem summable_latticeTermFDeriv (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : LatticeVec d => a k eta • fourierModeFDeriv k z) :=
  Summable.of_norm_bounded (summable_latticeTermFDerivBound_of_pos h.lam_pos h.s_pos C)
    (fun k => h.norm_latticeTermFDeriv_le z eta k)

/-- The differentiated lattice series, evaluated at a position direction: the lattice series of the
`i(k·w)`-multiplied coefficient field. -/
theorem latticeProfileFDeriv_apply (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) (w : X d) :
    latticeProfileFDeriv a z eta w
      = ∑' k : LatticeVec d,
          Complex.I * ((mixedIntRealDot k w : ℝ) : ℂ) * a k eta * fourierMode k z := by
  have happ : (∑' k : LatticeVec d, a k eta • fourierModeFDeriv k z) w
      = ∑' k : LatticeVec d, (a k eta • fourierModeFDeriv k z) w :=
    (ContinuousLinearMap.apply ℝ ℂ w).map_tsum (h.summable_latticeTermFDeriv z eta)
  rw [latticeProfileFDeriv, happ]
  refine tsum_congr fun k => ?_
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, fourierModeFDeriv_apply]
  ring

/-- **The lattice series of a directionally multiplied field**, split into its two slots.  The
position slot is the differentiated series; the velocity slot is a scalar in `k` and factors out. -/
theorem latticeProfile_dirMul (h : HasMixedGevreyDecay a C lam s) (w : X d)
    (uv : EuclideanSpace ℝ (Fin d)) (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile (dirMul w uv a) z eta
      = latticeProfileFDeriv a z eta w
        + Complex.I * ((⟪eta, uv⟫ : ℝ) : ℂ) * latticeProfile a z eta := by
  have hmap := (h.summable_latticeTermFDeriv z eta).map
    (ContinuousLinearMap.apply ℝ ℂ w).toLinearMap.toAddMonoidHom
    (ContinuousLinearMap.apply ℝ ℂ w).continuous
  have hs1 : Summable (fun k : LatticeVec d =>
      Complex.I * ((mixedIntRealDot k w : ℝ) : ℂ) * a k eta * fourierMode k z) := by
    refine hmap.congr fun k => ?_
    show (a k eta • fourierModeFDeriv k z) w
        = Complex.I * ((mixedIntRealDot k w : ℝ) : ℂ) * a k eta * fourierMode k z
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, fourierModeFDeriv_apply]
    ring
  have hs2 : Summable (fun k : LatticeVec d =>
      Complex.I * ((⟪eta, uv⟫ : ℝ) : ℂ) * (a k eta * fourierMode k z)) :=
    (h.summable_latticeTerm z eta).mul_left _
  have hsplit : ∀ k : LatticeVec d, dirMul w uv a k eta * fourierMode k z
      = Complex.I * ((mixedIntRealDot k w : ℝ) : ℂ) * a k eta * fourierMode k z
        + Complex.I * ((⟪eta, uv⟫ : ℝ) : ℂ) * (a k eta * fourierMode k z) := by
    intro k
    rw [dirMul_apply, dirSymbol]
    push_cast
    ring
  rw [latticeProfile_def, tsum_congr hsplit, hs1.tsum_add hs2,
    h.latticeProfileFDeriv_apply z eta w, tsum_mul_left, latticeProfile_def]

end HasMixedGevreyDecay

/-! ## The space-only derivative, read off -/

/-- **`profileReconstructionFDeriv` is the inversion of the symbol-multiplied field.**

At a fixed time, the joint `(x, v)`-derivative of the reconstruction, evaluated in the direction
`(w, u)`, is the double inversion of `dirMul w u a` — the coefficient field multiplied by
`i(k·w + ⟪η,u⟫)`. -/
theorem profileReconstructionFDeriv_apply {a : MixedCoeffField d d} {C lam s : ℝ}
    (h : HasMixedGevreyDecay a C lam s) (p : X d × EuclideanSpace ℝ (Fin d))
    (w : X d) (uv : EuclideanSpace ℝ (Fin d)) :
    profileReconstructionFDeriv a p (w, uv)
      = profileReconstruction (dirMul w uv a) p.1 p.2 := by
  have hint : Integrable (fun eta : EuclideanSpace ℝ (Fin d) => profileIntegrandFDeriv a eta p)
      volume := by
    refine Integrable.mono' (integrable_derivBound (d := d) h.lam_pos h.s_pos C)
      (h.continuous_profileIntegrandFDeriv_freq p).aestronglyMeasurable ?_
    filter_upwards with eta
    exact h.norm_profileIntegrandFDeriv_le eta p
  rw [profileReconstructionFDeriv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hint (w, uv),
    profileReconstruction_def, velocitySynthesis_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
  dsimp only
  rw [h.latticeProfile_dirMul w uv p.1 eta]
  simp only [profileIntegrandFDeriv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    velocityInnerCLM_apply]
  ring

/-! ## The joint derivative, read off -/

variable {A R : ℝ → MixedCoeffField d d} {C lam s : ℝ}

/-- Termwise summability of the jointly differentiated lattice series, at one time. -/
theorem summable_latticeProdTermFDeriv {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : LatticeVec d => latticeProdTermFDeriv A R k eta (t, z)) := by
  refine Summable.of_norm_bounded
    (summable_latticeProdTermBound (C := C) hA.lam_pos hA.s_pos) fun k => ?_
  refine norm_latticeProdTermFDeriv_le (S := ({t} : Set ℝ))
    (fun t' ht' => by rw [Set.mem_singleton_iff] at ht'; exact ht' ▸ hA)
    (fun t' ht' => by rw [Set.mem_singleton_iff] at ht'; exact ht' ▸ hR)
    k eta (q := (t, z)) rfl

/-- The jointly differentiated lattice series in the pure time direction is the lattice series of
the equation's right-hand side. -/
theorem latticeProfileProdFDeriv_apply_time {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfileProdFDeriv A R (t, z) eta ((1 : ℝ), (0 : X d))
      = latticeProfile (R t) z eta := by
  have happ : (∑' k : LatticeVec d, latticeProdTermFDeriv A R k eta (t, z))
        ((1 : ℝ), (0 : X d))
      = ∑' k : LatticeVec d, latticeProdTermFDeriv A R k eta (t, z) ((1 : ℝ), (0 : X d)) :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : X d))).map_tsum
      (summable_latticeProdTermFDeriv hA hR z eta)
  rw [latticeProfileProdFDeriv, happ, latticeProfile_def]
  refine tsum_congr fun k => ?_
  simp only [latticeProdTermFDeriv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_zero, mul_zero, zero_add, one_smul]
  ring

/-- The jointly differentiated lattice series in a pure space direction is the differentiated
lattice series of the coefficient field. -/
theorem latticeProfileProdFDeriv_apply_space {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (z : X d) (eta : EuclideanSpace ℝ (Fin d)) (w : X d) :
    latticeProfileProdFDeriv A R (t, z) eta ((0 : ℝ), w)
      = latticeProfileFDeriv (A t) z eta w := by
  have happ : (∑' k : LatticeVec d, latticeProdTermFDeriv A R k eta (t, z)) ((0 : ℝ), w)
      = ∑' k : LatticeVec d, latticeProdTermFDeriv A R k eta (t, z) ((0 : ℝ), w) :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), w)).map_tsum
      (summable_latticeProdTermFDeriv hA hR z eta)
  have happ2 : (∑' k : LatticeVec d, A t k eta • fourierModeFDeriv k z) w
      = ∑' k : LatticeVec d, (A t k eta • fourierModeFDeriv k z) w :=
    (ContinuousLinearMap.apply ℝ ℂ w).map_tsum (hA.summable_latticeTermFDeriv z eta)
  rw [latticeProfileProdFDeriv, happ, latticeProfileFDeriv, happ2]
  refine tsum_congr fun k => ?_
  simp only [latticeProdTermFDeriv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, zero_smul, mul_zero, add_zero]

/-- The jointly differentiated velocity integrand is integrable — the majorant is
`JointRegularity/TimeDeriv.lean`'s `timeDerivBound`. -/
theorem integrable_profileIntegrandProdFDeriv {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) (hp : p.1 = t) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      profileIntegrandProdFDeriv A R eta p) volume := by
  have hdec : ∀ t' ∈ ({t} : Set ℝ), HasMixedGevreyDecay (A t') C lam s :=
    fun t' ht' => by rw [Set.mem_singleton_iff] at ht'; exact ht' ▸ hA
  have hdecR : ∀ t' ∈ ({t} : Set ℝ), HasMixedGevreyDecay (R t') C lam s :=
    fun t' ht' => by rw [Set.mem_singleton_iff] at ht'; exact ht' ▸ hR
  have hmem : p.1 ∈ ({t} : Set ℝ) := by rw [Set.mem_singleton_iff]; exact hp
  refine Integrable.mono' (integrable_timeDerivBound (d := d) hA.lam_pos hA.s_pos C)
    (continuous_profileIntegrandProdFDeriv_freq hdec hdecR hA.lam_pos hA.s_pos
      hmem).aestronglyMeasurable ?_
  filter_upwards with eta
  exact norm_profileIntegrandProdFDeriv_le hdec hdecR hA.lam_pos hA.s_pos eta hmem

/-- **The `∂_t` slot of the joint derivative is the inversion of the equation's right-hand side.**

This is the identity that converts the coefficient equation into a statement about `F`: whatever
`R` is, `∂_t F` is the reconstruction of `R`. -/
theorem reconstructionProdFDeriv_apply_time {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) (hp : p.1 = t) :
    reconstructionProdFDeriv A R p ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d)))
      = profileReconstruction (R t) p.2.1 p.2.2 := by
  have hint := integrable_profileIntegrandProdFDeriv hA hR p hp
  rw [reconstructionProdFDeriv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hint
      ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d))),
    profileReconstruction_def, velocitySynthesis_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
  have hzero : ((⟪eta, (0 : EuclideanSpace ℝ (Fin d))⟫ : ℝ)) = 0 := by simp
  simp only [profileIntegrandProdFDeriv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    velProj_apply, timeSpaceProj_apply, velocityInnerCLM_apply, hzero]
  rw [hp, latticeProfileProdFDeriv_apply_time hA hR p.2.1 eta]
  push_cast
  ring

/-- **The space slots of the joint derivative are the inversion of the symbol-multiplied field.** -/
theorem reconstructionProdFDeriv_apply_space {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) (hp : p.1 = t)
    (w : X d) (uv : EuclideanSpace ℝ (Fin d)) :
    reconstructionProdFDeriv A R p ((0 : ℝ), w, uv)
      = profileReconstruction (dirMul w uv (A t)) p.2.1 p.2.2 := by
  have hint := integrable_profileIntegrandProdFDeriv hA hR p hp
  rw [reconstructionProdFDeriv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hint ((0 : ℝ), w, uv),
    profileReconstruction_def, velocitySynthesis_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
  dsimp only
  rw [hA.latticeProfile_dirMul w uv p.2.1 eta]
  simp only [profileIntegrandProdFDeriv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    velProj_apply, timeSpaceProj_apply, velocityInnerCLM_apply]
  rw [hp, latticeProfileProdFDeriv_apply_space hA hR p.2.1 eta w]
  ring

/-- **The joint derivative in an arbitrary direction**, by linearity of the two readoffs. -/
theorem reconstructionProdFDeriv_apply {t : ℝ}
    (hA : HasMixedGevreyDecay (A t) C lam s) (hR : HasMixedGevreyDecay (R t) C lam s)
    (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) (hp : p.1 = t)
    (tau : ℝ) (w : X d) (uv : EuclideanSpace ℝ (Fin d)) :
    reconstructionProdFDeriv A R p (tau, w, uv)
      = (tau : ℂ) * profileReconstruction (R t) p.2.1 p.2.2
        + profileReconstruction (dirMul w uv (A t)) p.2.1 p.2.2 := by
  have hsplit : reconstructionProdFDeriv A R p (tau, w, uv)
      = reconstructionProdFDeriv A R p
          (tau • ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d))))
        + reconstructionProdFDeriv A R p ((0 : ℝ), w, uv) := by
    rw [← ContinuousLinearMap.map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [hsplit, ContinuousLinearMap.map_smul,
    reconstructionProdFDeriv_apply_time hA hR p hp,
    reconstructionProdFDeriv_apply_space hA hR p hp w uv]
  congr 1

end

end Limit

end LandauDamping
