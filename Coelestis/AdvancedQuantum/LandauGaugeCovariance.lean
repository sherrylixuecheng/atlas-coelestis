import Coelestis.AdvancedQuantum.LandauMagneticTranslationGroup
import Coelestis.AdvancedQuantum.LandauClosureSpectrum

/-!
# QA-19 · Gauge covariance of the Landau Hamiltonian

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, vector potential
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions, gauge parameter `α`; `α = 0` Landau gauge,
`α = 1/2` symmetric gauge). Since `A_α = A_0 + ∇χ` with `χ = −α B x y`, the gauge transformation
is multiplication by `e^{ieχ/ħ}`:
`(G_α f)(x, y) = e^{−iκxy} f(x, y)`, `κ = α e B / ħ`.
(With QA-37's `Πₓ = −iħ∂ₓ + αeBy`, `Π_y = −iħ∂_y − (1 − α)eBx`, the sign is `−`:
`Π^α(e^{−iκxy} ψ) = e^{−iκxy} Π^0 ψ`.) Proved here:

1. `magneticHamiltonian_gaugeTransform`: pointwise, for every `C²` wave function,
   `H_α (G_α ψ) = G_α (H_0 ψ)` (all `α, m, e, B`);
2. `landauGauge_unitary_schwartz`: `G_α` is a unitary of `L²(ℝ²)` acting a.e. as the phase,
   restricts to a continuous linear automorphism of `𝓢(ℝ², ℂ)`, and on Schwartz functions
   intertwines the α-gauge operator with the Landau-gauge `schwartzLandauOp`;
3. `landauGaugeHamiltonian_selfAdjoint_spectrum` (`m, e, B > 0`): there is an operator `H_α`
   with domain `G_α(dom H̄)` and action `G_α H̄ G_α⁻¹` (`H̄` the closure of the Schwartz-core
   Landau Hamiltonian); it is self-adjoint, its spectrum is `{ħω_c(n + 1/2) : n ∈ ℕ}`, every
   Schwartz class lies in its domain and it acts there as the α-gauge differential operator;
4. `magneticTranslation_L2_commute_gaugeHamiltonian`: in every gauge `α`, every unitary acting
   a.e. as the α-gauge magnetic translation maps `dom H_α` onto itself and commutes with `H_α`
   (all `m, e, B`; removes the Landau-gauge restriction of QA-19.64).

**Proof sketch.** (1) product rule with `∂ₓ e^{−iκxy} = −iκy e^{−iκxy}`, `ħκ = αeB`.
(2) `|e^{−iκxy}| = 1`; the chirp has temperate growth (`chirp_hasTemperateGrowth`).
(3) `H_α` is the closure of the diagonal operator in the transported basis `G_α Ψ_{n,j}`;
domain, action, self-adjointness and spectrum follow from the diagonal-closure results of
`LandauClosureSpectrum` in the two bases. (4) `T^α_u G_α = e^{−iκab} G_α T^0_u` a.e., so
`G_α⁻¹ U G_α = e^{−iκab} U⁰` and QA-19.64 applies.

**Assumptions.** All explicit: `m, e, B > 0` in (3) (inherited from the planar basis and
QA-19.33); none elsewhere. The unitaries and `H_α` are characterised by their a.e. action and by
the domain/action clauses, which determine them.

**Not covered.** The Schwartz space as a core of `H_α` (stated only as `𝓢 ⊆ dom H_α`); weak
eigenfunctions; the spectral measure.

Catalogue: toward QA-19 (proposed QA-19.71–QA-19.74 in the round-12 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

/-! ### The gauge phase -/

/-- The gauge phase `p ↦ e^{−iκ p₁ p₂}`. -/
private noncomputable def gtPh (k : ℝ) (p : ℝ × ℝ) : ℂ :=
  cexp (-(I * ((k * (p.1 * p.2) : ℝ) : ℂ)))

private lemma gtPh_norm (k : ℝ) (p : ℝ × ℝ) : ‖gtPh k p‖ = 1 := by
  rw [gtPh, show -(I * ((k * (p.1 * p.2) : ℝ) : ℂ)) = ((-(k * (p.1 * p.2)) : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma gtPh_mul_neg (k : ℝ) (p : ℝ × ℝ) : gtPh k p * gtPh (-k) p = 1 := by
  have h : -(I * ((k * (p.1 * p.2) : ℝ) : ℂ)) + -(I * (((-k) * (p.1 * p.2) : ℝ) : ℂ)) = 0 := by
    push_cast; ring
  rw [gtPh, gtPh, ← Complex.exp_add, h, Complex.exp_zero]

private lemma gtPh_continuous (k : ℝ) : Continuous (gtPh k) := by
  unfold gtPh
  fun_prop

private lemma gtPh_eq_chirp (k : ℝ) : gtPh k = chirp (k / (2 * Real.pi)) := by
  funext p
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [gtPh, chirp]
  congr 1
  push_cast
  field_simp

private lemma gtPh_tg (k : ℝ) : (gtPh k).HasTemperateGrowth := by
  rw [gtPh_eq_chirp]
  exact chirp_hasTemperateGrowth _

/-! ### The gauge transformation on `L²` -/

private lemma gt_memLp (k : ℝ) {g : ℝ × ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun p => gtPh k p * g p) 2 volume :=
  hg.mono ((gtPh_continuous k).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => by rw [norm_mul, gtPh_norm, one_mul])

private noncomputable def gtL (k : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (gt_memLp k (Lp.memLp f)).toLp _

private lemma gtL_ae (k : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (gtL k f : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => gtPh k p * f p :=
  MemLp.coeFn_toLp _

private lemma gtL_norm (k : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : ‖gtL k f‖ = ‖f‖ := by
  rw [gtL, Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae (f := fun p => gtPh k p * f p)
    ((gtPh_continuous k).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f)
    (Filter.Eventually.of_forall fun p => by rw [norm_mul, gtPh_norm, one_mul])]

private lemma gtL_add (k : ℝ) (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    gtL k (f + g) = gtL k f + gtL k g := by
  apply Lp.ext
  filter_upwards [gtL_ae k (f + g), gtL_ae k f, gtL_ae k g, Lp.coeFn_add (gtL k f) (gtL k g),
    Lp.coeFn_add f g] with p h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  ring

private lemma gtL_smul (k : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    gtL k (c • f) = c • gtL k f := by
  apply Lp.ext
  filter_upwards [gtL_ae k (c • f), gtL_ae k f, Lp.coeFn_smul c (gtL k f), Lp.coeFn_smul c f]
    with p h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma gtL_neg_gtL (k : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    gtL (-k) (gtL k f) = f := by
  apply Lp.ext
  filter_upwards [gtL_ae (-k) (gtL k f), gtL_ae k f] with p h1 h2
  have h := gtPh_mul_neg (-k) p
  rw [neg_neg] at h
  rw [h1, h2, ← mul_assoc, h, one_mul]

/-- The gauge transformation `G = e^{−iκxy}` as a unitary of `L²(ℝ²)`. -/
private noncomputable def gtU (k : ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun := gtL k
  invFun := gtL (-k)
  map_add' := gtL_add k
  map_smul' := gtL_smul k
  left_inv := gtL_neg_gtL k
  right_inv f := by
    have h := gtL_neg_gtL (-k) f
    rwa [neg_neg] at h
  norm_map' := gtL_norm k

private lemma gtU_ae (k : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (gtU k f : ℝ × ℝ → ℂ) =ᵐ[volume] fun p => gtPh k p * f p :=
  gtL_ae k f

/-! ### Schwartz space -/

private noncomputable def gtS (k : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  smulLeftCLM ℂ (gtPh k)

private lemma gtS_apply (k : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) : gtS k s p = gtPh k p * s p := by
  rw [gtS, smulLeftCLM_apply_apply (gtPh_tg k), smul_eq_mul]

private lemma gtS_neg_gtS (k : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) : gtS (-k) (gtS k s) = s := by
  ext p
  have h := gtPh_mul_neg (-k) p
  rw [neg_neg] at h
  rw [gtS_apply, gtS_apply, ← mul_assoc, h, one_mul]

private noncomputable def gtSE (k : ℝ) : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (gtS k) (gtS (-k))
    (by
      ext1 s
      show gtS k (gtS (-k) s) = s
      have h := gtS_neg_gtS (-k) s
      rwa [neg_neg] at h)
    (by
      ext1 s
      exact gtS_neg_gtS k s)

private lemma gtL_schwartz (k : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    gtL k (schwartzL2 s) = schwartzL2 (gtS k s) := by
  apply Lp.ext
  filter_upwards [gtL_ae k (schwartzL2 s), (s.coeFn_toLp two_ne_zero volume :
      (schwartzL2 s : ℝ × ℝ → ℂ) =ᵐ[volume] s),
    ((gtS k s).coeFn_toLp two_ne_zero volume :
      (schwartzL2 (gtS k s) : ℝ × ℝ → ℂ) =ᵐ[volume] gtS k s)] with p h1 h2 h3
  rw [h1]
  refine (congrArg (gtPh k p * ·) h2).trans ?_
  rw [gtS_apply] at h3
  exact h3.symm

/-! ### Pointwise gauge covariance -/

private lemma gtPh_hasDerivAt_x (k x y : ℝ) :
    HasDerivAt (fun x' => gtPh k (x', y)) (gtPh k (x, y) * -(I * ((k * y : ℝ) : ℂ))) x := by
  have h : HasDerivAt (fun x' : ℝ => ((k * (x' * y) : ℝ) : ℂ)) ((k * y : ℝ) : ℂ) x := by
    have hf : (fun x' : ℝ => ((k * (x' * y) : ℝ) : ℂ)) = fun x' => (((k * y) * x' + 0 : ℝ) : ℂ) := by
      funext x'; push_cast; ring
    rw [hf]; exact hasDerivAt_ofReal_affine _ _ x
  exact (h.const_mul I).neg.cexp

private lemma gtPh_hasDerivAt_y (k x y : ℝ) :
    HasDerivAt (fun y' => gtPh k (x, y')) (gtPh k (x, y) * -(I * ((k * x : ℝ) : ℂ))) y := by
  have h : HasDerivAt (fun y' : ℝ => ((k * (x * y') : ℝ) : ℂ)) ((k * x : ℝ) : ℂ) y := by
    have hf : (fun y' : ℝ => ((k * (x * y') : ℝ) : ℂ)) = fun y' => (((k * x) * y' + 0 : ℝ) : ℂ) := by
      funext y'; push_cast; ring
    rw [hf]; exact hasDerivAt_ofReal_affine _ _ y
  exact (h.const_mul I).neg.cexp

private lemma gt_kineticX (α e B : ℝ) {ψ : ℝ → ℝ → ℂ} {x y : ℝ} {d : ℂ}
    (hψ : HasDerivAt (fun x' => ψ x' y) d x) :
    kineticX α e B (fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * ψ x y) x y =
      gtPh (α * e * B / (ℏ : ℝ)) (x, y) * kineticX 0 e B ψ x y := by
  have hT := (gtPh_hasDerivAt_x (α * e * B / (ℏ : ℝ)) x y).mul hψ
  rw [kineticX_apply_of_hasDerivAt
      (g := fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * ψ x y) hT,
    kineticX_apply_of_hasDerivAt hψ]
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma gt_kineticY (α e B : ℝ) {ψ : ℝ → ℝ → ℂ} {x y : ℝ} {d : ℂ}
    (hψ : HasDerivAt (fun y' => ψ x y') d y) :
    kineticY α e B (fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * ψ x y) x y =
      gtPh (α * e * B / (ℏ : ℝ)) (x, y) * kineticY 0 e B ψ x y := by
  have hT := (gtPh_hasDerivAt_y (α * e * B / (ℏ : ℝ)) x y).mul hψ
  rw [kineticY_apply_of_hasDerivAt
      (g := fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * ψ x y) hT,
    kineticY_apply_of_hasDerivAt hψ]
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma gt_hamiltonian (α m e B : ℝ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    magneticHamiltonian α m e B (fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * ψ x y) =
      fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * magneticHamiltonian 0 m e B ψ x y := by
  have hX : ∀ φ : ℝ → ℝ → ℂ, (∀ x y, DifferentiableAt ℝ (fun x' => φ x' y) x) →
      kineticX α e B (fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * φ x y) =
        fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * kineticX 0 e B φ x y :=
    fun φ hφ => funext fun x => funext fun y => gt_kineticX α e B (hφ x y).hasDerivAt
  have hY : ∀ φ : ℝ → ℝ → ℂ, (∀ x y, DifferentiableAt ℝ (fun y' => φ x y') y) →
      kineticY α e B (fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * φ x y) =
        fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) * kineticY 0 e B φ x y :=
    fun φ hφ => funext fun x => funext fun y => gt_kineticY α e B (hφ x y).hasDerivAt
  have h1x : ∀ x y, DifferentiableAt ℝ (fun x' => ψ x' y) x := fun x y =>
    (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))).differentiableAt
  have h1y : ∀ x y, DifferentiableAt ℝ (fun y' => ψ x y') y := fun x y =>
    (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))).differentiableAt
  have h2x : ∀ x y, DifferentiableAt ℝ (fun x' => kineticX 0 e B ψ x' y) x := fun x y =>
    (hasDerivAt_kineticX_x 0 e B hψ x y).differentiableAt
  have h2y : ∀ x y, DifferentiableAt ℝ (fun y' => kineticY 0 e B ψ x y') y := fun x y =>
    (hasDerivAt_kineticY_y 0 e B hψ x y).differentiableAt
  funext x y
  simp only [magneticHamiltonian]
  rw [hX ψ h1x, hY ψ h1y, hX _ h2x, hY _ h2y]
  ring

/-- **Gauge covariance of the magnetic Schrödinger operator (pointwise).** For every gauge `α`,
all `m, e, B` and every `C²` wave function `ψ`, multiplying by the gauge phase
`e^{−iκxy}`, `κ = αeB/ħ`, intertwines the Landau-gauge operator with the α-gauge one:
`H_α(e^{−iκxy} ψ) = e^{−iκxy} H_0 ψ`. -/
theorem magneticHamiltonian_gaugeTransform (α m e B : ℝ) (ψ : ℝ → ℝ → ℂ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    magneticHamiltonian α m e B
        (fun x y => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (x * y) : ℝ) : ℂ))) * ψ x y) =
      fun x y => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (x * y) : ℝ) : ℂ))) *
        magneticHamiltonian 0 m e B ψ x y :=
  gt_hamiltonian α m e B hψ

private lemma gt_schwartz_contDiff (s : 𝓢(ℝ × ℝ, ℂ)) :
    ContDiff ℝ 2 (Function.uncurry fun x' y' => s (x', y')) := by
  have h := s.smooth 2
  exact_mod_cast h

/-- **The gauge transformation is unitary and preserves Schwartz space.** For every gauge `α`
and all `m, e, B` there is a unitary `G` of `L²(ℝ²)` acting a.e. as multiplication by
`e^{−iκxy}`, `κ = αeB/ħ`, and a continuous linear automorphism `S` of `𝓢(ℝ², ℂ)` acting by the
same phase, compatible with the inclusion `𝓢 → L²`, with
`H_α (S s) = S (H_0 s)` pointwise for every Schwartz function `s`. -/
theorem landauGauge_unitary_schwartz (α m e B : ℝ) :
    ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p) ∧
      ∃ S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ),
        (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ),
          S s p = cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * s p) ∧
        (∀ s : 𝓢(ℝ × ℝ, ℂ), G (schwartzL2 s) = schwartzL2 (S s)) ∧
        ∀ (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ),
          magneticHamiltonian α m e B (fun x' y' => S s (x', y')) x y =
            S (schwartzLandauOp m e B s) (x, y) := by
  refine ⟨gtU (α * e * B / (ℏ : ℝ)), gtU_ae (α * e * B / (ℏ : ℝ)), gtSE (α * e * B / (ℏ : ℝ)),
    gtS_apply (α * e * B / (ℏ : ℝ)), gtL_schwartz (α * e * B / (ℏ : ℝ)), fun s x y => ?_⟩
  show magneticHamiltonian α m e B (fun x' y' => gtS (α * e * B / (ℏ : ℝ)) s (x', y')) x y =
    gtS (α * e * B / (ℏ : ℝ)) (schwartzLandauOp m e B s) (x, y)
  have hS : (fun x' y' => gtS (α * e * B / (ℏ : ℝ)) s (x', y')) =
      fun x' y' => gtPh (α * e * B / (ℏ : ℝ)) (x', y') * s (x', y') := by
    funext x' y'
    exact gtS_apply _ s (x', y')
  have hH := congrFun (congrFun (gt_hamiltonian α m e B (gt_schwartz_contDiff s)) x) y
  beta_reduce at hH
  rw [hS, hH, gtS_apply, schwartzLandauOp_apply]

/-! ### The α-gauge self-adjoint Hamiltonian -/

/-- **The α-gauge Landau Hamiltonian is self-adjoint with the Landau spectrum.** For every gauge
`α` and `m, e, B > 0`, with `G` the gauge unitary `e^{−iκxy}`, `κ = αeB/ħ`, there is an operator
`H` on `L²(ℝ²)` with domain `G(dom H̄)` and action `H f = G H̄ G⁻¹ f`, where `H̄` is the closure of
the Schwartz-core Landau-gauge Hamiltonian. It is self-adjoint, its spectrum is
`{ħω_c(n + 1/2) : n ∈ ℕ}`, and every Schwartz class lies in its domain, where `H` acts as the
α-gauge differential operator `(Πₓ² + Π_y²)/(2m)`. -/
theorem landauGaugeHamiltonian_selfAdjoint_spectrum (α m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p) ∧
      ∃ H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain) ∧
        (∀ f (hf : f ∈ H.domain)
            (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
          H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) ∧
        IsSelfAdjoint H ∧
        pmapSpectrum H = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) ∧
        ∀ s : 𝓢(ℝ × ℝ, ℂ), ∃ hs : schwartzL2 s ∈ H.domain,
          (H ⟨schwartzL2 s, hs⟩ : ℝ × ℝ → ℂ) =ᵐ[volume]
            fun p => magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2 := by
  set Q' := cyclotronOscillator m e B hMass hCharge hField
  set b := landauPlanarBasis m e B hMass hCharge hField Q'
  let b' : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
    HilbertBasis.ofRepr ((gtU (α * e * B / (ℏ : ℝ))).symm.trans b.repr)
  let lam : ℕ × ℕ → ℝ := fun i => landauLevel m e B i.1
  have hdom : ∀ f, f ∈ (diagonalOperator b' lam).closure.domain ↔
      (gtU (α * e * B / (ℏ : ℝ))).symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain :=
    fun f => (diagonalOperator_closure_domain b' lam f).trans
      (landauSchwartzHamiltonian_closure_domain m e B hMass hCharge hField Q' _).symm
  have hact : ∀ f (hf : f ∈ (diagonalOperator b' lam).closure.domain)
      (hf' : (gtU (α * e * B / (ℏ : ℝ))).symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      (diagonalOperator b' lam).closure ⟨f, hf⟩ = gtU (α * e * B / (ℏ : ℝ))
        ((landauSchwartzHamiltonian m e B).closure ⟨(gtU (α * e * B / (ℏ : ℝ))).symm f, hf'⟩) := by
    intro f hf hf'
    apply b'.repr.injective
    ext i
    have h1 := diagonalOperator_closure_repr b' lam ⟨f, hf⟩ i
    have h2 := landauSchwartzHamiltonian_closure_repr m e B hMass hCharge hField Q'
      ⟨(gtU (α * e * B / (ℏ : ℝ))).symm f, hf'⟩ i
    have h3 : ∀ Y, b'.repr (gtU (α * e * B / (ℏ : ℝ)) Y) = b.repr Y := fun Y => by
      show b.repr ((gtU (α * e * B / (ℏ : ℝ))).symm (gtU (α * e * B / (ℏ : ℝ)) Y)) = b.repr Y
      rw [LinearIsometryEquiv.symm_apply_apply]
    calc _ = (lam i : ℂ) * b'.repr f i := h1
      _ = (landauLevel m e B i.1 : ℂ) * b.repr ((gtU (α * e * B / (ℏ : ℝ))).symm f) i := rfl
      _ = b.repr ((landauSchwartzHamiltonian m e B).closure
            ⟨(gtU (α * e * B / (ℏ : ℝ))).symm f, hf'⟩) i := h2.symm
      _ = _ := by rw [h3]
  refine ⟨gtU (α * e * B / (ℏ : ℝ)), gtU_ae (α * e * B / (ℏ : ℝ)),
    (diagonalOperator b' lam).closure, hdom, hact,
    diagonalOperator_isEssentiallySelfAdjoint b' lam, ?_, ?_⟩
  · rw [diagonalOperator_closure_pmapSpectrum]
    have hrange : (Set.range fun i : ℕ × ℕ => ((lam i : ℝ) : ℂ)) =
        Set.range fun n : ℕ => (landauLevel m e B n : ℂ) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(n, 0), rfl⟩
    rw [hrange, (landauLevel_range_isClosed m e B hMass hCharge hField).closure_eq]
  · intro s
    have hsymm : (gtU (α * e * B / (ℏ : ℝ))).symm (schwartzL2 s) =
        schwartzL2 (gtS (-(α * e * B / (ℏ : ℝ))) s) := gtL_schwartz _ s
    have ht : schwartzL2 (gtS (-(α * e * B / (ℏ : ℝ))) s) ∈
        (landauSchwartzHamiltonian m e B).closure.domain :=
      (LinearPMap.le_closure (landauSchwartzHamiltonian m e B)).1
        (LinearMap.mem_range.2 ⟨_, rfl⟩)
    have h' : (gtU (α * e * B / (ℏ : ℝ))).symm (schwartzL2 s) ∈
        (landauSchwartzHamiltonian m e B).closure.domain := by
      rw [hsymm]; exact ht
    have hs : schwartzL2 s ∈ (diagonalOperator b' lam).closure.domain := (hdom _).2 h'
    refine ⟨hs, ?_⟩
    have hxy : ((schwartzL2Equiv (gtS (-(α * e * B / (ℏ : ℝ))) s) : schwartzL2.range) :
        Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = (gtU (α * e * B / (ℏ : ℝ))).symm (schwartzL2 s) := by
      rw [hsymm]; rfl
    have hL : landauSchwartzHamiltonian m e B (schwartzL2Equiv (gtS (-(α * e * B / (ℏ : ℝ))) s)) =
        (landauSchwartzHamiltonian m e B).closure ⟨(gtU (α * e * B / (ℏ : ℝ))).symm (schwartzL2 s), h'⟩ :=
      (LinearPMap.le_closure (landauSchwartzHamiltonian m e B)).2
        (x := schwartzL2Equiv (gtS (-(α * e * B / (ℏ : ℝ))) s)) (y := ⟨_, h'⟩) hxy
    rw [hact _ hs h', ← hL]
    filter_upwards [gtU_ae (α * e * B / (ℏ : ℝ))
        (landauSchwartzHamiltonian m e B (schwartzL2Equiv (gtS (-(α * e * B / (ℏ : ℝ))) s))),
      landauSchwartzHamiltonian_apply_ae m e B (gtS (-(α * e * B / (ℏ : ℝ))) s)] with p h1 h2
    rw [h1, h2]
    have hH := congrFun (congrFun (gt_hamiltonian α m e B
      (gt_schwartz_contDiff (gtS (-(α * e * B / (ℏ : ℝ))) s))) p.1) p.2
    beta_reduce at hH
    have hst : (fun x y => gtPh (α * e * B / (ℏ : ℝ)) (x, y) *
        gtS (-(α * e * B / (ℏ : ℝ))) s (x, y)) = fun x y => s (x, y) := by
      funext x y
      rw [gtS_apply, ← mul_assoc, gtPh_mul_neg, one_mul]
    rw [hst] at hH
    exact hH.symm

/-! ### Magnetic translations commute with the α-gauge Hamiltonian -/

private lemma gc_phase (α e B a b : ℝ) (p : ℝ × ℝ) :
    cexp (I * (magneticPhase α e B a b p.1 p.2 : ℂ)) *
        gtPh (α * e * B / (ℏ : ℝ)) (p.1 - a, p.2 - b) =
      cexp (-(I * ((α * e * B / (ℏ : ℝ) * (a * b) : ℝ) : ℂ))) *
        (gtPh (α * e * B / (ℏ : ℝ)) p * cexp (I * (magneticPhase 0 e B a b p.1 p.2 : ℂ))) := by
  simp only [gtPh, magneticPhase]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma gc_key (α e B a b : ℝ)
    (G U U0 : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => gtPh (α * e * B / (ℏ : ℝ)) p * f p)
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2)
    (hU0 : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U0 f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation 0 e B a b (fun x y => f (x, y)) p.1 p.2)
    (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    U (G g) = cexp (-(I * ((α * e * B / (ℏ : ℝ) * (a * b) : ℝ) : ℂ))) • G (U0 g) := by
  apply Lp.ext
  have hsh := (measurePreserving_sub_right volume ((a, b) : ℝ × ℝ)).quasiMeasurePreserving.ae_eq_comp
    (hG g)
  filter_upwards [hU (G g), hsh, Lp.coeFn_smul (cexp (-(I * ((α * e * B / (ℏ : ℝ) * (a * b) : ℝ) : ℂ))))
    (G (U0 g)), hG (U0 g), hU0 g] with p h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2
  have h2' : (G g : ℝ × ℝ → ℂ) (p.1 - a, p.2 - b) =
      gtPh (α * e * B / (ℏ : ℝ)) (p.1 - a, p.2 - b) * (g : ℝ × ℝ → ℂ) (p.1 - a, p.2 - b) := h2
  rw [h3, Pi.smul_apply, h4, h5, h1]
  simp only [magneticTranslation, smul_eq_mul]
  rw [h2']
  linear_combination ((g : ℝ × ℝ → ℂ) (p.1 - a, p.2 - b)) * gc_phase α e B a b p

/-- **Magnetic translations commute with the α-gauge Landau Hamiltonian.** For every gauge `α`,
all `m, e, B` and every `(a, b)`: let `G` act a.e. as the gauge phase `e^{−iκxy}`,
`κ = αeB/ħ`, and let `H` have domain `G(dom H̄)` and act as `G H̄ G⁻¹` (`H̄` the closure of the
Schwartz-core Landau-gauge Hamiltonian). Every unitary `U` acting a.e. as the α-gauge magnetic
translation `T^α_{(a,b)}` maps `dom H` onto itself and `H U f = U H f` there. -/
theorem magneticTranslation_L2_commute_gaugeHamiltonian (α m e B a b : ℝ)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2) :
    (∀ f, U f ∈ H.domain ↔ f ∈ H.domain) ∧
    ∀ f (hf : f ∈ H.domain) (hUf : U f ∈ H.domain), H ⟨U f, hUf⟩ = U (H ⟨f, hf⟩) := by
  obtain ⟨U0, hU0⟩ := magneticTranslation_L2_unitary 0 e B a b
  obtain ⟨-, -, hdomC, hcommC⟩ := magneticTranslation_L2_commute_closure m e B a b U0 hU0
  have key := gc_key α e B a b G U U0 hG hU hU0
  set c : ℂ := cexp (-(I * ((α * e * B / (ℏ : ℝ) * (a * b) : ℝ) : ℂ))) with hc
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hsymm : ∀ f, G.symm (U f) = c • U0 (G.symm f) := by
    intro f
    have h := key (G.symm f)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [h, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hdomU : ∀ f, U f ∈ H.domain ↔ f ∈ H.domain := by
    intro f
    rw [hDom, hDom, hsymm, Submodule.smul_mem_iff _ hc0, hdomC]
  refine ⟨hdomU, fun f hf hUf => ?_⟩
  have hf' := (hDom f).1 hf
  have hUf' := (hDom (U f)).1 hUf
  have h0 := (hdomC (G.symm f)).2 hf'
  rw [hAct _ hUf hUf', hAct f hf hf']
  have hsm : (⟨G.symm (U f), hUf'⟩ : (landauSchwartzHamiltonian m e B).closure.domain) =
      c • ⟨U0 (G.symm f), h0⟩ := Subtype.ext (hsymm f)
  rw [hsm, LinearPMap.map_smul, hcommC _ hf' h0, map_smul, key]

end Coelestis.AdvancedQuantum
