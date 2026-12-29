import Coelestis.ParticlePhysics.AxialAnomalyFiniteModeWard
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# PP-73 · Distributional Euclidean axial Ward identity under ordered weak limits

On four-dimensional Euclidean coordinate space, smooth spinor modes solve the covariant
Dirac equation in a real Abelian potential. Test the PP-72 finite-mode identity against
compactly supported smooth functions. Coordinate integration by parts identifies the
divergence of the regular current distribution.

Next exhaust the modes at fixed positive heat time, then take the heat time to zero
from above. Separate weak convergence assumptions on the current components, the
pseudoscalar density and the chiral heat density suffice to pass the identity to the
limit. Mode completeness, the existence of these limits and the evaluation of the
limiting chiral density for variable backgrounds remain analytic obligations.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped BigOperators Distributions Matrix Topology

namespace Coelestis.ParticlePhysics
noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)
local notation "AllPoints" => (⊤ : TopologicalSpace.Opens Point₄)
local notation "AxialDistribution" => 𝓓'(AllPoints, ℂ)
local notation "AxialTest" => 𝓓(AllPoints, ℝ)

variable {n s : Type*} [Fintype s]

/-- The regular distribution of a field on Euclidean coordinate space, with Lebesgue measure. -/
def abjRegularDistribution (f : Point₄ → ℂ) : AxialDistribution :=
  Distribution.ofFun AllPoints f volume ⊤

/-- Distributional divergence in the four coordinate directions. -/
def abjDistributionDivergence (J : Fin 4 → AxialDistribution) : AxialDistribution :=
  ∑ μ, Distribution.lineDerivCLM (Pi.single μ 1) (J μ)

/-- The finite resolvent-weighted axial current as a regular distribution. -/
def abjWardCurrent (modes : Finset n) (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ) (w : n → ℂ) (m : ℝ)
    (μ : Fin 4) : AxialDistribution :=
  abjRegularDistribution fun x =>
    ∑ k ∈ modes, (w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))) *
      abjModeCurrent γ Γ (ψ k) μ x

/-- The finite resolvent-weighted pseudoscalar as a regular distribution. -/
def abjWardPseudoscalar (modes : Finset n) (Γ : Matrix s s ℂ)
    (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ) (w : n → ℂ) (m : ℝ) : AxialDistribution :=
  abjRegularDistribution fun x =>
    ∑ k ∈ modes, (w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))) *
      abjModeChirality Γ (ψ k) x

/-- The finite weighted chiral density as a regular distribution. -/
def abjWardChiralDensity (modes : Finset n) (Γ : Matrix s s ℂ)
    (ψ : n → Point₄ → s → ℂ) (w : n → ℂ) : AxialDistribution :=
  abjRegularDistribution fun x => ∑ k ∈ modes, w k * abjModeChirality Γ (ψ k) x

/-- Euclidean Dirac heat weight at time `t` for an eigenvalue `i λ`. -/
def abjWardHeatWeight (frequency : n → ℝ) (t : ℝ) (k : n) : ℂ :=
  (Real.exp (-t * frequency k ^ 2) : ℂ)

private theorem abj_regular_apply {f : Point₄ → ℂ} (hf : Continuous f) (φ : AxialTest) :
    abjRegularDistribution f φ = ∫ x, φ x • f x :=
  Distribution.ofFun_apply (hf.locallyIntegrable.locallyIntegrableOn Set.univ)

private theorem abj_distribution_divergence_apply (J : Fin 4 → AxialDistribution)
    (φ : AxialTest) :
    abjDistributionDivergence J φ =
      ∑ μ, -J μ (TestFunction.lineDerivCLM ℝ (Pi.single μ 1) φ) := by
  simp only [abjDistributionDivergence, _root_.sum_apply,
    Distribution.lineDerivCLM_apply]

private theorem abj_partial_continuous {f : Point₄ → ℂ} (hf : ContDiff ℝ 1 f) (μ : Fin 4) :
    Continuous (abjModePartial μ f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem abj_regular_derivative {f : Point₄ → ℂ} (hf : ContDiff ℝ 1 f)
    (μ : Fin 4) (φ : AxialTest) :
    -abjRegularDistribution f (TestFunction.lineDerivCLM ℝ (Pi.single μ 1) φ) =
      ∫ x, φ x • abjModePartial μ f x := by
  let v : Point₄ := Pi.single μ 1
  let dφ : AxialTest := TestFunction.lineDerivCLM ℝ v φ
  have hφdiff := φ.contDiff.differentiable (by simp)
  have hφ' (x : Point₄) : dφ x = fderiv ℝ (⇑φ) x v := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (hφdiff x).lineDeriv_eq_fderiv]
  have hiLeft : Integrable (fun x => fderiv ℝ (⇑φ) x v • f x) volume := by
    simp_rw [← hφ']
    exact (dφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport
      dφ.hasCompactSupport.smul_right
  have hiRight : Integrable (fun x => φ x • fderiv ℝ f x v) volume :=
    (φ.continuous.smul (abj_partial_continuous hf μ)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hiProduct : Integrable (fun x => φ x • f x) volume :=
    (φ.continuous.smul hf.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hParts := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    hiLeft hiRight hiProduct (fun x _ => hφdiff x)
    (fun x _ => hf.differentiable one_ne_zero x)
  rw [abj_regular_apply hf.continuous]
  simp_rw [← hφ'] at hParts
  exact hParts.symm

private theorem abj_bilinear_smooth (M : Matrix s s ℂ) (ψ : Point₄ → s → ℂ)
    (hSmooth : ∀ j, ContDiff ℝ 1 (fun x => ψ x j)) :
    ContDiff ℝ 1 (fun x => star (ψ x) ⬝ᵥ (M *ᵥ ψ x)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  exact ContDiff.sum fun i _ =>
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hSmooth i)).mul
      (ContDiff.sum fun j _ => contDiff_const.mul (hSmooth j))

/-- The exact finite-mode Ward identity is an equality of distributions. -/
theorem abj_finite_mode_distributional_ward (modes : Finset n)
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ)
    (w : n → ℂ) (m : ℝ) (hm : 0 < m)
    (hSmooth : ∀ k ∈ modes, ∀ j, ContDiff ℝ 1 (fun x => ψ k x j))
    (hMode : ∀ k ∈ modes, ∀ x,
      abjModeDirac γ e A (ψ k) x = (Complex.I * (frequency k : ℂ)) • ψ k x) :
    abjDistributionDivergence (abjWardCurrent modes γ Γ ψ frequency w m) -
      (2 * m) • abjWardPseudoscalar modes Γ ψ frequency w m =
      (-2 : ℝ) • abjWardChiralDensity modes Γ ψ w := by
  classical
  let c (k : n) := w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))
  let j (μ : Fin 4) (x : Point₄) := ∑ k ∈ modes, c k * abjModeCurrent γ Γ (ψ k) μ x
  let p (x : Point₄) := ∑ k ∈ modes, c k * abjModeChirality Γ (ψ k) x
  let q (x : Point₄) := ∑ k ∈ modes, w k * abjModeChirality Γ (ψ k) x
  have hj (μ : Fin 4) : ContDiff ℝ 1 (j μ) :=
    ContDiff.sum fun k hk => contDiff_const.mul
      (abj_bilinear_smooth (γ μ * Γ) (ψ k) (hSmooth k hk))
  have hp : Continuous p := continuous_finsetSum _ fun k hk => continuous_const.mul
    (abj_bilinear_smooth Γ (ψ k) (hSmooth k hk)).continuous
  have hq : Continuous q := continuous_finsetSum _ fun k hk => continuous_const.mul
    (abj_bilinear_smooth Γ (ψ k) (hSmooth k hk)).continuous
  have hWard (x : Point₄) :
      (∑ μ, abjModePartial μ (j μ) x) - (2 * m) • p x = (-2 : ℝ) • q x := by
    have h := abj_finite_mode_ward modes γ Γ hHerm hAnti e A ψ frequency w m hm x
      (fun k hk a => (hSmooth k hk a).differentiable one_ne_zero x) (fun k hk => hMode k hk x)
    simpa [j, p, q, c, Complex.real_smul, mul_assoc] using h
  apply UniformConvergenceCLM.ext
  intro φ
  change (abjDistributionDivergence (fun μ => abjRegularDistribution (j μ)) -
    (2 * m) • abjRegularDistribution p) φ = ((-2 : ℝ) • abjRegularDistribution q) φ
  simp only [_root_.sub_apply, _root_.smul_apply,
    abj_distribution_divergence_apply, abj_regular_derivative (hj _),
    abj_regular_apply hp, abj_regular_apply hq]
  have hiJ (μ : Fin 4) : Integrable (fun x => φ x • abjModePartial μ (j μ) x) volume :=
    (φ.continuous.smul (abj_partial_continuous (hj μ) μ)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have hiP : Integrable (fun x => φ x • p x) volume :=
    (φ.continuous.smul hp).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  have hiDiv : Integrable (fun x => ∑ μ, φ x • abjModePartial μ (j μ) x) volume :=
    integrable_finsetSum Finset.univ (fun μ _ => hiJ μ)
  have hiMass : Integrable (fun x => (2 * m) • φ x • p x) volume := hiP.smul (2 * m)
  rw [← integral_finsetSum _ (fun μ _ => hiJ μ), ← integral_smul, ← integral_smul,
    ← integral_sub hiDiv hiMass]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [← Finset.smul_sum, smul_comm (2 * m) (φ x), smul_comm (-2 : ℝ) (φ x),
      ← smul_sub, hWard]

private theorem abj_weak_ward_limit {ι : Type*} {l : Filter ι} [l.NeBot] (m : ℝ)
    (current : ι → Fin 4 → AxialDistribution) (pseudo chiral : ι → AxialDistribution)
    (currentLimit : Fin 4 → AxialDistribution) (pseudoLimit chiralLimit : AxialDistribution)
    (hCurrent : ∀ μ (φ : AxialTest), Tendsto (fun a => current a μ φ) l (𝓝 (currentLimit μ φ)))
    (hPseudo : ∀ φ : AxialTest, Tendsto (fun a => pseudo a φ) l (𝓝 (pseudoLimit φ)))
    (hChiral : ∀ φ : AxialTest, Tendsto (fun a => chiral a φ) l (𝓝 (chiralLimit φ)))
    (hWard : ∀ᶠ a in l, abjDistributionDivergence (current a) - (2 * m) • pseudo a =
      (-2 : ℝ) • chiral a) :
    abjDistributionDivergence currentLimit - (2 * m) • pseudoLimit =
      (-2 : ℝ) • chiralLimit := by
  apply UniformConvergenceCLM.ext
  intro φ
  have hDiv : Tendsto (fun a => abjDistributionDivergence (current a) φ) l
      (𝓝 (abjDistributionDivergence currentLimit φ)) := by
    simp only [abj_distribution_divergence_apply]
    exact tendsto_finsetSum Finset.univ fun μ _ => (hCurrent μ _).neg
  simp only [_root_.sub_apply, _root_.smul_apply]
  apply tendsto_nhds_unique_of_eventuallyEq
    (hDiv.sub (tendsto_const_nhds.smul (hPseudo φ)))
    (tendsto_const_nhds.smul (hChiral φ))
  filter_upwards [hWard] with a ha
  exact congrArg (fun f : AxialDistribution => f φ) ha

/-- Exhausting the modes before removing heat regularization preserves the weak identity. -/
theorem abj_ordered_weak_heat_limit {n : Type*}
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ)
    (m : ℝ) (hm : 0 < m) (hSmooth : ∀ k j, ContDiff ℝ 1 (fun x => ψ k x j))
    (hMode : ∀ k x, abjModeDirac γ e A (ψ k) x = (Complex.I * (frequency k : ℂ)) • ψ k x)
    (Jt : ℝ → Fin 4 → AxialDistribution) (Pt St : ℝ → AxialDistribution)
    (J : Fin 4 → AxialDistribution) (P S : AxialDistribution)
    (hJt : ∀ t > 0, ∀ μ (φ : AxialTest),
      Tendsto (fun modes : Finset n =>
        abjWardCurrent modes γ Γ ψ frequency (abjWardHeatWeight frequency t) m μ φ)
        atTop (𝓝 (Jt t μ φ)))
    (hPt : ∀ t > 0, ∀ φ : AxialTest,
      Tendsto (fun modes : Finset n =>
        abjWardPseudoscalar modes Γ ψ frequency (abjWardHeatWeight frequency t) m φ)
        atTop (𝓝 (Pt t φ)))
    (hSt : ∀ t > 0, ∀ φ : AxialTest,
      Tendsto (fun modes : Finset n =>
        abjWardChiralDensity modes Γ ψ (abjWardHeatWeight frequency t) φ)
        atTop (𝓝 (St t φ)))
    (hJ : ∀ μ (φ : AxialTest),
      Tendsto (fun t => Jt t μ φ) (𝓝[>] 0) (𝓝 (J μ φ)))
    (hP : ∀ φ : AxialTest, Tendsto (fun t => Pt t φ) (𝓝[>] 0) (𝓝 (P φ)))
    (hS : ∀ φ : AxialTest, Tendsto (fun t => St t φ) (𝓝[>] 0) (𝓝 (S φ))) :
    abjDistributionDivergence J - (2 * m) • P = (-2 : ℝ) • S := by
  classical
  refine abj_weak_ward_limit m Jt Pt St J P S hJ hP hS ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  exact abj_weak_ward_limit m
    (fun modes => abjWardCurrent modes γ Γ ψ frequency (abjWardHeatWeight frequency t) m)
    (fun modes => abjWardPseudoscalar modes Γ ψ frequency (abjWardHeatWeight frequency t) m)
    (fun modes => abjWardChiralDensity modes Γ ψ (abjWardHeatWeight frequency t))
    (Jt t) (Pt t) (St t) (hJt t ht) (hPt t ht) (hSt t ht)
    (Eventually.of_forall fun modes =>
      abj_finite_mode_distributional_ward modes γ Γ hHerm hAnti e A ψ frequency
        (abjWardHeatWeight frequency t) m hm (fun k _ => hSmooth k) (fun k _ => hMode k))

end
end Coelestis.ParticlePhysics
