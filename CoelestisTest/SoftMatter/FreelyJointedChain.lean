import Coelestis.SoftMatter.FreelyJointedChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.HasLawExists

/-!
# Tests for PS-07 · Ideal chain statistics

1. **The hypotheses can hold together** (the statements are not vacuous):
   * `freelyJointed_of_indep`: a one-bond chain on the line (`E = ℝ`) whose bond is `+1` or `-1`
     with probability `½` each (a fair coin) satisfies all hypotheses with `b = 1`.
   * `latticeChain_average`: the six directions `±x̂, ±ŷ, ±ẑ` of the simple cubic lattice in
     `EuclideanSpace ℝ (Fin 3)` have unit length and sum to zero.
   * `freelyRotating_meanSq`: a deterministic two-bond chain in the plane (`μ` a point mass) with
     bond vectors `(1, 0)` and `(3/5, 4/5)`, so `b = 1`, `c = cos θ = 3/5`.
   * `freelyRotating_characteristicRatio`: a deterministic infinite chain of orthonormal bonds in
     `ℓ²(ℕ)` realizes `c = 0`, `b = 1` (the freely jointed limit).
2. **Known answers**:
   * the two-bond planar chain: the theorem's formula gives `⟨R²⟩ = 2 (1 + c) = 16/5`, which equals
     the direct value `‖(8/5, 4/5)‖² = 64/25 + 16/25`;
   * the cubic-lattice chain has `⟨R²⟩ = N` (unit bonds), and the six-direction mean is `0`;
   * `C_∞ = 1` for `c = 0` (freely jointed), and `C_∞ = 2` for the tetrahedral value `cos θ = 1/3`
     (polyethylene-like backbone with free rotation).
-/

namespace Coelestis.SoftMatter.Test

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

/-! ### Fair-coin one-bond chain on the line -/

/-- The fair coin: probability `½` on each of `true`, `false`. -/
private noncomputable def coin : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two, one_div]

/-- The bond `+1` (heads) or `-1` (tails). -/
private def coinBond : Fin 1 → Bool → ℝ := fun _ ω => if ω then 1 else -1

private lemma coin_map_not : coin.map not = coin := by
  rw [coin, Measure.map_smul, Measure.map_add _ _ measurable_from_top,
    Measure.map_dirac' measurable_from_top, Measure.map_dirac' measurable_from_top]
  all_goals first
    | exact measurable_from_top.aemeasurable
    | simp [add_comm]

/-- Test 1a: the hypotheses of `freelyJointed_of_indep` hold for the fair-coin bond. -/
private theorem coin_hypotheses :
    (∀ i, AEStronglyMeasurable (coinBond i) coin) ∧
    (∀ i, ∀ᵐ ω ∂coin, ‖coinBond i ω‖ = 1) ∧
    (∀ i, coin.map (coinBond i) = coin.map (fun ω => -coinBond i ω)) ∧
    (Pairwise fun i j => IndepFun (coinBond i) (coinBond j) coin) := by
  refine ⟨fun i => (measurable_from_top).aestronglyMeasurable, fun i => ?_, fun i => ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω => by cases ω <;> simp [coinBond]
  · have : (fun ω => -coinBond i ω) = coinBond i ∘ not := by
      funext ω; cases ω <;> simp [coinBond]
    rw [this, ← Measure.map_map measurable_from_top measurable_from_top, coin_map_not]
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

example : ∫ ω, ‖∑ i, coinBond i ω‖ ^ 2 ∂coin = (1 : ℕ) * 1 ^ 2 :=
  (freelyJointed_of_indep coinBond 1 coin_hypotheses.1 coin_hypotheses.2.1
    coin_hypotheses.2.2.1 coin_hypotheses.2.2.2).2

/-! ### Simple cubic lattice -/

/-- The six bond directions of the simple cubic lattice. -/
private noncomputable def cubic : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
    -EuclideanSpace.single 0 1, -EuclideanSpace.single 1 1, -EuclideanSpace.single 2 1]

private lemma cubic_sum : ∑ d, cubic d = 0 := by
  simp [Fin.sum_univ_six, cubic]
  abel

private lemma cubic_norm (d : Fin 6) : ‖cubic d‖ = 1 := by
  fin_cases d <;> simp [cubic]

/-- Test 2a: on the cubic lattice with unit bonds, `⟨R⟩ = 0` and `⟨R²⟩ = N`. -/
example (N : ℕ) :
    ((6 : ℝ) ^ N)⁻¹ • ∑ σ : Fin N → Fin 6, ∑ i, cubic (σ i) = 0 ∧
      (∑ σ : Fin N → Fin 6, ‖∑ i, cubic (σ i)‖ ^ 2) / (6 : ℝ) ^ N = N := by
  have h := latticeChain_average cubic 1 cubic_sum cubic_norm N
  simpa using h

/-! ### Two-bond freely rotating chain in the plane -/

/-- Bonds `(1, 0)` and `(3/5, 4/5)`: unit length, `cos θ = 3/5`. -/
private noncomputable def planar : Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ => EuclideanSpace.single 0 1,
    fun _ => (3 / 5 : ℝ) • EuclideanSpace.single 0 1 + (4 / 5 : ℝ) • EuclideanSpace.single 1 1]

private lemma planar_norm :
    ‖(3 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (4 / 5 : ℝ) • EuclideanSpace.single 1 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two, PiLp.single_apply]
  norm_num

private lemma planar_corr (i j : Fin 2) :
    ∫ ω, ⟪planar i ω, planar j ω⟫ ∂(Measure.dirac ()) =
      1 ^ 2 * (3 / 5 : ℝ) ^ Int.natAbs ((i : ℤ) - j) := by
  rw [integral_dirac]
  fin_cases i <;> fin_cases j <;>
    simp [planar, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, planar_norm]

private lemma planar_int (i j : Fin 2) :
    Integrable (fun ω => ⟪planar i ω, planar j ω⟫) (Measure.dirac ()) :=
  Integrable.of_finite

/-- Test 1c and 2b: the formula gives `16/5`, the direct computation gives `16/5`. -/
example : ∫ ω, ‖∑ i, planar i ω‖ ^ 2 ∂(Measure.dirac ()) = 16 / 5 := by
  rw [freelyRotating_meanSq planar 1 (3 / 5) (by norm_num) planar_int planar_corr]
  norm_num

example : ‖∑ i, planar i ()‖ ^ 2 = 16 / 5 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, planar, PiLp.single_apply]
  norm_num

/-! ### Infinite orthonormal chain (`c = 0`) -/

/-- Bond `i` is the `i`-th unit vector of `ℓ²(ℕ)`. -/
private noncomputable def orthoBond : ℕ → Unit → lp (fun _ : ℕ => ℝ) 2 :=
  fun i _ => lp.single 2 i (1 : ℝ)

private lemma orthoBond_corr (i j : ℕ) :
    ∫ ω, ⟪orthoBond i ω, orthoBond j ω⟫ ∂(Measure.dirac ()) =
      1 ^ 2 * (0 : ℝ) ^ Int.natAbs ((i : ℤ) - j) := by
  rw [integral_dirac]
  simp only [orthoBond, lp.inner_single_left, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have : Int.natAbs ((i : ℤ) - j) ≠ 0 := by omega
    simp [Ne.symm hij, zero_pow this]

/-- Test 1d: the characteristic-ratio theorem applies to the orthonormal chain, `C_∞ = 1`. -/
example : Tendsto (fun N : ℕ =>
    (∫ ω, ‖∑ i ∈ Finset.range N, orthoBond i ω‖ ^ 2 ∂(Measure.dirac ())) / (N * 1 ^ 2))
    atTop (𝓝 1) := by
  have h := freelyRotating_characteristicRatio orthoBond 1 0 one_ne_zero (by norm_num)
    (fun i j => Integrable.of_finite) orthoBond_corr
  simpa using h

/-- Test 2c: the tetrahedral bond angle (`cos θ = 1/3`) gives `C_∞ = 2`. -/
example : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num

end Coelestis.SoftMatter.Test

/-! ### PS-07.8–PS-07.9 · Isotropic bonds and the Gaussian limit -/

namespace Coelestis.SoftMatter.GaussianTest

open MeasureTheory ProbabilityTheory Filter Topology
open Coelestis.SoftMatter

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Radial projection to the sphere of radius `b` (`0 ↦ 0`). -/
private noncomputable def toSphereB (b : ℝ) (x : E3) : E3 := (b / ‖x‖) • x

private lemma toSphereB_comm (b : ℝ) (U : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    U (toSphereB b x) = toSphereB b (U x) := by
  simp [toSphereB]

private lemma measurable_toSphereB (b : ℝ) : Measurable (toSphereB b) := by
  unfold toSphereB; fun_prop

/-- The standard Gaussian on `ℝ³` has no atom at the origin. -/
private lemma stdGaussian_zero : stdGaussian E3 {0} = 0 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' {0} = Set.univ.pi fun _ => {0} := by
    ext x; simp [funext_iff]
  rw [hpre, Measure.pi_pi]
  have h0 : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  simp [h0]

/-- The uniform distribution on the sphere of radius `b`, as the radial projection of the
standard Gaussian. -/
private noncomputable def sphereLaw (b : ℝ) : Measure E3 := (stdGaussian E3).map (toSphereB b)

private instance (b : ℝ) : IsProbabilityMeasure (sphereLaw b) := by
  rw [sphereLaw]; infer_instance

private lemma sphereLaw_iso (b : ℝ) (U : E3 ≃ₗᵢ[ℝ] E3) :
    (sphereLaw b).map U = sphereLaw b := by
  rw [sphereLaw, Measure.map_map U.continuous.measurable (measurable_toSphereB b)]
  have : (U ∘ toSphereB b) = toSphereB b ∘ U := funext (toSphereB_comm b U)
  rw [this, ← Measure.map_map (measurable_toSphereB b) U.continuous.measurable,
    stdGaussian_map U]

private lemma sphereLaw_norm {b : ℝ} (hb : 0 ≤ b) : ∀ᵐ x ∂(sphereLaw b), ‖x‖ = b := by
  rw [sphereLaw, ae_map_iff (measurable_toSphereB b).aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have hne : ∀ᵐ x ∂(stdGaussian E3), x ≠ 0 := by
    rw [ae_iff]; simpa using stdGaussian_zero
  filter_upwards [hne] with x hx
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp [toSphereB, norm_smul, abs_of_nonneg hb, hx']

/-- Test 1e (non-vacuity of PS-07.8 and PS-07.9): an i.i.d. sequence of bonds uniformly
distributed on the sphere of radius `b ≥ 0` satisfies every hypothesis of
`freelyJointed_gaussian_limit`, and a Gaussian `Y` with covariance `(b²/3) I` exists. -/
private theorem uniformBonds_hypotheses {b : ℝ} (hb : 0 ≤ b) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ r : ℕ → Ω → E3,
      IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, ‖r 0 ω‖ = b) ∧
      (∀ U : E3 ≃ₗᵢ[ℝ] E3, μ.map (fun ω => U (r 0 ω)) = μ.map (r 0)) ∧
      iIndepFun r μ ∧ (∀ i, IdentDistrib (r i) (r 0) μ μ) := by
  obtain ⟨Ω, mΩ, μ, r, hmeas, hlaw, hind, hprob⟩ := exists_iid ℕ (sphereLaw b)
  refine ⟨Ω, mΩ, μ, r, hprob, ?_, fun U => ?_, hind, fun i => ?_⟩
  · have h := sphereLaw_norm hb
    rw [← (hlaw 0).map_eq] at h
    exact ae_of_ae_map (hmeas 0).aemeasurable h
  · change μ.map (U ∘ r 0) = _
    rw [← Measure.map_map U.continuous.measurable (hmeas 0), (hlaw 0).map_eq, sphereLaw_iso]
  · exact ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩

/-- Test 1e (continued): the CLT conclusion for unit bonds uniform on the sphere, with the limit
law realized by the identity on `(ℝ³, N(0, I/3))`. -/
example : ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ _ : IsProbabilityMeasure μ,
    ∃ r : ℕ → Ω → E3,
      TendstoInDistribution (fun (N : ℕ) ω => (√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, r i ω) atTop
        id (fun _ => μ)
        (multivariateGaussian 0 (((1 : ℝ) ^ 2 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  obtain ⟨Ω, mΩ, μ, r, hprob, hlen, hiso, hind, hident⟩ := uniformBonds_hypotheses zero_le_one
  exact ⟨Ω, mΩ, μ, hprob, r, freelyJointed_gaussian_limit r 1 hlen hiso hind hident id HasLaw.id⟩

/-- Test 2d (known answer for PS-07.8): for unit bonds uniform on the sphere in `ℝ³`, each
Cartesian component has variance `1/3` and distinct components are uncorrelated. -/
example : (sphereLaw 1)[id] = 0 ∧
    ∀ i j : Fin 3, cov[(fun x : E3 => x i), (fun x : E3 => x j); sphereLaw 1] =
      if i = j then 1 / 3 else 0 := by
  obtain ⟨hmean, hcov⟩ := isotropicBond_moments (μ := sphereLaw 1) (fun x => x) 1
    aemeasurable_id (sphereLaw_norm zero_le_one)
    (fun U => by simpa using sphereLaw_iso 1 U)
  refine ⟨hmean, fun i j => ?_⟩
  rw [hcov i j]
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

end Coelestis.SoftMatter.GaussianTest

/-! ### PS-07.10–PS-07.11 · The freely rotating chain model -/

namespace Coelestis.SoftMatter.FreelyRotatingModelTest

open MeasureTheory ProbabilityTheory Filter Topology Coelestis.SoftMatter
open scoped RealInnerProductSpace

local notation "ℓ²" => lp (fun _ : ℕ => ℝ) 2

/-- Unit vectors of `ℓ²(ℕ)`. -/
private noncomputable def e (k : ℕ) : ℓ² := lp.single 2 k 1

private lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

private lemma inner_e {a c : ℕ} (h : a ≠ c) : ⟪e a, e c⟫ = 0 := by
  rw [e, e, lp.inner_single_left]; simp [Ne.symm h]

/-- A concrete freely rotating chain in `ℓ²(ℕ)`: bond `i` uses the fresh directions
`e (2i+1)`, `e (2i+2)` as its torsion frame. -/
private noncomputable def chain {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) : ℕ → Ω → ℓ²
  | 0 => fun _ => b • e 0
  | i + 1 => fun ω => Real.cos θ • chain φ b θ i ω + (b * Real.sin θ) •
      (Real.cos (φ (i + 1) ω) • e (2 * i + 1) + Real.sin (φ (i + 1) ω) • e (2 * i + 2))

private lemma chain_apply_of_lt {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) (ω : Ω) :
    ∀ i m, 2 * i < m → (chain φ b θ i ω : ℕ → ℝ) m = 0
  | 0, m, h => by
    simp [chain, e, show m ≠ 0 by omega]
  | i + 1, m, h => by
    have ih := chain_apply_of_lt φ b θ ω i m (by omega)
    simp only [chain, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      e, lp.coeFn_single, Pi.single_apply, ih, show m ≠ 2 * i + 1 by omega,
      show m ≠ 2 * i + 2 by omega, ite_false]
    ring

private lemma inner_chain_e {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) (ω : Ω) {i m : ℕ}
    (h : 2 * i < m) : ⟪chain φ b θ i ω, e m⟫ = 0 := by
  rw [e, lp.inner_single_right]; simp [chain_apply_of_lt φ b θ ω i m h]

private lemma chain_succ {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) (i : ℕ) :
    chain φ b θ (i + 1) = fun ω => Real.cos θ • chain φ b θ i ω + (b * Real.sin θ) •
      (Real.cos (φ (i + 1) ω) • e (2 * i + 1) + Real.sin (φ (i + 1) ω) • e (2 * i + 2)) := rfl

/-- The natural filtration of the torsion angles. -/
private noncomputable def natF {Ω : Type*} (φ : ℕ → Ω → ℝ) (i : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iic i, MeasurableSpace.comap (φ j) inferInstance

private lemma chain_isModel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (φ i))
    (hlaw : ∀ i, pdf.IsUniform (φ i) (Set.Ico 0 (2 * Real.pi)) μ) (hind : iIndepFun φ μ)
    {b : ℝ} (hb : 0 ≤ b) (θ : ℝ) :
    IsFreelyRotatingChain μ (natF φ) (chain φ b θ) (fun i _ => e (2 * i + 1))
      (fun i _ => e (2 * i + 2)) φ b θ := by
  have hφF : ∀ i, Measurable[natF φ i] (φ i) := fun i =>
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic i) =>
      MeasurableSpace.comap (φ j) inferInstance) i (Set.mem_Iic.2 le_rfl))
  have hmono : Monotone (natF φ) := fun i j hij =>
    biSup_mono fun k hk => Set.mem_Iic.2 (le_trans (Set.mem_Iic.1 hk) hij)
  have hsm : ∀ i, StronglyMeasurable[natF φ i] (chain φ b θ i) := by
    intro i
    induction i with
    | zero => exact stronglyMeasurable_const
    | succ i ih =>
      have hc : Measurable[natF φ (i + 1)] (fun ω => Real.cos (φ (i + 1) ω)) :=
        Real.measurable_cos.comp (hφF (i + 1))
      have hs : Measurable[natF φ (i + 1)] (fun ω => Real.sin (φ (i + 1) ω)) :=
        Real.measurable_sin.comp (hφF (i + 1))
      rw [chain_succ]
      have hle : natF φ i ≤ natF φ (i + 1) := hmono (Nat.le_succ i)
      have h0 : StronglyMeasurable[natF φ (i + 1)] (chain φ b θ i) :=
        StronglyMeasurable.mono ih hle
      have h1 : StronglyMeasurable[natF φ (i + 1)] (fun ω => Real.cos θ • chain φ b θ i ω) :=
        (continuous_const_smul _).comp_stronglyMeasurable h0
      have h2 : StronglyMeasurable[natF φ (i + 1)]
          (fun ω => Real.cos (φ (i + 1) ω) • e (2 * i + 1)) :=
        hc.stronglyMeasurable.smul_const _
      have h3 : StronglyMeasurable[natF φ (i + 1)]
          (fun ω => Real.sin (φ (i + 1) ω) • e (2 * i + 2)) :=
        hs.stronglyMeasurable.smul_const _
      have h4 : StronglyMeasurable[natF φ (i + 1)] (fun ω => (b * Real.sin θ) •
          (Real.cos (φ (i + 1) ω) • e (2 * i + 1) + Real.sin (φ (i + 1) ω) • e (2 * i + 2))) :=
        (continuous_const_smul _).comp_stronglyMeasurable (h2.add h3)
      exact h1.add h4
  refine ⟨fun i => iSup₂_le fun j _ => (hmeas j).comap_le, hmono,
    fun i => ⟨hsm i, stronglyMeasurable_const, stronglyMeasurable_const⟩,
    fun ω => by rw [chain, norm_smul, norm_e, Real.norm_eq_abs, abs_of_nonneg hb, mul_one],
    fun i ω => ⟨norm_e _, norm_e _, inner_e (by omega), inner_chain_e φ b θ ω (by omega),
      inner_chain_e φ b θ ω (by omega)⟩, fun i ω => rfl, fun i => ⟨hlaw (i + 1), ?_⟩⟩
  have h := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap (φ j) inferInstance)
    (fun j => (hmeas j).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (S := {i + 1}) (T := Set.Iic i)
    (Set.disjoint_singleton_left.2 (by simp))
  simp only [iSup_singleton] at h
  exact h

private instance uniformAngle_prob :
    IsProbabilityMeasure ((volume : Measure ℝ)[|Set.Ico 0 (2 * Real.pi)]) :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.pi_pos]) measure_Ico_lt_top.ne

/-- Test 1f (non-vacuity of PS-07.10 and PS-07.11): for every `b ≥ 0` and bond angle `θ`, a
freely rotating chain model exists (i.i.d. uniform torsion angles, chain in `ℓ²(ℕ)`). -/
private theorem freelyRotatingModel_exists {b : ℝ} (hb : 0 ≤ b) (θ : ℝ) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ _ : IsProbabilityMeasure μ,
      ∃ F : ℕ → MeasurableSpace Ω, ∃ r u v : ℕ → Ω → ℓ², ∃ φ : ℕ → Ω → ℝ,
        IsFreelyRotatingChain μ F r u v φ b θ := by
  obtain ⟨Ω, mΩ, μ, φ, hmeas, hlaw, hind, hprob⟩ :=
    exists_iid ℕ ((volume : Measure ℝ)[|Set.Ico 0 (2 * Real.pi)])
  exact ⟨Ω, mΩ, μ, hprob, natF φ, chain φ b θ, _, _, φ,
    chain_isModel hmeas (fun i => hlaw i) hind hb θ⟩

/-- Test 2e (known answer for PS-07.10/PS-07.11): in the model with `b = 1` and right bond
angle `θ = π/2` (`cos θ = 0`), neighbouring bonds are uncorrelated and a two-bond chain has
`⟨R²⟩ = 2`; at `θ = π/3` (`cos θ = 1/2`) a two-bond chain has `⟨R²⟩ = 2(1 + 1/2) = 3`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace Ω} {r u v : ℕ → Ω → ℓ²} {φ : ℕ → Ω → ℝ}
    (h : IsFreelyRotatingChain μ F r u v φ 1 (Real.pi / 3)) :
    ∫ ω, ⟪r 0 ω, r 1 ω⟫ ∂μ = 1 / 2 ∧
      ∫ ω, ‖∑ i ∈ Finset.range 2, r i ω‖ ^ 2 ∂μ = 3 := by
  have hc : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  refine ⟨?_, ?_⟩
  · rw [(freelyRotating_correlation h 0 1).2, hc]; norm_num
  · rw [freelyRotating_meanSq_of_model h (by rw [hc]; norm_num) 2, hc]; norm_num

example {b : ℝ} (hb : 0 ≤ b) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ _ : IsProbabilityMeasure μ,
      ∃ F : ℕ → MeasurableSpace Ω, ∃ r u v : ℕ → Ω → ℓ², ∃ φ : ℕ → Ω → ℝ,
        IsFreelyRotatingChain μ F r u v φ b (Real.pi / 2) ∧
        ∫ ω, ⟪r 3 ω, r 5 ω⟫ ∂μ = 0 := by
  obtain ⟨Ω, mΩ, μ, hμ, F, r, u, v, φ, h⟩ := freelyRotatingModel_exists hb (Real.pi / 2)
  refine ⟨Ω, mΩ, μ, hμ, F, r, u, v, φ, h, ?_⟩
  rw [(freelyRotating_correlation h 3 5).2, Real.cos_pi_div_two]; norm_num

end Coelestis.SoftMatter.FreelyRotatingModelTest
