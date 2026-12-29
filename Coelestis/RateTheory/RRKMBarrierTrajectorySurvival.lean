import Coelestis.RateTheory.RRKMFluxDerivation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# RT-07 · Initial flux and survival at a classical inverted parabolic barrier

A Hamiltonian trajectory evolves without friction or thermalization after its initial
canonical Gibbs sample. The reactant initial sample is confined to the coordinate
slab `[-L,0)`; motion follows the full real-line inverted parabola. The turning
criterion for the actual trajectory gives one-way first crossings and an exact
Gibbs-weighted crossing fraction. The right derivative of that fraction at zero
equals the normalized canonical surface flux, with its Boltzmann barrier factor.
The initial population with nonpositive momentum is a positive permanent survivor
cohort, so the survival over all positive times cannot be a single exponential.

This is an explicit one-coordinate dynamical model. Its initial slab restricts the
sampling, and no reflection at the slab's left boundary is imposed. The result
separates instantaneous flux from lifetime kinetics in this model. General RRKM
ergodicity and microcanonical redistribution are outside this setting.

Catalogue id: RT-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology

namespace Coelestis.RateTheory

/-- Inverted parabolic potential, measured from its value at the initial slab's left endpoint. -/
def rrkmBarrierPotential (m ω L q : ℝ) : ℝ := m * ω ^ 2 * (L ^ 2 - q ^ 2) / 2

/-- Hamiltonian of the inverted parabolic barrier at position and momentum. -/
def rrkmBarrierEnergy (m ω L q p : ℝ) : ℝ := rrkmBarrierPotential m ω L q + p ^ 2 / (2 * m)

/-- Full inertial trajectory on the real line, in position and momentum coordinates. -/
def rrkmBarrierTrajectory (m ω q p t : ℝ) : ℝ × ℝ :=
  (q * Real.cosh (ω * t) + p / (m * ω) * Real.sinh (ω * t),
    p * Real.cosh (ω * t) + m * ω * q * Real.sinh (ω * t))

/-- Initial reactant slab, with all real momenta. -/
def rrkmBarrierReactant (L : ℝ) : Set (ℝ × ℝ) := Ico (-L) 0 ×ˢ univ

/-- Initial conditions whose actual trajectory reaches the surface by time t. -/
def rrkmBarrierCrossed (m ω t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ s ∈ Icc 0 t, 0 ≤ (rrkmBarrierTrajectory m ω z.1 z.2 s).1}

/-- Canonical normalization over the actual initial reactant slab. -/
def rrkmBarrierPartition (m ω L β : ℝ) : ℝ :=
  ∫ z in rrkmBarrierReactant L, Real.exp (-β * rrkmBarrierEnergy m ω L z.1 z.2)

/-- Normalized initial Gibbs weight of a phase-space event. -/
def rrkmBarrierGibbsMass (m ω L β : ℝ) (A : Set (ℝ × ℝ)) : ℝ :=
  (∫ z in rrkmBarrierReactant L ∩ A, Real.exp (-β * rrkmBarrierEnergy m ω L z.1 z.2)) /
    rrkmBarrierPartition m ω L β

/-- Actual first-crossing fraction from the canonical initial population. -/
def rrkmBarrierReactedFraction (m ω L β t : ℝ) : ℝ :=
  rrkmBarrierGibbsMass m ω L β (rrkmBarrierCrossed m ω t)

/-- Gibbs-normalized one-way velocity flux through the dividing surface q=0. -/
def rrkmBarrierCanonicalFlux (m ω L β : ℝ) : ℝ :=
  (∫ p in Ioi (0 : ℝ), p / m * Real.exp (-β * rrkmBarrierEnergy m ω L 0 p)) /
    rrkmBarrierPartition m ω L β

private theorem rrkm_barrier_tanh_derivative (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hEq : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh := by
    funext t
    exact (Real.tanh_eq_sinh_div_cosh (x := t)).symm
  simpa only [hEq, ← pow_two, Real.cosh_sq_sub_sinh_sq] using h

private theorem rrkm_barrier_tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_deriv_pos (fun x => by
    rw [(rrkm_barrier_tanh_derivative x).deriv]
    positivity)

/-- The explicit trajectory solves Hamilton's equations and keeps its initial energy. -/
theorem rrkm_barrier_trajectory (m ω L q p : ℝ) (hm : 0 < m) (hω : 0 < ω) :
    rrkmBarrierTrajectory m ω q p 0 = (q, p) ∧
    ∀ t : ℝ, let z := rrkmBarrierTrajectory m ω q p t
      HasDerivAt (fun s => (rrkmBarrierTrajectory m ω q p s).1) (z.2 / m) t ∧
      HasDerivAt (fun s => (rrkmBarrierTrajectory m ω q p s).2) (m * ω ^ 2 * z.1) t ∧
      rrkmBarrierEnergy m ω L z.1 z.2 = rrkmBarrierEnergy m ω L q p := by
  refine ⟨by simp [rrkmBarrierTrajectory], ?_⟩
  intro t
  dsimp only
  have harg : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcosh := harg.cosh
  have hsinh := harg.sinh
  refine ⟨?_, ?_, ?_⟩
  · have h := (hcosh.const_mul q).add (hsinh.const_mul (p / (m * ω)))
    have he : (rrkmBarrierTrajectory m ω q p t).2 / m =
        q * (Real.sinh (ω * t) * ω) + p / (m * ω) * (Real.cosh (ω * t) * ω) := by
      simp only [rrkmBarrierTrajectory]
      field_simp [hm.ne', hω.ne']
      <;> ring
    rw [he]
    exact h
  · have h := (hcosh.const_mul p).add (hsinh.const_mul (m * ω * q))
    have he : m * ω ^ 2 * (rrkmBarrierTrajectory m ω q p t).1 =
        p * (Real.sinh (ω * t) * ω) + m * ω * q * (Real.cosh (ω * t) * ω) := by
      simp only [rrkmBarrierTrajectory]
      field_simp [hm.ne', hω.ne']
      <;> ring
    rw [he]
    exact h
  · let z := rrkmBarrierTrajectory m ω q p t
    have hInvariant : z.2 ^ 2 - (m * ω * z.1) ^ 2 =
        p ^ 2 - (m * ω * q) ^ 2 := by
      calc
        _ = (p ^ 2 - (m * ω * q) ^ 2) *
            (Real.cosh (ω * t) ^ 2 - Real.sinh (ω * t) ^ 2) := by
          dsimp [z, rrkmBarrierTrajectory]
          field_simp [hm.ne', hω.ne']
          <;> ring
        _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    have hEnergy (r u : ℝ) : rrkmBarrierEnergy m ω L r u =
        m * ω ^ 2 * L ^ 2 / 2 + (u ^ 2 - (m * ω * r) ^ 2) / (2 * m) := by
      unfold rrkmBarrierEnergy rrkmBarrierPotential
      field_simp [hm.ne']
      <;> ring
    change rrkmBarrierEnergy m ω L z.1 z.2 = rrkmBarrierEnergy m ω L q p
    rw [hEnergy, hEnergy, hInvariant]

private theorem rrkm_barrier_position_factor (m ω q p t : ℝ) :
    (rrkmBarrierTrajectory m ω q p t).1 =
      Real.cosh (ω * t) * (q + p / (m * ω) * Real.tanh (ω * t)) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  unfold rrkmBarrierTrajectory
  field_simp [(Real.cosh_pos (ω * t)).ne']
  <;> ring

/-- For an initial negative position, the explicit criterion characterizes first crossing.
A zero of the position has positive momentum and is followed by strictly positive positions. -/
theorem rrkm_barrier_crossing (m ω q p : ℝ) (hm : 0 < m) (hω : 0 < ω) (hq : q < 0) :
    (∀ t : ℝ, 0 ≤ t → ((q, p) ∈ rrkmBarrierCrossed m ω t ↔
      0 < p ∧ -q ≤ p / (m * ω) * Real.tanh (ω * t))) ∧
    ∀ s : ℝ, 0 ≤ s → (rrkmBarrierTrajectory m ω q p s).1 = 0 →
      0 < (rrkmBarrierTrajectory m ω q p s).2 ∧
      ∀ t : ℝ, s < t → 0 < (rrkmBarrierTrajectory m ω q p t).1 := by
  have hPos (s : ℝ) : 0 ≤ (rrkmBarrierTrajectory m ω q p s).1 ↔
      -q ≤ p / (m * ω) * Real.tanh (ω * s) := by
    rw [rrkm_barrier_position_factor, mul_nonneg_iff_of_pos_left (Real.cosh_pos _)]
    constructor <;> intro h <;> linarith
  have hTanh (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Real.tanh (ω * s) := by
    simpa using rrkm_barrier_tanh_strictMono.monotone (mul_nonneg hω.le hs)
  have hForward (s : ℝ) (hs : 0 ≤ s) (h : 0 ≤ (rrkmBarrierTrajectory m ω q p s).1) :
      0 < p := by
    by_contra! hp
    have hTerm := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hp
      (mul_pos hm hω).le) (hTanh s hs)
    linarith [(hPos s).1 h]
  constructor
  · intro t ht
    constructor
    · rintro ⟨s, hs, h⟩
      have hp := hForward s hs.1 h
      exact ⟨hp, ((hPos s).1 h).trans (mul_le_mul_of_nonneg_left
        (rrkm_barrier_tanh_strictMono.monotone (mul_le_mul_of_nonneg_left hs.2 hω.le))
        (div_pos hp (mul_pos hm hω)).le)⟩
    · rintro ⟨_, h⟩
      exact ⟨t, ⟨ht, le_rfl⟩, (hPos t).2 h⟩
  · intro s hs hzero
    have hp := hForward s hs hzero.ge
    let C := Real.cosh (ω * s)
    let S := Real.sinh (ω * s)
    have hC : 0 < C := Real.cosh_pos _
    have hD : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hZ : q * C + p / (m * ω) * S = 0 := hzero
    have hScaled : m * ω * q * C + p * S = 0 := by
      calc
        _ = (m * ω) * (q * C + p / (m * ω) * S) := by
          field_simp [hm.ne', hω.ne']
          <;> ring
        _ = 0 := by rw [hZ, mul_zero]
    have hP : (rrkmBarrierTrajectory m ω q p s).2 * C = p := by
      change (p * C + m * ω * q * S) * C = p
      linear_combination p * hD + S * hScaled
    refine ⟨(mul_pos_iff_of_pos_right hC).mp (by rw [hP]; exact hp), ?_⟩
    intro t hst
    rw [rrkm_barrier_position_factor]
    apply mul_pos (Real.cosh_pos _)
    have he := mul_lt_mul_of_pos_left (rrkm_barrier_tanh_strictMono
      (mul_lt_mul_of_pos_left hst hω)) (div_pos hp (mul_pos hm hω))
    have hFirst := (hPos s).1 hzero.ge
    linarith

private def rrkmBarrierPositionWeight (m ω L β q : ℝ) : ℝ :=
  Real.exp (-β * rrkmBarrierPotential m ω L q)

private def rrkmBarrierMomentumWeight (m β p : ℝ) : ℝ :=
  Real.exp (-β * (p ^ 2 / (2 * m)))

private theorem rrkm_barrier_position_weight_continuous (m ω L β : ℝ) :
    Continuous (rrkmBarrierPositionWeight m ω L β) := by
  unfold rrkmBarrierPositionWeight rrkmBarrierPotential
  fun_prop

private theorem rrkm_barrier_weight_product (m ω L β q p : ℝ) :
    Real.exp (-β * rrkmBarrierEnergy m ω L q p) =
      rrkmBarrierPositionWeight m ω L β q * rrkmBarrierMomentumWeight m β p := by
  rw [rrkmBarrierPositionWeight, rrkmBarrierMomentumWeight, ← Real.exp_add]
  congr 1
  unfold rrkmBarrierEnergy
  ring

private theorem rrkm_barrier_gaussian_integrable (m β : ℝ) (hm : 0 < m) (hβ : 0 < β) :
    Integrable (rrkmBarrierMomentumWeight m β) := by
  have hArg (p : ℝ) : - (β / (2 * m)) * p ^ 2 = -β * (p ^ 2 / (2 * m)) := by ring
  unfold rrkmBarrierMomentumWeight
  simpa only [hArg] using
    integrable_exp_neg_mul_sq (b := β / (2 * m)) (by positivity)

private theorem rrkm_barrier_weight_integrable (m ω L β : ℝ) (hm : 0 < m) (hβ : 0 < β) :
    IntegrableOn (fun z : ℝ × ℝ => Real.exp (-β * rrkmBarrierEnergy m ω L z.1 z.2))
      (rrkmBarrierReactant L) := by
  have hQ : IntegrableOn (rrkmBarrierPositionWeight m ω L β) (Ico (-L) 0) :=
    (rrkm_barrier_position_weight_continuous m ω L β).integrableOn_Icc.mono_set Ico_subset_Icc_self
  simp_rw [rrkm_barrier_weight_product]
  rw [IntegrableOn, rrkmBarrierReactant, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]
  exact hQ.mul_prod (rrkm_barrier_gaussian_integrable m β hm hβ)

private theorem rrkm_barrier_partition_factor (m ω L β : ℝ) :
    rrkmBarrierPartition m ω L β =
      (∫ q in Ico (-L) 0, rrkmBarrierPositionWeight m ω L β q) *
        ∫ p, rrkmBarrierMomentumWeight m β p := by
  unfold rrkmBarrierPartition rrkmBarrierReactant
  simp_rw [rrkm_barrier_weight_product]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul, setIntegral_univ]

private theorem rrkm_barrier_partition_positive (m ω L β : ℝ)
    (hm : 0 < m) (hL : 0 < L) (hβ : 0 < β) : 0 < rrkmBarrierPartition m ω L β := by
  rw [rrkm_barrier_partition_factor, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith : -L ≤ 0)]
  have hQ : 0 < ∫ q in -L..0, rrkmBarrierPositionWeight m ω L β q :=
    intervalIntegral.integral_pos (by linarith)
      (rrkm_barrier_position_weight_continuous m ω L β).continuousOn
      (fun _ _ => (Real.exp_pos _).le) ⟨0, ⟨by linarith, le_rfl⟩, Real.exp_pos _⟩
  exact mul_pos hQ (integral_exp_pos (rrkm_barrier_gaussian_integrable m β hm hβ))

private theorem rrkm_barrier_crossed_slab (m ω L t : ℝ) (hm : 0 < m) (hω : 0 < ω) (ht : 0 ≤ t) :
    rrkmBarrierReactant L ∩ rrkmBarrierCrossed m ω t =
      {z : ℝ × ℝ | 0 < z.2 ∧
        z.1 ∈ Ico (-min L (z.2 / (m * ω) * Real.tanh (ω * t))) 0} := by
  ext z
  constructor
  · rintro ⟨⟨⟨hq, hq0⟩, _⟩, h⟩
    have hc := ((rrkm_barrier_crossing m ω z.1 z.2 hm hω hq0).1 t ht).1 h
    exact ⟨hc.1, by rw [← max_neg_neg]; exact max_le hq (by linarith [hc.2]), hq0⟩
  · rintro ⟨hp, hq, hq0⟩
    rw [← max_neg_neg] at hq
    have hqL := le_trans (le_max_left _ _) hq
    have hqW := le_trans (le_max_right _ _) hq
    exact ⟨⟨⟨hqL, hq0⟩, trivial⟩,
      ((rrkm_barrier_crossing m ω z.1 z.2 hm hω hq0).1 t ht).2 ⟨hp, by linarith⟩⟩

private theorem rrkm_barrier_width_nonneg (m ω L t p : ℝ) (hm : 0 < m) (hω : 0 < ω)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (hp : 0 ≤ p) :
    0 ≤ min L (p / (m * ω) * Real.tanh (ω * t)) := by
  have hTanh : 0 ≤ Real.tanh (ω * t) := by
    simpa using rrkm_barrier_tanh_strictMono.monotone (mul_nonneg hω.le ht)
  exact le_min hL (mul_nonneg (div_nonneg hp (mul_pos hm hω).le) hTanh)

/-- Positive canonical normalization and the exact first-crossing integral over positive momenta. -/
theorem rrkm_barrier_gibbs_reacted_fraction (m ω L β : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hL : 0 < L) (hβ : 0 < β) :
    0 < rrkmBarrierPartition m ω L β ∧ rrkmBarrierGibbsMass m ω L β univ = 1 ∧
    rrkmBarrierReactedFraction m ω L β 0 = 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      rrkmBarrierReactedFraction m ω L β t =
        (∫ p in Ioi (0 : ℝ), Real.exp (-β * (p ^ 2 / (2 * m))) *
          ∫ q in -min L (p / (m * ω) * Real.tanh (ω * t))..0,
            Real.exp (-β * rrkmBarrierPotential m ω L q)) / rrkmBarrierPartition m ω L β := by
  have hZ := rrkm_barrier_partition_positive m ω L β hm hL hβ
  have hMass : rrkmBarrierGibbsMass m ω L β univ = 1 := by
    unfold rrkmBarrierGibbsMass
    rw [inter_univ]
    exact div_self hZ.ne'
  have hFraction (t : ℝ) (ht : 0 ≤ t) :
      rrkmBarrierReactedFraction m ω L β t =
        (∫ p in Ioi (0 : ℝ), Real.exp (-β * (p ^ 2 / (2 * m))) *
          ∫ q in -min L (p / (m * ω) * Real.tanh (ω * t))..0,
            Real.exp (-β * rrkmBarrierPotential m ω L q)) / rrkmBarrierPartition m ω L β := by
    let d (p : ℝ) := min L (p / (m * ω) * Real.tanh (ω * t))
    let D : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1 ∈ Ico (-d z.2) 0}
    let Q := rrkmBarrierPositionWeight m ω L β
    let P := rrkmBarrierMomentumWeight m β
    let w (z : ℝ × ℝ) := Q z.1 * P z.2
    have hSet : rrkmBarrierReactant L ∩ rrkmBarrierCrossed m ω t = D :=
      rrkm_barrier_crossed_slab m ω L t hm hω ht
    have hD : MeasurableSet D := by
      have hd : Measurable d := by dsimp [d]; fun_prop
      change MeasurableSet ({z : ℝ × ℝ | (0 : ℝ) < z.2} ∩
        ({z : ℝ × ℝ | -d z.2 ≤ z.1} ∩ {z : ℝ × ℝ | z.1 < (0 : ℝ)}))
      exact (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le (hd.neg.comp measurable_snd) measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const))
    have hInt : Integrable (D.indicator w) (volume : Measure (ℝ × ℝ)) := by
      have h := (rrkm_barrier_weight_integrable m ω L β hm hβ).mono_set
        (show D ⊆ rrkmBarrierReactant L from hSet ▸ inter_subset_left)
      simp only [rrkm_barrier_weight_product] at h
      exact h.integrable_indicator hD
    have hIntegral : (∫ z in D, w z) =
        ∫ p in Ioi (0 : ℝ), P p * ∫ q in -d p..0, Q q := by
      rw [← integral_indicator hD, ← integral_indicator measurableSet_Ioi]
      rw [Measure.volume_eq_prod] at hInt ⊢
      rw [integral_prod_symm _ hInt]
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : 0 < p
      · rw [indicator_of_mem (show p ∈ Ioi (0 : ℝ) from hp)]
        have hd : 0 ≤ d p := rrkm_barrier_width_nonneg m ω L t p hm hω hL.le ht hp.le
        calc
          (∫ q, D.indicator w (q, p)) = ∫ q in Ico (-d p) 0, Q q * P p := by
            rw [← integral_indicator measurableSet_Ico]
            apply integral_congr_ae
            filter_upwards with q
            simp [D, w, hp, Set.indicator_apply]
          _ = P p * ∫ q in -d p..0, Q q := by
            rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hd), integral_Ico_eq_integral_Ioc,
              integral_mul_const, mul_comm]
      · rw [indicator_of_notMem (show p ∉ Ioi (0 : ℝ) from hp)]
        have hZero (q : ℝ) : D.indicator w (q, p) = 0 :=
          indicator_of_notMem (by simp [D, hp]) _
        simp only [hZero, integral_zero]
    unfold rrkmBarrierReactedFraction rrkmBarrierGibbsMass
    rw [hSet]
    simp only [rrkm_barrier_weight_product]
    exact congrArg (fun u : ℝ => u / rrkmBarrierPartition m ω L β) hIntegral
  refine ⟨hZ, hMass, ?_, hFraction⟩
  rw [hFraction 0 le_rfl]
  simp [min_eq_right hL.le]

private theorem rrkm_barrier_tanh_initial_derivative (ω : ℝ) :
    HasDerivAt (fun t => Real.tanh (ω * t)) ω 0 := by
  have hArg : HasDerivAt (fun t : ℝ => ω * t) ω 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
  simpa [Function.comp_def] using (rrkm_barrier_tanh_derivative (ω * 0)).comp 0 hArg

private theorem rrkm_barrier_right_quotient (F : ℝ → ℝ) (dF : ℝ)
    (h0 : F 0 = 0) (hF : HasDerivAt F dF 0) :
    Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 dF) := by
  simpa only [zero_add, h0, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    hF.tendsto_slope_zero_right

private theorem rrkm_barrier_strip_weight_derivative (m ω L β r : ℝ) :
    HasDerivAt (fun x => ∫ q in -x..0, rrkmBarrierPositionWeight m ω L β q)
      (rrkmBarrierPositionWeight m ω L β (-r)) r := by
  have hQ := rrkm_barrier_position_weight_continuous m ω L β
  have h := intervalIntegral.integral_hasDerivAt_left (hQ.intervalIntegrable (-r) 0)
    hQ.aestronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  simpa [Function.comp_def] using h.comp r (hasDerivAt_id r).neg

private theorem rrkm_barrier_strip_weight_bound (m ω L β r : ℝ) (hm : 0 < m) (hβ : 0 < β)
    (hr : 0 ≤ r) (hrL : r ≤ L) :
    ‖∫ q in -r..0, rrkmBarrierPositionWeight m ω L β q‖ ≤ r := by
  have hOrder : -r ≤ (0 : ℝ) := neg_nonpos.mpr hr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -r) (b := 0) (C := 1) (f := rrkmBarrierPositionWeight m ω L β) (fun q hq => by
      rw [uIoc_of_le hOrder] at hq
      have hAbs : |q| ≤ L := by
        rw [abs_of_nonpos hq.2]
        linarith [hq.1]
      have hSquare : q ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs q]
        gcongr
      have hU : 0 ≤ rrkmBarrierPotential m ω L q := by
        unfold rrkmBarrierPotential
        exact div_nonneg (mul_nonneg (mul_nonneg hm.le (sq_nonneg ω))
          (sub_nonneg.mpr hSquare)) (by norm_num)
      rw [rrkmBarrierPositionWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hU))
  simpa [abs_of_nonneg hr] using h

private theorem rrkm_barrier_flux_factored (m ω L β : ℝ) :
    rrkmBarrierCanonicalFlux m ω L β =
      (∫ p in Ioi (0 : ℝ), rrkmBarrierMomentumWeight m β p *
        ((p / m) * rrkmBarrierPositionWeight m ω L β 0)) / rrkmBarrierPartition m ω L β := by
  unfold rrkmBarrierCanonicalFlux
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p _
  change p / m * Real.exp (-β * rrkmBarrierEnergy m ω L 0 p) =
    rrkmBarrierMomentumWeight m β p * (p / m * rrkmBarrierPositionWeight m ω L β 0)
  rw [rrkm_barrier_weight_product]
  ring

private theorem rrkm_barrier_flux_value (m ω L β : ℝ) (hm : 0 < m) (hβ : 0 < β) :
    rrkmBarrierCanonicalFlux m ω L β =
      Real.exp (-β * (m * ω ^ 2 * L ^ 2 / 2)) / (β * rrkmBarrierPartition m ω L β) := by
  have hMomentum : (∫ p in Ioi (0 : ℝ), p / m * rrkmBarrierMomentumWeight m β p) = 1 / β := by
    unfold rrkmBarrierMomentumWeight
    rw [tst_momentum_substitution m hm (fun E => Real.exp (-β * E)),
      integral_exp_mul_Ioi (neg_neg_of_pos hβ) 0]
    simp
  rw [rrkm_barrier_flux_factored]
  have hProd (p : ℝ) : rrkmBarrierMomentumWeight m β p *
      (p / m * rrkmBarrierPositionWeight m ω L β 0) =
      (p / m * rrkmBarrierMomentumWeight m β p) * rrkmBarrierPositionWeight m ω L β 0 := by ring
  simp_rw [hProd]
  rw [integral_mul_const, hMomentum]
  simp only [rrkmBarrierPositionWeight, rrkmBarrierPotential, zero_pow (by decide : 2 ≠ 0),
    sub_zero]
  ring

set_option maxHeartbeats 800000 in
/-- The right initial derivative is positive and equals the actual normalized surface flux. -/
theorem rrkm_barrier_right_initial_flux (m ω L β : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hL : 0 < L) (hβ : 0 < β) :
    Tendsto (fun t => rrkmBarrierReactedFraction m ω L β t / t) (𝓝[>] 0)
      (𝓝 (rrkmBarrierCanonicalFlux m ω L β)) ∧
    rrkmBarrierCanonicalFlux m ω L β =
      Real.exp (-β * (m * ω ^ 2 * L ^ 2 / 2)) / (β * rrkmBarrierPartition m ω L β) ∧
    0 < rrkmBarrierCanonicalFlux m ω L β := by
  let Q := rrkmBarrierPositionWeight m ω L β
  let P := rrkmBarrierMomentumWeight m β
  let d (p t : ℝ) := min L (p / (m * ω) * Real.tanh (ω * t))
  let A (r : ℝ) := ∫ q in -r..0, Q q
  let F (t p : ℝ) := P p * (A (d p t) / t)
  let B (p : ℝ) := ((ω + 1) / (m * ω)) * (p * P p)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun r =>
    (rrkm_barrier_strip_weight_derivative m ω L β r).continuousAt
  have hP : Continuous P := by unfold P rrkmBarrierMomentumWeight; fun_prop
  have hMeas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have hd : Continuous (fun p => d p t) := by dsimp [d]; fun_prop
    have h : Continuous (F t) := hP.mul ((hA.comp hd).div_const t)
    exact h.aestronglyMeasurable
  have hIntB : Integrable B μ := by
    have hArg (p : ℝ) : - (β / (2 * m)) * p ^ 2 = -β * (p ^ 2 / (2 * m)) := by ring
    have hGaussian := integrable_mul_exp_neg_mul_sq (b := β / (2 * m)) (by positivity)
    change IntegrableOn B (Ioi 0)
    dsimp only [B, P, rrkmBarrierMomentumWeight]
    simpa only [hArg] using
      (hGaussian.const_mul ((ω + 1) / (m * ω))).integrableOn (s := Ioi 0)
  have hTanhLimit : Tendsto (fun t => Real.tanh (ω * t) / t) (𝓝[>] 0) (𝓝 ω) :=
    rrkm_barrier_right_quotient _ _ (by simp) (rrkm_barrier_tanh_initial_derivative ω)
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖F t p‖ ≤ B p := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0),
      hTanhLimit.eventually (gt_mem_nhds (show ω < ω + 1 by linarith))] with t ht hTanh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp0 : 0 < p := hp
    have ht0 : 0 < t := ht
    have hw := rrkm_barrier_width_nonneg m ω L t p hm hω hL.le ht0.le hp0.le
    have hwL : d p t ≤ L := min_le_left _ _
    have hqBound : ‖A (d p t)‖ ≤ d p t :=
      rrkm_barrier_strip_weight_bound m ω L β (d p t) hm hβ hw hwL
    have hPPos : 0 < P p := Real.exp_pos _
    have hSlope : d p t / t ≤ (p / (m * ω)) * (ω + 1) := by
      calc
        _ ≤ (p / (m * ω) * Real.tanh (ω * t)) / t :=
          div_le_div_of_nonneg_right (min_le_right _ _) ht0.le
        _ = (p / (m * ω)) * (Real.tanh (ω * t) / t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hTanh.le
          (div_pos hp0 (mul_pos hm hω)).le
    change ‖P p * (A (d p t) / t)‖ ≤ _
    rw [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hPPos, Real.norm_eq_abs t, abs_of_pos ht0]
    calc
      _ ≤ P p * (d p t / t) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hqBound ht0.le) hPPos.le
      _ ≤ P p * ((p / (m * ω)) * (ω + 1)) := mul_le_mul_of_nonneg_left hSlope hPPos.le
      _ = B p := by dsimp [B]; ring
  have hEach (p : ℝ) : Tendsto (fun t => F t p) (𝓝[>] 0) (𝓝 (P p * (p / m * Q 0))) := by
    let u (t : ℝ) := p / (m * ω) * Real.tanh (ω * t)
    have hu0 : u 0 = 0 := by simp [u]
    have hu : HasDerivAt u (p / m) 0 := by
      convert (rrkm_barrier_tanh_initial_derivative ω).const_mul (p / (m * ω)) using 1
      field_simp [hm.ne', hω.ne']
    have hUndersaturated : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < L :=
      (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show u 0 < L by rwa [hu0]))
    have hD : HasDerivAt (fun r => A r) (Q 0) 0 := by
      simpa only [A, Q, neg_zero] using rrkm_barrier_strip_weight_derivative m ω L β 0
    have hComp : HasDerivAt (fun t => A (u t)) (p / m * Q 0) 0 := by
      rw [mul_comm]
      have hAt : HasDerivAt A (Q 0) (u 0) := by simpa only [hu0] using hD
      exact hAt.comp 0 hu
    have hQuotient := rrkm_barrier_right_quotient _ _ (show A (u 0) = 0 by simp [A, hu0]) hComp
    refine (hQuotient.const_mul (P p)).congr' ?_
    filter_upwards [hUndersaturated] with t ht
    change P p * (A (u t) / t) = P p * (A (min L (u t)) / t)
    rw [min_eq_right ht.le]
  have hDCT : Tendsto (fun t => ∫ p, F t p ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, P p * (p / m * Q 0) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hMeas)
      hDom hIntB (Eventually.of_forall hEach)
  have hValue := rrkm_barrier_flux_value m ω L β hm hβ
  have hZ := rrkm_barrier_partition_positive m ω L β hm hL hβ
  refine ⟨?_, hValue, by rw [hValue]; positivity⟩
  rw [rrkm_barrier_flux_factored]
  refine (hDCT.div_const (rrkmBarrierPartition m ω L β)).congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)] with t ht
  rw [(rrkm_barrier_gibbs_reacted_fraction m ω L β hm hω hL hβ).2.2.2 t (le_of_lt ht)]
  simp only [F, μ, A, d, P, Q, rrkmBarrierMomentumWeight, rrkmBarrierPositionWeight]
  simp_rw [← mul_div_assoc]
  rw [integral_div]
  ring

private theorem rrkm_barrier_gibbs_rect (m ω L β : ℝ) (s : Set ℝ) :
    rrkmBarrierGibbsMass m ω L β {z | z.2 ∈ s} =
      ((∫ q in Ico (-L) 0, rrkmBarrierPositionWeight m ω L β q) *
        ∫ p in s, rrkmBarrierMomentumWeight m β p) / rrkmBarrierPartition m ω L β := by
  unfold rrkmBarrierGibbsMass
  have hSet : rrkmBarrierReactant L ∩ {z : ℝ × ℝ | z.2 ∈ s} = Ico (-L) 0 ×ˢ s := by
    ext z
    simp [rrkmBarrierReactant]
  rw [hSet]
  simp_rw [rrkm_barrier_weight_product]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul]

private theorem rrkm_barrier_momentum_halves (m β : ℝ) (hm : 0 < m) (hβ : 0 < β) :
    (∫ p in Iic (0 : ℝ), rrkmBarrierMomentumWeight m β p) =
      (∫ p, rrkmBarrierMomentumWeight m β p) / 2 ∧
    (∫ p in Ioi (0 : ℝ), rrkmBarrierMomentumWeight m β p) =
      (∫ p, rrkmBarrierMomentumWeight m β p) / 2 := by
  let P := rrkmBarrierMomentumWeight m β
  have hEven : (∫ p in Iic (0 : ℝ), P p) = ∫ p in Ioi (0 : ℝ), P p := by
    calc
      _ = ∫ p in Ioi (0 : ℝ), P (-p) := by simpa using (integral_comp_neg_Ioi 0 P).symm
      _ = _ := by simp [P, rrkmBarrierMomentumWeight]
  have hAdd := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (rrkm_barrier_gaussian_integrable m β hm hβ)
  rw [compl_Ioi] at hAdd
  change (∫ p in Ioi (0 : ℝ), P p) + ∫ p in Iic (0 : ℝ), P p = ∫ p, P p at hAdd
  change (∫ p in Iic (0 : ℝ), P p) = (∫ p, P p) / 2 ∧
    (∫ p in Ioi (0 : ℝ), P p) = (∫ p, P p) / 2
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- The nonpositive-momentum half of the initial law never crosses. The actual survivor
fraction stays above one half and cannot be described by a single exponential at all times. -/
theorem rrkm_barrier_survival_not_exponential (m ω L β : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hL : 0 < L) (hβ : 0 < β) :
    rrkmBarrierGibbsMass m ω L β {z | z.2 ≤ 0} = 1 / 2 ∧
    (∀ z ∈ rrkmBarrierReactant L, z.2 ≤ 0 →
      ∀ t : ℝ, 0 ≤ t → (rrkmBarrierTrajectory m ω z.1 z.2 t).1 < 0) ∧
    (∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ 1 - rrkmBarrierReactedFraction m ω L β t) ∧
    ¬ ∃ k : ℝ, ∀ t : ℝ, 0 ≤ t →
      1 - rrkmBarrierReactedFraction m ω L β t = Real.exp (-k * t) := by
  let Z := rrkmBarrierPartition m ω L β
  have hZ : 0 < Z := rrkm_barrier_partition_positive m ω L β hm hL hβ
  have hHalves := rrkm_barrier_momentum_halves m β hm hβ
  have hFactor := rrkm_barrier_partition_factor m ω L β
  have hHalfFor (s : Set ℝ) (h : (∫ p in s, rrkmBarrierMomentumWeight m β p) =
      (∫ p, rrkmBarrierMomentumWeight m β p) / 2) :
      rrkmBarrierGibbsMass m ω L β {z | z.2 ∈ s} = 1 / 2 := by
    rw [rrkm_barrier_gibbs_rect, h, ← mul_div_assoc, ← hFactor]
    change Z / 2 / Z = 1 / 2
    field_simp [hZ.ne']
  have hPermanent (z : ℝ × ℝ) (hz : z ∈ rrkmBarrierReactant L) (hp : z.2 ≤ 0)
      (t : ℝ) (ht : 0 ≤ t) : (rrkmBarrierTrajectory m ω z.1 z.2 t).1 < 0 := by
    by_contra! hq
    have hCross : z ∈ rrkmBarrierCrossed m ω t := ⟨t, ⟨ht, le_rfl⟩, hq⟩
    have hz0 : z.1 < 0 := hz.1.2
    have hp' := (((rrkm_barrier_crossing m ω z.1 z.2 hm hω hz0).1 t ht).mp hCross).1
    exact (not_lt_of_ge hp) hp'
  have hFloor (t : ℝ) (ht : 0 ≤ t) : 1 / 2 ≤ 1 - rrkmBarrierReactedFraction m ω L β t := by
    have hSub : rrkmBarrierReactant L ∩ rrkmBarrierCrossed m ω t ⊆
        rrkmBarrierReactant L ∩ {z : ℝ × ℝ | z.2 ∈ Ioi (0 : ℝ)} := by
      intro z hz
      have hz0 : z.1 < 0 := hz.1.1.2
      exact ⟨hz.1, (((rrkm_barrier_crossing m ω z.1 z.2 hm hω hz0).1 t ht).mp hz.2).1⟩
    have hUpper : rrkmBarrierReactedFraction m ω L β t ≤
        rrkmBarrierGibbsMass m ω L β {z | z.2 ∈ Ioi (0 : ℝ)} := by
      unfold rrkmBarrierReactedFraction rrkmBarrierGibbsMass
      apply div_le_div_of_nonneg_right _ hZ.le
      refine setIntegral_mono_set ((rrkm_barrier_weight_integrable m ω L β hm hβ).mono_set
        inter_subset_left) (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
      exact Eventually.of_forall hSub
    rw [hHalfFor _ hHalves.2] at hUpper
    linarith
  refine ⟨hHalfFor _ hHalves.1, hPermanent, hFloor, ?_⟩
  rintro ⟨k, hk⟩
  let G (t : ℝ) := 1 - Real.exp (-k * t)
  have hG0 : G 0 = 0 := by simp [G]
  have hG : HasDerivAt G k 0 := by
    have hArg : HasDerivAt (fun t : ℝ => -k * t) (-k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-k)
    simpa [G] using hArg.exp.const_sub (1 : ℝ)
  have hLimit := rrkm_barrier_right_quotient G k hG0 hG
  have hActual := (rrkm_barrier_right_initial_flux m ω L β hm hω hL hβ).1
  have hSame : Tendsto (fun t => rrkmBarrierReactedFraction m ω L β t / t) (𝓝[>] 0) (𝓝 k) := by
    refine hLimit.congr' ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)] with t ht
    have h := hk t (le_of_lt ht)
    have hG' : G t = rrkmBarrierReactedFraction m ω L β t := by
      dsimp [G]
      linarith
    rw [hG']
  have hK := tendsto_nhds_unique hSame hActual
  have hkPos : 0 < k := by
    rw [hK]
    exact (rrkm_barrier_right_initial_flux m ω L β hm hω hL hβ).2.2
  let t := Real.log 4 / k
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by norm_num)) hkPos.le
  have hArg : -k * t = -(Real.log 4) := by
    dsimp [t]
    field_simp [hkPos.ne']
  have hTail := hFloor t ht
  rw [hk t ht, hArg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hTail
  norm_num at hTail

end Coelestis.RateTheory
