import BoltzmannGaussian.FirstLayer
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Paper A concrete model layer

This module removes the scalar loss and Maxwellian-expansion black boxes used by
Paper A. It defines the genuine hard-potential collision frequency, proves its
linear-velocity bound from mass and first moment, records the exact nonnegative
mild-representative lower inequality, and expands powers of local Maxwellian
exponents in a real Hilbert velocity space.
-/

open MeasureTheory

namespace BoltzmannGaussian

/-- For `0 ≤ γ ≤ 1`, a nonnegative scalar power is controlled by `1 + x`. -/
theorem rpow_le_one_add_self {x γ : ℝ} (hx : 0 ≤ x) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    x ^ γ ≤ 1 + x := by
  rcases le_total x 1 with hx1 | h1x
  · exact (Real.rpow_le_one hx hx1 hγ0).trans (le_add_of_nonneg_right hx)
  · exact (Real.rpow_le_self_of_one_le h1x hγ1).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Pointwise hard-potential estimate used in the loss-frequency lemma. -/
theorem norm_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E]
    (v z : E) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ‖v - z‖ ^ γ ≤ 1 + ‖v‖ + ‖z‖ := by
  calc
    ‖v - z‖ ^ γ ≤ 1 + ‖v - z‖ :=
      rpow_le_one_add_self (norm_nonneg _) hγ0 hγ1
    _ ≤ 1 + ‖v‖ + ‖z‖ := by
      have htriangle := norm_sub_le v z
      linarith

/-- Genuine cutoff loss frequency after angular integration. -/
noncomputable def cutoffCollisionFrequency
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) (γ cb : ℝ) (F : E → ℝ) (v : E) : ℝ :=
  cb * ∫ z, ‖v - z‖ ^ γ * F z ∂μ

/-- The manuscript's loss bound follows directly from nonnegativity, mass and
first-moment bounds. The harmless factor `2` is absorbed into `A_δ`. -/
theorem cutoffCollisionFrequency_le_linear
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    {μ : Measure E} {γ cb M : ℝ} {F : E → ℝ} {v : E}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcb : 0 ≤ cb)
    (hF : ∀ᵐ z ∂μ, 0 ≤ F z)
    (hIntCollision : Integrable (fun z => ‖v - z‖ ^ γ * F z) μ)
    (hIntF : Integrable F μ)
    (hIntNormF : Integrable (fun z => ‖z‖ * F z) μ)
    (hmass : ∫ z, F z ∂μ ≤ M)
    (hmoment : ∫ z, ‖z‖ * F z ∂μ ≤ M) :
    cutoffCollisionFrequency μ γ cb F v ≤ 2 * cb * M * (1 + ‖v‖) := by
  let upper : E → ℝ := fun z => (1 + ‖v‖) * F z + ‖z‖ * F z
  have hIntUpper : Integrable upper μ :=
    (hIntF.const_mul (1 + ‖v‖)).add hIntNormF
  have hpoint : ∀ᵐ z ∂μ,
      ‖v - z‖ ^ γ * F z ≤ upper z := by
    filter_upwards [hF] with z hz
    have h := mul_le_mul_of_nonneg_right (norm_sub_rpow_le v z hγ0 hγ1) hz
    dsimp [upper]
    nlinarith
  have hint := integral_mono_ae hIntCollision hIntUpper hpoint
  have hupper : ∫ z, upper z ∂μ ≤ (1 + ‖v‖) * M + M := by
    rw [integral_add (hIntF.const_mul (1 + ‖v‖)) hIntNormF, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) hmoment
  unfold cutoffCollisionFrequency
  calc
    cb * ∫ z, ‖v - z‖ ^ γ * F z ∂μ ≤ cb * ∫ z, upper z ∂μ :=
      mul_le_mul_of_nonneg_left hint hcb
    _ ≤ cb * ((1 + ‖v‖) * M + M) := mul_le_mul_of_nonneg_left hupper hcb
    _ ≤ 2 * cb * M * (1 + ‖v‖) := by
      have hM : 0 ≤ M := le_trans (integral_nonneg_of_ae hF) hmass
      calc
        cb * ((1 + ‖v‖) * M + M) = (cb * M) * (2 + ‖v‖) := by ring
        _ ≤ (cb * M) * (2 + 2 * ‖v‖) := by
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v])
            (mul_nonneg hcb hM)
        _ = 2 * cb * M * (1 + ‖v‖) := by ring

/-- The collision frequency integrated along a characteristic inherits the
linear-velocity bound, uniformly from the same mass and first-moment constant. -/
theorem integratedCutoffCollisionFrequency_le_linear
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    {μ : Measure E} {γ cb M t : ℝ} {F : ℝ → E → ℝ} {v : E}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcb : 0 ≤ cb)
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ᵐ z ∂μ, 0 ≤ F s z)
    (hIntCollision : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun z => ‖v - z‖ ^ γ * F s z) μ)
    (hIntF : ∀ s ∈ Set.Icc (0 : ℝ) t, Integrable (F s) μ)
    (hIntNormF : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun z => ‖z‖ * F s z) μ)
    (hmass : ∀ s ∈ Set.Icc (0 : ℝ) t, ∫ z, F s z ∂μ ≤ M)
    (hmoment : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∫ z, ‖z‖ * F s z ∂μ ≤ M)
    (htime : IntervalIntegrable
      (fun s => cutoffCollisionFrequency μ γ cb (F s) v) volume 0 t) :
    (∫ s in (0 : ℝ)..t, cutoffCollisionFrequency μ γ cb (F s) v) ≤
      t * (2 * cb * M * (1 + ‖v‖)) := by
  have hconst : IntervalIntegrable
      (fun _s : ℝ => 2 * cb * M * (1 + ‖v‖)) volume 0 t :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on ht htime hconst
    (fun s hs => cutoffCollisionFrequency_le_linear hγ0 hγ1 hcb
      (hF s hs) (hIntCollision s hs) (hIntF s hs) (hIntNormF s hs)
      (hmass s hs) (hmoment s hs))
  calc
    (∫ s in (0 : ℝ)..t, cutoffCollisionFrequency μ γ cb (F s) v) ≤
        ∫ _s in (0 : ℝ)..t, 2 * cb * M * (1 + ‖v‖) := hmono
    _ = t * (2 * cb * M * (1 + ‖v‖)) := by simp; ring

/-- Exact scalar mild identity at one characteristic point. This is the defining
identity required of a Paper A mild representative. -/
def MildIdentityAt
    (δ initial lossIntegral gainContribution value : ℝ) : Prop :=
  value = initial * Real.exp (-lossIntegral / δ) + gainContribution

/-- Positivity of the gain term gives the characteristic lower bound. -/
theorem mildCharacteristicLower
    {δ initial lossIntegral gainContribution value : ℝ}
    (hidentity : MildIdentityAt δ initial lossIntegral gainContribution value)
    (hgain : 0 ≤ gainContribution) :
    initial * Real.exp (-lossIntegral / δ) ≤ value := by
  rw [hidentity]
  exact le_add_of_nonneg_right hgain

/-- A strict Gaussian mismatch is impossible for a nonnegative mild
representative once the characteristic loss has a supplied upper cap. Unlike
the first-layer bridge theorem, the lower bound is derived here from the exact
mild identity and gain positivity. -/
theorem mildStrictQuadraticContradiction
    {r initial loss gain value lossCap : ℕ → ℝ}
    {initialError upperError lowerOrder : ℝ → ℝ}
    {δ ah ac : ℝ}
    (hδ : 0 < δ) (hgap : ah < ac)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hlowerOrder : Filter.Tendsto
      (fun x => lowerOrder x / x ^ (2 : ℝ)) Filter.atTop (nhds 0))
    (hlowerOrderEq : ∀ n,
      lowerOrder (r n) = initialError (r n) - upperError (r n) - lossCap n / δ)
    (hinit : ∀ n,
      Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) ≤ initial n)
    (hloss : ∀ n, loss n ≤ lossCap n)
    (hmild : ∀ n, MildIdentityAt δ (initial n) (loss n) (gain n) (value n))
    (hgain : ∀ n, 0 ≤ gain n)
    (hupper : ∀ n,
      value n ≤ Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))) :
    False := by
  let G : ℕ → ℝ := fun n =>
    value n / Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))
  have hGupper : ∀ n, G n ≤ 1 := by
    intro n
    unfold G
    exact (div_le_one (Real.exp_pos _)).2 (hupper n)
  have hGlower : ∀ n,
      Real.exp ((ac - ah) * r n ^ (2 : ℝ) + lowerOrder (r n)) ≤ G n := by
    intro n
    have hlossexp : Real.exp (-lossCap n / δ) ≤ Real.exp (-loss n / δ) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_div_iff_of_pos_right hδ).2 (neg_le_neg (hloss n))
    have hinitnonneg : 0 ≤ initial n :=
      (Real.exp_pos _).le.trans (hinit n)
    have hchar : initial n * Real.exp (-loss n / δ) ≤ value n :=
      mildCharacteristicLower (hmild n) (hgain n)
    have hlowerVal :
        Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n) - lossCap n / δ) ≤
          value n := by
      calc
        Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n) - lossCap n / δ) =
            Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) *
              Real.exp (-lossCap n / δ) := by
                rw [← Real.exp_add]
                congr 1
                ring
        _ ≤ initial n * Real.exp (-lossCap n / δ) :=
          mul_le_mul_of_nonneg_right (hinit n) (Real.exp_pos _).le
        _ ≤ initial n * Real.exp (-loss n / δ) :=
          mul_le_mul_of_nonneg_left hlossexp hinitnonneg
        _ ≤ value n := hchar
    unfold G
    apply (le_div_iff₀ (Real.exp_pos _)).2
    calc
      Real.exp ((ac - ah) * r n ^ (2 : ℝ) + lowerOrder (r n)) *
          Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n)) =
        Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n) - lossCap n / δ) := by
          rw [← Real.exp_add, hlowerOrderEq n]
          congr 1
          ring
      _ ≤ value n := hlowerVal
  exact strictQuadraticEnvelopeContradiction hr (sub_pos.mpr hgap) hlowerOrder
    (Filter.Eventually.of_forall hGlower) (Filter.Eventually.of_forall hGupper)

/-- Genuine cutoff-model specialization: the loss cap used above is derived
from the actual collision-frequency integral and uniform mass/first moment. -/
theorem cutoffMildStrictQuadraticContradiction
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    {μ : Measure E} {γ cb M δ ah ac : ℝ}
    {r t : ℕ → ℝ} {v : ℕ → E} {F : ℕ → ℝ → E → ℝ}
    {initial gain value : ℕ → ℝ}
    {initialError upperError lowerOrder : ℝ → ℝ}
    (hδ : 0 < δ) (hgap : ah < ac)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcb : 0 ≤ cb)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hvr : ∀ n, ‖v n‖ = r n)
    (ht : ∀ n, 0 ≤ t n)
    (hF : ∀ n s, s ∈ Set.Icc (0 : ℝ) (t n) → ∀ᵐ z ∂μ, 0 ≤ F n s z)
    (hIntCollision : ∀ n s, s ∈ Set.Icc (0 : ℝ) (t n) →
      Integrable (fun z => ‖v n - z‖ ^ γ * F n s z) μ)
    (hIntF : ∀ n s, s ∈ Set.Icc (0 : ℝ) (t n) → Integrable (F n s) μ)
    (hIntNormF : ∀ n s, s ∈ Set.Icc (0 : ℝ) (t n) →
      Integrable (fun z => ‖z‖ * F n s z) μ)
    (hmass : ∀ n s, s ∈ Set.Icc (0 : ℝ) (t n) → ∫ z, F n s z ∂μ ≤ M)
    (hmoment : ∀ n s, s ∈ Set.Icc (0 : ℝ) (t n) →
      ∫ z, ‖z‖ * F n s z ∂μ ≤ M)
    (htime : ∀ n, IntervalIntegrable
      (fun s => cutoffCollisionFrequency μ γ cb (F n s) (v n)) volume 0 (t n))
    (hlowerOrder : Filter.Tendsto
      (fun x => lowerOrder x / x ^ (2 : ℝ)) Filter.atTop (nhds 0))
    (hlowerOrderEq : ∀ n,
      lowerOrder (r n) = initialError (r n) - upperError (r n) -
        (t n * (2 * cb * M * (1 + r n))) / δ)
    (hinit : ∀ n,
      Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) ≤ initial n)
    (hmild : ∀ n, MildIdentityAt δ (initial n)
      (∫ s in (0 : ℝ)..t n, cutoffCollisionFrequency μ γ cb (F n s) (v n))
      (gain n) (value n))
    (hgain : ∀ n, 0 ≤ gain n)
    (hupper : ∀ n,
      value n ≤ Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))) :
    False := by
  let loss : ℕ → ℝ := fun n =>
    ∫ s in (0 : ℝ)..t n, cutoffCollisionFrequency μ γ cb (F n s) (v n)
  let lossCap : ℕ → ℝ := fun n => t n * (2 * cb * M * (1 + r n))
  apply mildStrictQuadraticContradiction hδ hgap hr hlowerOrder
    (fun n => by simpa [lossCap] using hlowerOrderEq n) hinit
  · intro n
    simpa [lossCap, hvr n] using
      integratedCutoffCollisionFrequency_le_linear (ht n) hγ0 hγ1 hcb
        (fun s hs => hF n s hs) (fun s hs => hIntCollision n s hs)
        (fun s hs => hIntF n s hs) (fun s hs => hIntNormF n s hs)
        (fun s hs => hmass n s hs) (fun s hs => hmoment n s hs) (htime n)
  · intro n
    simpa [loss] using hmild n
  · exact hgain
  · exact hupper

/-- Exponent of the normalized local Maxwellian, excluding its velocity-
independent density/temperature prefactor. -/
noncomputable def localMaxwellianExponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℝ) (u v : E) : ℝ :=
  -‖v - u‖ ^ 2 / (2 * T)

/-- Difference between the exponents of two Maxwellian powers. -/
noncomputable def maxwellianPowerExponentGap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α β Th Tc : ℝ) (uh uc v : E) : ℝ :=
  α * localMaxwellianExponent Th uh v -
    β * localMaxwellianExponent Tc uc v

/-- Exact quadratic, linear and constant decomposition of the Maxwellian-power
exponent gap. -/
theorem maxwellianPowerExponentGap_expand
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β Th Tc : ℝ} (hTh : Th ≠ 0) (hTc : Tc ≠ 0) (uh uc v : E) :
    maxwellianPowerExponentGap α β Th Tc uh uc v =
      (β / (2 * Tc) - α / (2 * Th)) * ‖v‖ ^ 2 +
      inner ℝ ((α / Th) • uh - (β / Tc) • uc) v +
      (β * ‖uc‖ ^ 2 / (2 * Tc) - α * ‖uh‖ ^ 2 / (2 * Th)) := by
  simp only [maxwellianPowerExponentGap, localMaxwellianExponent, norm_sub_sq_real]
  rw [real_inner_comm uh v, real_inner_comm uc v]
  simp only [inner_sub_left, real_inner_smul_left]
  field_simp
  ring

/-- At equality of the quadratic coefficients, the exact residual exponent is
linear in the center difference, up to a velocity-independent constant. -/
theorem criticalMaxwellianPowerExponentGap_expand
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β Th Tc lam : ℝ} (hTh : Th ≠ 0) (hTc : Tc ≠ 0)
    (heqH : α / Th = lam) (heqC : β / Tc = lam) (uh uc v : E) :
    maxwellianPowerExponentGap α β Th Tc uh uc v =
      inner ℝ (lam • (uh - uc)) v +
      (β * ‖uc‖ ^ 2 / (2 * Tc) - α * ‖uh‖ ^ 2 / (2 * Th)) := by
  have ha : α = lam * Th := (div_eq_iff hTh).mp heqH
  have hb : β = lam * Tc := (div_eq_iff hTc).mp heqC
  rw [maxwellianPowerExponentGap_expand hTh hTc]
  have hhalfH : α / (2 * Th) = lam / 2 := by
    rw [ha]
    field_simp
  have hhalfC : β / (2 * Tc) = lam / 2 := by
    rw [hb]
    field_simp
  rw [hhalfH, hhalfC, heqH, heqC]
  simp [smul_sub]

/-- The stationary background `ρ = p/T`, `u = 0` has constant pressure. -/
theorem stationaryDensityTemperatureIdentity
    {p T : ℝ} (hT : T ≠ 0) : (p / T) * T = p := by
  exact div_mul_cancel₀ p hT

end BoltzmannGaussian
