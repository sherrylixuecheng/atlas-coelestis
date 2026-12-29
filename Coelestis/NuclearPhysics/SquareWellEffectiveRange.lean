import Coelestis.NuclearPhysics.DeuteronSquareWell
import Coelestis.NuclearPhysics.EffectiveRange
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# NP-10 · S-wave effective range of an attractive spherical square well

The reduced radial wave is regular, with `u(0) = 0` and `u′(0) = 1`. For a well of depth `V₀`,
reduced mass `μ`, and radius `R`, its interior wave number satisfies `K² = κ² + k²`,
where `κ = √(2 μ V₀)/ħ` and the exterior energy is `ħ² k²/(2 μ)`. The free exterior
solution continues the interior value and derivative at `R`. Expressing it in the
unshifted sine and cosine basis gives the phase and the effective-range function.

The zero-energy intercept defines a finite scattering length when the exterior slope is
nonzero. When the slope vanishes the exterior is constant and the threshold resonant
case has vanishing inverse length. When the intercept itself is zero, the standard
effective-range expansion fails: `k² · k cot δ` tends to `6/R³`. All expansions concern
s waves of an exactly sharp well; higher partial waves and general potentials are outside
the claim. The two-sided punctured momentum filter is used for the even effective-range
function, extending the physical result at positive momentum.

Catalogue id: NP-10. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Asymptotics Filter Real Set Topology

/-- Interior wave number at exterior wave number `k`. -/
noncomputable def squareWellScatteringK (κ k : ℝ) : ℝ := Real.sqrt (κ ^ 2 + k ^ 2)

/-- Value at the edge of the interior wave normalized to unit initial derivative. -/
noncomputable def squareWellScatteringS (κ R k : ℝ) : ℝ :=
  R * Real.sinc (squareWellScatteringK κ k * R)

/-- Derivative of the normalized interior wave at the edge. -/
noncomputable def squareWellScatteringC (κ R k : ℝ) : ℝ :=
  Real.cos (squareWellScatteringK κ k * R)

/-- The regular reduced radial wave continued by the free Cauchy data at the edge. -/
noncomputable def squareWellScatteringWave (κ R k r : ℝ) : ℝ :=
  if r ≤ R then r * Real.sinc (squareWellScatteringK κ k * r) else
    squareWellScatteringS κ R k * Real.cos (k * (r - R)) +
      squareWellScatteringC κ R k * ((r - R) * Real.sinc (k * (r - R)))

/-- Radial derivative of the continued wave. -/
noncomputable def squareWellScatteringSlope (κ R k r : ℝ) : ℝ :=
  if r ≤ R then Real.cos (squareWellScatteringK κ k * r) else
    -(squareWellScatteringS κ R k * k * Real.sin (k * (r - R))) +
      squareWellScatteringC κ R k * Real.cos (k * (r - R))

/-- Coefficient of `sin(kr)/k` in the unshifted exterior basis. -/
noncomputable def squareWellScatteringN (κ R k : ℝ) : ℝ :=
  squareWellScatteringC κ R k * Real.cos (k * R) +
    k ^ 2 * squareWellScatteringS κ R k * (R * Real.sinc (k * R))

/-- Coefficient of `cos(kr)` in the unshifted exterior basis. -/
noncomputable def squareWellScatteringD (κ R k : ℝ) : ℝ :=
  squareWellScatteringS κ R k * Real.cos (k * R) -
    squareWellScatteringC κ R k * (R * Real.sinc (k * R))

/-- A phase representative modulo π from the actual exterior coefficients. -/
noncomputable def squareWellScatteringPhase (κ R k : ℝ) : ℝ :=
  if squareWellScatteringN κ R k = 0 then Real.pi / 2 else
    Real.arctan (k * squareWellScatteringD κ R k / squareWellScatteringN κ R k)

private theorem squareWellSine_div {k : ℝ} (hk : k ≠ 0) (r : ℝ) :
    r * Real.sinc (k * r) = Real.sin (k * r) / k := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hk hr)]
    field_simp

private theorem squareWellSine_deriv (k r : ℝ) :
    HasDerivAt (fun x => x * Real.sinc (k * x)) (Real.cos (k * r)) r := by
  by_cases hk : k = 0
  · simpa [hk] using hasDerivAt_id' r
  · have h := (((hasDerivAt_id' r).const_mul k).sin.div_const k)
    have hEq : (fun x => Real.sin (k * x) / k) = (fun x => x * Real.sinc (k * x)) :=
      funext fun x => (squareWellSine_div hk x).symm
    rw [hEq] at h
    convert h using 1 <;> field_simp

private theorem squareWellScattering_exterior_basis (κ R k r : ℝ) (hr : R ≤ r) :
    squareWellScatteringWave κ R k r =
      squareWellScatteringN κ R k * (r * Real.sinc (k * r)) +
      squareWellScatteringD κ R k * Real.cos (k * r) := by
  have hWave : squareWellScatteringWave κ R k r =
      squareWellScatteringS κ R k * Real.cos (k * (r - R)) +
      squareWellScatteringC κ R k * ((r - R) * Real.sinc (k * (r - R))) := by
    rcases hr.eq_or_lt with heq | hlt
    · subst r
      simp [squareWellScatteringWave, squareWellScatteringS]
    · simp only [squareWellScatteringWave, if_neg hlt.not_ge]
  rw [hWave, squareWellScatteringN, squareWellScatteringD]
  by_cases hk : k = 0
  · simp only [hk, zero_mul, Real.cos_zero, Real.sinc_zero, zero_pow (by decide : 2 ≠ 0)]
    ring
  · simp only [squareWellSine_div hk]
    simp only [mul_sub, Real.sin_sub, Real.cos_sub]
    field_simp <;> ring

/-- The continued wave solves the reduced radial Schrödinger equation off the edge and has a
continuous first derivative through it. The origin fixes the solution's normalization. -/
theorem squareWell_scattering_solution {ħ μ V₀ R : ℝ}
    (hħ : 0 < ħ) (hμ : 0 < μ) (hV : 0 < V₀) (hR : 0 < R) (k : ℝ) :
    let κ := wellWaveNumber ħ μ V₀ 0
    let E := ħ ^ 2 * k ^ 2 / (2 * μ)
    squareWellScatteringWave κ R k 0 = 0 ∧ squareWellScatteringSlope κ R k 0 = 1 ∧
    Continuous (squareWellScatteringSlope κ R k) ∧
    (∀ r, HasDerivAt (squareWellScatteringWave κ R k) (squareWellScatteringSlope κ R k r) r) ∧
    ∀ r, r ≠ R → HasDerivAt (squareWellScatteringSlope κ R k)
      (2 * μ / ħ ^ 2 * (squareWellPotential V₀ R r - E) * squareWellScatteringWave κ R k r) r := by
  let κ := wellWaveNumber ħ μ V₀ 0
  let K := squareWellScatteringK κ k
  let E := ħ ^ 2 * k ^ 2 / (2 * μ)
  let s := squareWellScatteringS κ R k
  let c := squareWellScatteringC κ R k
  let inner : ℝ → ℝ := fun r => r * Real.sinc (K * r)
  let outer : ℝ → ℝ := fun r => s * Real.cos (k * (r - R)) +
    c * ((r - R) * Real.sinc (k * (r - R)))
  let innerSlope : ℝ → ℝ := fun r => Real.cos (K * r)
  let outerSlope : ℝ → ℝ := fun r => -(s * k * Real.sin (k * (r - R))) +
    c * Real.cos (k * (r - R))
  have hκ : 0 < κ := wellWaveNumber_pos hħ hμ (by linarith)
  have hK : 0 < K := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hκ _) (sq_nonneg k))
  have hκsq : κ ^ 2 = 2 * μ * V₀ / ħ ^ 2 := by
    simpa [κ] using wellWaveNumber_sq (hbar := ħ) (V₀ := V₀) (E := 0) hμ.le (by linarith)
  have hKsq : K ^ 2 = κ ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hInner : ∀ r, HasDerivAt inner (innerSlope r) r := squareWellSine_deriv K
  have hOuter : ∀ r, HasDerivAt outer (outerSlope r) r := by
    intro r
    have hShift := (hasDerivAt_id' r).sub_const R
    have hCos := ((hShift.const_mul k).cos).const_mul s
    have hSin := ((squareWellSine_deriv k (r - R)).comp r hShift).const_mul c
    refine (hCos.add hSin).congr_deriv ?_
    dsimp [outerSlope]
    ring
  have hSecondInner : ∀ r, HasDerivAt innerSlope (-(K ^ 2) * inner r) r := by
    intro r
    have h := ((hasDerivAt_id' r).const_mul K).cos
    refine h.congr_deriv ?_
    dsimp [inner]
    rw [squareWellSine_div hK.ne']
    field_simp <;> ring
  have hSecondOuter : ∀ r, HasDerivAt outerSlope (-(k ^ 2) * outer r) r := by
    intro r
    have hShift := ((hasDerivAt_id' r).sub_const R).const_mul k
    have h := (hShift.sin.const_mul (-(s * k))).add (hShift.cos.const_mul c)
    have hEq : (fun x => -(s * k) * Real.sin (k * (x - R)) + c * Real.cos (k * (x - R))) =
        outerSlope := funext fun x => by dsimp [outerSlope]; ring
    change HasDerivAt (fun x => -(s * k) * Real.sin (k * (x - R)) +
      c * Real.cos (k * (x - R))) _ r at h
    rw [hEq] at h
    refine h.congr_deriv ?_
    by_cases hk : k = 0
    · simp [hk]
    · dsimp [outer]
      rw [squareWellSine_div hk]
      field_simp <;> ring
  have hWaveEq : squareWellScatteringWave κ R k = (fun r => if r ≤ R then inner r else outer r) := rfl
  have hSlopeEq : squareWellScatteringSlope κ R k =
      (fun r => if r ≤ R then innerSlope r else outerSlope r) := rfl
  have hWaveInside (r : ℝ) (hr : r ≤ R) : squareWellScatteringWave κ R k r = inner r := by
    rw [squareWellScatteringWave, ite_eq_left hr]
  have hWaveOutside (r : ℝ) (hr : R < r) : squareWellScatteringWave κ R k r = outer r := by
    rw [squareWellScatteringWave, ite_eq_right hr.not_ge]
  have hSlopeInside (r : ℝ) (hr : r ≤ R) : squareWellScatteringSlope κ R k r = innerSlope r := by
    rw [squareWellScatteringSlope, ite_eq_left hr]
  have hSlopeOutside (r : ℝ) (hr : R < r) : squareWellScatteringSlope κ R k r = outerSlope r := by
    rw [squareWellScatteringSlope, ite_eq_right hr.not_ge]
  have hEdgeWave : inner R = outer R := by simp [inner, outer, s, K, squareWellScatteringS]
  have hEdgeSlope : innerSlope R = outerSlope R := by simp [innerSlope, outerSlope, c, K, squareWellScatteringC]
  change squareWellScatteringWave κ R k 0 = 0 ∧ squareWellScatteringSlope κ R k 0 = 1 ∧ _
  refine ⟨by simp [hWaveEq, hR.le, inner], by simp [hSlopeEq, hR.le, innerSlope], ?_, ?_, ?_⟩
  · rw [hSlopeEq]
    exact (continuous_iff_continuousAt.2 fun r => (hSecondInner r).continuousAt).if_le
      (continuous_iff_continuousAt.2 fun r => (hSecondOuter r).continuousAt)
      continuous_id continuous_const (fun r hr => hr ▸ hEdgeSlope)
  · intro r
    change HasDerivAt (squareWellScatteringWave κ R k) (squareWellScatteringSlope κ R k r) r
    rcases lt_trichotomy r R with hlt | heq | hgt
    · rw [hSlopeInside r hlt.le]
      exact (hInner r).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
        fun x hx => hWaveInside x (mem_Iio.mp hx).le)
    · subst r
      rw [hSlopeInside R le_rfl]
      have hL : HasDerivWithinAt (squareWellScatteringWave κ R k) (innerSlope R) (Iic R) R :=
        (hInner R).hasDerivWithinAt.congr_of_mem
          (fun x hx => hWaveInside x (mem_Iic.mp hx)) self_mem_Iic
      have hRight : HasDerivWithinAt (squareWellScatteringWave κ R k) (innerSlope R) (Ici R) R := by
        rw [hEdgeSlope]
        refine (hOuter R).hasDerivWithinAt.congr_of_mem (fun x hx => ?_) self_mem_Ici
        rcases (mem_Ici.mp hx).eq_or_lt with heq | hlt
        · subst x
          exact (hWaveInside R le_rfl).trans hEdgeWave
        · exact hWaveOutside x hlt
      simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hRight
    · rw [hSlopeOutside r hgt]
      exact (hOuter r).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
        fun x hx => hWaveOutside x (mem_Ioi.mp hx))
  · intro r hr
    change HasDerivAt (squareWellScatteringSlope κ R k)
      (2 * μ / ħ ^ 2 * (squareWellPotential V₀ R r - E) * squareWellScatteringWave κ R k r) r
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hEq : -(K ^ 2) = 2 * μ / ħ ^ 2 * (squareWellPotential V₀ R r - E) := by
        rw [hKsq, hκsq, squareWellPotential, ite_eq_left hlt.le]
        dsimp [E]; field_simp; ring
      rw [hWaveInside r hlt.le, ← hEq]
      exact (hSecondInner r).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
        fun x hx => hSlopeInside x (mem_Iio.mp hx).le)
    · have hEq : -(k ^ 2) = 2 * μ / ħ ^ 2 * (squareWellPotential V₀ R r - E) := by
        rw [squareWellPotential, ite_eq_right hgt.not_ge]
        dsimp [E]; field_simp; ring
      rw [hWaveOutside r hgt, ← hEq]
      exact (hSecondOuter r).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
        fun x hx => hSlopeOutside x (mem_Ioi.mp hx))

/-- The matched exterior coefficients give the nonzero normalized radial state's phase.
The ratio formula for `k cot δ` holds where its denominator is nonzero. -/
theorem squareWell_scattering_phase {κ R k : ℝ} (hκ : 0 < κ) (hk : k ≠ 0) :
    (∃ A : ℝ, A ≠ 0 ∧ ∀ r, R ≤ r → squareWellScatteringWave κ R k r =
      A * Real.sin (k * r + squareWellScatteringPhase κ R k)) ∧
    (squareWellScatteringD κ R k ≠ 0 →
      k * Real.cot (squareWellScatteringPhase κ R k) =
        squareWellScatteringN κ R k / squareWellScatteringD κ R k) := by
  set N := squareWellScatteringN κ R k
  set D := squareWellScatteringD κ R k
  by_cases hN : N = 0
  · have hD : D ≠ 0 := by
      intro hD
      let K := squareWellScatteringK κ k
      let s := squareWellScatteringS κ R k
      let c := squareWellScatteringC κ R k
      have hK : 0 < K := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hκ _) (sq_nonneg k))
      have hN' : c * Real.cos (k * R) + k * s * Real.sin (k * R) = 0 := by
        have h := hN
        change squareWellScatteringN κ R k = 0 at h
        rw [squareWellScatteringN, squareWellSine_div hk] at h
        convert h using 1 <;> field_simp <;> ring
      have hD' : s * Real.cos (k * R) - c * (Real.sin (k * R) / k) = 0 := by
        simpa only [D, squareWellScatteringD, squareWellSine_div hk] using hD
      have hs : s = 0 := by
        calc
          s = s * (Real.sin (k * R) ^ 2 + Real.cos (k * R) ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = (Real.sin (k * R) / k) * (c * Real.cos (k * R) + k * s * Real.sin (k * R)) +
              Real.cos (k * R) * (s * Real.cos (k * R) - c * (Real.sin (k * R) / k)) := by
            field_simp <;> ring
          _ = 0 := by rw [hN', hD']; ring
      have hc : c = 0 := by
        calc
          c = c * (Real.sin (k * R) ^ 2 + Real.cos (k * R) ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = Real.cos (k * R) * (c * Real.cos (k * R) + k * s * Real.sin (k * R)) -
              k * Real.sin (k * R) * (s * Real.cos (k * R) - c * (Real.sin (k * R) / k)) := by
            field_simp <;> ring
          _ = 0 := by rw [hN', hD']; ring
      have hs0 : Real.sin (K * R) = 0 := by
        change R * Real.sinc (K * R) = 0 at hs
        rwa [squareWellSine_div hK.ne', div_eq_zero_iff, or_iff_left hK.ne'] at hs
      change Real.cos (K * R) = 0 at hc
      have hUnit := Real.sin_sq_add_cos_sq (K * R)
      simp [hs0, hc] at hUnit
    refine ⟨⟨D, hD, fun r hr => ?_⟩, fun _ => ?_⟩
    · rw [squareWellScattering_exterior_basis κ R k r hr]
      change N * (r * Real.sinc (k * r)) + D * Real.cos (k * r) =
        D * Real.sin (k * r + (if N = 0 then Real.pi / 2 else Real.arctan (k * D / N)))
      simp [hN, Real.sin_add]
    · change k * Real.cot (if N = 0 then Real.pi / 2 else Real.arctan (k * D / N)) = N / D
      simp [hN, Real.cot_eq_cos_div_sin]
  · let u := k * D / N
    let b := Real.sqrt (1 + u ^ 2)
    have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
    have hPhase : squareWellScatteringPhase κ R k = Real.arctan u := by
      change (if N = 0 then Real.pi / 2 else Real.arctan u) = _
      rw [if_neg hN]
    refine ⟨⟨N / k * b, mul_ne_zero (div_ne_zero hN hk) hb.ne', fun r hr => ?_⟩, fun hD => ?_⟩
    · rw [squareWellScattering_exterior_basis κ R k r hr, squareWellSine_div hk, hPhase,
        Real.sin_add, Real.sin_arctan, Real.cos_arctan]
      change N * (Real.sin (k * r) / k) + D * Real.cos (k * r) =
        N / k * b * (Real.sin (k * r) * (1 / b) + Real.cos (k * r) * (u / b))
      dsimp [u]
      field_simp [hN, hk, hb.ne'] <;> ring
    · change D ≠ 0 at hD
      rw [hPhase, Real.cot_eq_cos_div_sin, Real.cos_arctan, Real.sin_arctan]
      change k * ((1 / b) / (u / b)) = N / D
      dsimp [u]
      field_simp [hN, hD, hk, hb.ne'] <;> ring

private theorem squareWellScattering_zero_data {κ : ℝ} (hκ : 0 < κ) (R : ℝ) :
    squareWellScatteringS κ R 0 = Real.sin (κ * R) / κ ∧
      squareWellScatteringC κ R 0 = Real.cos (κ * R) := by
  have hK : squareWellScatteringK κ 0 = κ := by
    simp [squareWellScatteringK, Real.sqrt_sq_eq_abs, abs_of_pos hκ]
  exact ⟨by rw [squareWellScatteringS, hK, squareWellSine_div hκ.ne'], by rw [squareWellScatteringC, hK]⟩

/-- Outside the well, the zero-energy radial state is the line with slope `c` and intercept
`−c a` when `c ≠ 0`. At threshold resonance it is a nonzero constant. -/
theorem squareWell_zero_energy_exterior {κ R : ℝ} (hκ : 0 < κ) :
    let s := Real.sin (κ * R) / κ
    let c := Real.cos (κ * R)
    (∀ r, R ≤ r → squareWellScatteringWave κ R 0 r = s + c * (r - R)) ∧
    (c ≠ 0 → ∀ r, R ≤ r → squareWellScatteringWave κ R 0 r = c * (r - (R - s / c))) ∧
    (c = 0 → s ≠ 0) := by
  let s := Real.sin (κ * R) / κ
  let c := Real.cos (κ * R)
  obtain ⟨hS, hC⟩ := squareWellScattering_zero_data hκ R
  have hExterior : ∀ r, R ≤ r → squareWellScatteringWave κ R 0 r = s + c * (r - R) := by
    intro r hr
    rw [squareWellScattering_exterior_basis κ R 0 r hr, squareWellScatteringN, squareWellScatteringD, hS, hC]
    simp only [zero_mul, Real.cos_zero, Real.sinc_zero, mul_one, zero_pow (by decide : 2 ≠ 0), add_zero]
    dsimp [s, c]
    ring
  change _ ∧ (c ≠ 0 → _) ∧ (c = 0 → _)
  refine ⟨hExterior, fun hc r hr => ?_, fun hc hs => ?_⟩
  · change squareWellScatteringWave κ R 0 r = c * (r - (R - s / c))
    rw [hExterior r hr]
    field_simp [hc] <;> ring
  · have hSin : Real.sin (κ * R) = 0 := (div_eq_zero_iff.mp hs).resolve_right hκ.ne'
    have hUnit := Real.sin_sq_add_cos_sq (κ * R)
    simp [hSin, show Real.cos (κ * R) = 0 from hc] at hUnit

private theorem squareWell_taylor_at_zero {f : ℝ → ℝ} {d b : ℝ} (hb : b < 0)
    (hf : ContDiffOn ℝ 2 f (Ioi b)) (hd : HasDerivAt f d 0) :
    (fun t => f t - (f 0 + d * t)) =O[𝓝 0] fun t => t ^ 2 := by
  have h0 : (0 : ℝ) ∈ Ioi b := hb
  have hTaylor := (taylor_isLittleO (convex_Ioi b) h0 hf).isBigO
  rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hb)] at hTaylor
  let d2 := iteratedDerivWithin 2 f (Ioi b) 0 / 2
  have hPoly (t : ℝ) : taylorWithinEval f 2 (Ioi b) 0 t = f 0 + d * t + d2 * t ^ 2 := by
    rw [taylorWithinEval_succ f 1 (Ioi b) 0 t, taylorWithinEval_succ f 0 (Ioi b) 0 t,
      taylor_within_zero_eval]
    simp only [Nat.reduceAdd, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, sub_zero,
      iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_Ioi h0, hd.deriv, smul_eq_mul]
    dsimp [d2]
    ring
  have hTaylor' : (fun t => f t - taylorWithinEval f 2 (Ioi b) 0 t) =O[𝓝 0] fun t => t ^ 2 := by
    simpa only [sub_zero] using hTaylor
  refine (hTaylor'.add (isBigO_const_mul_self d2 (fun t : ℝ => t ^ 2) (𝓝 0))).congr_left fun t => ?_
  rw [hPoly]
  ring

private theorem squareWell_scattering_interior_jets {κ : ℝ} (hκ : 0 < κ) (R : ℝ) :
    let s := Real.sin (κ * R) / κ
    let c := Real.cos (κ * R)
    ((fun k => squareWellScatteringS κ R k - (s + ((R * c - s) / (2 * κ ^ 2)) * k ^ 2))
      =O[𝓝 0] fun k => k ^ 4) ∧
    ((fun k => squareWellScatteringC κ R k - (c - (R * s / 2) * k ^ 2))
      =O[𝓝 0] fun k => k ^ 4) := by
  let s := Real.sin (κ * R) / κ
  let c := Real.cos (κ * R)
  let q : ℝ → ℝ := fun t => Real.sqrt (κ ^ 2 + t)
  let f : ℝ → ℝ := fun t => Real.sin (q t * R) / q t
  let g : ℝ → ℝ := fun t => Real.cos (q t * R)
  have hDom : ∀ t ∈ Ioi (-(κ ^ 2)), 0 < κ ^ 2 + t := by
    intro t ht
    have : -(κ ^ 2) < t := ht
    linarith
  have hqOn : ContDiffOn ℝ 2 q (Ioi (-(κ ^ 2))) := by
    apply ContDiffOn.sqrt (f := fun t : ℝ => κ ^ 2 + t)
    · fun_prop
    · exact fun t ht => (hDom t ht).ne'
  have hqPos (t : ℝ) (ht : t ∈ Ioi (-(κ ^ 2))) : 0 < q t := Real.sqrt_pos.2 (hDom t ht)
  have hfOn : ContDiffOn ℝ 2 f (Ioi (-(κ ^ 2))) :=
    ((hqOn.mul contDiffOn_const).sin).div hqOn fun t ht => (hqPos t ht).ne'
  have hgOn : ContDiffOn ℝ 2 g (Ioi (-(κ ^ 2))) := (hqOn.mul contDiffOn_const).cos
  have hq0 : q 0 = κ := by simp [q, Real.sqrt_sq_eq_abs, abs_of_pos hκ]
  have hf0 : f 0 = s := by simp [f, hq0, s]
  have hg0 : g 0 = c := by simp [g, hq0, c]
  have hκsq : 0 < κ ^ 2 := pow_pos hκ 2
  have hq : HasDerivAt q (1 / (2 * κ)) 0 := by
    have hh := ((hasDerivAt_id' (0 : ℝ)).const_add (κ ^ 2)).sqrt
      (by simpa only [add_zero] using hκsq.ne')
    change HasDerivAt q (1 / (2 * q 0)) 0 at hh
    simpa only [hq0] using hh
  have hf : HasDerivAt f ((R * c - s) / (2 * κ ^ 2)) 0 := by
    have hh := ((hq.mul_const R).sin).div hq (hq0.trans_ne hκ.ne')
    refine hh.congr_deriv ?_
    rw [hq0]
    dsimp [s, c]
    field_simp <;> ring
  have hg : HasDerivAt g (-(R * s / 2)) 0 := by
    refine ((hq.mul_const R).cos).congr_deriv ?_
    rw [hq0]
    dsimp [s]
    field_simp <;> ring
  have hComp : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝 0) := by simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
  have hfJet := (squareWell_taylor_at_zero (neg_neg_of_pos hκsq) hfOn hf).comp_tendsto hComp
  have hgJet := (squareWell_taylor_at_zero (neg_neg_of_pos hκsq) hgOn hg).comp_tendsto hComp
  rw [hf0] at hfJet
  rw [hg0] at hgJet
  change _ ∧ _
  constructor
  · refine hfJet.congr (fun k => ?_) (fun k => by change (k ^ 2) ^ 2 = k ^ 4; ring)
    dsimp only [Function.comp_apply, f, q]
    rw [squareWellScatteringS, squareWellScatteringK, squareWellSine_div
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hκsq (sq_nonneg k))).ne']
  · exact hgJet.congr (fun k => by dsimp [g, q, squareWellScatteringC, squareWellScatteringK]; ring)
      (fun k => by change (k ^ 2) ^ 2 = k ^ 4; ring)

private theorem squareWell_sinc_bound {x : ℝ} (h : |x| ≤ 1) :
    |Real.sinc x - (1 - x ^ 2 / 6)| ≤ |x| ^ 4 / 100 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    calc
      |Real.sin x / x - (1 - x ^ 2 / 6)| = |Real.sin x - (x - x ^ 3 / 6)| / |x| := by
        rw [← abs_div]
        congr 1
        field_simp <;> ring
      _ ≤ (|x| ^ 5 / 100) / |x| := div_le_div_of_nonneg_right (Real.sin_bound h) (abs_nonneg x)
      _ = |x| ^ 4 / 100 := by field_simp [abs_ne_zero.mpr hx] <;> ring

private theorem squareWell_scattering_exterior_jets (R : ℝ) :
    ((fun k => Real.cos (k * R) - (1 - R ^ 2 / 2 * k ^ 2)) =O[𝓝 0] fun k => k ^ 4) ∧
    ((fun k => R * Real.sinc (k * R) - (R - R ^ 3 / 6 * k ^ 2)) =O[𝓝 0] fun k => k ^ 4) := by
  have hNear : ∀ᶠ k : ℝ in 𝓝 0, |k * R| ≤ 1 := by
    have hC : ContinuousAt (fun k : ℝ => |k * R|) 0 := by fun_prop
    have hT : Tendsto (fun k : ℝ => |k * R|) (𝓝 0) (𝓝 0) := by simpa using hC.tendsto
    exact (hT.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk => le_of_lt hk
  constructor
  · refine isBigO_iff.2 ⟨|R| ^ 4 * (5 / 96), hNear.mono fun k hk => ?_⟩
    have hb := Real.cos_bound hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc
      |Real.cos (k * R) - (1 - R ^ 2 / 2 * k ^ 2)| =
          |Real.cos (k * R) - (1 - (k * R) ^ 2 / 2)| := by congr 1; ring
      _ ≤ |k * R| ^ 4 * (5 / 96) := hb
      _ = |R| ^ 4 * (5 / 96) * |k| ^ 4 := by rw [abs_mul]; ring
  · refine isBigO_iff.2 ⟨|R| ^ 5 / 100, hNear.mono fun k hk => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc
      |R * Real.sinc (k * R) - (R - R ^ 3 / 6 * k ^ 2)| =
          |R| * |Real.sinc (k * R) - (1 - (k * R) ^ 2 / 6)| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ |R| * (|k * R| ^ 4 / 100) := mul_le_mul_of_nonneg_left (squareWell_sinc_bound hk) (abs_nonneg R)
      _ = |R| ^ 5 / 100 * |k| ^ 4 := by rw [abs_mul]; ring

private theorem squareWell_mul_jets {f g : ℝ → ℝ} {f0 f2 g0 g2 : ℝ}
    (hg : ContinuousAt g 0)
    (hfJet : (fun k => f k - (f0 + f2 * k ^ 2)) =O[𝓝 0] fun k => k ^ 4)
    (hgJet : (fun k => g k - (g0 + g2 * k ^ 2)) =O[𝓝 0] fun k => k ^ 4) :
    (fun k => f k * g k - (f0 * g0 + (f2 * g0 + f0 * g2) * k ^ 2))
      =O[𝓝 0] fun k => k ^ 4 := by
  have hgBound : g =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := hg.isBigO
  have hfPoly : ContinuousAt (fun k : ℝ => f0 + f2 * k ^ 2) 0 := by fun_prop
  have hfBound : (fun k : ℝ => f0 + f2 * k ^ 2) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := hfPoly.isBigO
  have ha := (hfJet.mul hgBound).congr_right (fun k : ℝ => mul_one (k ^ 4))
  have hb := (hfBound.mul hgJet).congr_right (fun k : ℝ => one_mul (k ^ 4))
  refine ((ha.add hb).add (isBigO_const_mul_self (f2 * g2) (fun k : ℝ => k ^ 4) (𝓝 0))).congr_left
    fun k => by ring

private theorem squareWell_scattering_coefficients_continuous (κ R : ℝ) :
    Continuous (squareWellScatteringN κ R) ∧ Continuous (squareWellScatteringD κ R) := by
  have hK : Continuous (squareWellScatteringK κ) := by unfold squareWellScatteringK; fun_prop
  have hS : Continuous (squareWellScatteringS κ R) :=
    continuous_const.mul (Real.continuous_sinc.comp (hK.mul continuous_const))
  have hC : Continuous (squareWellScatteringC κ R) := Real.continuous_cos.comp (hK.mul continuous_const)
  have hX : Continuous (fun k : ℝ => Real.cos (k * R)) := by fun_prop
  have hY : Continuous (fun k : ℝ => R * Real.sinc (k * R)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const))
  exact ⟨(hC.mul hX).add (((continuous_pow 2).mul hS).mul hY), (hS.mul hX).sub (hC.mul hY)⟩

private theorem squareWell_scattering_coefficient_jets {κ : ℝ} (hκ : 0 < κ) (R : ℝ) :
    let s := Real.sin (κ * R) / κ
    let c := Real.cos (κ * R)
    let d := s - R * c
    ((fun k => squareWellScatteringN κ R k - (c + (R * d / 2) * k ^ 2)) =O[𝓝 0] fun k => k ^ 4) ∧
    ((fun k => squareWellScatteringD κ R k - (d + (-d / (2 * κ ^ 2) + c * R ^ 3 / 6) * k ^ 2))
      =O[𝓝 0] fun k => k ^ 4) := by
  let s := Real.sin (κ * R) / κ
  let c := Real.cos (κ * R)
  let d := s - R * c
  let S := squareWellScatteringS κ R
  let C := squareWellScatteringC κ R
  let X : ℝ → ℝ := fun k => Real.cos (k * R)
  let Y : ℝ → ℝ := fun k => R * Real.sinc (k * R)
  obtain ⟨hS, hC⟩ := squareWell_scattering_interior_jets hκ R
  obtain ⟨hX, hY⟩ := squareWell_scattering_exterior_jets R
  have hScont : ContinuousAt S 0 := by
    have hK : Continuous (squareWellScatteringK κ) := by unfold squareWellScatteringK; fun_prop
    exact (continuous_const.mul (Real.continuous_sinc.comp (hK.mul continuous_const))).continuousAt
  have hXcont : ContinuousAt X 0 := by dsimp [X]; fun_prop
  have hYcont : ContinuousAt Y 0 :=
    (continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const))).continuousAt
  have hKjet : (fun k : ℝ => k ^ 2 - (0 + 1 * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 :=
    (isBigO_zero (fun k : ℝ => k ^ 4) (𝓝 0)).congr_left (fun k => by ring)
  have hC' : (fun k => C k - (c + (-(R * s / 2)) * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 :=
    hC.congr_left (fun k => by dsimp [C, c, s]; ring)
  have hX' : (fun k => X k - (1 + (-(R ^ 2 / 2)) * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 :=
    hX.congr_left (fun k => by dsimp [X]; ring)
  have hY' : (fun k => Y k - (R + (-(R ^ 3 / 6)) * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 :=
    hY.congr_left (fun k => by dsimp [Y]; ring)
  have hCX := squareWell_mul_jets hXcont hC' hX'
  have hSX := squareWell_mul_jets hXcont hS hX'
  have hCY := squareWell_mul_jets hYcont hC' hY'
  have hKS := squareWell_mul_jets hScont hKjet hS
  have hKSY := squareWell_mul_jets hYcont hKS hY'
  change _ ∧ _
  refine ⟨(hCX.add hKSY).congr_left (fun k => ?_), (hSX.sub hCY).congr_left (fun k => ?_)⟩
  · dsimp [squareWellScatteringN, C, S, X, Y, d, c, s]
    ring
  · dsimp [squareWellScatteringD, C, S, X, Y, d]
    ring

private theorem squareWell_scattering_coefficient_zero {κ : ℝ} (hκ : 0 < κ) (R : ℝ) :
    squareWellScatteringN κ R 0 = Real.cos (κ * R) ∧
    squareWellScatteringD κ R 0 = Real.sin (κ * R) / κ - R * Real.cos (κ * R) := by
  obtain ⟨hS, hC⟩ := squareWellScattering_zero_data hκ R
  simp [squareWellScatteringN, squareWellScatteringD, hS, hC, mul_comm]

/-- The reciprocal length and effective range for every nonzero physical length, including
threshold resonance. If `c ≠ 0`, the length parameter equals `R − tan(κ R)/κ`.
If `c = 0`, the inverse length is zero and the range is `R`. The parameter `0` matches the
existing `HasEffectiveRange` convention for infinite physical scattering length. -/
theorem squareWell_hasEffectiveRange {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hLength : Real.sin (κ * R) / κ ≠ R * Real.cos (κ * R)) :
    let c := Real.cos (κ * R)
    let invA := c / (R * c - Real.sin (κ * R) / κ)
    let rEff := R - R ^ 3 * invA ^ 2 / 3 - invA / κ ^ 2
    HasEffectiveRange (squareWellScatteringPhase κ R) invA⁻¹ rEff ∧
    (c ≠ 0 → invA⁻¹ = R - Real.tan (κ * R) / κ) ∧
    (c = 0 → invA = 0 ∧ rEff = R) := by
  let s := Real.sin (κ * R) / κ
  let c := Real.cos (κ * R)
  let d := s - R * c
  let d2 := -d / (2 * κ ^ 2) + c * R ^ 3 / 6
  let invA := c / (R * c - s)
  let rEff := R - R ^ 3 * invA ^ 2 / 3 - invA / κ ^ 2
  let D := squareWellScatteringD κ R
  let N := squareWellScatteringN κ R
  let P : ℝ → ℝ := fun k => -invA + rEff / 2 * k ^ 2
  have hd : d ≠ 0 := sub_ne_zero.mpr hLength
  have hDen : R * c - s ≠ 0 := sub_ne_zero.mpr hLength.symm
  have hinv : invA = -(c / d) := by
    have heq : R * c - s = -d := by dsimp [d]; ring
    rw [show invA = c / (R * c - s) from rfl, heq, div_neg]
  obtain ⟨_, hD0⟩ := squareWell_scattering_coefficient_zero hκ R
  obtain ⟨hN, hD⟩ := squareWell_scattering_coefficient_jets hκ R
  have hNJet : (fun k => N k - (c + (R * d / 2) * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 := hN
  have hDJet : (fun k => D k - (d + d2 * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 := hD
  have hDcont : ContinuousAt D 0 := (squareWell_scattering_coefficients_continuous κ R).2.continuousAt
  have hDne : D 0 ≠ 0 := by rw [show D 0 = d from hD0]; exact hd
  have hP : (fun k => P k - (-invA + (rEff / 2) * k ^ 2)) =O[𝓝 0] fun k => k ^ 4 :=
    (isBigO_zero (fun k : ℝ => k ^ 4) (𝓝 0)).congr_left (fun k => by simp [P])
  have hConst : -invA * d = c := by rw [hinv]; field_simp
  have hQuad : (rEff / 2) * d + (-invA) * d2 = R * d / 2 := by
    dsimp only [rEff, d2]
    rw [hinv]
    field_simp [hd, hκ.ne'] <;> ring
  have hCross : (fun k => N k - P k * D k) =O[𝓝 0] fun k => k ^ 4 := by
    have hPD := squareWell_mul_jets hDcont hP hDJet
    rw [hConst, hQuad] at hPD
    exact (hNJet.sub hPD).congr_left (fun k => by ring)
  have hInvD : (fun k => (D k)⁻¹) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := (hDcont.inv₀ hDne).isBigO
  have hNear : ∀ᶠ k in 𝓝[≠] (0 : ℝ), k ≠ 0 ∧ D k ≠ 0 :=
    (show ∀ᶠ k in 𝓝[≠] (0 : ℝ), k ≠ 0 from self_mem_nhdsWithin).and
      ((hDcont.eventually_ne hDne).filter_mono nhdsWithin_le_nhds)
  have hRemainder : HasEffectiveRange (squareWellScatteringPhase κ R) invA⁻¹ rEff := by
    unfold HasEffectiveRange
    refine ((hCross.mul hInvD).mono nhdsWithin_le_nhds).congr' (hNear.mono fun k hk => ?_)
      (EventuallyEq.of_eq (funext fun k => mul_one (k ^ 4)))
    change (N k - P k * D k) * (D k)⁻¹ =
      k * Real.cot (squareWellScatteringPhase κ R k) - (-(invA⁻¹)⁻¹ + rEff * k ^ 2 / 2)
    rw [(squareWell_scattering_phase hκ hk.1).2 hk.2, inv_inv]
    change (N k - P k * D k) * (D k)⁻¹ = N k / D k - (-invA + rEff * k ^ 2 / 2)
    dsimp only [P]
    field_simp [hk.2] <;> ring
  change _ ∧ _ ∧ _
  refine ⟨hRemainder, fun hc => ?_, fun hc => ?_⟩
  · change invA⁻¹ = R - Real.tan (κ * R) / κ
    rw [Real.tan_eq_sin_div_cos]
    change (c / (R * c - s))⁻¹ = R - Real.sin (κ * R) / c / κ
    rw [inv_div]
    dsimp only [s]
    field_simp [show c ≠ 0 from hc, hκ.ne'] <;> ring
  · change c = 0 at hc
    have hZero : invA = 0 := by simp [invA, hc]
    change invA = 0 ∧ rEff = R
    exact ⟨hZero, by simp [rEff, hZero]⟩

/-- A zero physical scattering length produces a pole in `k cot δ`, rather than the zero inverse
length of a threshold resonance. The rescaled limit rules out an ordinary effective range. -/
theorem squareWell_zero_length_pole {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hLength : Real.sin (κ * R) / κ = R * Real.cos (κ * R)) :
    Tendsto (fun k => k ^ 2 * (k * Real.cot (squareWellScatteringPhase κ R k)))
      (𝓝[≠] 0) (𝓝 (6 / R ^ 3)) ∧
    ¬ ∃ a rEff, HasEffectiveRange (squareWellScatteringPhase κ R) a rEff := by
  let c := Real.cos (κ * R)
  let D := squareWellScatteringD κ R
  let N := squareWellScatteringN κ R
  let d2 := c * R ^ 3 / 6
  have hc : c ≠ 0 := by
    intro hc
    have hSin : Real.sin (κ * R) = 0 := by
      have hz : Real.sin (κ * R) / κ = 0 := hLength.trans (by simp [show Real.cos (κ * R) = 0 from hc])
      exact (div_eq_zero_iff.mp hz).resolve_right hκ.ne'
    have hUnit := Real.sin_sq_add_cos_sq (κ * R)
    simp [hSin, show Real.cos (κ * R) = 0 from hc] at hUnit
  have hd2 : d2 ≠ 0 := div_ne_zero (mul_ne_zero hc (pow_ne_zero 3 hR.ne')) (by norm_num)
  have hKnonzero : ∀ᶠ k : ℝ in 𝓝[≠] 0, k ≠ 0 := self_mem_nhdsWithin
  have hPow (n : ℕ) (hn : n ≠ 0) : Tendsto (fun k : ℝ => k ^ n) (𝓝[≠] 0) (𝓝 0) :=
    (show Tendsto (fun k : ℝ => k ^ n) (𝓝 0) (𝓝 0) by
      simpa [zero_pow hn] using ((continuous_pow n).continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
  have hDJet : (fun k => D k - d2 * k ^ 2) =O[𝓝 0] fun k => k ^ 4 := by
    simpa [hLength, d2, c, D] using (squareWell_scattering_coefficient_jets hκ R).2
  obtain ⟨C, hEstimate⟩ := isBigO_iff.mp (hDJet.mono nhdsWithin_le_nhds)
  have hDivJet : (fun k => D k / k ^ 2 - d2) =O[𝓝[≠] 0] fun k => k ^ 2 := by
    refine isBigO_iff.2 ⟨C, (hKnonzero.and hEstimate).mono fun k hk => ?_⟩
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk.1
    rw [div_sub' hk2.ne', mul_comm (k ^ 2) d2, norm_div, Real.norm_eq_abs (k ^ 2), abs_of_pos hk2]
    apply (div_le_iff₀ hk2).2
    calc
      ‖D k - d2 * k ^ 2‖ ≤ C * ‖k ^ 4‖ := hk.2
      _ = C * k ^ 2 * k ^ 2 := by rw [show k ^ 4 = k ^ 2 * k ^ 2 by ring, norm_mul,
        Real.norm_eq_abs (k ^ 2), abs_of_pos hk2]; ring
  have hDT : Tendsto (fun k => D k / k ^ 2) (𝓝[≠] 0) (𝓝 d2) :=
    tendsto_sub_nhds_zero_iff.mp (hDivJet.trans_tendsto (hPow 2 (by decide)))
  have hNear : ∀ᶠ k : ℝ in 𝓝[≠] 0, k ≠ 0 ∧ D k ≠ 0 := by
    refine hKnonzero.and ((hDT.eventually (isOpen_ne.mem_nhds hd2)).mono fun k hk => ?_)
    exact fun hD => hk (by simp [hD])
  have hNT : Tendsto N (𝓝[≠] 0) (𝓝 c) := by
    have h := ((squareWell_scattering_coefficients_continuous κ R).1.continuousAt (x := (0 : ℝ))).tendsto
    rw [(squareWell_scattering_coefficient_zero hκ R).1] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hLimit : Tendsto (fun k => k ^ 2 * (k * Real.cot (squareWellScatteringPhase κ R k)))
      (𝓝[≠] 0) (𝓝 (6 / R ^ 3)) := by
    have hp := hNT.div hDT hd2
    have hcDivide : c / d2 = 6 / R ^ 3 := by dsimp only [d2]; field_simp [hc, hR.ne'] <;> ring
    rw [hcDivide] at hp
    refine Tendsto.congr' (hNear.mono fun k hk => ?_) hp
    change N k / (D k / k ^ 2) = k ^ 2 * (k * Real.cot (squareWellScatteringPhase κ R k))
    rw [(squareWell_scattering_phase hκ hk.1).2 hk.2]
    change N k / (D k / k ^ 2) = k ^ 2 * (N k / D k)
    field_simp [hk.1, hk.2] <;> ring
  refine ⟨hLimit, ?_⟩
  rintro ⟨a, rEff, hERE⟩
  have hSmall : Tendsto (fun k => k * Real.cot (squareWellScatteringPhase κ R k) -
      (-a⁻¹ + rEff * k ^ 2 / 2)) (𝓝[≠] 0) (𝓝 0) := hERE.trans_tendsto (hPow 4 (by decide))
  have hPoly : Tendsto (fun k : ℝ => -a⁻¹ + rEff * k ^ 2 / 2) (𝓝[≠] 0) (𝓝 (-a⁻¹)) := by
    simpa using tendsto_const_nhds.add (((hPow 2 (by decide)).const_mul rEff).div_const 2)
  have hReg : Tendsto (fun k => k * Real.cot (squareWellScatteringPhase κ R k))
      (𝓝[≠] 0) (𝓝 (-a⁻¹)) := by
    convert hSmall.add hPoly using 1
    · ext k; ring
    · simp
  have hZero : Tendsto (fun k => k ^ 2 * (k * Real.cot (squareWellScatteringPhase κ R k)))
      (𝓝[≠] 0) (𝓝 0) := by simpa using (hPow 2 (by decide)).mul hReg
  exact (div_ne_zero (by norm_num : (6 : ℝ) ≠ 0) (pow_ne_zero 3 hR.ne')) (tendsto_nhds_unique hLimit hZero)

end Coelestis.NuclearPhysics
